module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The Hecke-Baxter Operator for `GL(ℓ+1, ℝ)` and the Rank-One Realization

This file formalizes Sections 2 and 3 of Gerasimov–Lebedev–Oblezin (`arXiv:2412.11604`):
the `O(ℓ+1)`-biinvariant Hecke-Baxter kernel `Q_{s,c}` on `GL(ℓ+1, ℝ)`, the local Archimedean
`L`-factors `L(s)` and `L(s; c)`, the `GL₁(ℝ)` convolution eigenfunction identity with respect
to the Haar measure `dy / |y|`, and the rank-one hyperbolic harmonic oscillator realization on
`𝓢(ℝ, ℂ)` reproducing `Q_{1/2 + iκ, c}` as a generalized Whittaker matrix element.

## Main declarations

- `heckeBaxterKernel`: the kernel `Q_{s,c}(g) = |det g|^{s + ℓ/2} exp(-Tr(gᵀ g) / (2c))`.
- `heckeBaxterKernel_biinvariant`: `O(ℓ+1)`-biinvariance of `Q_{s,c}`.
- `archimedeanLFactor`, `normalizedArchimedeanLFactor`: the local Archimedean `L`-factors.
- `gl1SphericalChar`, `gl1HeckeBaxterKernel`, `gl1Convolution`: rank-one spherical character,
  Hecke-Baxter kernel, and `GL₁(ℝ)` convolution with Haar measure `dy / |y|`.
- `gl1_heckeBaxter_convolution_eq`: proof of `(Q_{s,c} * Φ_γ)(x) = L(s, c) Φ_γ(x)` for
  `0 < c` and `0 < Re(s)`.
- `schwartzX1`, `schwartzY1`, `schwartzH1`, `schwartzC1`: operators of the `hgl₁`
  representation on `𝓢(ℝ, ℂ)` and their commutation relations.
- `schwartzH1Tilde`: repaired oscillator shift `H + (2 i c)⁻¹ (XY + YX)` commuting with
  `X` and `Y`.
- `gl1SphericalVec`, `gl1WhittakerDist`, `gl1GroupAction`, `gl1WhittakerMatrixElement`,
  `gl1WhittakerMatrixElement_eq_heckeBaxterKernel`: matrix-element realization of `Q_{s,c}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604`):
- Section 2: `heckeBaxterKernel`,
  `heckeBaxterKernel_biinvariant`, `archimedeanLFactor`, `normalizedArchimedeanLFactor`.
- Section 3: `gl1SphericalChar`, `gl1HeckeBaxterKernel`,
  `gl1_heckeBaxter_convolution_eq`, `schwartzX1`–`schwartzC1`, `gl1SphericalVec`,
  `gl1WhittakerDist`, `gl1GroupAction`, `gl1WhittakerMatrixElement_eq_heckeBaxterKernel`.

## Formalization notes

In Section 3 (`main.tex` L885), the decoupling element is written `H - (1/2) C⁻¹ (XY + YX)`;
with `[X, Y] = C` and `[H, X] = X`, the commuting element is `H + (1/2) C⁻¹ (XY + YX)`
(`schwartzH1Tilde`). See `Papers/arxiv_2412_11604/Errata.lean` and
`Papers/arxiv_2412_11604/README.md`.
-/

public section

namespace Papers.arxiv_2412_11604

open Complex MeasureTheory Matrix
open scoped ContDiff SchwartzMap

/-! ### Section 2: `GL(ℓ+1, ℝ)` Hecke-Baxter kernel and Archimedean `L`-factors -/

/-- The `O(ℓ+1)`-biinvariant Hecke-Baxter kernel
`Q_{s,c}(g) = |det g|^{s + ℓ/2} exp(-Tr(gᵀ g) / (2c))` on `GL(ℓ+1, ℝ)`. -/
noncomputable def heckeBaxterKernel (l : ℕ) (s : ℂ) (c : ℝ) (g : GL (Fin (l + 1)) ℝ) : ℂ :=
  ((|g.val.det| : ℝ) : ℂ) ^ (s + (l : ℂ) / 2) *
    Complex.exp (-(1 / (2 * (c : ℂ))) * ((g.valᵀ * g.val).trace : ℂ))

theorem heckeBaxterKernel_def (l : ℕ) (s : ℂ) (c : ℝ) (g : GL (Fin (l + 1)) ℝ) :
    heckeBaxterKernel l s c g =
      ((|g.val.det| : ℝ) : ℂ) ^ (s + (l : ℂ) / 2) *
        Complex.exp (-(1 / (2 * (c : ℂ))) * ((g.valᵀ * g.val).trace : ℂ)) := by
  rfl

private lemma abs_det_orthogonal {n : ℕ} (k : Matrix.orthogonalGroup (Fin n) ℝ) :
    |(k : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  have hmem : (k : Matrix (Fin n) (Fin n) ℝ)ᵀ * (k : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp k.2
  have hsq : (k : Matrix (Fin n) (Fin n) ℝ).det * (k : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have hdet := congrArg Matrix.det hmem
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using hdet
  have hsq' : |(k : Matrix (Fin n) (Fin n) ℝ).det| ^ 2 = 1 := by
    rw [sq_abs, sq, hsq]
  nlinarith [abs_nonneg (k : Matrix (Fin n) (Fin n) ℝ).det]

/-- Canonical inclusion of the real orthogonal group `O(n)` into `GL(n, ℝ)`. -/
def orthogonalToGL {n : ℕ} (k : Matrix.orthogonalGroup (Fin n) ℝ) : GL (Fin n) ℝ :=
  ⟨k.1, k.1ᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp k.2,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp k.2⟩

theorem orthogonalToGL_val {n : ℕ} (k : Matrix.orthogonalGroup (Fin n) ℝ) :
    (orthogonalToGL k).val = (k : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

@[simp]
theorem orthogonalToGL_coe {n : ℕ} (k : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((orthogonalToGL k : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = k.1 := by
  rfl

/-- Left `O(ℓ+1)`-invariance of the Hecke-Baxter kernel `Q_{s,c}`. -/
theorem heckeBaxterKernel_mul_orthogonal_left (l : ℕ) (s : ℂ) (c : ℝ)
    (k : Matrix.orthogonalGroup (Fin (l + 1)) ℝ) (g : GL (Fin (l + 1)) ℝ) :
    heckeBaxterKernel l s c (orthogonalToGL k * g) = heckeBaxterKernel l s c g := by
  rw [heckeBaxterKernel_def, heckeBaxterKernel_def]
  have hktk : k.1ᵀ * k.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (l + 1)) ℝ).mp k.2
  have hdet : |(orthogonalToGL k * g).val.det| = |g.val.det| := by
    simp [Units.val_mul, Matrix.det_mul, abs_mul, abs_det_orthogonal k]
  have htr : ((orthogonalToGL k * g).valᵀ * (orthogonalToGL k * g).val).trace =
      (g.valᵀ * g.val).trace := by
    have hmul : (orthogonalToGL k * g).valᵀ * (orthogonalToGL k * g).val = g.valᵀ * g.val := by
      simp only [Units.val_mul, orthogonalToGL_coe, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc k.1ᵀ k.1 g.val, hktk, Matrix.one_mul]
    rw [hmul]
  rw [hdet, htr]

/-- Right `O(ℓ+1)`-invariance of the Hecke-Baxter kernel `Q_{s,c}`. -/
theorem heckeBaxterKernel_mul_orthogonal_right (l : ℕ) (s : ℂ) (c : ℝ)
    (g : GL (Fin (l + 1)) ℝ) (k : Matrix.orthogonalGroup (Fin (l + 1)) ℝ) :
    heckeBaxterKernel l s c (g * orthogonalToGL k) = heckeBaxterKernel l s c g := by
  rw [heckeBaxterKernel_def, heckeBaxterKernel_def]
  have hkkt : k.1 * k.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (l + 1)) ℝ).mp k.2
  have hdet : |(g * orthogonalToGL k).val.det| = |g.val.det| := by
    simp [Units.val_mul, Matrix.det_mul, abs_mul, abs_det_orthogonal k]
  have htr : ((g * orthogonalToGL k).valᵀ * (g * orthogonalToGL k).val).trace =
      (g.valᵀ * g.val).trace := by
    simp only [Units.val_mul, orthogonalToGL_coe, Matrix.transpose_mul]
    rw [Matrix.trace_mul_comm]
    have h1 : g.val * k.1 * (k.1ᵀ * g.valᵀ) = g.val * g.valᵀ := by
      rw [Matrix.mul_assoc g.val k.1 (k.1ᵀ * g.valᵀ), ← Matrix.mul_assoc k.1 k.1ᵀ g.valᵀ,
        hkkt, Matrix.one_mul]
    rw [h1, Matrix.trace_mul_comm]
  rw [hdet, htr]

/-- `O(ℓ+1)`-biinvariance of the Hecke-Baxter kernel `Q_{s,c}`. -/
theorem heckeBaxterKernel_biinvariant (l : ℕ) (s : ℂ) (c : ℝ)
    (k₁ k₂ : Matrix.orthogonalGroup (Fin (l + 1)) ℝ) (g : GL (Fin (l + 1)) ℝ) :
    heckeBaxterKernel l s c (orthogonalToGL k₁ * g * orthogonalToGL k₂) =
      heckeBaxterKernel l s c g := by
  rw [heckeBaxterKernel_mul_orthogonal_right, heckeBaxterKernel_mul_orthogonal_left]

/-- The local Archimedean `L`-factor `L(s; c) = ∏_{j} (2c)^{(s - iγ_j)/2} Γ((s - iγ_j)/2)`
attached to a spherical principal series parameter `γ : Fin (l + 1) → ℝ`. -/
noncomputable def archimedeanLFactor (l : ℕ) (γ : Fin (l + 1) → ℝ) (s : ℂ) (c : ℝ) : ℂ :=
  ∏ j : Fin (l + 1),
    ((2 * (c : ℂ)) ^ ((s - Complex.I * (γ j : ℂ)) / 2) *
      Complex.Gamma ((s - Complex.I * (γ j : ℂ)) / 2))

theorem archimedeanLFactor_def (l : ℕ) (γ : Fin (l + 1) → ℝ) (s : ℂ) (c : ℝ) :
    archimedeanLFactor l γ s c =
      ∏ j : Fin (l + 1),
        ((2 * (c : ℂ)) ^ ((s - Complex.I * (γ j : ℂ)) / 2) *
          Complex.Gamma ((s - Complex.I * (γ j : ℂ)) / 2)) := by
  rfl

/-- The globally normalized local Archimedean `L`-factor
`L(s) = ∏_{j} π^{-(s - iγ_j)/2} Γ((s - iγ_j)/2)`. -/
noncomputable def normalizedArchimedeanLFactor (l : ℕ) (γ : Fin (l + 1) → ℝ) (s : ℂ) : ℂ :=
  ∏ j : Fin (l + 1),
    ((Real.pi : ℂ) ^ (-((s - Complex.I * (γ j : ℂ)) / 2)) *
      Complex.Gamma ((s - Complex.I * (γ j : ℂ)) / 2))

theorem normalizedArchimedeanLFactor_def (l : ℕ) (γ : Fin (l + 1) → ℝ) (s : ℂ) :
    normalizedArchimedeanLFactor l γ s =
      ∏ j : Fin (l + 1),
        ((Real.pi : ℂ) ^ (-((s - Complex.I * (γ j : ℂ)) / 2)) *
          Complex.Gamma ((s - Complex.I * (γ j : ℂ)) / 2)) := by
  rfl

private lemma ofReal_pos_inv_cpow {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    ((r : ℂ)⁻¹) ^ w = (r : ℂ) ^ (-w) := by
  rw [Complex.cpow_neg]
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr]
    exact Real.pi_ne_zero.symm
  have hite : (if (r : ℂ).arg = Real.pi then starRingEnd ℂ ((r : ℂ) ^ starRingEnd ℂ w)⁻¹
      else ((r : ℂ) ^ w)⁻¹) = ((r : ℂ) ^ w)⁻¹ := by
    split_ifs with h
    · exact absurd h harg
    · rfl
  exact (Complex.inv_cpow_eq_ite (r : ℂ) w).trans hite

/-- Fixing `2c = π⁻¹` recovers the globally normalized Archimedean `L`-factor. -/
theorem archimedeanLFactor_eq_normalized_of_two_mul_eq_inv_pi
    (l : ℕ) (γ : Fin (l + 1) → ℝ) (s : ℂ) {c : ℝ} (hc : 2 * c = Real.pi⁻¹) :
    archimedeanLFactor l γ s c = normalizedArchimedeanLFactor l γ s := by
  rw [archimedeanLFactor_def, normalizedArchimedeanLFactor_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h2c : (2 * (c : ℂ)) = (Real.pi : ℂ)⁻¹ := by
    have : ((2 * c : ℝ) : ℂ) = ((Real.pi⁻¹ : ℝ) : ℂ) := congrArg (fun r : ℝ ↦ (r : ℂ)) hc
    simpa using this
  rw [h2c, ofReal_pos_inv_cpow Real.pi_pos.le]

/-! ### Section 3: The `GL₁(ℝ)` Hecke-Baxter kernel, spherical character, and convolution -/

/-- The rank-one Hecke-Baxter kernel `Q_{s,c}(x) = |x|^s exp(-x² / (2c))` on `GL₁(ℝ) = ℝˣ`. -/
noncomputable def gl1HeckeBaxterKernel (s : ℂ) (c : ℝ) (x : ℝˣ) : ℂ :=
  ((|x.val| : ℝ) : ℂ) ^ s * Complex.exp (-(((x.val ^ 2) / (2 * c) : ℝ) : ℂ))

theorem gl1HeckeBaxterKernel_def (s : ℂ) (c : ℝ) (x : ℝˣ) :
    gl1HeckeBaxterKernel s c x =
      ((|x.val| : ℝ) : ℂ) ^ s * Complex.exp (-(((x.val ^ 2) / (2 * c) : ℝ) : ℂ)) := by
  rfl

/-- `O₁ = {±1}`-invariance of the `GL₁(ℝ)` Hecke-Baxter kernel. -/
@[simp]
theorem gl1HeckeBaxterKernel_neg (s : ℂ) (c : ℝ) (x : ℝˣ) :
    gl1HeckeBaxterKernel s c (-x) = gl1HeckeBaxterKernel s c x := by
  simp [gl1HeckeBaxterKernel_def]

/-- Canonical identification `GL(1, ℝ) ≃* ℝˣ`. -/
def glOneMulEquivUnits : GL (Fin 1) ℝ ≃* ℝˣ where
  toFun g :=
    ⟨g.val 0 0, g.inv 0 0,
      by simpa [Matrix.mul_apply] using congrFun (congrFun g.val_inv 0) 0,
      by simpa [Matrix.mul_apply] using congrFun (congrFun g.inv_val 0) 0⟩
  invFun x :=
    ⟨Matrix.of (fun _ _ ↦ x.val), Matrix.of (fun _ _ ↦ x.inv),
      by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply],
      by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩
  left_inv g := by
    ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := by
    ext; rfl
  map_mul' g₁ g₂ := by
    ext; simp [Units.val_mul, Matrix.mul_apply]

theorem glOneMulEquivUnits_val (g : GL (Fin 1) ℝ) :
    (glOneMulEquivUnits g).val = g.val 0 0 := by
  rfl

/-- `gl1HeckeBaxterKernel` coincides with `heckeBaxterKernel 0` under `GL(1, ℝ) ≃* ℝˣ`. -/
theorem gl1HeckeBaxterKernel_eq_heckeBaxterKernel_zero (s : ℂ) (c : ℝ) (g : GL (Fin 1) ℝ) :
    gl1HeckeBaxterKernel s c (glOneMulEquivUnits g) = heckeBaxterKernel 0 s c g := by
  rw [gl1HeckeBaxterKernel_def, heckeBaxterKernel_def, glOneMulEquivUnits_val]
  have hdet : g.val.det = g.val 0 0 := Matrix.det_fin_one g.val
  have htr : (g.valᵀ * g.val).trace = (g.val 0 0) ^ 2 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  rw [hdet, htr]
  congr 1
  · simp
  · congr 1
    push_cast
    ring

/-- The spherical character / zonal spherical function `Φ_γ(x) = |x|^{iγ}` of the
one-dimensional principal series representation of `GL₁(ℝ) = ℝˣ`. -/
noncomputable def gl1SphericalChar (γ : ℝ) (x : ℝˣ) : ℂ :=
  ((|x.val| : ℝ) : ℂ) ^ (Complex.I * (γ : ℂ))

theorem gl1SphericalChar_def (γ : ℝ) (x : ℝˣ) :
    gl1SphericalChar γ x = ((|x.val| : ℝ) : ℂ) ^ (Complex.I * (γ : ℂ)) := by
  rfl

@[simp]
theorem gl1SphericalChar_one (γ : ℝ) : gl1SphericalChar γ 1 = 1 := by
  simp [gl1SphericalChar_def]

@[simp]
theorem gl1SphericalChar_neg (γ : ℝ) (x : ℝˣ) :
    gl1SphericalChar γ (-x) = gl1SphericalChar γ x := by
  simp [gl1SphericalChar_def]

theorem gl1SphericalChar_mul (γ : ℝ) (x y : ℝˣ) :
    gl1SphericalChar γ (x * y) = gl1SphericalChar γ x * gl1SphericalChar γ y := by
  rw [gl1SphericalChar_def, gl1SphericalChar_def, gl1SphericalChar_def]
  rw [Units.val_mul, abs_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]

theorem gl1SphericalChar_inv (γ : ℝ) (x : ℝˣ) :
    gl1SphericalChar γ x⁻¹ = ((|x.val| : ℝ) : ℂ) ^ (-(Complex.I * (γ : ℂ))) := by
  rw [gl1SphericalChar_def, Units.val_inv_eq_inv_val, abs_inv, Complex.ofReal_inv,
    ofReal_pos_inv_cpow (abs_nonneg _)]

/-- Convolution on `GL₁(ℝ) = ℝˣ` with respect to the Haar measure `dy / |y|`. -/
noncomputable def gl1Convolution (f₁ f₂ : ℝˣ → ℂ) (x : ℝˣ) : ℂ :=
  ∫ y : ℝ, if hy : y = 0 then 0 else
    ((|y|⁻¹ : ℝ) : ℂ) * f₁ (Units.mk0 y hy) * f₂ (x * (Units.mk0 y hy)⁻¹)

theorem gl1Convolution_def (f₁ f₂ : ℝˣ → ℂ) (x : ℝˣ) :
    gl1Convolution f₁ f₂ x =
      ∫ y : ℝ, if hy : y = 0 then 0 else
        ((|y|⁻¹ : ℝ) : ℂ) * f₁ (Units.mk0 y hy) * f₂ (x * (Units.mk0 y hy)⁻¹) := by
  rfl

private lemma sq_ofReal_cpow_of_pos {y : ℝ} (hy : 0 < y) (w : ℂ) :
    ((y ^ 2 : ℝ) : ℂ) ^ w = (y : ℂ) ^ (2 * w) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [show ((y ^ 2 : ℝ) : ℂ) = ((y : ℝ) : ℂ) * ((y : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.mul_cpow_ofReal_nonneg hy.le hy.le, ← Complex.cpow_add _ _ hy_ne]
  congr 1
  ring

private lemma change_var_integrand_eq {z : ℂ} {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (1 / 2 : ℂ) * (2 * (c : ℂ)) ^ (z / 2) *
        (|y / c| • ((Real.exp (-(y ^ 2 / (2 * c))) : ℂ) *
          ((y ^ 2 / (2 * c) : ℝ) : ℂ) ^ (z / 2 - 1))) =
      (y : ℂ) ^ (z - 1) * Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ)) := by
  have h2c_pos : (0 : ℝ) < 2 * c := by positivity
  have hφ'_pos : 0 < y / c := div_pos hy hc
  rw [abs_of_pos hφ'_pos, Complex.real_smul]
  have h2c_ne : (2 * (c : ℂ)) ≠ 0 := by exact_mod_cast h2c_pos.ne'
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hexp : (Real.exp (-(y ^ 2 / (2 * c))) : ℂ) =
      Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ)) := by
    simp [Complex.ofReal_exp]
  have hφ_eq : ((y ^ 2 / (2 * c) : ℝ) : ℂ) = ((y ^ 2 : ℝ) : ℂ) * (((2 * c : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  have hcpow_φ : ((y ^ 2 / (2 * c) : ℝ) : ℂ) ^ (z / 2 - 1) =
      (y : ℂ) ^ (z - 2) * (2 * (c : ℂ)) ^ (-(z / 2 - 1)) := by
    rw [hφ_eq, Complex.mul_cpow_ofReal_nonneg (sq_nonneg y) (inv_nonneg.mpr h2c_pos.le),
      sq_ofReal_cpow_of_pos hy]
    congr 1
    · congr 1; ring
    · rw [Complex.ofReal_inv, ofReal_pos_inv_cpow h2c_pos.le]
      push_cast; rfl
  have hmul_2c : (2 * (c : ℂ)) ^ (z / 2) * (2 * (c : ℂ)) ^ (-(z / 2 - 1)) = 2 * (c : ℂ) := by
    rw [← Complex.cpow_add _ _ h2c_ne]
    have : z / 2 + -(z / 2 - 1) = 1 := by ring
    rw [this, Complex.cpow_one]
  have hmul_y : (y : ℂ) * (y : ℂ) ^ (z - 2) = (y : ℂ) ^ (z - 1) := by
    have h1 : (y : ℂ) ^ (1 : ℂ) * (y : ℂ) ^ (z - 2) = (y : ℂ) ^ (1 + (z - 2)) :=
      (Complex.cpow_add (x := (y : ℂ)) 1 (z - 2) hy_ne).symm
    rw [Complex.cpow_one] at h1
    rw [h1]
    congr 1; ring
  rw [hexp, hcpow_φ]
  have hdiv : ((y / c : ℝ) : ℂ) = (y : ℂ) / (c : ℂ) := by push_cast; rfl
  rw [hdiv]
  calc
    (1 / 2 : ℂ) * (2 * (c : ℂ)) ^ (z / 2) *
        ((y : ℂ) / (c : ℂ) *
          (Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ)) *
            ((y : ℂ) ^ (z - 2) * (2 * (c : ℂ)) ^ (-(z / 2 - 1)))))
        = ((1 / 2 : ℂ) * ((2 * (c : ℂ)) ^ (z / 2) * (2 * (c : ℂ)) ^ (-(z / 2 - 1))) / (c : ℂ)) *
            ((y : ℂ) * (y : ℂ) ^ (z - 2)) *
            Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ)) := by ring
    _ = ((1 / 2 : ℂ) * (2 * (c : ℂ)) / (c : ℂ)) * (y : ℂ) ^ (z - 1) *
            Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ)) := by rw [hmul_2c, hmul_y]
    _ = (y : ℂ) ^ (z - 1) * Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ)) := by
          have h1 : (1 / 2 : ℂ) * (2 * (c : ℂ)) / (c : ℂ) = 1 := by field_simp [hc_ne]
          rw [h1, one_mul]

private lemma hasDerivWithinAt_sq_div_two_mul {c y : ℝ} (hc : 0 < c) :
    HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / (2 * c)) (y / c) (Set.Ioi 0) y := by
  have h1 := (hasDerivAt_pow 2 y).div_const (2 * c)
  have heq : ((2 : ℕ) : ℝ) * y ^ (2 - 1) / (2 * c) = y / c := by
    norm_num
    field_simp [hc.ne']
  rw [heq] at h1
  exact h1.hasDerivWithinAt

private lemma injOn_sq_div_two_mul {c : ℝ} (hc : 0 < c) :
    Set.InjOn (fun t : ℝ ↦ t ^ 2 / (2 * c)) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have hsq : a ^ 2 = b ^ 2 := (div_left_inj₀ (by positivity : (2 * c) ≠ 0)).mp hab
  nlinarith

private lemma image_sq_div_two_mul {c : ℝ} (hc : 0 < c) :
    (fun t : ℝ ↦ t ^ 2 / (2 * c)) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨y, hy, rfl⟩; positivity
  · intro hu
    refine ⟨Real.sqrt (2 * c * u), Real.sqrt_pos.mpr (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hc.ne']

private lemma integral_Ioi_cpow_mul_exp_neg_sq {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c) :
    (∫ y in Set.Ioi (0 : ℝ), ((y : ℂ) ^ (z - 1) * Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ)))) =
      (1 / 2 : ℂ) * (2 * (c : ℂ)) ^ (z / 2) * Complex.Gamma (z / 2) := by
  have hz2 : 0 < (z / 2).re := by
    have : (z / 2).re = z.re / 2 := by simp [Complex.div_ofNat_re]
    linarith
  have hgamma : Complex.Gamma (z / 2) =
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (z / 2 - 1) := by
    rw [Complex.Gamma_eq_integral hz2, Complex.GammaIntegral]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun y _ ↦ hasDerivWithinAt_sq_div_two_mul hc) (injOn_sq_div_two_mul hc)
    (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (z / 2 - 1))
  rw [image_sq_div_two_mul hc, ← hgamma] at hcov
  rw [hcov, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  exact (change_var_integrand_eq hc hy).symm

private lemma integrableOn_Ioi_cpow_mul_exp_neg_sq {z : ℂ} (hz : 0 < z.re) {c : ℝ}
    (hc : 0 < c) :
    IntegrableOn
      (fun y : ℝ ↦ ((y : ℂ) ^ (z - 1) * Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ))))
      (Set.Ioi 0) volume := by
  have hz2 : 0 < (z / 2).re := by
    have : (z / 2).re = z.re / 2 := by simp [Complex.div_ofNat_re]
    linarith
  have hgamma_int : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (z / 2 - 1))
      ((fun t : ℝ ↦ t ^ 2 / (2 * c)) '' Set.Ioi (0 : ℝ)) volume := by
    rw [image_sq_div_two_mul hc]
    exact Complex.GammaIntegral_convergent hz2
  have hback : IntegrableOn
      (fun y : ℝ ↦ |y / c| • ((Real.exp (-(y ^ 2 / (2 * c))) : ℂ) *
        ((y ^ 2 / (2 * c) : ℝ) : ℂ) ^ (z / 2 - 1))) (Set.Ioi 0) volume :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (fun y _ ↦ hasDerivWithinAt_sq_div_two_mul hc)
      (injOn_sq_div_two_mul hc)
      (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (z / 2 - 1))).mp hgamma_int
  have hback_mul : IntegrableOn
      (fun y : ℝ ↦ (1 / 2 : ℂ) * (2 * (c : ℂ)) ^ (z / 2) *
        (|y / c| • ((Real.exp (-(y ^ 2 / (2 * c))) : ℂ) *
          ((y ^ 2 / (2 * c) : ℝ) : ℂ) ^ (z / 2 - 1)))) (Set.Ioi 0) volume :=
    hback.const_mul ((1 / 2 : ℂ) * (2 * (c : ℂ)) ^ (z / 2))
  exact IntegrableOn.congr_fun hback_mul (fun y hy ↦ change_var_integrand_eq hc hy)
    measurableSet_Ioi

/-- The `GL₁(ℝ)` convolution eigenfunction theorem (Section 3): for `0 < c` and `0 < Re(s)`,
`(Q_{s,c} * Φ_γ)(x) = (2c)^{(s - iγ)/2} Γ((s - iγ)/2) Φ_γ(x)`. -/
theorem gl1_heckeBaxter_convolution_eq {s : ℂ} (hs : 0 < s.re) {c : ℝ} (hc : 0 < c)
    (γ : ℝ) (x : ℝˣ) :
    gl1Convolution (gl1HeckeBaxterKernel s c) (gl1SphericalChar γ) x =
      ((2 * (c : ℂ)) ^ ((s - Complex.I * (γ : ℂ)) / 2) *
        Complex.Gamma ((s - Complex.I * (γ : ℂ)) / 2)) * gl1SphericalChar γ x := by
  rw [gl1Convolution_def]
  set z : ℂ := s - Complex.I * (γ : ℂ)
  have hz : 0 < z.re := by simp [z, hs]
  set g : ℝ → ℂ := fun y ↦
    if hy : y = 0 then 0 else
      ((|y|⁻¹ : ℝ) : ℂ) * gl1HeckeBaxterKernel s c (Units.mk0 y hy) *
        gl1SphericalChar γ (x * (Units.mk0 y hy)⁻¹)
  set h : ℝ → ℂ := fun y ↦
    ((y : ℂ) ^ (z - 1) * Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ)))
  have hg_pos : ∀ y ∈ Set.Ioi (0 : ℝ), g y = gl1SphericalChar γ x * h y := by
    intro y hy
    simp only [Set.mem_Ioi] at hy
    have hne : y ≠ 0 := hy.ne'
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have hgy : g y = ((|y|⁻¹ : ℝ) : ℂ) * gl1HeckeBaxterKernel s c (Units.mk0 y hne) *
        gl1SphericalChar γ (x * (Units.mk0 y hne)⁻¹) := by
      simp [g, hne]
    rw [hgy]
    simp only [gl1HeckeBaxterKernel_def, gl1SphericalChar_mul,
      gl1SphericalChar_inv, Units.val_mk0, abs_of_pos hy]
    have hcp1 : ((y⁻¹ : ℝ) : ℂ) = (y : ℂ) ^ (-1 : ℂ) := by
      rw [Complex.cpow_neg_one, Complex.ofReal_inv]
    rw [hcp1]
    have hpow : (y : ℂ) ^ (-1 : ℂ) * (y : ℂ) ^ s * (y : ℂ) ^ (-(Complex.I * (γ : ℂ))) =
        (y : ℂ) ^ (z - 1) := by
      rw [← Complex.cpow_add _ _ hy_ne, ← Complex.cpow_add _ _ hy_ne]
      congr 1; simp only [z]; ring
    calc
      (y : ℂ) ^ (-1 : ℂ) *
          ((y : ℂ) ^ s * Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ))) *
          (gl1SphericalChar γ x * (y : ℂ) ^ (-(Complex.I * (γ : ℂ))))
          = gl1SphericalChar γ x *
              (((y : ℂ) ^ (-1 : ℂ) * (y : ℂ) ^ s * (y : ℂ) ^ (-(Complex.I * (γ : ℂ)))) *
                Complex.exp (-(((y ^ 2) / (2 * c) : ℝ) : ℂ))) := by ring
      _ = gl1SphericalChar γ x * h y := by rw [hpow]
  have hg_even : ∀ y : ℝ, g (-y) = g y := by
    intro y
    by_cases hy : y = 0
    · simp [g, hy]
    · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      have hmk : Units.mk0 (-y) hny = -(Units.mk0 y hy) := by ext; rfl
      have hgny : g (-y) = ((|-y|⁻¹ : ℝ) : ℂ) * gl1HeckeBaxterKernel s c (Units.mk0 (-y) hny) *
          gl1SphericalChar γ (x * (Units.mk0 (-y) hny)⁻¹) := by simp [g, hny]
      have hgy : g y = ((|y|⁻¹ : ℝ) : ℂ) * gl1HeckeBaxterKernel s c (Units.mk0 y hy) *
          gl1SphericalChar γ (x * (Units.mk0 y hy)⁻¹) := by simp [g, hy]
      rw [hgny, hgy, hmk, abs_neg, gl1HeckeBaxterKernel_neg, inv_neg, mul_neg,
        gl1SphericalChar_neg]
  have hint_pos : IntegrableOn g (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun y ↦ gl1SphericalChar γ x * h y) (Set.Ioi 0) volume :=
      (integrableOn_Ioi_cpow_mul_exp_neg_sq hz hc).const_mul (gl1SphericalChar γ x)
    exact IntegrableOn.congr_fun h1 (fun y hy ↦ (hg_pos y hy).symm) measurableSet_Ioi
  have hint_Iic : IntegrableOn g (Set.Iic 0) volume := by
    have hcomp : IntegrableOn (fun y ↦ g (-y)) (Set.Ioi 0) volume := by
      simpa [hg_even] using hint_pos
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
      ext y; simp
    have hint_Ici : IntegrableOn (fun y ↦ g (-y)) (Set.Ici 0) volume := by
      rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
    rw [← hpre] at hint_Ici
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hint_Ici
  have huniv : (∫ y : ℝ, g y) = (∫ y in Set.Iic (0 : ℝ), g y) + (∫ y in Set.Ioi (0 : ℝ), g y) := by
    have hu : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
    rw [← MeasureTheory.setIntegral_univ, ← hu,
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi hint_Iic hint_pos]
  have hneg_eq : (∫ y in Set.Iic (0 : ℝ), g y) = ∫ y in Set.Ioi (0 : ℝ), g y := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) g
    simp only [neg_zero, hg_even] at hcomp
    exact hcomp.symm
  rw [huniv, hneg_eq, ← two_mul]
  have hIoi : (∫ y in Set.Ioi (0 : ℝ), g y) =
      gl1SphericalChar γ x * ∫ y in Set.Ioi (0 : ℝ), h y := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hg_pos
  rw [hIoi, integral_Ioi_cpow_mul_exp_neg_sq hz hc]
  ring

/-! ### Section 3: `hgl₁` Schwartz realization, spherical/Whittaker vectors, and matrix element -/

/-- Multiplication operator `π_{κ,c}(X) f(x) = i x f(x)` on `𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzX1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.I * (x : ℂ))

theorem schwartzX1_def :
    schwartzX1 = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.I * (x : ℂ)) := by
  rfl

private lemma hasTemperateGrowth_I_mul_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ ↦ Complex.I * (x : ℂ)) :=
  (Function.HasTemperateGrowth.const Complex.I).mul Complex.ofRealCLM.hasTemperateGrowth

private lemma hasTemperateGrowth_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth

@[simp]
theorem schwartzX1_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzX1 f x = Complex.I * (x : ℂ) * f x := by
  rw [schwartzX1_def, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_I_mul_ofReal]
  simp [smul_eq_mul]

/-- Differentiation operator `π_{κ,c}(Y) f(x) = -c f'(x)` on `𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzY1 (c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-(c : ℂ)) • SchwartzMap.derivCLM ℂ ℂ

theorem schwartzY1_def (c : ℝ) :
    schwartzY1 c = (-(c : ℂ)) • SchwartzMap.derivCLM ℂ ℂ := by
  rfl

@[simp]
theorem schwartzY1_apply (c : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzY1 c f x = -(c : ℂ) * deriv f x := by
  simp [schwartzY1_def, SchwartzMap.derivCLM_apply]

/-- Scaling operator `π_{κ,c}(H) f(x) = (1/2 + iκ) f(x) + x f'(x)` on `𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzH1 (κ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) +
    (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))).comp (SchwartzMap.derivCLM ℂ ℂ)

theorem schwartzH1_def (κ : ℝ) :
    schwartzH1 κ =
      ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) +
        (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))).comp (SchwartzMap.derivCLM ℂ ℂ) := by
  rfl

@[simp]
theorem schwartzH1_apply (κ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzH1 κ f x = ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) * f x + (x : ℂ) * deriv f x := by
  simp [schwartzH1_def, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
    SchwartzMap.derivCLM_apply]

/-- Central operator `π_{κ,c}(C) = i c · id` on `𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzC1 (c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (Complex.I * (c : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)

theorem schwartzC1_def (c : ℝ) :
    schwartzC1 c = (Complex.I * (c : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  rfl

@[simp]
theorem schwartzC1_apply (c : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzC1 c f x = Complex.I * (c : ℂ) * f x := by
  simp [schwartzC1_def]

private lemma deriv_mul_ofReal_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (fun t : ℝ ↦ (t : ℂ) * f t) x = f x + (x : ℂ) * deriv f x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hd2 : HasDerivAt (fun t : ℝ ↦ f t) (deriv f x) x :=
    (f.differentiableAt (x := x)).hasDerivAt
  have hd_prod : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * f t)
      ((1 : ℂ) * f x + (x : ℂ) * deriv f x) x :=
    hd1.mul hd2
  rw [hd_prod.deriv, one_mul]

private lemma deriv_I_mul_ofReal_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (fun t : ℝ ↦ Complex.I * (t : ℂ) * f t) x =
      Complex.I * f x + Complex.I * (x : ℂ) * deriv f x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hd2 : HasDerivAt (fun t : ℝ ↦ f t) (deriv f x) x :=
    (f.differentiableAt (x := x)).hasDerivAt
  have hd_prod : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * f t)
      ((1 : ℂ) * f x + (x : ℂ) * deriv f x) x :=
    hd1.mul hd2
  have hd_const : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t : ℂ) * f t))
      (Complex.I * ((1 : ℂ) * f x + (x : ℂ) * deriv f x)) x :=
    hd_prod.const_mul Complex.I
  have hfn : (fun t : ℝ ↦ Complex.I * (t : ℂ) * f t) =
      fun t : ℝ ↦ Complex.I * ((t : ℂ) * f t) := by
    ext t; ring
  rw [hfn, hd_const.deriv]
  ring

/-- Canonical commutation relation `[π(X), π(Y)] = π(C)` on `𝓢(ℝ, ℂ)`. -/
theorem schwartz_comm_X1_Y1 (c : ℝ) :
    schwartzX1.comp (schwartzY1 c) - (schwartzY1 c).comp schwartzX1 = schwartzC1 c := by
  ext f x
  change schwartzX1 (schwartzY1 c f) x - schwartzY1 c (schwartzX1 f) x = schwartzC1 c f x
  simp only [schwartzX1_apply, schwartzY1_apply, schwartzC1_apply]
  have hfun : (schwartzX1 f : ℝ → ℂ) = fun t : ℝ ↦ Complex.I * (t : ℂ) * f t := by
    ext t; exact schwartzX1_apply f t
  rw [hfun, deriv_I_mul_ofReal_apply]
  ring

theorem schwartz_comm_X1_C1 (c : ℝ) :
    schwartzX1.comp (schwartzC1 c) - (schwartzC1 c).comp schwartzX1 = 0 := by
  ext f x
  change schwartzX1 (schwartzC1 c f) x - schwartzC1 c (schwartzX1 f) x = 0
  simp only [schwartzX1_apply, schwartzC1_apply]
  ring

theorem schwartz_comm_Y1_C1 (c : ℝ) :
    (schwartzY1 c).comp (schwartzC1 c) - (schwartzC1 c).comp (schwartzY1 c) = 0 := by
  ext f x
  change schwartzY1 c (schwartzC1 c f) x - schwartzC1 c (schwartzY1 c f) x = 0
  simp only [schwartzY1_apply, schwartzC1_apply]
  have hfun : (schwartzC1 c f : ℝ → ℂ) = fun t : ℝ ↦ (Complex.I * (c : ℂ)) * f t := by
    ext t; exact schwartzC1_apply c f t
  rw [hfun, deriv_const_mul _ f.differentiableAt]
  ring

/-- `[π(H), π(X)] = π(X)` on `𝓢(ℝ, ℂ)`. -/
theorem schwartz_comm_H1_X1 (κ : ℝ) :
    (schwartzH1 κ).comp schwartzX1 - schwartzX1.comp (schwartzH1 κ) = schwartzX1 := by
  ext f x
  change schwartzH1 κ (schwartzX1 f) x - schwartzX1 (schwartzH1 κ f) x = schwartzX1 f x
  simp only [schwartzH1_apply, schwartzX1_apply]
  have hfun : (schwartzX1 f : ℝ → ℂ) = fun t : ℝ ↦ Complex.I * (t : ℂ) * f t := by
    ext t; exact schwartzX1_apply f t
  rw [hfun, deriv_I_mul_ofReal_apply]
  ring

/-- `[π(H), π(Y)] = -π(Y)` on `𝓢(ℝ, ℂ)`. -/
theorem schwartz_comm_H1_Y1 (κ c : ℝ) :
    (schwartzH1 κ).comp (schwartzY1 c) - (schwartzY1 c).comp (schwartzH1 κ) = -schwartzY1 c := by
  ext f x
  change schwartzH1 κ (schwartzY1 c f) x - schwartzY1 c (schwartzH1 κ f) x = -schwartzY1 c f x
  simp only [schwartzH1_apply, schwartzY1_apply]
  have hfunY : (schwartzY1 c f : ℝ → ℂ) = fun t : ℝ ↦ -(c : ℂ) * deriv f t := by
    ext t; exact schwartzY1_apply c f t
  have hfunH : (schwartzH1 κ f : ℝ → ℂ) =
      fun t : ℝ ↦ ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) * f t + (t : ℂ) * deriv f t := by
    ext t; exact schwartzH1_apply κ f t
  have hdiff_df : DifferentiableAt ℝ (fun t : ℝ ↦ deriv f t) x := by
    have h1 : (fun t : ℝ ↦ deriv f t) = (SchwartzMap.derivCLM ℂ ℂ f : ℝ → ℂ) := by
      ext t; exact (SchwartzMap.derivCLM_apply (𝕜 := ℂ) f t).symm
    rw [h1]
    exact (SchwartzMap.derivCLM ℂ ℂ f).differentiableAt
  have hderiv_Y : deriv (fun t : ℝ ↦ -(c : ℂ) * deriv f t) x = -(c : ℂ) * deriv (deriv f) x :=
    deriv_const_mul _ hdiff_df
  have hderiv_H :
      deriv (fun t : ℝ ↦ ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) * f t + (t : ℂ) * deriv f t) x =
        ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) * deriv f x +
          deriv f x + (x : ℂ) * deriv (deriv f) x := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) * f t)
        (((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) * deriv f x) x :=
      f.differentiableAt.hasDerivAt.const_mul _
    have hd_ofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * deriv f t)
        ((1 : ℂ) * deriv f x + (x : ℂ) * deriv (deriv f) x) x :=
      hd_ofReal.mul hdiff_df.hasDerivAt
    have hd_sum : HasDerivAt
        (fun t : ℝ ↦ ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) * f t + (t : ℂ) * deriv f t)
        (((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) * deriv f x +
          ((1 : ℂ) * deriv f x + (x : ℂ) * deriv (deriv f) x)) x :=
      hd1.add hd2
    rw [hd_sum.deriv]
    ring
  rw [hfunY, hfunH, hderiv_Y, hderiv_H]
  ring

theorem schwartz_comm_H1_C1 (κ c : ℝ) :
    (schwartzH1 κ).comp (schwartzC1 c) - (schwartzC1 c).comp (schwartzH1 κ) = 0 := by
  ext f x
  change schwartzH1 κ (schwartzC1 c f) x - schwartzC1 c (schwartzH1 κ f) x = 0
  simp only [schwartzH1_apply, schwartzC1_apply]
  have hfun : (schwartzC1 c f : ℝ → ℂ) = fun t : ℝ ↦ (Complex.I * (c : ℂ)) * f t := by
    ext t; exact schwartzC1_apply c f t
  rw [hfun, deriv_const_mul _ f.differentiableAt]
  ring

/-- The repaired rank-one decoupling operator `H̃ = H + (1/2) (i c)⁻¹ (XY + YX)` on `𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzH1Tilde (κ c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  schwartzH1 κ +
    ((1 / 2 : ℂ) * (Complex.I * (c : ℂ))⁻¹) •
      (schwartzX1.comp (schwartzY1 c) + (schwartzY1 c).comp schwartzX1)

theorem schwartzH1Tilde_def (κ c : ℝ) :
    schwartzH1Tilde κ c =
      schwartzH1 κ +
        ((1 / 2 : ℂ) * (Complex.I * (c : ℂ))⁻¹) •
          (schwartzX1.comp (schwartzY1 c) + (schwartzY1 c).comp schwartzX1) := by
  rfl

/-- On `𝓢(ℝ, ℂ)`, for `c ≠ 0`, `H̃ = H + (1/2) (i c)⁻¹ (XY + YX)` reduces to the scalar
`i κ · id`. -/
theorem schwartzH1Tilde_eq_scalar (κ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    schwartzH1Tilde κ c = (Complex.I * (κ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  rw [schwartzH1Tilde_def]
  change schwartzH1 κ f x +
    ((1 / 2 : ℂ) * (Complex.I * (c : ℂ))⁻¹) *
      (schwartzX1 (schwartzY1 c f) x + schwartzY1 c (schwartzX1 f) x) =
    (Complex.I * (κ : ℂ)) * f x
  simp only [schwartzH1_apply, schwartzX1_apply, schwartzY1_apply]
  have hfun : (schwartzX1 f : ℝ → ℂ) = fun t : ℝ ↦ Complex.I * (t : ℂ) * f t := by
    ext t; exact schwartzX1_apply f t
  rw [hfun, deriv_I_mul_ofReal_apply]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hc_ne, hI_ne]
  ring

theorem schwartz_comm_H1Tilde_X1 (κ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (schwartzH1Tilde κ c).comp schwartzX1 - schwartzX1.comp (schwartzH1Tilde κ c) = 0 := by
  rw [schwartzH1Tilde_eq_scalar κ hc]
  ext f x
  change (Complex.I * (κ : ℂ)) * schwartzX1 f x -
    schwartzX1 ((Complex.I * (κ : ℂ)) • f) x = 0
  simp only [schwartzX1_apply]
  have hsmul : (((Complex.I * (κ : ℂ)) • f : 𝓢(ℝ, ℂ)) x) = (Complex.I * (κ : ℂ)) * f x := rfl
  rw [hsmul]
  ring

theorem schwartz_comm_H1Tilde_Y1 (κ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (schwartzH1Tilde κ c).comp (schwartzY1 c) - (schwartzY1 c).comp (schwartzH1Tilde κ c) = 0 := by
  rw [schwartzH1Tilde_eq_scalar κ hc]
  ext f x
  change (Complex.I * (κ : ℂ)) * schwartzY1 c f x -
    schwartzY1 c ((Complex.I * (κ : ℂ)) • f) x = 0
  simp only [schwartzY1_apply]
  have hfun : (((Complex.I * (κ : ℂ)) • f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      fun t : ℝ ↦ (Complex.I * (κ : ℂ)) * f t := by
    ext t; rfl
  rw [hfun, deriv_const_mul _ f.differentiableAt]
  ring

/-- The rank-one Gaussian spherical vector `φ(x) = exp(-x² / (2c)) ∈ 𝓢(ℝ, ℂ)` (`0 < c`). -/
noncomputable def gl1SphericalVec (c : ℝ) (hc : 0 < c) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (V := ℝ) (b := ((1 / (2 * c) : ℝ) : ℂ)) (by simp [hc])

theorem gl1SphericalVec_def (c : ℝ) (hc : 0 < c) :
    gl1SphericalVec c hc =
      SchwartzMap.gaussian (V := ℝ) (b := ((1 / (2 * c) : ℝ) : ℂ)) (by simp [hc]) := by
  rfl

@[simp]
theorem gl1SphericalVec_apply (c : ℝ) (hc : 0 < c) (x : ℝ) :
    gl1SphericalVec c hc x = Complex.exp (-(((x ^ 2) / (2 * c) : ℝ) : ℂ)) := by
  rw [gl1SphericalVec_def, SchwartzMap.gaussian_apply]
  congr 1
  have hnorm : ‖x‖ ^ 2 = x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  have hcast : ((‖x‖ : ℂ) ^ 2) = ((x ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hnorm]
  rw [hcast]
  push_cast
  ring

/-- The spherical vector `φ(x) = exp(-x² / (2c))` satisfies `π_{κ,c}(X - i Y) φ = 0`. -/
theorem gl1SphericalVec_annihilated (c : ℝ) (hc : 0 < c) :
    (schwartzX1 - Complex.I • schwartzY1 c) (gl1SphericalVec c hc) = 0 := by
  ext x
  change schwartzX1 (gl1SphericalVec c hc) x -
    Complex.I * schwartzY1 c (gl1SphericalVec c hc) x = 0
  simp only [schwartzX1_apply, schwartzY1_apply, gl1SphericalVec_apply]
  have hfn : (gl1SphericalVec c hc : ℝ → ℂ) =
      fun t : ℝ ↦ Complex.exp (-(((t ^ 2) / (2 * c) : ℝ) : ℂ)) := by
    ext t; exact gl1SphericalVec_apply c hc t
  rw [hfn]
  have hd_real : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / (2 * c))) (-(x / c)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / (2 * c)))
        (-(((2 : ℕ) : ℝ) * x ^ (2 - 1) / (2 * c))) x :=
      HasDerivAt.neg ((hasDerivAt_pow 2 x).div_const (2 * c))
    have heq : -(((2 : ℕ) : ℝ) * x ^ (2 - 1) / (2 * c)) = -(x / c) := by
      norm_num
      field_simp [hc.ne']
    rwa [heq] at h1
  have hd_arg : HasDerivAt (fun t : ℝ ↦ -(((t ^ 2) / (2 * c) : ℝ) : ℂ))
      (-(x : ℂ) / (c : ℂ)) x := by
    have h2 := hd_real.ofReal_comp
    have hfun_eq : (fun y : ℝ ↦ ((-(y ^ 2 / (2 * c)) : ℝ) : ℂ)) =
        fun t : ℝ ↦ -(((t ^ 2) / (2 * c) : ℝ) : ℂ) := by
      ext t; push_cast; ring
    have hval_eq : ((-(x / c) : ℝ) : ℂ) = -(x : ℂ) / (c : ℂ) := by push_cast; ring
    rwa [hfun_eq, hval_eq] at h2
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(((t ^ 2) / (2 * c) : ℝ) : ℂ)))
      (Complex.exp (-(((x ^ 2) / (2 * c) : ℝ) : ℂ)) * (-(x : ℂ) / (c : ℂ))) x :=
    hd_arg.cexp
  rw [hd_exp.deriv]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  field_simp [hc_ne]
  ring

/-- The rank-one Whittaker tempered distribution `ψ = δ(x - 1) ∈ 𝓢'(ℝ, ℂ)`. -/
noncomputable def gl1WhittakerDist : 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.delta (1 : ℝ)

theorem gl1WhittakerDist_def :
    gl1WhittakerDist = TemperedDistribution.delta (1 : ℝ) := by
  rfl

@[simp]
theorem gl1WhittakerDist_apply (f : 𝓢(ℝ, ℂ)) : gl1WhittakerDist f = f 1 := by
  rw [gl1WhittakerDist_def, TemperedDistribution.delta_apply]

/-- Contragredient Whittaker eigenrelation for `δ(x - 1)`: under the Hermitian pairing
`⟨χ₁, π(X) χ₂⟩ = -⟨π^∨(X) χ₁, χ₂⟩`, `⟨δ₁, π(X) f⟩ = i ⟨δ₁, f⟩ = -⟨i δ₁, f⟩`. -/
theorem gl1WhittakerDist_schwartzX1 (f : 𝓢(ℝ, ℂ)) :
    gl1WhittakerDist (schwartzX1 f) = Complex.I * gl1WhittakerDist f := by
  simp [gl1WhittakerDist_apply, schwartzX1_apply]

/-- Continuous linear equivalence `x ↦ |y| * x` on `ℝ` for `y ∈ ℝˣ`. -/
noncomputable def gl1ScaleCLE (y : ℝˣ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
    (Units.mk0 |y.val| (abs_ne_zero.mpr y.ne_zero))

@[simp]
theorem gl1ScaleCLE_apply (y : ℝˣ) (x : ℝ) :
    gl1ScaleCLE y x = |y.val| * x := by
  rfl

/-- The integrated `GL₁(ℝ)` group action `(π_{κ,c}(|y|^H) f)(x) = |y|^{1/2 + iκ} f(|y| x)`
on `𝓢(ℝ, ℂ)`. -/
noncomputable def gl1GroupAction (κ : ℝ) (y : ℝˣ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (((|y.val| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (κ : ℂ))) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (gl1ScaleCLE y)

theorem gl1GroupAction_def (κ : ℝ) (y : ℝˣ) :
    gl1GroupAction κ y =
      (((|y.val| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (κ : ℂ))) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (gl1ScaleCLE y) := by
  rfl

@[simp]
theorem gl1GroupAction_apply (κ : ℝ) (y : ℝˣ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    gl1GroupAction κ y f x =
      ((|y.val| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) * f (|y.val| * x) := by
  rw [gl1GroupAction_def]
  simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, smul_eq_mul]

theorem gl1GroupAction_one (κ : ℝ) :
    gl1GroupAction κ 1 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  simp [gl1GroupAction_apply]

theorem gl1GroupAction_mul (κ : ℝ) (y₁ y₂ : ℝˣ) :
    gl1GroupAction κ (y₁ * y₂) = (gl1GroupAction κ y₁).comp (gl1GroupAction κ y₂) := by
  ext f x
  simp only [gl1GroupAction_apply, ContinuousLinearMap.comp_apply, Units.val_mul, abs_mul]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]
  have hassoc : |y₂.val| * (|y₁.val| * x) = |y₁.val| * |y₂.val| * x := by ring
  rw [hassoc]
  ring

@[simp]
theorem gl1GroupAction_neg (κ : ℝ) (y : ℝˣ) :
    gl1GroupAction κ (-y) = gl1GroupAction κ y := by
  ext f x
  simp [gl1GroupAction_apply]

/-- The `ℋGL₁`-Whittaker matrix element `W_{κ,c}(y) = ⟨ψ, π_{κ,c}(|y|^H) φ⟩`. -/
noncomputable def gl1WhittakerMatrixElement (κ : ℝ) (c : ℝ) (hc : 0 < c) (y : ℝˣ) : ℂ :=
  gl1WhittakerDist (gl1GroupAction κ y (gl1SphericalVec c hc))

theorem gl1WhittakerMatrixElement_def (κ : ℝ) (c : ℝ) (hc : 0 < c) (y : ℝˣ) :
    gl1WhittakerMatrixElement κ c hc y =
      gl1WhittakerDist (gl1GroupAction κ y (gl1SphericalVec c hc)) := by
  rfl

/-- Matrix-element representation of the `GL₁(ℝ)` Hecke-Baxter kernel (Section 3):
`W_{κ,c}(y) = Q_{1/2 + iκ, c}(y)`. -/
theorem gl1WhittakerMatrixElement_eq_heckeBaxterKernel
    (κ : ℝ) (c : ℝ) (hc : 0 < c) (y : ℝˣ) :
    gl1WhittakerMatrixElement κ c hc y =
      gl1HeckeBaxterKernel ((1 / 2 : ℂ) + Complex.I * (κ : ℂ)) c y := by
  rw [gl1WhittakerMatrixElement_def, gl1WhittakerDist_apply, gl1GroupAction_apply,
    gl1SphericalVec_apply, gl1HeckeBaxterKernel_def]
  simp [mul_one, sq_abs]

end Papers.arxiv_2412_11604
