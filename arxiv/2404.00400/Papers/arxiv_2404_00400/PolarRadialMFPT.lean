module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hillen, Maria R. D’Orsogna, Jacob C.
   Mantooth, Alan E. Lindsay, "Mean First Passage Times for Transport Equations",
   arXiv:2404.00400v2, https://arxiv.org/abs/2404.00400v2, DOI: https://doi.org/10.1137/24m1647667.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PolarHarmonic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Polar Radial MFPT Equations and Disk Exit Solutions

Formalizes Section 6.1 through Section 6.1.1 of Hillen–D'Orsogna–Mantooth–Lindsay
(*Mean First Passage Times for Transport Equations*, arXiv:2404.00400).

## Main declarations

- **Bimodal von Mises anisotropy indicator & diffusion tensors**:
  - `besselAnisotropy`, `polarAnisotropy`: `I_2(k) / I_0(k)`
    and `α = ±I_2(k) / I_0(k)` (`∈ (-1, 1)` for `k ≥ 0`, limits `1` and `-1` as `k → +∞`, and
    `0` at `k = 0`).
  - `radialUnit`, `tangentUnit`,
    `vecOuterProd`, `vonMisesDiffTensor`,
    `polarDiffTensor`: polar frame away from `0`, outer product, bimodal von Mises
    tensor, and piecewise polar diffusion tensor `𝔻(x)` (including `x = 0`), with symmetry,
    trace `σ² / μ`, uniform ellipticity on `α x ∈ (-1, 1)`, and radial/circular identifications.
- **Anisotropic MFPT PDE and polar radial reduction**:
  - `hessianMatrix`, `anisotropicMFPTOp`,
    `IsAnisotropicMFPTSolOn`: double-dot operator `𝔻(x) : ∇ ⊗ ∇ T(x) = -1`.
  - `radialMFPTOp`, `IsRadialMFPTSolOn`: radial MFPT ODE
    operator `((1 + α(r)) / (2 r)) (r T'(r))' - (α(r) / r) T'(r) = -1 / (2 D)`.
  - `anisotropicMFPTOp_polarDiffTensor_comp_norm`,
    `isAnisotropicMFPTSolOn_polarDiffTensor_iff_isRadialMFPTSolOn`: exact `↔`
    reduction on `{x | ‖x‖ ∈ J}` (`J ⊆ (0, ∞)`).
- **General and uniform-`α` radial solutions**:
  - `radialIntegrand`, `radialGenPrimitive`,
    `isRadialMFPTSolOn_iff_integratingFactor`: general `↔` solution on any open
    interval `J ⊆ (0, ∞)` for spatially varying `α`.
  - `isRadialMFPTSolOn_uniform_iff`,
    `isRadialMFPTSolOn_isotropic_iff`: complete `↔` classifications for uniform
    `α ≠ -1` (`α ≠ 0` power family `r ^ (2 α / (1 + α))` and `α = 0` logarithmic family `log r`).
- **Exit from a disk, origin PDE validity, uniqueness, and witnesses**:
  - `diskExitMFPT`: `T(r) = (R₀² - r²) / (4 D)`.
  - `isRadialMFPTSolOn_diskExitMFPT`,
    `isAnisotropicMFPTSolOn_diskExitMFPT`: radial ODE validity and global 2D PDE
    validity on all of `ℝ²` including `x = 0`, for arbitrary `α`.
  - `eq_diskExitMFPT_of_hasDerivWithinAt_zero`,
    `eq_diskExitMFPT_of_tendsto_deriv_zero`,
    `eq_diskExitMFPT_of_isAnisotropicMFPTSolOn`: uniqueness on the disk for
    `α ∈ (-1, 1)` from `T'(0⁺) = 0` (or `2D` regularity at `0`) and `T(R₀) = 0`.
  - `diskExitMFPT_iteratedDeriv_two_zero_ne_zero`,
    `exists_isAnisotropicMFPTSolOn_polarDiffTensor_witness`,
    `exists_not_eq_diskExitMFPT_of_drop_origin_cond`: precision witness
    `T''(0) ≠ 0`, `[Nontrivial]` 2D witness, and sharpness witnesses for the origin condition.

## Source correspondence

- `main.tex`: `\label{anisotropicMFPT3}`, `\label{eqn:MainFD}`,
  `\label{eq:DiffVonMises}`, `\label{radialD}`, `\label{eqn:DiffTensor}`, `\label{radialD2}`,
  `\label{eqn:MFPT_radial}`, `\label{disk1}`, `\label{disk2}`, and `\label{solutionlong}`.

## Formalization notes

1. In `\eqref{disk2}` (`main.tex` line 1224), `T_α(r) = -r² / (4 D) + H₁ + H₂ r^(2 α / (1 + α))`
   degenerates at `α = 0` and omits the `H₂ log r` mode (`isRadialMFPTSolOn_isotropic_iff`).
2. Preceding `\eqref{solutionlong}` (`main.tex` line 1236), prose states "all derivatives at `r = 0`
   be zero", whereas `T_α'(0) = 0` and `T_α''(0) = -1 / (2 D) ≠ 0`
   (`diskExitMFPT_iteratedDeriv_two_zero_ne_zero`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_00400

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Anisotropy Indicator and Polar / von Mises Diffusion Tensors -/
section AnisotropyIndicator
/-- Modified Bessel anisotropy ratio `I_2(k) / I_0(k)`. -/
def besselAnisotropy (k : ℝ) : ℝ := Real.besselI 2 k / Real.besselI 0 k

theorem besselAnisotropy_def (k : ℝ) :
    besselAnisotropy k = Real.besselI 2 k / Real.besselI 0 k := rfl
/-- Value of `besselAnisotropy` at `k = 0`. -/
@[simp, grind =]
theorem besselAnisotropy_zero : besselAnisotropy 0 = 0 := by simp [besselAnisotropy_def]

/-- Factorization `I_2(k) / I_0(k) = A_1(k) * A_0(k)` for `k ≥ 0`. -/
theorem besselAnisotropy_eq_mul_besselIRatio {k : ℝ} (hk : 0 ≤ k) :
    besselAnisotropy k = Real.besselIRatio 1 k * Real.besselIRatio 0 k := by
  rcases hk.eq_or_lt with rfl | hkpos
  · simp
  · have h1 : Real.besselI 1 k ≠ 0 := (Real.besselI_pos (by norm_num) hkpos).ne'
    rw [besselAnisotropy_def, Real.besselIRatio_eq_div 1 hkpos, Real.besselIRatio_eq_div 0 hkpos]
    norm_num; field_simp [h1]
/-- Nonnegativity of `besselAnisotropy k` for `k ≥ 0`. -/
theorem besselAnisotropy_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ besselAnisotropy k := by
  rw [besselAnisotropy_eq_mul_besselIRatio hk]
  exact mul_nonneg (Real.besselIRatio_nonneg (by norm_num) hk)
    (Real.besselIRatio_nonneg (by norm_num) hk)
/-- Strict positivity of `besselAnisotropy k` for `k > 0`. -/
theorem besselAnisotropy_pos {k : ℝ} (hk : 0 < k) : 0 < besselAnisotropy k := by
  rw [besselAnisotropy_eq_mul_besselIRatio hk.le]
  exact mul_pos (Real.besselIRatio_pos (by norm_num) hk) (Real.besselIRatio_pos (by norm_num) hk)
/-- Strict upper bound `I_2(k) / I_0(k) < 1` for `k ≥ 0`. -/
theorem besselAnisotropy_lt_one {k : ℝ} (hk : 0 ≤ k) : besselAnisotropy k < 1 := by
  rw [besselAnisotropy_eq_mul_besselIRatio hk]
  have h1 := Real.besselIRatio_lt_one (by norm_num : (-1 / 2 : ℝ) ≤ 1) k
  have h0 := Real.besselIRatio_lt_one (by norm_num : (-1 / 2 : ℝ) ≤ 0) k
  have h1nn := Real.besselIRatio_nonneg (by norm_num : (-1 : ℝ) < 1) hk
  have h0nn := Real.besselIRatio_nonneg (by norm_num : (-1 : ℝ) < 0) hk
  nlinarith
/-- Strict monotonicity of `k ↦ I_2(k) / I_0(k)` on `[0, ∞)`. -/
theorem strictMonoOn_besselAnisotropy : StrictMonoOn besselAnisotropy (Ici 0) := by
  intro a ha b hb hab
  rw [besselAnisotropy_eq_mul_besselIRatio ha, besselAnisotropy_eq_mul_besselIRatio hb]
  have h1 := Real.strictMono_besselIRatio (by norm_num : (-1 / 2 : ℝ) ≤ 1) hab
  have h0 := Real.strictMono_besselIRatio (by norm_num : (-1 / 2 : ℝ) ≤ 0) hab
  have ha1 := Real.besselIRatio_nonneg (by norm_num : (-1 : ℝ) < 1) ha
  have hb0 := Real.besselIRatio_pos (by norm_num : (-1 : ℝ) < 0) (lt_of_le_of_lt ha hab)
  nlinarith
/-- Concentrated limit `I_2(k) / I_0(k) → 1` as `k → +∞`. -/
theorem tendsto_besselAnisotropy_atTop : Tendsto besselAnisotropy atTop (𝓝 1) := by
  have hmul : Tendsto (fun k ↦ Real.besselIRatio 1 k * Real.besselIRatio 0 k) atTop (𝓝 1) := by
    simpa using (Real.tendsto_besselIRatio_atTop 1).mul (Real.tendsto_besselIRatio_atTop 0)
  exact hmul.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
    exact (besselAnisotropy_eq_mul_besselIRatio hk).symm)
/-- Signed anisotropy indicator `α = ±I_2(k) / I_0(k)` (`true` radial, `false` circular). -/
def polarAnisotropy (isRadial : Bool) (k : ℝ) : ℝ :=
  if isRadial then besselAnisotropy k else -besselAnisotropy k

theorem polarAnisotropy_def (isRadial : Bool) (k : ℝ) :
    polarAnisotropy isRadial k = if isRadial then besselAnisotropy k else -besselAnisotropy k :=
  rfl
/-- Radial-orientation evaluation `polarAnisotropy true k = besselAnisotropy k`. -/
@[simp, grind =] theorem polarAnisotropy_true (k : ℝ) :
    polarAnisotropy true k = besselAnisotropy k := rfl
/-- Circular-orientation evaluation `polarAnisotropy false k = -besselAnisotropy k`. -/
@[simp, grind =] theorem polarAnisotropy_false (k : ℝ) :
    polarAnisotropy false k = -besselAnisotropy k := rfl
/-- Vanishing of `polarAnisotropy` at `k = 0`. -/
@[simp, grind =] theorem polarAnisotropy_zero (isRadial : Bool) :
    polarAnisotropy isRadial 0 = 0 := by cases isRadial <;> simp

/-- For every `k ≥ 0` and orientation, `polarAnisotropy isRadial k ∈ (-1, 1)`. -/
theorem polarAnisotropy_mem_Ioo {isRadial : Bool} {k : ℝ} (hk : 0 ≤ k) :
    polarAnisotropy isRadial k ∈ Ioo (-1) 1 := by
  have hnn := besselAnisotropy_nonneg hk; have hlt := besselAnisotropy_lt_one hk
  cases isRadial <;> simp only [polarAnisotropy_true, polarAnisotropy_false, mem_Ioo] <;>
    constructor <;> linarith

/-- Radial limit `polarAnisotropy true k → 1` as `k → +∞`. -/
theorem tendsto_polarAnisotropy_true_atTop : Tendsto (polarAnisotropy true) atTop (𝓝 1) :=
  tendsto_besselAnisotropy_atTop.congr fun k ↦ (polarAnisotropy_true k).symm

/-- Circular limit `polarAnisotropy false k → -1` as `k → +∞`. -/
theorem tendsto_polarAnisotropy_false_atTop : Tendsto (polarAnisotropy false) atTop (𝓝 (-1)) :=
  tendsto_besselAnisotropy_atTop.neg.congr fun k ↦ (polarAnisotropy_false k).symm
end AnisotropyIndicator

section PolarTensors
/-- Radial unit vector `x̂ = ‖x‖⁻¹ • x` in `ℝ²`, totalized to `0` at `x = 0`. -/
def radialUnit (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x

theorem radialUnit_def (x : EuclideanSpace ℝ (Fin 2)) : radialUnit x = ‖x‖⁻¹ • x := rfl

/-- Default value `radialUnit 0 = 0` at the origin. -/
@[simp, grind =] theorem radialUnit_zero : radialUnit 0 = 0 := by simp [radialUnit_def]

/-- For `x ≠ 0`, `‖radialUnit x‖ = 1`. -/
theorem norm_radialUnit {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : ‖radialUnit x‖ = 1 := by
  rw [radialUnit_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- For `r > 0`, `radialUnit (r • polarUnitVec φ) = polarUnitVec φ`. -/
theorem radialUnit_smul_polarUnitVec {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    radialUnit (r • polarUnitVec φ) = polarUnitVec φ := by
  rw [radialUnit_def, norm_smul, Real.norm_of_nonneg hr.le, norm_polarUnitVec, mul_one,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Orthogonal tangent unit vector `x̂⊥ = ‖x‖⁻¹ • (-x₁, x₀)` in `ℝ²`, totalized to `0` at `0`. -/
def tangentUnit (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • !₂[-x 1, x 0]

theorem tangentUnit_def (x : EuclideanSpace ℝ (Fin 2)) :
    tangentUnit x = ‖x‖⁻¹ • !₂[-x 1, x 0] := rfl

/-- Default value `tangentUnit 0 = 0` at the origin. -/
@[simp, grind =] theorem tangentUnit_zero : tangentUnit 0 = 0 := by simp [tangentUnit_def]

/-- For `x ≠ 0`, `‖tangentUnit x‖ = 1`. -/
theorem norm_tangentUnit {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : ‖tangentUnit x‖ = 1 := by
  have hnorm : ‖!₂[-x 1, x 0]‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, neg_sq]; ring_nf
  rw [tangentUnit_def, norm_smul, norm_inv, norm_norm, hnorm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Orthogonality `⟪radialUnit x, tangentUnit x⟫_ℝ = 0`. -/
@[simp, grind =]
theorem inner_radialUnit_tangentUnit (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪radialUnit x, tangentUnit x⟫_ℝ = 0 := by
  simp only [radialUnit_def, tangentUnit_def, inner_smul_left, inner_smul_right, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

/-- For `r > 0`, `tangentUnit (r • polarUnitVec φ) = polarTanVec φ`. -/
theorem tangentUnit_smul_polarUnitVec {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    tangentUnit (r • polarUnitVec φ) = polarTanVec φ := by
  rw [tangentUnit_def, norm_smul, Real.norm_of_nonneg hr.le, norm_polarUnitVec, mul_one]
  ext i; fin_cases i <;> simp [polarUnitVec_apply, polarTanVec_apply] <;> field_simp [hr.ne']

/-- Rank-one outer product matrix `(v vᵀ)_{i j} = v_i v_j`. -/
def vecOuterProd (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ v i * v j

theorem vecOuterProd_def (v : EuclideanSpace ℝ (Fin 2)) :
    vecOuterProd v = Matrix.of fun i j ↦ v i * v j := rfl

@[simp, grind =] theorem vecOuterProd_apply (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    vecOuterProd v i j = v i * v j := rfl

/-- Symmetry of `vecOuterProd v`. -/
theorem isSymm_vecOuterProd (v : EuclideanSpace ℝ (Fin 2)) : (vecOuterProd v).IsSymm := by
  ext i j; simp [mul_comm]

/-- Trace of `v vᵀ` equals `‖v‖²`. -/
@[simp, grind =]
theorem trace_vecOuterProd (v : EuclideanSpace ℝ (Fin 2)) : (vecOuterProd v).trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, vecOuterProd_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]; ring

/-- Polar entries of `x̂ x̂ᵀ` along `polarUnitVec φ`. -/
theorem vecOuterProd_polarUnitVec (φ : ℝ) :
    vecOuterProd (polarUnitVec φ) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Real.cos φ ^ 2 else Real.sin φ * Real.cos φ)
        else (if j = 0 then Real.sin φ * Real.cos φ else Real.sin φ ^ 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, mul_comm]

/-- Completeness relation `x̂ x̂ᵀ + x̂⊥ x̂⊥ᵀ = I₂` for `x ≠ 0`. -/
theorem vecOuterProd_radialUnit_add_tangentUnit {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    vecOuterProd (radialUnit x) + vecOuterProd (tangentUnit x) = 1 := by
  have hnorm : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, vecOuterProd_apply,
      radialUnit_def, tangentUnit_def, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, ite_true]
  · calc ‖x‖⁻¹ * x 0 * (‖x‖⁻¹ * x 0) + ‖x‖⁻¹ * -x 1 * (‖x‖⁻¹ * -x 1) =
          (x 0 ^ 2 + x 1 ^ 2) / ‖x‖ ^ 2 := by ring
      _ = 1 := by rw [hnorm, div_self (pow_ne_zero 2 hnx)]
  · simp only [Fin.reduceEq, ite_false]; ring
  · simp only [Fin.reduceEq, ite_false]; ring
  · calc ‖x‖⁻¹ * x 1 * (‖x‖⁻¹ * x 1) + ‖x‖⁻¹ * x 0 * (‖x‖⁻¹ * x 0) =
          (x 0 ^ 2 + x 1 ^ 2) / ‖x‖ ^ 2 := by ring
      _ = 1 := by rw [hnorm, div_self (pow_ne_zero 2 hnx)]

/-- Bimodal von Mises diffusion tensor `(σ² / (2 μ)) ((1 - a) I₂ + 2 a γ γᵀ)`. -/
def vonMisesDiffTensor (σ μ : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (σ ^ 2 / (2 * μ)) • ((1 - a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * a) • vecOuterProd γ)

theorem vonMisesDiffTensor_def (σ μ : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    vonMisesDiffTensor σ μ γ a =
      (σ ^ 2 / (2 * μ)) • ((1 - a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * a) • vecOuterProd γ) :=
  rfl

@[simp, grind =]
theorem vonMisesDiffTensor_apply (σ μ : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (i j : Fin 2) :
    vonMisesDiffTensor σ μ γ a i j =
      (σ ^ 2 / (2 * μ)) *
        ((1 - a) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + 2 * a * (γ i * γ j)) := by
  simp [vonMisesDiffTensor_def, mul_assoc]

/-- Symmetry of `vonMisesDiffTensor`. -/
theorem isSymm_vonMisesDiffTensor (σ μ : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    (vonMisesDiffTensor σ μ γ a).IsSymm := by
  ext i j; simp [Matrix.one_apply, eq_comm, mul_comm]

/-- Piecewise polar diffusion tensor `𝔻(x)`: `(σ² / μ) (((1 - α(x))/2) I₂ + α(x) x̂ x̂ᵀ)` away
from `0` and `(σ² / (2 μ)) I₂` at `0`. -/
def polarDiffTensor (σ μ : ℝ) (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  if x = 0 then (σ ^ 2 / (2 * μ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  else (σ ^ 2 / μ) • (((1 - α x) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    α x • vecOuterProd (radialUnit x))

theorem polarDiffTensor_def (σ μ : ℝ) (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    polarDiffTensor σ μ α x =
      if x = 0 then (σ ^ 2 / (2 * μ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      else (σ ^ 2 / μ) • (((1 - α x) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        α x • vecOuterProd (radialUnit x)) := rfl

/-- Evaluation of `polarDiffTensor` at the origin `x = 0`. -/
@[simp, grind =]
theorem polarDiffTensor_zero (σ μ : ℝ) (α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    polarDiffTensor σ μ α 0 = (σ ^ 2 / (2 * μ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [polarDiffTensor_def]

/-- Evaluation of `polarDiffTensor` at `x ≠ 0`. -/
theorem polarDiffTensor_of_ne_zero (σ μ : ℝ) (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    polarDiffTensor σ μ α x =
      (σ ^ 2 / μ) • (((1 - α x) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        α x • vecOuterProd (radialUnit x)) := by
  simp [polarDiffTensor_def, hx]

/-- Symmetry of `polarDiffTensor` everywhere on `ℝ²`. -/
theorem isSymm_polarDiffTensor (σ μ : ℝ) (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : (polarDiffTensor σ μ α x).IsSymm := by
  by_cases hx : x = 0
  · subst hx; ext i j; simp [Matrix.one_apply, eq_comm]
  · rw [polarDiffTensor_of_ne_zero σ μ α hx]; ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      vecOuterProd_apply, smul_eq_mul, eq_comm, mul_comm]

/-- Trace of `polarDiffTensor` equals `σ² / μ` everywhere. -/
@[simp, grind =]
theorem trace_polarDiffTensor (σ μ : ℝ) (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : (polarDiffTensor σ μ α x).trace = σ ^ 2 / μ := by
  by_cases hx : x = 0
  · subst hx; rw [polarDiffTensor_zero, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]; ring
  · rw [polarDiffTensor_of_ne_zero σ μ α hx, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      trace_vecOuterProd, norm_radialUnit hx]
    simp only [smul_eq_mul, Nat.cast_ofNat, one_pow, mul_one]; ring

/-- Radial von Mises identification for `polarDiffTensor` (`x ≠ 0`). -/
theorem polarDiffTensor_eq_vonMises_radial (σ μ : ℝ) (k : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    polarDiffTensor σ μ (fun y ↦ polarAnisotropy true (k y)) x =
      vonMisesDiffTensor σ μ (radialUnit x) (besselAnisotropy (k x)) := by
  rw [polarDiffTensor_of_ne_zero σ μ _ hx, vonMisesDiffTensor_def, polarAnisotropy_true]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- Circular von Mises identification for `polarDiffTensor` (`x ≠ 0`). -/
theorem polarDiffTensor_eq_vonMises_circular (σ μ : ℝ) (k : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    polarDiffTensor σ μ (fun y ↦ polarAnisotropy false (k y)) x =
      vonMisesDiffTensor σ μ (tangentUnit x) (besselAnisotropy (k x)) := by
  rw [polarDiffTensor_of_ne_zero σ μ _ hx, vonMisesDiffTensor_def, polarAnisotropy_false,
    eq_sub_of_add_eq' (vecOuterProd_radialUnit_add_tangentUnit hx)]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring

private lemma dotProduct_mulVec_vecOuterProd (u v : EuclideanSpace ℝ (Fin 2)) :
    v.ofLp ⬝ᵥ ((vecOuterProd u).mulVec v.ofLp) = ⟪u, v⟫_ℝ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, vecOuterProd_apply, Fin.sum_univ_two, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Uniform ellipticity lower bound for `polarDiffTensor` on `α x ∈ (-1, 1)`. -/
theorem dotProduct_mulVec_polarDiffTensor_ge {σ μ : ℝ} (hμ : 0 < μ)
    {α : EuclideanSpace ℝ (Fin 2) → ℝ} (x v : EuclideanSpace ℝ (Fin 2)) (hα : α x ∈ Ioo (-1) 1) :
    (σ ^ 2 / (2 * μ)) * (1 - |α x|) * ‖v‖ ^ 2 ≤
      v.ofLp ⬝ᵥ ((polarDiffTensor σ μ α x).mulVec v.ofLp) := by
  have hD : 0 ≤ σ ^ 2 / (2 * μ) := by positivity
  have hvsq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [dotProduct, Real.norm_eq_abs, sq]
  by_cases hx : x = 0
  · subst hx
    rw [polarDiffTensor_zero, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
      hvsq]
    have h1 : (σ ^ 2 / (2 * μ)) * (1 - |α 0|) ≤ (σ ^ 2 / (2 * μ)) * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (abs_nonneg _)) hD
    simpa only [mul_one] using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
  · rw [polarDiffTensor_of_ne_zero σ μ α hx, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hvsq,
      dotProduct_mulVec_vecOuterProd]
    have hcs : ⟪radialUnit x, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h := abs_real_inner_le_norm (radialUnit x) v
      rw [norm_radialUnit hx, one_mul] at h
      calc ⟪radialUnit x, v⟫_ℝ ^ 2 = |⟪radialUnit x, v⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    have hq : (1 - |α x|) / 2 * ‖v‖ ^ 2 ≤
        (1 - α x) / 2 * ‖v‖ ^ 2 + α x * ⟪radialUnit x, v⟫_ℝ ^ 2 := by
      rcases le_or_gt 0 (α x) with ha | ha
      · rw [abs_of_nonneg ha]; nlinarith [sq_nonneg ⟪radialUnit x, v⟫_ℝ]
      · rw [abs_of_neg ha]; nlinarith
    calc (σ ^ 2 / (2 * μ)) * (1 - |α x|) * ‖v‖ ^ 2 =
        (σ ^ 2 / μ) * ((1 - |α x|) / 2 * ‖v‖ ^ 2) := by ring
      _ ≤ (σ ^ 2 / μ) * ((1 - α x) / 2 * ‖v‖ ^ 2 + α x * ⟪radialUnit x, v⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_left hq (by positivity)

/-- Positive definiteness of `polarDiffTensor` when `σ ≠ 0`, `μ > 0`, and `α x ∈ (-1, 1)`. -/
theorem polarDiffTensor_posDef {σ μ : ℝ} (hσ : σ ≠ 0) (hμ : 0 < μ)
    {α : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hα : α x ∈ Ioo (-1) 1) :
    ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      0 < v.ofLp ⬝ᵥ ((polarDiffTensor σ μ α x).mulVec v.ofLp) := by
  intro v hv
  have h1 : 0 < 1 - |α x| := sub_pos.mpr (abs_lt.mpr hα)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h2 : 0 < (σ ^ 2 / (2 * μ)) * (1 - |α x|) * ‖v‖ ^ 2 := by positivity
  exact h2.trans_le (dotProduct_mulVec_polarDiffTensor_ge hμ x v hα)
end PolarTensors

/-! ### 2. Anisotropic MFPT PDE and Polar Radial Reduction -/
section PDEAndRadialReduction
/-- Coordinate Hessian matrix `H(T)(x)_{i j} = D²T(x)(eᵢ, eⱼ)` on `EuclideanSpace ℝ (Fin 2)`. -/
def hessianMatrix (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ T) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem hessianMatrix_def (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix T x = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ T) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

@[simp, grind =]
theorem hessianMatrix_apply (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) :
    hessianMatrix T x i j =
      fderiv ℝ (fderiv ℝ T) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Symmetry of `hessianMatrix T x` at a `C²` point. -/
theorem isSymm_hessianMatrix {T : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hT : ContDiffAt ℝ 2 T x) : (hessianMatrix T x).IsSymm := by
  ext i j; exact hT.isSymmSndFDerivAt (by norm_num) _ _

/-- Trace of the Hessian matrix equals the planar Laplacian `Δ T x`. -/
@[simp, grind =]
theorem trace_hessianMatrix_eq_laplacian (T : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : (hessianMatrix T x).trace = Δ T x := by
  have h := congrFun
    (laplacian_eq_iteratedFDeriv_orthonormalBasis T (EuclideanSpace.basisFun (Fin 2) ℝ)) x
  rw [h, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, hessianMatrix_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply]

/-- Second-order anisotropic MFPT differential operator `𝔻(x) : ∇ ⊗ ∇ T(x)`. -/
def anisotropicMFPTOp (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, D x i j * hessianMatrix T x i j

theorem anisotropicMFPTOp_def (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    anisotropicMFPTOp D T x = ∑ i : Fin 2, ∑ j : Fin 2, D x i j * hessianMatrix T x i j := rfl

@[simp, grind =]
theorem anisotropicMFPTOp_apply (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    anisotropicMFPTOp D T x =
      ∑ i : Fin 2, ∑ j : Fin 2, D x i j *
        fderiv ℝ (fderiv ℝ T) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

section FrobeniusBridge
open scoped Matrix.Norms.Frobenius

/-- `anisotropicMFPTOp D T x` equals the Frobenius inner product `⟪D x, hessianMatrix T x⟫_ℝ`. -/
theorem anisotropicMFPTOp_eq_frobenius_inner
    (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    anisotropicMFPTOp D T x = ⟪D x, hessianMatrix T x⟫_ℝ :=
  (Matrix.frobenius_real_inner_eq_sum_mul (D x) (hessianMatrix T x)).symm
end FrobeniusBridge

/-- When `D x` is symmetric, `𝔻(x) : ∇ ⊗ ∇ T(x) = trace (D x * hessianMatrix T x)`. -/
theorem anisotropicMFPTOp_eq_trace_mul {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hD : (D x).IsSymm) (T : EuclideanSpace ℝ (Fin 2) → ℝ) :
    anisotropicMFPTOp D T x = (D x * hessianMatrix T x).trace := by
  rw [anisotropicMFPTOp_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show D x i j = D x j i from congrFun (congrFun hD j) i]

/-- Expanded 2D coordinate form `D₀₀ T₀₀ + 2 D₀₁ T₀₁ + D₁₁ T₁₁`. -/
theorem anisotropicMFPTOp_eq_expanded {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {T : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hD : (D x).IsSymm)
    (hT : ContDiffAt ℝ 2 T x) :
    anisotropicMFPTOp D T x =
      D x 0 0 * hessianMatrix T x 0 0 + 2 * D x 0 1 * hessianMatrix T x 0 1 +
        D x 1 1 * hessianMatrix T x 1 1 := by
  have h10 : D x 1 0 = D x 0 1 := congrFun (congrFun hD 0) 1
  have hH : hessianMatrix T x 1 0 = hessianMatrix T x 0 1 :=
    congrFun (congrFun (isSymm_hessianMatrix hT) 0) 1
  rw [anisotropicMFPTOp_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h10, hH]; ring

/-- Solution predicate for the anisotropic MFPT PDE `𝔻(x) : ∇ ⊗ ∇ T(x) = -1` on `Ω`. -/
def IsAnisotropicMFPTSolOn (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x ∈ Ω, ContDiffAt ℝ 2 T x) ∧ ∀ x ∈ Ω, anisotropicMFPTOp D T x = -1

theorem isAnisotropicMFPTSolOn_def (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsAnisotropicMFPTSolOn D Ω T =
      ((∀ x ∈ Ω, ContDiffAt ℝ 2 T x) ∧ ∀ x ∈ Ω, anisotropicMFPTOp D T x = -1) := rfl

@[simp, grind =]
theorem isAnisotropicMFPTSolOn_iff (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsAnisotropicMFPTSolOn D Ω T ↔
      (∀ x ∈ Ω, ContDiffAt ℝ 2 T x) ∧ ∀ x ∈ Ω, anisotropicMFPTOp D T x = -1 := Iff.rfl

/-- Restrict an anisotropic MFPT solution to a subset `Ω₁ ⊆ Ω₂`. -/
theorem IsAnisotropicMFPTSolOn.mono {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))} {T : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsAnisotropicMFPTSolOn D Ω₂ T) (hΩ : Ω₁ ⊆ Ω₂) : IsAnisotropicMFPTSolOn D Ω₁ T :=
  ⟨fun x hx ↦ h.1 x (hΩ hx), fun x hx ↦ h.2 x (hΩ hx)⟩

private lemma basis_sum_single (u : EuclideanSpace ℝ (Fin 2)) :
    u = ∑ i : Fin 2, u i • EuclideanSpace.single i (1 : ℝ) := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_two]

private lemma sum_vecOuterProd_hessian (u : EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, ∑ j : Fin 2, vecOuterProd u i j * hessianMatrix T x i j =
      fderiv ℝ (fderiv ℝ T) x u u := by
  set H := fderiv ℝ (fderiv ℝ T) x
  have h1 : ∀ i : Fin 2, ∑ j : Fin 2, vecOuterProd u i j * hessianMatrix T x i j =
      u i • H (EuclideanSpace.single i 1) u := fun i ↦ by
    have hmul : ∑ j : Fin 2, vecOuterProd u i j * hessianMatrix T x i j =
        u i * ∑ j : Fin 2, u j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [vecOuterProd_apply, hessianMatrix_apply]; ring
    rw [hmul]
    calc u i * ∑ j : Fin 2, u j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          u i • H (EuclideanSpace.single i 1)
            (∑ j : Fin 2, u j • EuclideanSpace.single j (1 : ℝ)) := by simp [map_smul]
      _ = u i • H (EuclideanSpace.single i 1) u := by rw [← basis_sum_single u]
  simp_rw [h1]
  have hsum : ∑ i : Fin 2, u i • H (EuclideanSpace.single i 1) u =
      H (∑ i : Fin 2, u i • EuclideanSpace.single i (1 : ℝ)) u := by simp [map_smul]
  rw [hsum, ← basis_sum_single u]

/-- At `x = 0`, `anisotropicMFPTOp (polarDiffTensor σ μ α) T 0 = (σ² / (2 μ)) Δ T 0`. -/
theorem anisotropicMFPTOp_polarDiffTensor_zero (σ μ : ℝ)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (T : EuclideanSpace ℝ (Fin 2) → ℝ) :
    anisotropicMFPTOp (polarDiffTensor σ μ α) T 0 = (σ ^ 2 / (2 * μ)) * Δ T 0 := by
  rw [anisotropicMFPTOp_def, polarDiffTensor_zero]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [← trace_hessianMatrix_eq_laplacian T 0, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Matrix.one_apply]

/-- Away from `0`, `anisotropicMFPTOp (polarDiffTensor σ μ α) T x` decomposes into Laplacian and
radial second directional derivative. -/
theorem anisotropicMFPTOp_polarDiffTensor_ne_zero (σ μ : ℝ)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (T : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    anisotropicMFPTOp (polarDiffTensor σ μ α) T x =
      (σ ^ 2 / μ) * (((1 - α x) / 2) * Δ T x +
        α x * fderiv ℝ (fderiv ℝ T) x (radialUnit x) (radialUnit x)) := by
  rw [anisotropicMFPTOp_def, polarDiffTensor_of_ne_zero σ μ α hx]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_vecOuterProd_hessian (radialUnit x) T x, ← trace_hessianMatrix_eq_laplacian T x,
    Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Matrix.one_apply]

/-- Away from `0`, `y ↦ u ‖y‖` is `C²` at `x` iff `u` is `C²` at `‖x‖`. -/
theorem contDiffAt_comp_norm_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {u : ℝ → ℝ} :
    ContDiffAt ℝ 2 (fun y ↦ u ‖y‖) x ↔ ContDiffAt ℝ 2 u ‖x‖ := by
  constructor
  · intro hcomp
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • radialUnit x
    have hγ : ContDiffAt ℝ 2 γ ‖x‖ := contDiffAt_id.smul contDiffAt_const
    have hγ0 : γ ‖x‖ = x := by
      dsimp only [γ]
      rw [radialUnit_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    rw [← hγ0] at hcomp
    have hev : (fun t ↦ u ‖γ t‖) =ᶠ[𝓝 ‖x‖] u := by
      filter_upwards [Ioi_mem_nhds (norm_pos_iff.mpr hx)] with t ht
      dsimp only [γ]; rw [norm_smul, Real.norm_of_nonneg ht.le, norm_radialUnit hx, mul_one]
    exact (hcomp.comp ‖x‖ hγ).congr_of_eventuallyEq hev.symm
  · intro hu; exact hu.comp x (contDiffAt_norm ℝ hx)

private lemma hasFDerivAt_norm_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (norm : EuclideanSpace ℝ (Fin 2) → ℝ) (innerSL ℝ (radialUnit x)) x := by
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_pos (norm_pos_iff.mpr hx) 2).ne'
  have hnorm : HasFDerivAt (norm : EuclideanSpace ℝ (Fin 2) → ℝ) _ x :=
    hsq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [Real.sqrt_sq (norm_nonneg y)])
  refine hnorm.congr_fderiv ?_
  ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, radialUnit_def,
    real_inner_smul_left, smul_eq_mul, Real.sqrt_sq (norm_nonneg x)]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- Second Fréchet derivative of a radial function `y ↦ u ‖y‖` at `x ≠ 0`. -/
theorem fderiv_fderiv_comp_norm_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {u : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u ‖x‖) (v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ u ‖y‖)) x v w =
      iteratedDeriv 2 u ‖x‖ * (⟪radialUnit x, v⟫_ℝ * ⟪radialUnit x, w⟫_ℝ) +
        (deriv u ‖x‖ / ‖x‖) * (⟪v, w⟫_ℝ - ⟪radialUnit x, v⟫_ℝ * ⟪radialUnit x, w⟫_ℝ) := by
  have hnormC2 : ContDiffAt ℝ 2 (norm : EuclideanSpace ℝ (Fin 2) → ℝ) x := contDiffAt_norm ℝ hx
  have h1 : fderiv ℝ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x]
      fun y ↦ ‖y‖⁻¹ • innerSL ℝ y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [(hasFDerivAt_norm_of_ne_zero hy).fderiv]; ext z; simp [radialUnit_def]
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹)
      (-(‖x‖ ^ 2)⁻¹ • innerSL ℝ (radialUnit x)) x :=
    (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x (hasFDerivAt_norm_of_ne_zero hx)
  have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (innerSL ℝ y :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (innerSL ℝ) x :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) x v w =
      ‖x‖⁻¹ * (⟪v, w⟫_ℝ - ⟪radialUnit x, v⟫_ℝ * ⟪radialUnit x, w⟫_ℝ) := by
    rw [h1.fderiv_eq, (hinv.fun_smul hid).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, radialUnit_def, real_inner_smul_left]
    rw [innerSL_apply_apply]
    field_simp [norm_ne_zero_iff.mpr hx]; ring
  change fderiv ℝ (fderiv ℝ (u ∘ norm)) x v w = _
  rw [TauCeti.fderiv_fderiv_scalar_comp_apply (f := norm) (φ := u) hu hnormC2 v w,
    (hasFDerivAt_norm_of_ne_zero hx).fderiv, h2]
  simp only [innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]; ring

/-- Planar Laplacian of a radial function `y ↦ u ‖y‖` at `x ≠ 0`:
`Δ (u ∘ ‖·‖) x = u''(‖x‖) + u'(‖x‖) / ‖x‖`. -/
theorem laplacian_comp_norm_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {u : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u ‖x‖) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ u ‖y‖) x = iteratedDeriv 2 u ‖x‖ + deriv u ‖x‖ / ‖x‖ := by
  rw [← trace_hessianMatrix_eq_laplacian, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, hessianMatrix_apply]
  rw [fderiv_fderiv_comp_norm_of_ne_zero hx hu, fderiv_fderiv_comp_norm_of_ne_zero hx hu]
  have hsq : radialUnit x 0 ^ 2 + radialUnit x 1 ^ 2 = 1 := by
    have h2 : ‖radialUnit x‖ ^ 2 = 1 := by rw [norm_radialUnit hx, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq] using h2
  simp only [EuclideanSpace.inner_single_right, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    starRingEnd_apply, star_trivial]
  linear_combination (iteratedDeriv 2 u ‖x‖ - deriv u ‖x‖ / ‖x‖) * hsq

/-- Radial MFPT differential operator `((1 + α(r)) / (2 r)) (r u'(r))' - (α(r) / r) u'(r)`. -/
def radialMFPTOp (α u : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 + α r) / (2 * r) * deriv (fun s ↦ s * deriv u s) r - α r / r * deriv u r

theorem radialMFPTOp_def (α u : ℝ → ℝ) (r : ℝ) :
    radialMFPTOp α u r =
      (1 + α r) / (2 * r) * deriv (fun s ↦ s * deriv u s) r - α r / r * deriv u r := rfl

@[simp, grind =]
theorem radialMFPTOp_apply (α u : ℝ → ℝ) (r : ℝ) :
    radialMFPTOp α u r =
      (1 + α r) / (2 * r) * deriv (fun s ↦ s * deriv u s) r - α r / r * deriv u r := rfl

private lemma differentiableAt_deriv_of_contDiffAt {u : ℝ → ℝ} {r : ℝ} (hu : ContDiffAt ℝ 2 u r) :
    DifferentiableAt ℝ (deriv u) r := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ u) r := hu.fderiv_right (m := 1) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (deriv u) r := by
    simpa only [fderiv_apply_one_eq_deriv] using hfd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  exact h1.differentiableAt one_ne_zero

/-- Expanded second-order form of `radialMFPTOp` for `C²` functions away from `0`. -/
theorem radialMFPTOp_eq_of_contDiffAt (α : ℝ → ℝ) {u : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hu : ContDiffAt ℝ 2 u r) :
    radialMFPTOp α u r =
      (1 + α r) / 2 * iteratedDeriv 2 u r + (1 - α r) / (2 * r) * deriv u r := by
  have hd : HasDerivAt (fun s ↦ s * deriv u s) (1 * deriv u r + r * deriv (deriv u) r) r :=
    (hasDerivAt_id' r).mul (differentiableAt_deriv_of_contDiffAt hu).hasDerivAt
  rw [radialMFPTOp_apply, hd.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  field_simp [hr]; ring

/-- Pointwise additivity of `radialMFPTOp` for `C²` functions away from `0`. -/
theorem radialMFPTOp_add (α : ℝ → ℝ) {u₁ u₂ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hu₁ : ContDiffAt ℝ 2 u₁ r) (hu₂ : ContDiffAt ℝ 2 u₂ r) :
    radialMFPTOp α (u₁ + u₂) r = radialMFPTOp α u₁ r + radialMFPTOp α u₂ r := by
  have h12 : ContDiffAt ℝ 2 (u₁ + u₂) r := hu₁.add hu₂
  rw [radialMFPTOp_eq_of_contDiffAt α hr h12, radialMFPTOp_eq_of_contDiffAt α hr hu₁,
    radialMFPTOp_eq_of_contDiffAt α hr hu₂, iteratedDeriv_add hu₁ hu₂,
    deriv_add (hu₁.differentiableAt (by norm_num)) (hu₂.differentiableAt (by norm_num))]
  ring

/-- Pointwise subtractivity of `radialMFPTOp` for `C²` functions away from `0`. -/
theorem radialMFPTOp_sub (α : ℝ → ℝ) {u₁ u₂ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hu₁ : ContDiffAt ℝ 2 u₁ r) (hu₂ : ContDiffAt ℝ 2 u₂ r) :
    radialMFPTOp α (u₁ - u₂) r = radialMFPTOp α u₁ r - radialMFPTOp α u₂ r := by
  have h12 : ContDiffAt ℝ 2 (u₁ - u₂) r := hu₁.sub hu₂
  rw [radialMFPTOp_eq_of_contDiffAt α hr h12, radialMFPTOp_eq_of_contDiffAt α hr hu₁,
    radialMFPTOp_eq_of_contDiffAt α hr hu₂, iteratedDeriv_sub hu₁ hu₂,
    deriv_sub (hu₁.differentiableAt (by norm_num)) (hu₂.differentiableAt (by norm_num))]
  ring

/-- Pointwise scalar homogeneity for `radialMFPTOp` away from `0`. -/
theorem radialMFPTOp_smul (α : ℝ → ℝ) (c : ℝ) {u : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hu : ContDiffAt ℝ 2 u r) :
    radialMFPTOp α (c • u) r = c * radialMFPTOp α u r := by
  have hcu : ContDiffAt ℝ 2 (c • u) r := hu.const_smul c
  rw [radialMFPTOp_eq_of_contDiffAt α hr hcu, radialMFPTOp_eq_of_contDiffAt α hr hu,
    iteratedDeriv_const_smul_field, deriv_const_smul_field, smul_eq_mul, smul_eq_mul]
  ring

/-- Constants lie in the kernel of `radialMFPTOp`. -/
theorem radialMFPTOp_const (α : ℝ → ℝ) (c r : ℝ) :
    radialMFPTOp α (fun _ ↦ c) r = 0 := by simp [radialMFPTOp_apply]

/-- Solution predicate for the radial MFPT ODE on `J ⊆ ℝ`. -/
def IsRadialMFPTSolOn (α : ℝ → ℝ) (D : ℝ) (J : Set ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ r ∈ J, ContDiffAt ℝ 2 u r) ∧ ∀ r ∈ J, radialMFPTOp α u r = -(1 / (2 * D))

theorem isRadialMFPTSolOn_def (α : ℝ → ℝ) (D : ℝ) (J : Set ℝ) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn α D J u =
      ((∀ r ∈ J, ContDiffAt ℝ 2 u r) ∧ ∀ r ∈ J, radialMFPTOp α u r = -(1 / (2 * D))) := rfl

@[simp, grind =] theorem isRadialMFPTSolOn_iff (α : ℝ → ℝ) (D : ℝ) (J : Set ℝ) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn α D J u ↔
      (∀ r ∈ J, ContDiffAt ℝ 2 u r) ∧ ∀ r ∈ J, radialMFPTOp α u r = -(1 / (2 * D)) := Iff.rfl

/-- Restrict a radial MFPT solution to a subset `J₁ ⊆ J₂`. -/
theorem IsRadialMFPTSolOn.mono {α : ℝ → ℝ} {D : ℝ} {J₁ J₂ : Set ℝ} {u : ℝ → ℝ}
    (h : IsRadialMFPTSolOn α D J₂ u) (hJ : J₁ ⊆ J₂) : IsRadialMFPTSolOn α D J₁ u :=
  ⟨fun r hr ↦ h.1 r (hJ hr), fun r hr ↦ h.2 r (hJ hr)⟩

/-- **Polar radial PDE reduction (pointwise)**: for `x ≠ 0` and `u` `C²` at `‖x‖`,
`𝔻(x) : ∇ ⊗ ∇ (u ∘ ‖·‖)(x) = (σ² / μ) * radialMFPTOp α u ‖x‖`. -/
theorem anisotropicMFPTOp_polarDiffTensor_comp_norm (σ μ : ℝ) (α : ℝ → ℝ)
    {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u ‖x‖) :
    anisotropicMFPTOp (polarDiffTensor σ μ (fun y ↦ α ‖y‖)) (fun y ↦ u ‖y‖) x =
      (σ ^ 2 / μ) * radialMFPTOp α u ‖x‖ := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hrad : fderiv ℝ (fderiv ℝ (fun y ↦ u ‖y‖)) x (radialUnit x) (radialUnit x) =
      iteratedDeriv 2 u ‖x‖ := by
    rw [fderiv_fderiv_comp_norm_of_ne_zero hx hu, real_inner_self_eq_norm_sq,
      norm_radialUnit hx, one_pow]; ring
  rw [anisotropicMFPTOp_polarDiffTensor_ne_zero σ μ _ _ hx,
    laplacian_comp_norm_of_ne_zero hx hu, hrad, radialMFPTOp_eq_of_contDiffAt α hnx hu]
  congr 1; ring

private lemma norm_smul_e0 {r : ℝ} (hr : 0 < r) :
    ‖r • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, EuclideanSpace.norm_eq]; simp

/-- **Polar radial PDE reduction (equivalence)**: for `σ ≠ 0`, `μ ≠ 0`, `D = σ² / (2 μ)`, and
`J ⊆ (0, ∞)`, `y ↦ u ‖y‖` solves the 2D anisotropic MFPT PDE on `{x | ‖x‖ ∈ J}` iff `u` solves the
radial MFPT ODE on `J`. -/
theorem isAnisotropicMFPTSolOn_polarDiffTensor_iff_isRadialMFPTSolOn {σ μ : ℝ} (hσ : σ ≠ 0)
    (hμ : μ ≠ 0) (α : ℝ → ℝ) {J : Set ℝ} (hJ : J ⊆ Ioi 0) (u : ℝ → ℝ) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun y ↦ α ‖y‖))
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ J} (fun y ↦ u ‖y‖) ↔
      IsRadialMFPTSolOn α (σ ^ 2 / (2 * μ)) J u := by
  have hD : σ ^ 2 / μ ≠ 0 := div_ne_zero (pow_ne_zero 2 hσ) hμ
  have h2D : σ ^ 2 / μ * -(1 / (2 * (σ ^ 2 / (2 * μ)))) = -1 := by field_simp [hσ, hμ]
  constructor
  · rintro ⟨hC, hPDE⟩
    have hpt : ∀ r ∈ J, ContDiffAt ℝ 2 u r ∧ (σ ^ 2 / μ) * radialMFPTOp α u r = -1 := by
      intro r hr
      have hrpos : 0 < r := hJ hr
      let x : EuclideanSpace ℝ (Fin 2) := r • !₂[1, 0]
      have hnx : ‖x‖ = r := norm_smul_e0 hrpos
      have hxne : x ≠ 0 := norm_pos_iff.mp (hnx.symm ▸ hrpos)
      have hxmem : x ∈ {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ∈ J} := by simpa [hnx] using hr
      have hu : ContDiffAt ℝ 2 u r := hnx ▸ (contDiffAt_comp_norm_iff hxne).mp (hC x hxmem)
      refine ⟨hu, ?_⟩
      have hp := hPDE x hxmem
      rw [anisotropicMFPTOp_polarDiffTensor_comp_norm σ μ α hxne (hnx ▸ hu), hnx] at hp; exact hp
    refine ⟨fun r hr ↦ (hpt r hr).1, fun r hr ↦ mul_left_cancel₀ hD ((hpt r hr).2.trans h2D.symm)⟩
  · rintro ⟨hu, hODE⟩
    refine ⟨fun x hx ↦ (contDiffAt_comp_norm_iff (norm_pos_iff.mp (hJ hx))).mpr (hu ‖x‖ hx),
      fun x hx ↦ ?_⟩
    rw [anisotropicMFPTOp_polarDiffTensor_comp_norm σ μ α (norm_pos_iff.mp (hJ hx)) (hu ‖x‖ hx),
      hODE ‖x‖ hx]
    exact h2D
end PDEAndRadialReduction

/-! ### 3. General Integrating-Factor Solution and Uniform-`α` Classification -/
section GeneralSolutions
/-- Integrating-factor weight `exp (-∫_{r₀}^η (1 - α(s)) / (s (1 + α(s))) ds)`. -/
def radialIntegrand (α : ℝ → ℝ) (r₀ η : ℝ) : ℝ :=
  Real.exp (-∫ s in r₀..η, (1 - α s) / (s * (1 + α s)))

theorem radialIntegrand_def (α : ℝ → ℝ) (r₀ η : ℝ) :
    radialIntegrand α r₀ η = Real.exp (-∫ s in r₀..η, (1 - α s) / (s * (1 + α s))) := rfl

/-- Normalization `radialIntegrand α r₀ r₀ = 1` at the base radius. -/
@[simp, grind =] theorem radialIntegrand_self (α : ℝ → ℝ) (r₀ : ℝ) :
    radialIntegrand α r₀ r₀ = 1 := by simp [radialIntegrand_def]

/-- Positivity of `radialIntegrand α r₀ η`. -/
theorem radialIntegrand_pos (α : ℝ → ℝ) (r₀ η : ℝ) :
    0 < radialIntegrand α r₀ η := Real.exp_pos _

/-- Integrating-factor homogeneous primitive `∫_{r₀}^r radialIntegrand α r₀ η dη`. -/
def radialGenPrimitive (α : ℝ → ℝ) (r₀ r : ℝ) : ℝ := ∫ η in r₀..r, radialIntegrand α r₀ η

theorem radialGenPrimitive_def (α : ℝ → ℝ) (r₀ r : ℝ) :
    radialGenPrimitive α r₀ r = ∫ η in r₀..r, radialIntegrand α r₀ η := rfl

/-- Vanishing `radialGenPrimitive α r₀ r₀ = 0` at the base radius. -/
@[simp, grind =] theorem radialGenPrimitive_self (α : ℝ → ℝ) (r₀ : ℝ) :
    radialGenPrimitive α r₀ r₀ = 0 := by simp [radialGenPrimitive_def]

private lemma continuousOn_integrand_coeff {J : Set ℝ} (hJ0 : J ⊆ Ioi 0)
    {α : ℝ → ℝ} (hαc : ContinuousOn α J) (hα1 : ∀ s ∈ J, 1 + α s ≠ 0) :
    ContinuousOn (fun s ↦ (1 - α s) / (s * (1 + α s))) J :=
  (continuousOn_const.sub hαc).div (continuousOn_id.mul (continuousOn_const.add hαc))
    fun s hs ↦ mul_ne_zero (hJ0 hs).ne' (hα1 s hs)

private lemma hasDerivAt_integral_of_isOpen_ordConnected {J : Set ℝ} (hJ : IsOpen J)
    (hJc : J.OrdConnected) {g : ℝ → ℝ} (hg : ContinuousOn g J) {r₀ r : ℝ} (hr₀ : r₀ ∈ J)
    (hr : r ∈ J) :
    HasDerivAt (fun η ↦ ∫ s in r₀..η, g s) (g r) r := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ r hr
  have hmem : ∀ {y : ℝ}, |y - r| < δ → y ∈ J := fun hy ↦ hball (by simpa [Real.dist_eq] using hy)
  have hrm : r - δ / 2 ∈ J := hmem (by
    rw [show r - δ / 2 - r = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
  have hrp : r + δ / 2 ∈ J := hmem (by
    rw [show r + δ / 2 - r = δ / 2 by ring, abs_of_pos (by linarith)]; linarith)
  let a := min r₀ (r - δ / 2)
  let b := max r₀ (r + δ / 2)
  have ha : a ∈ J := by rcases le_total r₀ (r - δ / 2) with h | h <;> simp [a, h, hr₀, hrm]
  have hb : b ∈ J := by rcases le_total r₀ (r + δ / 2) with h | h <;> simp [b, h, hr₀, hrp]
  have hab : a ≤ b := (min_le_right _ _).trans (by linarith [le_max_right r₀ (r + δ / 2)])
  have hIcc : Icc a b ⊆ J := by rw [← uIcc_of_le hab]; exact hJc.uIcc_subset ha hb
  let g' : ℝ → ℝ := fun s ↦ g (projIcc a b hab s)
  have hg' : Continuous g' :=
    (hg.mono hIcc).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ Subtype.mem _
  have hd := (hg'.integral_hasStrictDerivAt r₀ r).hasDerivAt
  have hev : (fun η ↦ ∫ s in r₀..η, g' s) =ᶠ[𝓝 r] fun η ↦ ∫ s in r₀..η, g s := by
    filter_upwards [Ioo_mem_nhds (by linarith : r - δ / 2 < r) (by linarith : r < r + δ / 2)] with
      η hη
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsab : s ∈ Icc a b := (uIcc_subset_Icc ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨(min_le_right _ _).trans hη.1.le, hη.2.le.trans (le_max_right _ _)⟩) hs
    simp [g', projIcc_of_mem hab hsab]
  have hgr : g' r = g r := by
    simp [g', projIcc_of_mem hab ⟨(min_le_right _ _).trans (by linarith),
      (by linarith : r ≤ r + δ / 2).trans (le_max_right _ _)⟩]
  exact (hd.congr_of_eventuallyEq hev.symm).congr_deriv hgr

/-- First derivative of `radialIntegrand α r₀` on an open interval `J ⊆ (0, ∞)`. -/
theorem hasDerivAt_radialIntegrand {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJ0 : J ⊆ Ioi 0) {α : ℝ → ℝ} (hαc : ContinuousOn α J) (hα1 : ∀ s ∈ J, 1 + α s ≠ 0)
    {r₀ r : ℝ} (hr₀ : r₀ ∈ J) (hr : r ∈ J) :
    HasDerivAt (radialIntegrand α r₀)
      (-((1 - α r) / (r * (1 + α r))) * radialIntegrand α r₀ r) r := by
  have hG := hasDerivAt_integral_of_isOpen_ordConnected hJ hJc
    (continuousOn_integrand_coeff hJ0 hαc hα1) hr₀ hr
  exact (hG.fun_neg.exp).congr_deriv (by rw [radialIntegrand_def, mul_comm])

/-- Continuity of `radialIntegrand α r₀` on `J`. -/
theorem continuousOn_radialIntegrand {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJ0 : J ⊆ Ioi 0) {α : ℝ → ℝ} (hαc : ContinuousOn α J) (hα1 : ∀ s ∈ J, 1 + α s ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ J) : ContinuousOn (radialIntegrand α r₀) J := fun _ hr ↦
  (hasDerivAt_radialIntegrand hJ hJc hJ0 hαc hα1 hr₀ hr).continuousAt.continuousWithinAt

/-- First derivative of `radialGenPrimitive α r₀` on `J`. -/
theorem hasDerivAt_radialGenPrimitive {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJ0 : J ⊆ Ioi 0) {α : ℝ → ℝ} (hαc : ContinuousOn α J) (hα1 : ∀ s ∈ J, 1 + α s ≠ 0)
    {r₀ r : ℝ} (hr₀ : r₀ ∈ J) (hr : r ∈ J) :
    HasDerivAt (radialGenPrimitive α r₀) (radialIntegrand α r₀ r) r :=
  hasDerivAt_integral_of_isOpen_ordConnected hJ hJc
    (continuousOn_radialIntegrand hJ hJc hJ0 hαc hα1 hr₀) hr₀ hr

/-- `C²` regularity of `radialGenPrimitive α r₀` at every `r ∈ J`. -/
theorem contDiffAt_radialGenPrimitive {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJ0 : J ⊆ Ioi 0) {α : ℝ → ℝ} (hαc : ContinuousOn α J) (hα1 : ∀ s ∈ J, 1 + α s ≠ 0)
    {r₀ r : ℝ} (hr₀ : r₀ ∈ J) (hr : r ∈ J) :
    ContDiffAt ℝ 2 (radialGenPrimitive α r₀) r := by
  have hg := continuousOn_integrand_coeff hJ0 hαc hα1
  have hIc := continuousOn_radialIntegrand hJ hJc hJ0 hαc hα1 hr₀
  have hI_deriv : ContDiffOn ℝ 1 (radialIntegrand α r₀) J := by
    rw [contDiffOn_one_iff_derivWithin hJ.uniqueDiffOn]
    refine ⟨fun s hs ↦ (hasDerivAt_radialIntegrand hJ hJc hJ0 hαc hα1 hr₀
        hs).differentiableAt.differentiableWithinAt, ?_⟩
    exact ((hg.neg).mul hIc).congr fun s hs ↦ by
      simp only [Pi.mul_apply, Pi.neg_apply]
      rw [derivWithin_of_isOpen hJ hs,
        (hasDerivAt_radialIntegrand hJ hJc hJ0 hαc hα1 hr₀ hs).deriv]
  have hP : ContDiffOn ℝ 2 (radialGenPrimitive α r₀) J := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨fun s hs ↦ (hasDerivAt_radialGenPrimitive hJ hJc hJ0 hαc hα1 hr₀
        hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hI_deriv.congr fun s hs ↦ (hasDerivAt_radialGenPrimitive hJ hJc hJ0 hαc hα1 hr₀ hs).deriv
  exact (hP r hr).contDiffAt (hJ.mem_nhds hr)

/-- Particular solution `-r² / (4 D)` of the radial MFPT ODE on `Ioi 0` for arbitrary `α`. -/
theorem isRadialMFPTSolOn_neg_sq_div (α : ℝ → ℝ) {D : ℝ} (hD : D ≠ 0) :
    IsRadialMFPTSolOn α D (Ioi 0) (fun r ↦ -(r ^ 2 / (4 * D))) := by
  refine ⟨fun r _ ↦ (contDiffAt_id.pow 2 |>.div_const (4 * D)).neg, fun r hr ↦ ?_⟩
  have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
  have h1 : ∀ s, deriv (fun t ↦ -(t ^ 2 / (4 * D))) s = -(s / (2 * D)) := fun s ↦ by
    have hd : HasDerivAt (fun t ↦ -(t ^ 2 / (4 * D))) (-(s / (2 * D))) s := by
      convert ((hasDerivAt_pow 2 s).div_const (4 * D)).fun_neg using 1; ring
    exact hd.deriv
  have h2 : deriv (fun s ↦ s * deriv (fun t ↦ -(t ^ 2 / (4 * D))) s) r = -(r / D) := by
    have heq : (fun s ↦ s * deriv (fun t ↦ -(t ^ 2 / (4 * D))) s) = fun s ↦ -(s ^ 2 / (2 * D)) := by
      ext s; rw [h1 s]; ring
    have hd : HasDerivAt (fun s ↦ -(s ^ 2 / (2 * D))) (-(r / D)) r := by
      convert ((hasDerivAt_pow 2 r).div_const (2 * D)).fun_neg using 1; ring
    rw [heq, hd.deriv]
  rw [radialMFPTOp_apply, h1 r, h2]; field_simp [hr0, hD]; ring

/-- `radialGenPrimitive α r₀` solves `radialMFPTOp α P r = 0` on `J`. -/
theorem radialMFPTOp_radialGenPrimitive {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJ0 : J ⊆ Ioi 0) {α : ℝ → ℝ} (hαc : ContinuousOn α J) (hα1 : ∀ s ∈ J, 1 + α s ≠ 0)
    {r₀ r : ℝ} (hr₀ : r₀ ∈ J) (hr : r ∈ J) :
    radialMFPTOp α (radialGenPrimitive α r₀) r = 0 := by
  have hP := contDiffAt_radialGenPrimitive hJ hJc hJ0 hαc hα1 hr₀ hr
  have hr0 : r ≠ 0 := (hJ0 hr).ne'
  have h1 : ∀ s ∈ J, deriv (radialGenPrimitive α r₀) s = radialIntegrand α r₀ s := fun s hs ↦
    (hasDerivAt_radialGenPrimitive hJ hJc hJ0 hαc hα1 hr₀ hs).deriv
  have h2 : iteratedDeriv 2 (radialGenPrimitive α r₀) r =
      -((1 - α r) / (r * (1 + α r))) * radialIntegrand α r₀ r := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (radialGenPrimitive α r₀) =ᶠ[𝓝 r] radialIntegrand α r₀ := by
      filter_upwards [hJ.mem_nhds hr] with s hs; exact h1 s hs
    rw [hev.deriv_eq]
    exact (hasDerivAt_radialIntegrand hJ hJc hJ0 hαc hα1 hr₀ hr).deriv
  rw [radialMFPTOp_eq_of_contDiffAt α hr0 hP, h1 r hr, h2]
  field_simp [hr0, hα1 r hr]; ring

/-- **General integrating-factor solution**: on any open interval `J ⊆ (0, ∞)` containing `r₀`,
`u` solves the radial MFPT ODE on `J` iff
`u r = -(r² / (4 D)) + H₁ + H₂ * radialGenPrimitive α r₀ r` on `J` for some `H₁, H₂ : ℝ`. -/
theorem isRadialMFPTSolOn_iff_integratingFactor {J : Set ℝ} (hJ : IsOpen J)
    (hJc : J.OrdConnected) (hJ0 : J ⊆ Ioi 0) {α : ℝ → ℝ} (hαc : ContinuousOn α J)
    (hα1 : ∀ s ∈ J, 1 + α s ≠ 0) {D r₀ : ℝ} (hD : D ≠ 0) (hr₀ : r₀ ∈ J) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn α D J u ↔ ∃ H₁ H₂ : ℝ, ∀ r ∈ J,
      u r = -(r ^ 2 / (4 * D)) + H₁ + H₂ * radialGenPrimitive α r₀ r := by
  have hp := (isRadialMFPTSolOn_neg_sq_div α hD).mono hJ0
  constructor
  · intro hu
    let w : ℝ → ℝ := fun r ↦ u r - -(r ^ 2 / (4 * D))
    have hwC2 : ∀ r ∈ J, ContDiffAt ℝ 2 w r := fun r hr ↦ (hu.1 r hr).sub (hp.1 r hr)
    have hw0 : ∀ r ∈ J, radialMFPTOp α w r = 0 := fun r hr ↦ by
      have hsub : w = u - fun r ↦ -(r ^ 2 / (4 * D)) := rfl
      rw [hsub, radialMFPTOp_sub α (hJ0 hr).ne' (hu.1 r hr) (hp.1 r hr), hu.2 r hr, hp.2 r hr,
        sub_self]
    let g : ℝ → ℝ := fun s ↦ -((1 - α s) / (s * (1 + α s)))
    have hg : ContinuousOn g J := (continuousOn_integrand_coeff hJ0 hαc hα1).neg
    have hP : ∀ s ∈ J, HasDerivWithinAt (deriv w) (g s • deriv w s) J s := fun s hs ↦ by
      have hs0 : s ≠ 0 := (hJ0 hs).ne'
      have hds := differentiableAt_deriv_of_contDiffAt (hwC2 s hs)
      have hode := hw0 s hs
      rw [radialMFPTOp_eq_of_contDiffAt α hs0 (hwC2 s hs), iteratedDeriv_succ, iteratedDeriv_one]
        at hode
      have h1a : 1 + α s ≠ 0 := hα1 s hs
      have hval : deriv (deriv w) s = g s • deriv w s := by
        dsimp only [g]; rw [smul_eq_mul]
        calc deriv (deriv w) s =
              (2 / (1 + α s)) *
                ((1 + α s) / 2 * deriv (deriv w) s + (1 - α s) / (2 * s) * deriv w s) -
                ((1 - α s) / (s * (1 + α s))) * deriv w s := by field_simp [hs0, h1a]; ring
          _ = -((1 - α s) / (s * (1 + α s))) * deriv w s := by rw [hode]; ring
      exact (hval ▸ hds.hasDerivAt).hasDerivWithinAt
    have hdw : ∀ r ∈ J, deriv w r = deriv w r₀ * radialIntegrand α r₀ r := fun r hr ↦ by
      have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hg hP hr₀ hr
      simpa only [g, smul_eq_mul, mul_comm (deriv w r₀), radialIntegrand_def,
        intervalIntegral.integral_neg] using h
    let diff : ℝ → ℝ := fun r ↦ w r - (w r₀ + deriv w r₀ * radialGenPrimitive α r₀ r)
    have hdiff_deriv : ∀ r ∈ J, HasDerivWithinAt diff 0 J r := fun r hr ↦ by
      have hw1 := ((hwC2 r hr).differentiableAt (by norm_num)).hasDerivAt
      have hP1 := hasDerivAt_radialGenPrimitive hJ hJc hJ0 hαc hα1 hr₀ hr
      have hd := hw1.sub ((hP1.const_mul (deriv w r₀)).const_add (w r₀))
      rw [hdw r hr, sub_self] at hd; exact hd.hasDerivWithinAt
    refine ⟨w r₀, deriv w r₀, fun r hr ↦ ?_⟩
    have hle := (convex_iff_ordConnected.mpr hJc).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) hdiff_deriv (fun _ _ ↦ by simp) hr₀ hr
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, show diff r₀ = 0 by simp [diff]] at hle
    have hw_eq : w r = w r₀ + deriv w r₀ * radialGenPrimitive α r₀ r := sub_eq_zero.mp hle
    dsimp only [w] at hw_eq; linarith
  · rintro ⟨H₁, H₂, hu⟩
    let rhs : ℝ → ℝ := fun r ↦ -(r ^ 2 / (4 * D)) + H₁ + H₂ * radialGenPrimitive α r₀ r
    have hrhsC2 : ∀ r ∈ J, ContDiffAt ℝ 2 rhs r := fun r hr ↦
      ((hp.1 r hr).add contDiffAt_const).add
        (contDiffAt_const.mul (contDiffAt_radialGenPrimitive hJ hJc hJ0 hαc hα1 hr₀ hr))
    have hev : ∀ r ∈ J, u =ᶠ[𝓝 r] rhs := fun r hr ↦ by
      filter_upwards [hJ.mem_nhds hr] with s hs; exact hu s hs
    refine ⟨fun r hr ↦ (hrhsC2 r hr).congr_of_eventuallyEq (hev r hr), fun r hr ↦ ?_⟩
    have hcongr_op : radialMFPTOp α u r = radialMFPTOp α rhs r := by
      have heq := hev r hr
      have hd1 : deriv u =ᶠ[𝓝 r] deriv rhs := heq.deriv
      have hd2 : (fun s ↦ s * deriv u s) =ᶠ[𝓝 r] fun s ↦ s * deriv rhs s :=
        hd1.mono fun s hs ↦ by simp [hs]
      simp only [radialMFPTOp_apply, heq.deriv_eq, hd2.deriv_eq]
    rw [hcongr_op]
    have hP := contDiffAt_radialGenPrimitive hJ hJc hJ0 hαc hα1 hr₀ hr
    have hr0 : r ≠ 0 := (hJ0 hr).ne'
    have hc1 : ContDiffAt ℝ 2 (fun r ↦ -(r ^ 2 / (4 * D)) + H₁) r :=
      (hp.1 r hr).add contDiffAt_const
    have hc2 : ContDiffAt ℝ 2 (H₂ • radialGenPrimitive α r₀) r := hP.const_smul H₂
    have hsum1 : rhs = (fun r ↦ -(r ^ 2 / (4 * D)) + H₁) + (H₂ • radialGenPrimitive α r₀) := rfl
    have hsum2 : (fun r ↦ -(r ^ 2 / (4 * D)) + H₁) =
        (fun r ↦ -(r ^ 2 / (4 * D))) + (fun _ ↦ H₁) := rfl
    rw [hsum1, radialMFPTOp_add α hr0 hc1 hc2, hsum2,
      radialMFPTOp_add α hr0 (hp.1 r hr) (contDiffAt_const : ContDiffAt ℝ 2 (fun _ ↦ H₁) r),
      radialMFPTOp_smul α H₂ hr0 hP, radialMFPTOp_const,
      radialMFPTOp_radialGenPrimitive hJ hJc hJ0 hαc hα1 hr₀ hr, hp.2 r hr]
    ring

private lemma uIcc_pos_of_pos {r₀ r η : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) (hη : η ∈ uIcc r₀ r) :
    0 < η := by
  rcases le_total r₀ r with h | h
  · rw [uIcc_of_le h] at hη; exact lt_of_lt_of_le hr₀ hη.1
  · rw [uIcc_of_ge h] at hη; exact lt_of_lt_of_le hr hη.1

private lemma radialGenPrimitive_const_ne_zero {α r₀ r : ℝ} (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0)
    (hr₀ : 0 < r₀) (hr : 0 < r) :
    radialGenPrimitive (fun _ ↦ α) r₀ r =
      r₀ ^ ((1 - α) / (1 + α)) * (r ^ (2 * α / (1 + α)) - r₀ ^ (2 * α / (1 + α))) /
        (2 * α / (1 + α)) := by
  let p : ℝ := (1 - α) / (1 + α)
  let β : ℝ := 2 * α / (1 + α)
  have hβ : β ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hα0) hα1
  have hpβ : -p = β - 1 := by dsimp only [p, β]; field_simp [hα1]; ring
  have hInt : ∀ η ∈ uIcc r₀ r, radialIntegrand (fun _ ↦ α) r₀ η = r₀ ^ p * η ^ (β - 1) := by
    intro η hη
    have hηpos : 0 < η := uIcc_pos_of_pos hr₀ hr hη
    have heq : (fun s ↦ (1 - α) / (s * (1 + α))) = fun s ↦ p * s⁻¹ := by
      ext s; dsimp only [p]; field_simp [hα1]
    have hlog : ∫ s in r₀..η, (1 - α) / (s * (1 + α)) = p * (Real.log η - Real.log r₀) := by
      rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos hr₀ hηpos,
        Real.log_div hηpos.ne' hr₀.ne']
    rw [radialIntegrand_def, hlog, Real.rpow_def_of_pos hr₀, Real.rpow_def_of_pos hηpos,
      ← Real.exp_add]
    congr 1; rw [← hpβ]; ring
  rw [radialGenPrimitive_def, intervalIntegral.integral_congr hInt,
    intervalIntegral.integral_const_mul]
  have hprim : ∀ η ∈ uIcc r₀ r, HasDerivAt (fun t ↦ t ^ β / β) (η ^ (β - 1)) η := fun η hη ↦ by
    convert (Real.hasDerivAt_rpow_const (Or.inl (uIcc_pos_of_pos hr₀ hr hη).ne')
      (p := β)).div_const β using 1; field_simp [hβ]
  have hint : IntervalIntegrable (fun η ↦ η ^ (β - 1)) volume r₀ r :=
    ContinuousOn.intervalIntegrable fun η hη ↦ (Real.continuousAt_rpow_const η (β - 1)
      (Or.inl (uIcc_pos_of_pos hr₀ hr hη).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]; ring

private lemma radialGenPrimitive_const_zero {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    radialGenPrimitive (fun _ ↦ 0) r₀ r = r₀ * (Real.log r - Real.log r₀) := by
  have hInt : ∀ η ∈ uIcc r₀ r, radialIntegrand (fun _ ↦ 0) r₀ η = r₀ * η⁻¹ := fun η hη ↦ by
    have hηpos : 0 < η := uIcc_pos_of_pos hr₀ hr hη
    have hlog : ∫ s in r₀..η, (1 - (0 : ℝ)) / (s * (1 + 0)) = Real.log η - Real.log r₀ := by
      rw [show (fun s : ℝ ↦ (1 - (0 : ℝ)) / (s * (1 + 0))) = fun s ↦ s⁻¹ from funext fun _ ↦ by
        ring, integral_inv_of_pos hr₀ hηpos, Real.log_div hηpos.ne' hr₀.ne']
    rw [radialIntegrand_def, hlog, Real.exp_neg, Real.exp_sub, Real.exp_log hηpos,
      Real.exp_log hr₀, inv_div, div_eq_mul_inv]
  rw [radialGenPrimitive_def, intervalIntegral.integral_congr hInt,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hr₀ hr, Real.log_div hr.ne' hr₀.ne']

/-- **Uniform-`α` power-law general solution**: for constant `α` with `1 + α ≠ 0` and `α ≠ 0` on
any nonempty open interval `J ⊆ (0, ∞)`, `u` solves the radial MFPT ODE iff
`u r = -(r² / (4 D)) + H₁ + H₂ * r ^ (2 α / (1 + α))` on `J` for some `H₁, H₂ : ℝ`. -/
theorem isRadialMFPTSolOn_uniform_iff {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJ0 : J ⊆ Ioi 0) (hne : J.Nonempty) {α D : ℝ} (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) (hD : D ≠ 0)
    (u : ℝ → ℝ) :
    IsRadialMFPTSolOn (fun _ ↦ α) D J u ↔ ∃ H₁ H₂ : ℝ, ∀ r ∈ J,
      u r = -(r ^ 2 / (4 * D)) + H₁ + H₂ * r ^ (2 * α / (1 + α)) := by
  obtain ⟨r₀, hr₀⟩ := hne; have hr₀pos : 0 < r₀ := hJ0 hr₀
  let β : ℝ := 2 * α / (1 + α)
  have hβ : β ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hα0) hα1
  let c : ℝ := r₀ ^ ((1 - α) / (1 + α)) / β
  have hc : c ≠ 0 := div_ne_zero (Real.rpow_pos_of_pos hr₀pos _).ne' hβ
  rw [isRadialMFPTSolOn_iff_integratingFactor hJ hJc hJ0 continuousOn_const
    (fun _ _ ↦ hα1) hD hr₀]
  constructor
  · rintro ⟨H₁, H₂, h⟩; refine ⟨H₁ - H₂ * c * r₀ ^ β, H₂ * c, fun r hr ↦ ?_⟩
    rw [h r hr, radialGenPrimitive_const_ne_zero hα1 hα0 hr₀pos (hJ0 hr)]; dsimp only [c, β]; ring
  · rintro ⟨H₁, H₂, h⟩; refine ⟨H₁ + H₂ * r₀ ^ β, H₂ / c, fun r hr ↦ ?_⟩
    rw [h r hr, radialGenPrimitive_const_ne_zero hα1 hα0 hr₀pos (hJ0 hr)]
    have hmul : (H₂ / c) * (r₀ ^ ((1 - α) / (1 + α)) * (r ^ β - r₀ ^ β) / β) =
        H₂ * (r ^ β - r₀ ^ β) := by dsimp only [c]; field_simp [hc, hβ]
    dsimp only [β] at hmul ⊢; rw [hmul]; ring

/-- **Isotropic `α = 0` logarithmic general solution**: on any nonempty open interval `J ⊆ (0, ∞)`,
`u` solves the isotropic radial MFPT ODE (`α = 0`) iff `u r = -r² / (4 D) + H₁ + H₂ log r` on
`J`. -/
theorem isRadialMFPTSolOn_isotropic_iff {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJ0 : J ⊆ Ioi 0) (hne : J.Nonempty) {D : ℝ} (hD : D ≠ 0) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn (fun _ ↦ 0) D J u ↔ ∃ H₁ H₂ : ℝ, ∀ r ∈ J,
      u r = -(r ^ 2 / (4 * D)) + H₁ + H₂ * Real.log r := by
  obtain ⟨r₀, hr₀⟩ := hne; have hr₀pos : 0 < r₀ := hJ0 hr₀
  rw [isRadialMFPTSolOn_iff_integratingFactor hJ hJc hJ0 continuousOn_const
    (fun _ _ ↦ by norm_num) hD hr₀]
  constructor
  · rintro ⟨H₁, H₂, h⟩; refine ⟨H₁ - H₂ * r₀ * Real.log r₀, H₂ * r₀, fun r hr ↦ ?_⟩
    rw [h r hr, radialGenPrimitive_const_zero hr₀pos (hJ0 hr)]; ring
  · rintro ⟨H₁, H₂, h⟩; refine ⟨H₁ + H₂ * Real.log r₀, H₂ / r₀, fun r hr ↦ ?_⟩
    rw [h r hr, radialGenPrimitive_const_zero hr₀pos (hJ0 hr)]; field_simp [hr₀pos.ne']; ring
end GeneralSolutions

/-! ### 4. Exit from a Disk, Origin PDE Validity, Uniqueness, and Precision Witnesses -/
section DiskExit
/-- Disk exit MFPT `T(r) = (R₀² - r²) / (4 D)`, independent of uniform `α ∈ (-1, 1)`. -/
def diskExitMFPT (D R₀ r : ℝ) : ℝ := (R₀ ^ 2 - r ^ 2) / (4 * D)

theorem diskExitMFPT_def (D R₀ r : ℝ) : diskExitMFPT D R₀ r = (R₀ ^ 2 - r ^ 2) / (4 * D) := rfl

@[simp, grind =] theorem diskExitMFPT_apply (D R₀ r : ℝ) :
    diskExitMFPT D R₀ r = (R₀ ^ 2 - r ^ 2) / (4 * D) := rfl

/-- Absorbing boundary condition at `r = R₀`: `diskExitMFPT D R₀ R₀ = 0`. -/
@[grind =] theorem diskExitMFPT_boundary (D R₀ : ℝ) : diskExitMFPT D R₀ R₀ = 0 := by simp

/-- First derivative of `diskExitMFPT D R₀` is `-r / (2 D)`. -/
theorem hasDerivAt_diskExitMFPT (D R₀ r : ℝ) :
    HasDerivAt (diskExitMFPT D R₀) (-(r / (2 * D))) r := by
  have hfn : diskExitMFPT D R₀ = fun t ↦ (R₀ ^ 2 - t ^ 2) / (4 * D) := rfl
  rw [hfn]; convert ((hasDerivAt_pow 2 r).const_sub (R₀ ^ 2)).div_const (4 * D) using 1; ring

/-- Vanishing of the first derivative at `0`: `deriv (diskExitMFPT D R₀) 0 = 0`. -/
@[simp, grind =] theorem deriv_diskExitMFPT_zero (D R₀ : ℝ) :
    deriv (diskExitMFPT D R₀) 0 = 0 := by simpa using (hasDerivAt_diskExitMFPT D R₀ 0).deriv

/-- Exact second derivative of `diskExitMFPT D R₀`: `T''(r) = -1 / (2 D)`. -/
@[simp, grind =] theorem iteratedDeriv_two_diskExitMFPT (D R₀ r : ℝ) :
    iteratedDeriv 2 (diskExitMFPT D R₀) r = -(1 / (2 * D)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (diskExitMFPT D R₀) = fun t ↦ -(t / (2 * D)) from funext fun t ↦
      (hasDerivAt_diskExitMFPT D R₀ t).deriv]
  exact (by simpa using ((hasDerivAt_id r).div_const (2 * D)).fun_neg :
    HasDerivAt (fun t : ℝ ↦ -(t / (2 * D))) (-(1 / (2 * D))) r).deriv

/-- `diskExitMFPT D R₀` solves the radial MFPT ODE on `(0, ∞)` for any `α : ℝ → ℝ` and `D ≠ 0`. -/
theorem isRadialMFPTSolOn_diskExitMFPT (α : ℝ → ℝ) {D : ℝ} (hD : D ≠ 0) (R₀ : ℝ) :
    IsRadialMFPTSolOn α D (Ioi 0) (diskExitMFPT D R₀) := by
  have hp := isRadialMFPTSolOn_neg_sq_div α hD
  refine ⟨fun r _ ↦ (contDiffAt_const.sub (contDiffAt_id.pow 2)).div_const (4 * D), fun r hr ↦ ?_⟩
  have heq : diskExitMFPT D R₀ = (fun t ↦ -(t ^ 2 / (4 * D))) + fun _ ↦ R₀ ^ 2 / (4 * D) := by
    ext t; simp only [diskExitMFPT_def, Pi.add_apply]; ring
  rw [heq, radialMFPTOp_add α (mem_Ioi.mp hr).ne' (hp.1 r hr) contDiffAt_const,
    radialMFPTOp_const, add_zero, hp.2 r hr]

/-- **Full 2D PDE validity including `x = 0`**: `x ↦ diskExitMFPT (σ² / (2 μ)) R₀ ‖x‖` is `C²`
on all of `ℝ²` and satisfies `𝔻(x) : ∇ ⊗ ∇ T(x) = -1` for every `x` (including `x = 0`) and
every anisotropy field `α`. -/
theorem isAnisotropicMFPTSolOn_diskExitMFPT {σ μ : ℝ} (hσ : σ ≠ 0) (hμ : μ ≠ 0) (R₀ : ℝ)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ α) univ
      (fun x ↦ diskExitMFPT (σ ^ 2 / (2 * μ)) R₀ ‖x‖) := by
  let D : ℝ := σ ^ 2 / (2 * μ)
  have hD : D ≠ 0 := div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero hμ)
  let T : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ diskExitMFPT D R₀ ‖x‖
  have hTC2 : ContDiff ℝ 2 T := (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const (4 * D)
  refine ⟨fun x _ ↦ hTC2.contDiffAt, fun x _ ↦ ?_⟩
  have h1 : ∀ y : EuclideanSpace ℝ (Fin 2), T y = R₀ ^ 2 / (4 * D) - (4 * D)⁻¹ * ‖y‖ ^ 2 :=
    fun y ↦ by dsimp only [T, diskExitMFPT_def]; ring
  have hfst : fderiv ℝ T = fun y ↦ -(2 * (4 * D)⁻¹) • innerSL ℝ y := by
    ext y v
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ R₀ ^ 2 / (4 * D) -
        (4 * D)⁻¹ * ‖z‖ ^ 2) (-(2 * (4 * D)⁻¹) • innerSL ℝ y) y := by
      convert (hasFDerivAt_const (R₀ ^ 2 / (4 * D)) y).sub
        ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (4 * D)⁻¹) using 1
      ext w; simp; ring
    rw [(hd.congr_of_eventuallyEq (Eventually.of_forall h1)).fderiv]
  have hsnd : fderiv ℝ (fderiv ℝ T) x = -(2 * (4 * D)⁻¹) • (innerSL ℝ :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    rw [hfst]
    exact ((innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.const_smul (-(2 * (4 * D)⁻¹))).fderiv
  have hdiag : ∀ i : Fin 2,
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i 1) = 1 := fun i ↦ by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp
  have hlap : Δ T x = -(1 / D) := by
    rw [← trace_hessianMatrix_eq_laplacian, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, hessianMatrix_apply, hsnd, smul_apply, smul_eq_mul, hdiag]
    field_simp [hD]; ring
  by_cases hx : x = 0
  · subst hx; rw [anisotropicMFPTOp_polarDiffTensor_zero, hlap]; dsimp only [D]; field_simp [hσ, hμ]
  · have hu : ContDiffAt ℝ 2 (diskExitMFPT D R₀) ‖x‖ :=
      (contDiffAt_const.sub (contDiffAt_id.pow 2)).div_const (4 * D)
    have hrad : fderiv ℝ (fderiv ℝ T) x (radialUnit x) (radialUnit x) = -(1 / (2 * D)) := by
      have h := fderiv_fderiv_comp_norm_of_ne_zero hx hu (radialUnit x) (radialUnit x)
      rw [real_inner_self_eq_norm_sq, norm_radialUnit hx, one_pow,
        iteratedDeriv_two_diskExitMFPT] at h
      simpa [T] using h
    rw [anisotropicMFPTOp_polarDiffTensor_ne_zero σ μ α T hx, hlap, hrad]
    dsimp only [D]; field_simp [hσ, hμ]; ring

private lemma eq_zero_of_tendsto_abs_add_mul {u f g : ℝ → ℝ} {a c b : ℝ}
    (hu : Tendsto (fun r ↦ |u r|) (𝓝[>] 0) (𝓝 a))
    (hf : Tendsto (fun r ↦ |f r|) (𝓝[>] 0) (𝓝 c))
    (hg : Tendsto (fun r ↦ |g r|) (𝓝[>] 0) atTop)
    (heq : ∀ᶠ r in 𝓝[>] 0, u r = f r + b * g r) : b = 0 := by
  by_contra hb
  have hU : Tendsto (fun r ↦ |u r|) (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]; intro M
    have hfM : ∀ᶠ r in 𝓝[>] 0, |f r| ≤ c + 1 := hf.eventually (ge_mem_nhds (by linarith))
    have hgM : ∀ᶠ r in 𝓝[>] 0, M + c + 1 ≤ |b| * |g r| :=
      (hg.const_mul_atTop (abs_pos.mpr hb)).eventually_ge_atTop (M + c + 1)
    filter_upwards [heq, hfM, hgM] with r hr hfr hgr
    rw [hr]
    have htri := abs_sub_abs_le_abs_sub (b * g r) (-f r)
    rw [abs_neg, sub_neg_eq_add, add_comm (b * g r) (f r), abs_mul] at htri
    linarith
  exact not_tendsto_nhds_of_tendsto_atTop hU a hu

private lemma tendsto_abs_rpow_neg_nhdsGT_zero {p : ℝ} (hp : p < 0) :
    Tendsto (fun r : ℝ ↦ |r ^ p|) (𝓝[>] 0) atTop :=
  tendsto_abs_atTop_atTop.comp (tendsto_rpow_neg_nhdsGT_zero hp)

private lemma tendsto_nhdsGT_const_sub_sq {D H₁ : ℝ} :
    Tendsto (fun r : ℝ ↦ |-(r ^ 2 / (4 * D)) + H₁|) (𝓝[>] 0) (𝓝 |H₁|) := by
  have hc : Continuous fun r : ℝ ↦ |-(r ^ 2 / (4 * D)) + H₁| := by fun_prop
  convert (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds using 2; simp

private lemma tendsto_nhdsGT_linear {D : ℝ} :
    Tendsto (fun r : ℝ ↦ |-(r / (2 * D))|) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun r : ℝ ↦ |-(r / (2 * D))| := by fun_prop
  convert (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds using 2; simp

private lemma eq_diskExitMFPT_of_coeff_zero {D R₀ H₁ : ℝ} (hR₀ : 0 < R₀) {u : ℝ → ℝ}
    (hu : ∀ r ∈ Ioo 0 R₀, u r = -(r ^ 2 / (4 * D)) + H₁)
    (hR : Tendsto u (𝓝[<] R₀) (𝓝 0)) :
    ∀ r ∈ Ioo 0 R₀, u r = diskExitMFPT D R₀ r := by
  have hc : Continuous fun r : ℝ ↦ -(r ^ 2 / (4 * D)) + H₁ := by fun_prop
  have hev : (fun r : ℝ ↦ -(r ^ 2 / (4 * D)) + H₁) =ᶠ[𝓝[<] R₀] u := by
    filter_upwards [Ioo_mem_nhdsLT hR₀] with r hr; exact (hu r hr).symm
  have hH₁ : -(R₀ ^ 2 / (4 * D)) + H₁ = 0 :=
    tendsto_nhds_unique ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev) hR
  intro r hr
  rw [hu r hr, diskExitMFPT_def, show H₁ = R₀ ^ 2 / (4 * D) by linarith]; ring

/-- **Uniqueness on the disk (1D radial, `T'(0⁺) = 0` and `T(R₀) = 0`)**: for `α ∈ (-1, 1)`,
`D ≠ 0`, `R₀ > 0`, the unique solution of `radialMFPTOp` on `(0, R₀)` continuous on `[0, R₀]`
with `HasDerivWithinAt u 0 (Ici 0) 0` and `u R₀ = 0` is `diskExitMFPT D R₀`. -/
theorem eq_diskExitMFPT_of_hasDerivWithinAt_zero {α D R₀ : ℝ} (hα : α ∈ Ioo (-1) 1)
    (hD : D ≠ 0) (hR₀ : 0 < R₀) {u : ℝ → ℝ}
    (hsol : IsRadialMFPTSolOn (fun _ ↦ α) D (Ioo 0 R₀) u)
    (hcont : ContinuousOn u (Icc 0 R₀))
    (hd0 : HasDerivWithinAt u 0 (Ici 0) 0) (hR : u R₀ = 0) :
    ∀ r ∈ Icc 0 R₀, u r = diskExitMFPT D R₀ r := by
  have hα1 : 1 + α ≠ 0 := by linarith [hα.1]
  have hRlim : Tendsto u (𝓝[<] R₀) (𝓝 0) := by
    rw [← hR, ← nhdsWithin_Ioo_eq_nhdsLT hR₀]
    exact (hcont.continuousWithinAt ⟨hR₀.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have h0_nhds : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hR₀]
    exact (hcont.continuousWithinAt ⟨le_rfl, hR₀.le⟩).tendsto.mono_left
      (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hIoo : ∀ r ∈ Ioo 0 R₀, u r = diskExitMFPT D R₀ r := by
    by_cases hα0 : α = 0
    · subst hα0
      obtain ⟨H₁, H₂, hu⟩ := (isRadialMFPTSolOn_isotropic_iff isOpen_Ioo ordConnected_Ioo
        (fun _ h ↦ h.1) ⟨R₀ / 2, by constructor <;> linarith⟩ hD u).mp hsol
      have hH₂ : H₂ = 0 := eq_zero_of_tendsto_abs_add_mul h0_nhds.abs tendsto_nhdsGT_const_sub_sq
        (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
        (by filter_upwards [Ioo_mem_nhdsGT hR₀] with r hr; exact hu r hr)
      exact eq_diskExitMFPT_of_coeff_zero hR₀ (fun r hr ↦ by simpa [hH₂] using hu r hr) hRlim
    · obtain ⟨H₁, H₂, hu⟩ := (isRadialMFPTSolOn_uniform_iff isOpen_Ioo ordConnected_Ioo
        (fun _ h ↦ h.1) ⟨R₀ / 2, by constructor <;> linarith⟩ hα1 hα0 hD u).mp hsol
      let β : ℝ := 2 * α / (1 + α)
      have hα1pos : 0 < 1 + α := by linarith [hα.1]
      have hH₂ : H₂ = 0 := by
        rcases lt_or_gt_of_ne hα0 with hneg | hpos
        · exact eq_zero_of_tendsto_abs_add_mul (b := H₂) (g := fun r ↦ r ^ β) h0_nhds.abs
            tendsto_nhdsGT_const_sub_sq
            (tendsto_abs_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by linarith) hα1pos))
            (by filter_upwards [Ioo_mem_nhdsGT hR₀] with r hr; exact hu r hr)
        · have hβpos : 0 < β := div_pos (by linarith) hα1pos
          have hβ1 : β - 1 < 0 := by
            dsimp only [β]; rw [sub_neg, div_lt_one hα1pos]; linarith [hα.2]
          have ht0 : Tendsto u (𝓝[>] 0) (𝓝 H₁) := by
            have hrp : Tendsto (fun r : ℝ ↦ r ^ β) (𝓝[>] 0) (𝓝 0) :=
              ((Real.continuousAt_rpow_const 0 β (Or.inr hβpos.le)).tendsto.mono_left
                nhdsWithin_le_nhds).trans (by simp [Real.zero_rpow hβpos.ne'])
            have hc : Continuous fun r : ℝ ↦ -(r ^ 2 / (4 * D)) + H₁ := by fun_prop
            have hlim : Tendsto (fun r ↦ -(r ^ 2 / (4 * D)) + H₁ + H₂ * r ^ β) (𝓝[>] 0)
                (𝓝 H₁) := by
              convert ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).add (hrp.const_mul H₂) using 2
              simp
            refine hlim.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hR₀] with r hr; exact (hu r hr).symm
          have hu0 : u 0 = H₁ := tendsto_nhds_unique h0_nhds ht0
          have hslope : Tendsto (fun r : ℝ ↦ |r⁻¹ * (u r - u 0)|) (𝓝[>] 0) (𝓝 0) := by
            have h := (hasDerivWithinAt_iff_tendsto_slope.mp hd0).abs
            rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm],
              abs_zero] at h
            refine h.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with r _
            simp [slope_def_field, div_eq_inv_mul]
          have hlin : Tendsto (fun r : ℝ ↦ |-(r / (4 * D))|) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous fun r : ℝ ↦ |-(r / (4 * D))| := by fun_prop
            convert (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds using 2; simp
          exact eq_zero_of_tendsto_abs_add_mul (b := H₂) (g := fun r ↦ r ^ (β - 1)) hslope hlin
            (tendsto_abs_rpow_neg_nhdsGT_zero hβ1) (by
              filter_upwards [Ioo_mem_nhdsGT hR₀] with r hr
              have hr0 := hr.1
              have hpow : r⁻¹ * r ^ β = r ^ (β - 1) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add hr0, neg_add_eq_sub]
              calc r⁻¹ * (u r - u 0) = r⁻¹ * (-(r ^ 2 / (4 * D)) + H₁ + H₂ * r ^ β - H₁) := by
                    rw [hu r hr, hu0]
                _ = -(r⁻¹ * r ^ 2 / (4 * D)) + H₂ * (r⁻¹ * r ^ β) := by ring
                _ = -(r / (4 * D)) + H₂ * r ^ (β - 1) := by
                    rw [hpow, sq, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul])
      exact eq_diskExitMFPT_of_coeff_zero hR₀ (fun r hr ↦ by simpa [hH₂] using hu r hr) hRlim
  intro r hr
  rcases hr.1.eq_or_lt with rfl | hr0
  · have hc : Continuous fun r : ℝ ↦ (R₀ ^ 2 - r ^ 2) / (4 * D) := by fun_prop
    have hdlim : Tendsto (diskExitMFPT D R₀) (𝓝[>] 0) (𝓝 (diskExitMFPT D R₀ 0)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h0_nhds (hdlim.congr'
      (by filter_upwards [Ioo_mem_nhdsGT hR₀] with s hs; exact (hIoo s hs).symm))
  · rcases hr.2.eq_or_lt with rfl | hrR
    · simp [hR]
    · exact hIoo r ⟨hr0, hrR⟩

/-- **Uniqueness on `(0, R₀)` (interior-limit form)** for `α ∈ (-1, 1)`. -/
theorem eq_diskExitMFPT_of_tendsto_deriv_zero {α D R₀ : ℝ} (hα : α ∈ Ioo (-1) 1)
    (hD : D ≠ 0) (hR₀ : 0 < R₀) {u : ℝ → ℝ}
    (hsol : IsRadialMFPTSolOn (fun _ ↦ α) D (Ioo 0 R₀) u)
    (hd0 : Tendsto (deriv u) (𝓝[>] 0) (𝓝 0)) (hR : Tendsto u (𝓝[<] R₀) (𝓝 0)) :
    ∀ r ∈ Ioo 0 R₀, u r = diskExitMFPT D R₀ r := by
  have hα1 : 1 + α ≠ 0 := by linarith [hα.1]
  have hd0abs : Tendsto (fun r ↦ |deriv u r|) (𝓝[>] 0) (𝓝 0) := by simpa using hd0.abs
  by_cases hα0 : α = 0
  · subst hα0
    obtain ⟨H₁, H₂, hu⟩ := (isRadialMFPTSolOn_isotropic_iff isOpen_Ioo ordConnected_Ioo
      (fun _ h ↦ h.1) ⟨R₀ / 2, by constructor <;> linarith⟩ hD u).mp hsol
    have hev : deriv u =ᶠ[𝓝[>] 0] fun r ↦ -(r / (2 * D)) + H₂ * r⁻¹ := by
      filter_upwards [Ioo_mem_nhdsGT hR₀] with r hr
      have hnh : (fun t ↦ -(t ^ 2 / (4 * D)) + H₁ + H₂ * Real.log t) =ᶠ[𝓝 r] u := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht; exact (hu t ht).symm
      have hd := (((hasDerivAt_pow 2 r).div_const (4 * D)).fun_neg.add_const H₁).add
        ((Real.hasDerivAt_log hr.1.ne').const_mul H₂)
      rw [← hnh.deriv_eq]; convert hd.deriv using 1; ring
    have hH₂ : H₂ = 0 := eq_zero_of_tendsto_abs_add_mul hd0abs tendsto_nhdsGT_linear
      (by simpa [Real.rpow_neg_one] using tendsto_abs_rpow_neg_nhdsGT_zero (p := -1) (by norm_num))
      hev
    exact eq_diskExitMFPT_of_coeff_zero hR₀ (fun r hr ↦ by simpa [hH₂] using hu r hr) hR
  · obtain ⟨H₁, H₂, hu⟩ := (isRadialMFPTSolOn_uniform_iff isOpen_Ioo ordConnected_Ioo
      (fun _ h ↦ h.1) ⟨R₀ / 2, by constructor <;> linarith⟩ hα1 hα0 hD u).mp hsol
    let β : ℝ := 2 * α / (1 + α)
    have hα1pos : 0 < 1 + α := by linarith [hα.1]
    have hβ0 : β ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hα0) hα1
    have hβ1 : β - 1 < 0 := by dsimp only [β]; rw [sub_neg, div_lt_one hα1pos]; linarith [hα.2]
    have hev : deriv u =ᶠ[𝓝[>] 0] fun r ↦ -(r / (2 * D)) + (H₂ * β) * r ^ (β - 1) := by
      filter_upwards [Ioo_mem_nhdsGT hR₀] with r hr
      have hnh : (fun t ↦ -(t ^ 2 / (4 * D)) + H₁ + H₂ * t ^ β) =ᶠ[𝓝 r] u := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht; exact (hu t ht).symm
      have hd := (((hasDerivAt_pow 2 r).div_const (4 * D)).fun_neg.add_const H₁).add
        ((Real.hasDerivAt_rpow_const (Or.inl hr.1.ne') (p := β)).const_mul H₂)
      rw [← hnh.deriv_eq]; convert hd.deriv using 1; ring
    have hH₂β : H₂ * β = 0 := eq_zero_of_tendsto_abs_add_mul hd0abs tendsto_nhdsGT_linear
      (tendsto_abs_rpow_neg_nhdsGT_zero hβ1) hev
    exact eq_diskExitMFPT_of_coeff_zero hR₀ (fun r hr ↦ by
      simpa [(mul_eq_zero.mp hH₂β).resolve_right hβ0] using hu r hr) hR

/-- **Uniqueness on the 2D disk**: if `x ↦ u ‖x‖` solves the anisotropic MFPT PDE
`𝔻(x) : ∇² T(x) = -1` on `ball 0 R₀` (including `x = 0`) for `α ∈ (-1, 1)`, is continuous on
`closedBall 0 R₀`, and vanishes on `sphere 0 R₀`, then `u ‖x‖ = diskExitMFPT D R₀ ‖x‖` on
`closedBall 0 R₀`. -/
theorem eq_diskExitMFPT_of_isAnisotropicMFPTSolOn {σ μ α R₀ : ℝ} (hσ : σ ≠ 0) (hμ : μ ≠ 0)
    (hα : α ∈ Ioo (-1) 1) (hR₀ : 0 < R₀) {u : ℝ → ℝ}
    (hsol : IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ α))
      (ball 0 R₀) (fun x ↦ u ‖x‖))
    (hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ u ‖x‖) (closedBall 0 R₀))
    (hbdy : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) R₀, u ‖x‖ = 0) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀,
      u ‖x‖ = diskExitMFPT (σ ^ 2 / (2 * μ)) R₀ ‖x‖ := by
  let D : ℝ := σ ^ 2 / (2 * μ)
  have hD : D ≠ 0 := div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero hμ)
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ Ioo 0 R₀} ⊆ ball 0 R₀ := fun _ hx ↦
    mem_ball_zero_iff.mpr hx.2
  have hrad_sol := (isAnisotropicMFPTSolOn_polarDiffTensor_iff_isRadialMFPTSolOn hσ hμ (fun _ ↦ α)
    (J := Ioo 0 R₀) (fun _ h ↦ h.1) u).mp (hsol.mono hsub)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ r • !₂[1, 0]
  have hγnorm : ∀ r : ℝ, ‖γ r‖ = |r| := fun r ↦ by
    dsimp only [γ]; rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.norm_eq]; simp
  have hγdiff : Differentiable ℝ γ :=
    differentiable_id.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
  have hu_cont : ContinuousOn u (Icc 0 R₀) := by
    have hcomp : ContinuousOn (fun r ↦ u ‖γ r‖) (Icc 0 R₀) :=
      hcont.comp hγdiff.continuous.continuousOn fun r hr ↦ by
        rw [mem_closedBall_zero_iff, hγnorm r, abs_of_nonneg hr.1]; exact hr.2
    exact hcomp.congr fun r hr ↦ by dsimp only; rw [hγnorm r, abs_of_nonneg hr.1]
  have huR₀ : u R₀ = 0 := by
    have hnormR₀ : ‖γ R₀‖ = R₀ := by rw [hγnorm R₀, abs_of_nonneg hR₀.le]
    simpa [hnormR₀] using hbdy (γ R₀) (mem_sphere_zero_iff_norm.mpr hnormR₀)
  have hdiff0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ u ‖x‖) (γ 0) := by
    simpa [γ] using (hsol.1 0 (mem_ball_self hR₀)).differentiableAt (by norm_num)
  have hφ : DifferentiableAt ℝ (fun r ↦ u ‖γ r‖) 0 := hdiff0.comp 0 (hγdiff 0)
  have heven : ∀ r : ℝ, u ‖γ (-r)‖ = u ‖γ r‖ := fun r ↦ by rw [hγnorm, hγnorm, abs_neg]
  have hderiv0 : deriv (fun r ↦ u ‖γ r‖) 0 = 0 := by
    have hφ0 : HasDerivAt (fun r ↦ u ‖γ r‖) (deriv (fun r ↦ u ‖γ r‖) 0) (-0 : ℝ) := by
      simpa only [neg_zero] using hφ.hasDerivAt
    have hd := hφ0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hd' : HasDerivAt (fun r ↦ u ‖γ r‖) (-deriv (fun r ↦ u ‖γ r‖) 0) 0 := by
      convert hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ (heven r).symm) using 1
      simp
    linarith [hφ.hasDerivAt.unique hd']
  have hd_ici : HasDerivWithinAt u 0 (Ici 0) 0 := by
    refine ((hderiv0 ▸ hφ.hasDerivAt).hasDerivWithinAt).congr (fun r hr ↦ ?_) (by simp [γ])
    rw [hγnorm r, abs_of_nonneg hr]
  intro x hx
  exact eq_diskExitMFPT_of_hasDerivWithinAt_zero hα hD hR₀ hrad_sol hu_cont hd_ici huR₀
    ‖x‖ ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩

/-! ### 5. Precision, `[Nontrivial]`, and Sharpness Witnesses -/
/-- **Precision witness**: for `D ≠ 0`, `diskExitMFPT D R₀` satisfies `T'(0) = 0` while
`T''(0) = -1 / (2 D) ≠ 0`. -/
theorem diskExitMFPT_iteratedDeriv_two_zero_ne_zero {D : ℝ} (hD : D ≠ 0) (R₀ : ℝ) :
    deriv (diskExitMFPT D R₀) 0 = 0 ∧ iteratedDeriv 2 (diskExitMFPT D R₀) 0 ≠ 0 := by
  refine ⟨deriv_diskExitMFPT_zero D R₀, ?_⟩
  rw [iteratedDeriv_two_diskExitMFPT]
  exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hD))

/-- **Positive `[Nontrivial]` witness** on `EuclideanSpace ℝ (Fin 2)` (`σ = 1, μ = 1/2, R₀ = 1,
k = 1`, radial and circular). -/
theorem exists_isAnisotropicMFPTSolOn_polarDiffTensor_witness :
    ∃ (σ μ R₀ k : ℝ), σ = 1 ∧ μ = 1 / 2 ∧ R₀ = 1 ∧ k = 1 ∧
      (∀ b : Bool, polarAnisotropy b k ∈ Ioo (-1) 1) ∧
      polarAnisotropy true k > 0 ∧ polarAnisotropy false k < 0 ∧
      (∀ b : Bool, ∀ x v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
        0 < v.ofLp ⬝ᵥ
          ((polarDiffTensor σ μ (fun _ ↦ polarAnisotropy b k) x).mulVec v.ofLp)) ∧
      (∀ b : Bool, IsAnisotropicMFPTSolOn
        (polarDiffTensor σ μ (fun _ ↦ polarAnisotropy b k)) univ
        (fun x ↦ diskExitMFPT (σ ^ 2 / (2 * μ)) R₀ ‖x‖)) ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        diskExitMFPT (σ ^ 2 / (2 * μ)) R₀ ‖x‖ = 0) ∧
      diskExitMFPT (σ ^ 2 / (2 * μ)) R₀ 0 ≠ 0 ∧
      iteratedDeriv 2 (diskExitMFPT (σ ^ 2 / (2 * μ)) R₀) 0 ≠ 0 := by
  refine ⟨1, 1 / 2, 1, 1, rfl, rfl, rfl, rfl,
    fun _ ↦ polarAnisotropy_mem_Ioo zero_le_one,
    by simpa using besselAnisotropy_pos zero_lt_one,
    by simpa using neg_lt_zero.mpr (besselAnisotropy_pos zero_lt_one),
    fun _ x v hv ↦ polarDiffTensor_posDef one_ne_zero (by norm_num)
      (polarAnisotropy_mem_Ioo zero_le_one) v hv,
    fun _ ↦ isAnisotropicMFPTSolOn_diskExitMFPT one_ne_zero (by norm_num) 1 _,
    fun x hx ↦ by rw [mem_sphere_zero_iff_norm.mp hx, diskExitMFPT_boundary],
    by norm_num [diskExitMFPT_def],
    (diskExitMFPT_iteratedDeriv_two_zero_ne_zero (D := 1 ^ 2 / (2 * (1 / 2)))
      (by norm_num) 1).2⟩

/-- **Sharpness witnesses for `T'(0⁺) = 0`**: dropping the origin condition breaks uniqueness at
`α = 0` (`log r` mode) and at `α = 1 / 2 ∈ (0, 1)` (`r^(2/3) - 1` mode, even though continuous on
`[0, 1]`). -/
theorem exists_not_eq_diskExitMFPT_of_drop_origin_cond :
    (∃ u : ℝ → ℝ, IsRadialMFPTSolOn (fun _ ↦ 0) 1 (Ioo 0 1) u ∧ u 1 = 0 ∧
      u (1 / 2) ≠ diskExitMFPT 1 1 (1 / 2)) ∧
    (∃ u : ℝ → ℝ, IsRadialMFPTSolOn (fun _ ↦ 1 / 2) 1 (Ioo 0 1) u ∧ ContinuousOn u (Icc 0 1) ∧
      u 1 = 0 ∧ u (1 / 8) ≠ diskExitMFPT 1 1 (1 / 8)) := by
  constructor
  · let u₀ : ℝ → ℝ := fun r ↦ diskExitMFPT 1 1 r + Real.log r
    refine ⟨u₀, (isRadialMFPTSolOn_isotropic_iff isOpen_Ioo ordConnected_Ioo (fun _ h ↦ h.1)
        ⟨1 / 2, by norm_num⟩ one_ne_zero u₀).mpr ⟨1 ^ 2 / (4 * 1), 1, fun r _ ↦ ?_⟩,
      by simp [u₀], by simp only [u₀, ne_eq, add_eq_left]; exact
        (Real.log_neg (by norm_num) (by norm_num)).ne⟩
    dsimp only [u₀, diskExitMFPT_def]; ring
  · let u₁ : ℝ → ℝ := fun r ↦ diskExitMFPT 1 1 r + (r ^ (2 / 3 : ℝ) - 1)
    have hc : Continuous (fun r : ℝ ↦ (1 ^ 2 - r ^ 2) / (4 * 1)) := by fun_prop
    have hlt : (1 / 8 : ℝ) ^ (2 / 3 : ℝ) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    refine ⟨u₁, (isRadialMFPTSolOn_uniform_iff isOpen_Ioo ordConnected_Ioo (fun _ h ↦ h.1)
        ⟨1 / 2, by norm_num⟩ (by norm_num) (by norm_num) one_ne_zero u₁).mpr
        ⟨1 ^ 2 / (4 * 1) - 1, 1, fun r _ ↦ ?_⟩,
      hc.continuousOn.add ((ContinuousOn.rpow_const continuousOn_id
        fun _ _ ↦ Or.inr (by norm_num)).sub continuousOn_const),
      by simp [u₁], by simp only [u₁, ne_eq, add_eq_left, sub_eq_zero]; exact hlt.ne⟩
    dsimp only [u₁, diskExitMFPT_def]; norm_num; ring
end DiskExit
end Papers.arxiv_2404_00400
