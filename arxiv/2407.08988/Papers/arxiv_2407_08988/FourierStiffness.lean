module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongbin Chen, Changtao Sheng, and Li-Lian Wang,
"FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One Dimension",
arXiv:2407.08988 (v1), https://arxiv.org/abs/2407.08988. Original paper copyright (c) 2024 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2407_08988/README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Papers.arxiv_2407_08988.MeshRatios
public import Papers.arxiv_2407_08988.NonlocalOperator

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fourier Representation of the Nonuniform Nonlocal FEM Stiffness Matrix (`arXiv:2407.08988v1`)

Semi-analytic Fourier representation of the 1D nonlocal FEM stiffness matrix on nonuniform meshes
from Section 2 (`\label{Non-uniformP}`–`\label{abasis}`) of Chen, Sheng, and Wang
(`arXiv:2407.08988v1`).

## Main declarations

1. **Stencils & Kernel**:
   `hatStencilNode`, `nodeDist`, `secondDiffStencil`, `sum_secondDiffStencil_eq_zero`,
   `sum_secondDiffStencil_mul_node_eq_zero`, `cubicStencilKernel`, `nodeDistMatrix`,
   `nonuniformIEntry`, `fourierStiffnessMatrix`, `isSymm_fourierStiffnessMatrix`.
2. **Hat-Basis Fourier Transform**: `bochnerFourier_nonlocalInteriorHat`,
   `bochnerFourier_nonlocalInteriorHat_shift_diff`, `integrable_nonlocalInteriorHat_shift_diff`,
   `memLp_nonlocalInteriorHat_shift_diff`.
3. **Scalar Integrals**:
   `integrableOn_cos_sub_one_add_sq_div_pow_four`, `integral_cos_sub_one_add_sq_div_pow_four`,
   `integrableOn_cos_mul_sub_one_add_sq_div_pow_four`,
   `integral_cos_mul_sub_one_add_sq_div_pow_four`, `integral_nonuniform_fourier_kernel_eq`.
4. **Parseval, Fubini & Stiffness**:
   `integral_hat_shift_diff_mul`, `nonlocalStiffnessℝ_eq_fourierStiffnessMatrix`,
   `exists_fourierStiffness_eq_witness`.

## Source correspondence

`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`, Section 2, lines 245–378).

## Formalization Notes

None for `\label{HY2.2}`–`\label{abasis}`; `\label{AuvM}` identifies the
bounded-domain form with `nonlocalStiffnessℝ`, so `nonlocalStiffnessℝ_eq_fourierStiffnessMatrix`
equates `fourierStiffnessMatrix` directly to `nonlocalStiffnessℝ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix Filter
open scoped BigOperators Topology InnerProductSpace

namespace Papers.arxiv_2407_08988

/-! ### 1. Stencil, Distance Matrix, and Kernel Definitions -/

section StencilDefs

/-- Three-point support node index map `0 ↦ j - 1`, `1 ↦ j`, `2 ↦ j + 1` in `Fin (N + 2)`. -/
def hatStencilNode {N : ℕ} (j : Fin N) : Fin 3 → Fin (N + 2)
  | 0 => j.castSucc.castSucc
  | 1 => j.succ.castSucc
  | 2 => j.succ.succ

@[simp, grind =] theorem hatStencilNode_zero {N : ℕ} (j : Fin N) :
    hatStencilNode j 0 = j.castSucc.castSucc := rfl
@[simp, grind =] theorem hatStencilNode_one {N : ℕ} (j : Fin N) :
    hatStencilNode j 1 = j.succ.castSucc := rfl
@[simp, grind =] theorem hatStencilNode_two {N : ℕ} (j : Fin N) :
    hatStencilNode j 2 = j.succ.succ := rfl

/-- Pairwise absolute node distance `d_j^k = |y_j - y_k|`. -/
def nodeDist {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin (N + 2)) : ℝ := |y j - y k|

@[simp, grind =] theorem nodeDist_apply {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin (N + 2)) :
    nodeDist y j k = |y j - y k| := rfl

/-- Symmetry `nodeDist y j k = nodeDist y k j`. -/
theorem nodeDist_comm {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin (N + 2)) :
    nodeDist y j k = nodeDist y k j := abs_sub_comm _ _

/-- Second-difference slope jump stencil
`c_j = (1 / h_j, -(1 / h_j + 1 / h_{j+1}), 1 / h_{j+1})`. -/
def secondDiffStencil {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin N) : Fin 3 → ℝ
  | 0 => (meshStep y j.castSucc)⁻¹
  | 1 => -((meshStep y j.castSucc)⁻¹ + (meshStep y j.succ)⁻¹)
  | 2 => (meshStep y j.succ)⁻¹

@[simp, grind =] theorem secondDiffStencil_zero {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin N) :
    secondDiffStencil y j 0 = (meshStep y j.castSucc)⁻¹ := rfl
@[simp, grind =] theorem secondDiffStencil_one {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin N) :
    secondDiffStencil y j 1 = -((meshStep y j.castSucc)⁻¹ + (meshStep y j.succ)⁻¹) := rfl
@[simp, grind =] theorem secondDiffStencil_two {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin N) :
    secondDiffStencil y j 2 = (meshStep y j.succ)⁻¹ := rfl

/-- Zero-sum property `∑ r, c_j r = 0` of `secondDiffStencil`. -/
theorem sum_secondDiffStencil_eq_zero {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin N) :
    ∑ r : Fin 3, secondDiffStencil y j r = 0 := by
  rw [Fin.sum_univ_three]; simp

/-- Vanishing first moment `∑ r, c_j r * y (hatStencilNode j r) = 0` for `StrictMono y`. -/
theorem sum_secondDiffStencil_mul_node_eq_zero {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) : ∑ r : Fin 3, secondDiffStencil y j r * y (hatStencilNode j r) = 0 := by
  rw [Fin.sum_univ_three]; simp only [secondDiffStencil_zero, secondDiffStencil_one,
    secondDiffStencil_two, hatStencilNode_zero, hatStencilNode_one, hatStencilNode_two,
    meshStep_apply, Fin.succ_castSucc]
  have h1 : y j.succ.castSucc - y j.castSucc.castSucc ≠ 0 :=
    (sub_pos.mpr (hy (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ))).ne'
  have h2 : y j.succ.succ - y j.succ.castSucc ≠ 0 := (sub_pos.mpr (hy j.succ.castSucc_lt_succ)).ne'
  field_simp [h1, h2]; ring

/-- Cubic second-difference stencil kernel
`g(z; s) = -(1 / 12) * (|z + s|^3 - 2|z|^3 + |z - s|^3)`. -/
def cubicStencilKernel (z s : ℝ) : ℝ :=
  -(1 / 12 : ℝ) * (|z + s| ^ 3 - 2 * |z| ^ 3 + |z - s| ^ 3)

@[simp, grind =] theorem cubicStencilKernel_apply (z s : ℝ) :
    cubicStencilKernel z s = -(1 / 12 : ℝ) * (|z + s| ^ 3 - 2 * |z| ^ 3 + |z - s| ^ 3) := rfl

/-- Evenness in the first argument: `cubicStencilKernel (-z) s = cubicStencilKernel z s`. -/
theorem cubicStencilKernel_even_fst (z s : ℝ) :
    cubicStencilKernel (-z) s = cubicStencilKernel z s := by
  simp only [cubicStencilKernel_apply, abs_neg,
    show -z + s = -(z - s) by ring, show -z - s = -(z + s) by ring]; ring

/-- Evenness in the shift argument: `cubicStencilKernel z (-s) = cubicStencilKernel z s`. -/
theorem cubicStencilKernel_even_snd (z s : ℝ) :
    cubicStencilKernel z (-s) = cubicStencilKernel z s := by
  simp only [cubicStencilKernel_apply, ← sub_eq_add_neg, sub_neg_eq_add]; ring

/-- Vanishing at zero shift: `cubicStencilKernel z 0 = 0`. -/
theorem cubicStencilKernel_zero_snd (z : ℝ) : cubicStencilKernel z 0 = 0 := by
  simp only [cubicStencilKernel_apply, add_zero, sub_zero]; ring

/-- `3 × 3` pairwise node distance matrix `D_j^k`. -/
def nodeDistMatrix {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r p ↦ nodeDist y (hatStencilNode j r) (hatStencilNode k p)

@[simp, grind =] theorem nodeDistMatrix_apply {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N)
    (r p : Fin 3) :
    nodeDistMatrix y j k r p = nodeDist y (hatStencilNode j r) (hatStencilNode k p) := rfl

/-- Transpose symmetry `(nodeDistMatrix y j k)ᵀ = nodeDistMatrix y k j`. -/
theorem nodeDistMatrix_transpose {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N) :
    (nodeDistMatrix y j k)ᵀ = nodeDistMatrix y k j := by
  ext r p; exact nodeDist_comm y _ _

/-- Stencil integrand entry `I_{jk}(s) = c_j ⬝ᵥ (g(D_j^k; s) *ᵥ c_k)`. -/
def nonuniformIEntry {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N) (s : ℝ) : ℝ :=
  secondDiffStencil y j ⬝ᵥ (Matrix.of
    (fun r p ↦ cubicStencilKernel (nodeDistMatrix y j k r p) s) *ᵥ secondDiffStencil y k)

/-- Expanded double-sum formula for `nonuniformIEntry`. -/
theorem nonuniformIEntry_eq_sum {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N) (s : ℝ) :
    nonuniformIEntry y j k s = ∑ r : Fin 3, ∑ p : Fin 3, secondDiffStencil y j r *
      cubicStencilKernel (nodeDistMatrix y j k r p) s * secondDiffStencil y k p := by
  simp only [nonuniformIEntry, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Entry symmetry `nonuniformIEntry y j k s = nonuniformIEntry y k j s`. -/
theorem nonuniformIEntry_comm {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N) (s : ℝ) :
    nonuniformIEntry y j k s = nonuniformIEntry y k j s := by
  rw [nonuniformIEntry_eq_sum, nonuniformIEntry_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by
    rw [nodeDistMatrix_apply, nodeDistMatrix_apply, nodeDist_comm]; ring

/-- Parity `nonuniformIEntry y j k (-s) = nonuniformIEntry y j k s`. -/
theorem nonuniformIEntry_neg {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N) (s : ℝ) :
    nonuniformIEntry y j k (-s) = nonuniformIEntry y j k s := by
  simp only [nonuniformIEntry_eq_sum, cubicStencilKernel_even_snd]

/-- Vanishing at zero shift: `nonuniformIEntry y j k 0 = 0`. -/
@[simp] theorem nonuniformIEntry_zero {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N) :
    nonuniformIEntry y j k 0 = 0 := by
  simp only [nonuniformIEntry_eq_sum, cubicStencilKernel_zero_snd, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- Fourier semi-analytic nonlocal FEM stiffness matrix
`(S_δ)_{jk} = ∫_0^δ I_{jk}(s) ρ(s) ds`. -/
def fourierStiffnessMatrix {N : ℕ} (y : Fin (N + 2) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ ∫ s in (0 : ℝ)..δ, nonuniformIEntry y j k s * ρ s

@[simp, grind =] theorem fourierStiffnessMatrix_apply {N : ℕ} (y : Fin (N + 2) → ℝ) (δ : ℝ)
    (ρ : ℝ → ℝ) (j k : Fin N) :
    fourierStiffnessMatrix y δ ρ j k = ∫ s in (0 : ℝ)..δ, nonuniformIEntry y j k s * ρ s := rfl

/-- Symmetry of `fourierStiffnessMatrix y δ ρ`. -/
theorem isSymm_fourierStiffnessMatrix {N : ℕ} (y : Fin (N + 2) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) :
    (fourierStiffnessMatrix y δ ρ).IsSymm := by
  ext j k; exact intervalIntegral.integral_congr fun s _ ↦ by simp [nonuniformIEntry_comm]

end StencilDefs

/-! ### 2. Fourier Transform of the Hat Basis -/

section HatFourier

private lemma integral_linear_exp_cell (a b : ℝ) (m c w : ℂ) (hw : w ≠ 0) :
    (∫ x in a..b, (m * ((x : ℂ) - c)) * Complex.exp (w * (x : ℂ))) =
      ((m * ((b : ℂ) - c)) / w - m / w ^ 2) * Complex.exp (w * (b : ℂ)) -
      ((m * ((a : ℂ) - c)) / w - m / w ^ 2) * Complex.exp (w * (a : ℂ)) := by
  let F : ℝ → ℂ := fun t ↦ ((m * ((t : ℂ) - c)) / w - m / w ^ 2) * Complex.exp (w * (t : ℂ))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦ ?_)
    ((by fun_prop : Continuous fun t : ℝ ↦ (m * ((t : ℂ) - c)) *
      Complex.exp (w * (t : ℂ))).intervalIntegrable a b)
  have ho : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ (m * ((t : ℂ) - c)) / w - m / w ^ 2) (m / w) x := by
    convert (((ho.sub_const c).const_mul m).div_const w).sub_const (m / w ^ 2) using 1; simp
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (w * (t : ℂ)))
      (w * Complex.exp (w * (x : ℂ))) x := by convert (ho.const_mul w).cexp using 1; ring
  convert h1.mul h2 using 1; field_simp [hw]; ring

/-- Exact angular-frequency Bochner–Fourier transform of an interior hat basis function `φ_j`. -/
theorem bochnerFourier_nonlocalInteriorHat {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) {ξ : ℝ} (hξ : ξ ≠ 0) :
    MeasureTheory.bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y j x : ℂ)) ξ =
      -(1 / ((Real.sqrt (2 * Real.pi) : ℂ) * (ξ : ℂ) ^ 2)) *
        ∑ r : Fin 3, (secondDiffStencil y j r : ℂ) *
          Complex.exp (-((y (hatStencilNode j r) * ξ : ℝ) : ℂ) * Complex.I) := by
  let xL := y j.castSucc.castSucc; let xM := y j.succ.castSucc; let xR := y j.succ.succ
  let w : ℂ := -((ξ : ℂ) * Complex.I)
  have hw : w ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hξ) Complex.I_ne_zero)
  have hLM : xL < xM := hy (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)
  have hMR : xM < xR := hy j.succ.castSucc_lt_succ
  let f : ℝ → ℂ := fun x ↦ Complex.exp (w * (x : ℂ)) * (nonlocalInteriorHat y j x : ℂ)
  have hbf : (∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
      (nonlocalInteriorHat y j x : ℂ)) = ∫ x : ℝ, f x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [f, smul_eq_mul, w, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring)
  have hint_full : ∫ x : ℝ, f x = (∫ x in xL..xM, f x) + ∫ x in xM..xR, f x := by
    have hfc : Continuous f := (Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (continuous_nonlocalInteriorHat hy j))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc xL xR) fun x hx ↦ by
        simp only [f, nonlocalInteriorHat_eq_zero_of_notMem_Ioo hy j fun h ↦ hx ⟨h.1, h.2.le⟩,
          Complex.ofReal_zero, mul_zero], ← intervalIntegral.integral_of_le (hLM.trans hMR).le]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable xL xM) (hfc.intervalIntegrable xM xR)).symm
  have hI_L : ∫ x in xL..xM, f x =
      ∫ x in xL..xM, (((xM - xL : ℝ) : ℂ)⁻¹ * ((x : ℂ) - xL)) * Complex.exp (w * (x : ℂ)) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      dsimp only [f]
      rw [nonlocalInteriorHat_eq_left_of_mem_Icc hy j (Set.uIcc_of_le hLM.le ▸ hx)]; push_cast; ring
  have hI_R : ∫ x in xM..xR, f x =
      ∫ x in xM..xR, (-((xR - xM : ℝ) : ℂ)⁻¹ * ((x : ℂ) - xR)) * Complex.exp (w * (x : ℂ)) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      dsimp only [f]
      rw [nonlocalInteriorHat_eq_right_of_mem_Icc hy j (Set.uIcc_of_le hMR.le ▸ hx)]
      push_cast; ring
  have hsqrt : ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [neg_div, Real.rpow_neg Real.two_pi_pos.le, Real.sqrt_eq_rpow]
  have hexp : ∀ z : ℝ, Complex.exp (w * (z : ℂ)) =
      Complex.exp (-((z * ξ : ℝ) : ℂ) * Complex.I) := fun z ↦ by
    congr 1; simp only [w]; push_cast; ring
  rw [MeasureTheory.bochnerFourier_def, Module.finrank_self, Nat.cast_one]
  change ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • _ = _
  rw [hbf, hint_full, hI_L, hI_R, integral_linear_exp_cell xL xM _ (xL : ℂ) w hw,
    integral_linear_exp_cell xM xR _ (xR : ℂ) w hw, Complex.real_smul, Fin.sum_univ_three,
    hsqrt, Complex.ofReal_inv]
  simp only [secondDiffStencil_zero, secondDiffStencil_one, secondDiffStencil_two,
    hatStencilNode_zero, hatStencilNode_one, hatStencilNode_two, meshStep_apply, Fin.succ_castSucc]
  rw [← hexp xL, ← hexp xM, ← hexp xR]
  have hL_ne : (xM : ℂ) - xL ≠ 0 := by exact_mod_cast (sub_pos.mpr hLM).ne'
  have hR_ne : (xR : ℂ) - xM ≠ 0 := by exact_mod_cast (sub_pos.mpr hMR).ne'
  dsimp only [xL, xM, xR] at hL_ne hR_ne ⊢; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne',
    Complex.ofReal_ne_zero.mpr hξ, hw, hL_ne, hR_ne]
  rw [show w ^ 2 = -((ξ : ℂ) ^ 2) by simp only [w, neg_sq, mul_pow, Complex.I_sq]; ring]; ring

/-- Translation-difference formula for the Bochner–Fourier transform of `φ_j(· + s) - φ_j`. -/
theorem bochnerFourier_nonlocalInteriorHat_shift_diff {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (j : Fin N) (s ξ : ℝ) :
    MeasureTheory.bochnerFourier
        (fun x : ℝ ↦ (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x : ℂ)) ξ =
      (Complex.exp ((s * ξ : ℝ) * Complex.I) - 1) *
        MeasureTheory.bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y j x : ℂ)) ξ := by
  let φc : ℝ → ℂ := fun x ↦ (nonlocalInteriorHat y j x : ℂ)
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)
  have hφ_int : Integrable (fun x : ℝ ↦ E x • φc x) :=
    ((Complex.continuous_exp.comp (by fun_prop)).smul (Complex.continuous_ofReal.comp
      (continuous_nonlocalInteriorHat hy j))).integrable_of_hasCompactSupport
      ((hasCompactSupport_nonlocalInteriorHat hy j).comp_left Complex.ofReal_zero |>.smul_left)
  have hshift : (fun x : ℝ ↦ E x • φc (x + s)) =
      fun x : ℝ ↦ Complex.exp ((s * ξ : ℝ) * Complex.I) * (E (x + s) • φc (x + s)) := by
    ext x; simp only [E, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have htr : (∫ x : ℝ, E x • φc (x + s)) =
      Complex.exp ((s * ξ : ℝ) * Complex.I) * ∫ x : ℝ, E x • φc x := by
    rw [hshift, integral_const_mul]
    exact congrArg _ (integral_add_right_eq_self (fun x : ℝ ↦ E x • φc x) s)
  rw [MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def, Complex.real_smul,
    Complex.real_smul]; change _ * (∫ x : ℝ, E x • _) = _
  rw [show (∫ x : ℝ, E x • (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x : ℂ)) =
      (∫ x : ℝ, E x • φc (x + s)) - ∫ x : ℝ, E x • φc x from by
    simpa only [φc, Complex.ofReal_sub, smul_sub] using
      integral_sub (hshift ▸ ((hφ_int.comp_add_right s).const_mul _)) hφ_int, htr]; ring

private lemma hat_shift_diff_cont_supp {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) (s : ℝ) :
    Continuous (fun x : ℝ ↦ (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x : ℂ)) ∧
      HasCompactSupport (fun x : ℝ ↦
        (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x : ℂ)) := by
  have hc : Continuous (fun x : ℝ ↦ nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) :=
    ((continuous_nonlocalInteriorHat hy j).comp (continuous_id.add continuous_const)).sub
      (continuous_nonlocalInteriorHat hy j)
  have hs : HasCompactSupport
      (fun x : ℝ ↦ nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) :=
    ((hasCompactSupport_nonlocalInteriorHat hy j).comp_homeomorph
      (Homeomorph.addRight s)).sub (hasCompactSupport_nonlocalInteriorHat hy j)
  exact ⟨by simpa only [Function.comp_def, Complex.ofReal_sub] using
      Complex.continuous_ofReal.comp hc,
    by simpa only [Function.comp_def, Complex.ofReal_sub] using hs.comp_left Complex.ofReal_zero⟩

/-- `x ↦ (φ_j(x + s) - φ_j(x) : ℂ)` is integrable on `ℝ`. -/
theorem integrable_nonlocalInteriorHat_shift_diff {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (j : Fin N) (s : ℝ) :
    Integrable (fun x : ℝ ↦ (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x : ℂ)) :=
  (hat_shift_diff_cont_supp hy j s).1.integrable_of_hasCompactSupport (μ := volume)
    (hat_shift_diff_cont_supp hy j s).2

/-- `x ↦ (φ_j(x + s) - φ_j(x) : ℂ)` belongs to `L²(ℝ; ℂ)`. -/
theorem memLp_nonlocalInteriorHat_shift_diff {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (j : Fin N) (s : ℝ) :
    MemLp (fun x : ℝ ↦ (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x : ℂ)) 2 :=
  (hat_shift_diff_cont_supp hy j s).1.memLp_of_hasCompactSupport (μ := volume)
    (hat_shift_diff_cont_supp hy j s).2

end HatFourier

/-! ### 3. Scalar Improper Integral via `Real.sineIntegral` -/

section ScalarIntegral

private lemma cos_sub_one_add_sq_nonneg (u : ℝ) : 0 ≤ Real.cos u - 1 + u ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := u)]

private lemma cos_sub_one_add_sq_le {u : ℝ} (hu : 0 ≤ u) :
    Real.cos u - 1 + u ^ 2 / 2 ≤ u ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 4 / 24 - (Real.cos t - 1 + t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ deriv f t := fun t ht ↦ by
    have hd := ((hasDerivAt_pow 4 t).div_const 24).sub
      (((Real.hasDerivAt_cos t).sub_const 1).add ((hasDerivAt_pow 2 t).div_const 2))
    rw [(by convert hd using 1; ring : HasDerivAt f (t ^ 3 / 6 - (t - Real.sin t)) t).deriv]
    linarith [Real.sin_ge_sub_cube (Set.mem_Ici.mp ht)]
  have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    (fun t ht ↦ hderiv t (interior_subset ht)) (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f] at h0; norm_num at h0; linarith

private lemma tendsto_div_atTop_zero (c a : ℝ) {n d : ℝ → ℝ}
    (hn0 : ∀ u : ℝ, a < u → 0 ≤ n u) (hd0 : ∀ u : ℝ, a < u → 0 < d u)
    (hle : ∀ u : ℝ, a < u → n u * u ≤ c * d u) : Tendsto (fun u ↦ n u / d u) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_inv_atTop_zero.const_mul c)
    ((eventually_gt_atTop (max a 0)).mono fun u hu ↦ div_nonneg
      (hn0 u ((le_max_left a 0).trans_lt hu)) (hd0 u ((le_max_left a 0).trans_lt hu)).le)
    ((eventually_gt_atTop (max a 0)).mono fun u hu ↦ by
      have hua := (le_max_left a 0).trans_lt hu; have hu0 := (le_max_right a 0).trans_lt hu
      rw [div_le_iff₀ (hd0 u hua)]
      calc n u = (n u * u) * u⁻¹ := by field_simp [hu0.ne']
        _ ≤ (c * d u) * u⁻¹ := mul_le_mul_of_nonneg_right (hle u hua) (inv_nonneg.mpr hu0.le)
        _ = c * u⁻¹ * d u := by ring)

private lemma tendsto_nhdsGT_zero (c : ℝ) {f : ℝ → ℝ}
    (h0 : ∀ u : ℝ, 0 < u → 0 ≤ f u) (hle : ∀ u : ℝ, 0 < u → f u ≤ c * u) :
    Tendsto f (𝓝[>] 0) (𝓝 0) :=
  have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id : Continuous (fun u : ℝ ↦ u)).continuousWithinAt.tendsto
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hid.const_mul c)
    (eventually_nhdsWithin_of_forall h0) (eventually_nhdsWithin_of_forall hle)

/-- Integrability on `(0, ∞)` of `(cos u - 1 + u^2 / 2) / u^4`. -/
theorem integrableOn_cos_sub_one_add_sq_div_pow_four :
    IntegrableOn (fun u : ℝ ↦ (Real.cos u - 1 + u ^ 2 / 2) / u ^ 4) (Set.Ioi 0) volume := by
  let h : ℝ → ℝ := fun u ↦ (Real.cos u - 1 + u ^ 2 / 2) / u ^ 4
  have hmeas : AEStronglyMeasurable h volume := by fun_prop
  have hnn : ∀ u : ℝ, 0 ≤ h u := fun u ↦ div_nonneg (cos_sub_one_add_sq_nonneg u) (by positivity)
  have h_loc : IntegrableOn h (Set.Ioc 0 1) volume := by
    refine Integrable.mono' ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 24 : ℝ))
      (Set.Icc 0 1)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn u), div_le_iff₀ (pow_pos hu.1 4)]
    linarith [cos_sub_one_add_sq_le hu.1.le]
  have h_tail : IntegrableOn h (Set.Ioi 1) volume := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      zero_lt_one).const_mul (1 / 2)) hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn u), show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hu0.le, Real.rpow_natCast]
    calc h u ≤ (u ^ 2 / 2) / u ^ 4 := by dsimp [h]; gcongr; linarith [Real.cos_le_one u]
      _ = (1 / 2 : ℝ) * (u ^ 2)⁻¹ := by field_simp [hu0.ne']
  simpa only [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using h_loc.union h_tail

private def antiderivFour (u : ℝ) : ℝ :=
  -(Real.cos u - 1 + u ^ 2 / 2) / (3 * u ^ 3) - (-Real.sin u + u) / (6 * u ^ 2) -
    (1 - Real.cos u) / (6 * u) + (1 / 6) * Real.sineIntegral u

private lemma hasDerivAt_antiderivFour {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt antiderivFour ((Real.cos u - 1 + u ^ 2 / 2) / u ^ 4) u := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have hd1 := (((Real.hasDerivAt_cos u).fun_sub (hasDerivAt_const u 1)).fun_add
    ((hasDerivAt_pow 2 u).div_const 2)).fun_neg.fun_div ((hasDerivAt_pow 3 u).const_mul 3)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu))
  have hd2 := ((Real.hasDerivAt_sin u).fun_neg.fun_add hid).fun_div
    ((hasDerivAt_pow 2 u).const_mul 6) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu))
  have hd3 := ((hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_cos u)).fun_div
    (hid.const_mul 6) (mul_ne_zero (by norm_num) hu)
  change HasDerivAt (fun t : ℝ ↦ -(Real.cos t - 1 + t ^ 2 / 2) / (3 * t ^ 3) - (-Real.sin t + t) /
    (6 * t ^ 2) - (1 - Real.cos t) / (6 * t) + (1 / 6) * Real.sineIntegral t) _ u
  convert ((hd1.fun_sub hd2).fun_sub hd3).fun_add
    ((Real.hasDerivAt_sineIntegral u).const_mul (1 / 6 : ℝ)) using 1
  rw [Real.sinc_of_ne_zero hu]; field_simp [hu]; ring

private lemma tendsto_antiderivFour {l : Filter ℝ} {L : ℝ}
    (h1 : Tendsto (fun u : ℝ ↦ (Real.cos u - 1 + u ^ 2 / 2) / (3 * u ^ 3)) l (𝓝 0))
    (h2 : Tendsto (fun u : ℝ ↦ (-Real.sin u + u) / (6 * u ^ 2)) l (𝓝 0))
    (h3 : Tendsto (fun u : ℝ ↦ (1 - Real.cos u) / (6 * u)) l (𝓝 0))
    (h4 : Tendsto (fun u : ℝ ↦ (1 / 6 : ℝ) * Real.sineIntegral u) l (𝓝 L)) :
    Tendsto antiderivFour l (𝓝 L) := by
  unfold antiderivFour
  simpa only [neg_div, neg_zero, sub_zero, zero_add] using ((h1.neg.sub h2).sub h3).add h4

private lemma tendsto_antiderivFour_atTop : Tendsto antiderivFour atTop (𝓝 (Real.pi / 12)) :=
  tendsto_antiderivFour
    (tendsto_div_atTop_zero (1 / 6) 0 (fun _ _ ↦ cos_sub_one_add_sq_nonneg _)
      (fun _ _ ↦ by positivity) fun u _ ↦ by nlinarith [Real.cos_le_one u])
    (tendsto_div_atTop_zero (1 / 3) 1 (fun u hu ↦ by linarith [Real.sin_le (by linarith : 0 ≤ u)])
      (fun _ _ ↦ by positivity) fun u hu ↦ by nlinarith [Real.neg_one_le_sin u])
    (tendsto_div_atTop_zero (1 / 3) 0 (fun u _ ↦ by linarith [Real.cos_le_one u])
      (fun _ _ ↦ by positivity) fun u _ ↦ by nlinarith [Real.neg_one_le_cos u])
    (by convert Real.tendsto_sineIntegral_atTop.const_mul (1 / 6 : ℝ) using 2; ring)

private lemma tendsto_antiderivFour_nhdsWithin : Tendsto antiderivFour (𝓝[>] 0) (𝓝 0) :=
  tendsto_antiderivFour
    (tendsto_nhdsGT_zero (1 / 72) (fun _ _ ↦ div_nonneg (cos_sub_one_add_sq_nonneg _)
      (by positivity)) fun u hu ↦ (div_le_iff₀ (by positivity)).mpr
        (by linarith [cos_sub_one_add_sq_le hu.le]))
    (tendsto_nhdsGT_zero (1 / 36) (fun u hu ↦ div_nonneg (by linarith [Real.sin_le hu.le])
      (by positivity)) fun u hu ↦ (div_le_iff₀ (by positivity)).mpr
        (by linarith [Real.sin_ge_sub_cube hu.le]))
    (tendsto_nhdsGT_zero (1 / 12) (fun u _ ↦ div_nonneg (by linarith [Real.cos_le_one u])
      (by positivity)) fun u _ ↦ (div_le_iff₀ (by positivity)).mpr
        (by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]))
    (by simpa [Real.sineIntegral_zero] using ((Real.continuous_sineIntegral.continuousWithinAt
      (s := Set.Ioi 0) (x := 0)).tendsto).const_mul (1 / 6 : ℝ))

/-- Exact scalar improper integral `∫_{0}^∞ (cos u - 1 + u^2 / 2) / u^4 du = π / 12`. -/
theorem integral_cos_sub_one_add_sq_div_pow_four :
    ∫ u in Set.Ioi (0 : ℝ), (Real.cos u - 1 + u ^ 2 / 2) / u ^ 4 = Real.pi / 12 := by
  let h : ℝ → ℝ := fun u ↦ (Real.cos u - 1 + u ^ 2 / 2) / u ^ 4
  have hint_full := integrableOn_cos_sub_one_add_sq_div_pow_four
  have hIoi_eq : ∀ ε : ℝ, 0 < ε →
      ∫ u in Set.Ioi ε, h u = Real.pi / 12 - antiderivFour ε := fun ε hε ↦ by
    refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi ε
      (hint_full.mono_set (Set.Ioi_subset_Ioi hε.le)) tendsto_id)
      ((tendsto_antiderivFour_atTop.sub_const (antiderivFour ε)).congr' ?_)
    filter_upwards [eventually_ge_atTop ε] with R hR
    have hcont : ContinuousOn h (Set.uIcc ε R) := Set.uIcc_of_le hR ▸
      (((Real.continuous_cos.sub continuous_const).add
        ((continuous_pow 2).div_const 2)).continuousOn.div (continuous_pow 4).continuousOn
        fun u hu ↦ pow_ne_zero 4 (lt_of_lt_of_le hε hu.1).ne')
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hasDerivAt_antiderivFour
      (lt_of_lt_of_le hε (Set.uIcc_of_le hR ▸ hu).1).ne') hcont.intervalIntegrable).symm
  have htail : Tendsto (fun ε : ℝ ↦ ∫ u in Set.Ioc 0 ε, h u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsGT_zero (1 / 24) (fun _ _ ↦ setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        div_nonneg (cos_sub_one_add_sq_nonneg u) (pow_nonneg hu.1.le 4))
      fun ε hε ↦ (show ∫ _ in Set.Ioc 0 ε, (1 / 24 : ℝ) = (1 / 24 : ℝ) * ε by
        rw [← intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]; ring) ▸ setIntegral_mono_on
        (hint_full.mono_set Set.Ioc_subset_Ioi_self) ((continuousOn_const : ContinuousOn
          (fun _ : ℝ ↦ (1 / 24 : ℝ)) (Set.Icc 0 ε)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) measurableSet_Ioc fun u hu ↦
          (div_le_iff₀ (pow_pos hu.1 4)).mpr (by linarith [cos_sub_one_add_sq_le hu.1.le])
  refine tendsto_const_nhds_iff.mp ((by simpa only [sub_zero, add_zero] using
    ((tendsto_const_nhds (x := Real.pi / 12)).sub tendsto_antiderivFour_nhdsWithin).add htail :
      Tendsto (fun ε : ℝ ↦ Real.pi / 12 - antiderivFour ε + ∫ u in Set.Ioc 0 ε, h u)
        (𝓝[>] 0) (𝓝 (Real.pi / 12))).congr' (eventually_nhdsWithin_of_forall fun ε
      (hε : 0 < ε) ↦ ?_))
  rw [← hIoi_eq ε hε, add_comm, ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_full.mono_set Set.Ioc_subset_Ioi_self) (hint_full.mono_set (Set.Ioi_subset_Ioi hε.le)),
    Set.Ioc_union_Ioi_eq_Ioi hε.le]

private lemma cos_mul_pow_four_rescale {a : ℝ} (ha : a ≠ 0) (ξ : ℝ) :
    (Real.cos (a * ξ) - 1 + (a * ξ) ^ 2 / 2) / ξ ^ 4 =
      |a| ^ 4 * ((Real.cos (|a| * ξ) - 1 + (|a| * ξ) ^ 2 / 2) / (|a| * ξ) ^ 4) := by
  have hcos : Real.cos (|a| * ξ) = Real.cos (a * ξ) := by
    rcases abs_choice a with h | h <;> simp [h]
  rw [hcos, show (|a| * ξ) ^ 2 = (a * ξ) ^ 2 by rw [mul_pow, sq_abs, ← mul_pow], mul_pow]
  field_simp [abs_ne_zero.mpr ha]

/-- Integrability on `(0, ∞)` of `(cos(a ξ) - 1 + (a ξ)^2 / 2) / ξ^4` for any `a : ℝ`. -/
theorem integrableOn_cos_mul_sub_one_add_sq_div_pow_four (a : ℝ) :
    IntegrableOn (fun ξ : ℝ ↦ (Real.cos (a * ξ) - 1 + (a * ξ) ^ 2 / 2) / ξ ^ 4)
      (Set.Ioi 0) volume := by
  by_cases ha : a = 0
  · subst ha; simp
  let h : ℝ → ℝ := fun u ↦ (Real.cos u - 1 + u ^ 2 / 2) / u ^ 4
  have hint : IntegrableOn (fun ξ : ℝ ↦ |a| ^ 4 * h (|a| * ξ)) (Set.Ioi 0) volume :=
    ((MeasureTheory.integrableOn_Ioi_comp_mul_left_iff h 0 (abs_pos.mpr ha)).mpr
      (by simpa [mul_zero] using integrableOn_cos_sub_one_add_sq_div_pow_four)).const_mul (|a| ^ 4)
  exact hint.congr_fun (fun ξ _ ↦ (cos_mul_pow_four_rescale ha ξ).symm) measurableSet_Ioi

/-- Scaled improper integral `∫_{0}^∞ (cos(a ξ) - 1 + (a ξ)^2 / 2) / ξ^4 dξ = |a|^3 π / 12`. -/
theorem integral_cos_mul_sub_one_add_sq_div_pow_four (a : ℝ) :
    ∫ ξ in Set.Ioi (0 : ℝ), (Real.cos (a * ξ) - 1 + (a * ξ) ^ 2 / 2) / ξ ^ 4 =
      |a| ^ 3 * (Real.pi / 12) := by
  by_cases ha : a = 0
  · subst ha; simp
  let h : ℝ → ℝ := fun u ↦ (Real.cos u - 1 + u ^ 2 / 2) / u ^ 4
  rw [show (fun ξ : ℝ ↦ (Real.cos (a * ξ) - 1 + (a * ξ) ^ 2 / 2) / ξ ^ 4) =
      fun ξ ↦ |a| ^ 4 * h (|a| * ξ) from funext (cos_mul_pow_four_rescale ha),
    integral_const_mul, integral_comp_mul_left_Ioi h 0 (abs_pos.mpr ha), mul_zero,
    smul_eq_mul, integral_cos_sub_one_add_sq_div_pow_four]
  field_simp [abs_ne_zero.mpr ha]

private def fourierTestKern (a ξ : ℝ) : ℝ := (Real.cos (a * ξ) - 1 + (a * ξ) ^ 2 / 2) / ξ ^ 4

private lemma integral_stencil_diff (z s : ℝ) :
    ∫ ξ in Set.Ioi (0 : ℝ),
        (2 * fourierTestKern z ξ - fourierTestKern (z + s) ξ - fourierTestKern (z - s) ξ) =
      (Real.pi / 2) * (2 * cubicStencilKernel z s) := by
  have hint : ∀ b : ℝ, IntegrableOn (fun ξ : ℝ ↦ fourierTestKern b ξ) (Set.Ioi 0) volume :=
    integrableOn_cos_mul_sub_one_add_sq_div_pow_four
  have hA : IntegrableOn (fun ξ : ℝ ↦ 2 * fourierTestKern z ξ) (Set.Ioi 0) volume :=
    (hint z).const_mul 2
  have hAB : IntegrableOn (fun ξ : ℝ ↦ 2 * fourierTestKern z ξ - fourierTestKern (z + s) ξ)
      (Set.Ioi 0) volume := hA.sub (hint (z + s))
  rw [integral_sub hAB (hint (z - s)), integral_sub hA (hint (z + s)), integral_const_mul]
  simp only [fourierTestKern, integral_cos_mul_sub_one_add_sq_div_pow_four,
    cubicStencilKernel_apply]; ring

private lemma integral_fourier_kernel_stencil (c₁ c₂ : Fin 3 → ℝ) (hc₁ : ∑ r : Fin 3, c₁ r = 0)
    (D : Fin 3 → Fin 3 → ℝ) (s : ℝ) :
    ∫ ξ in Set.Ioi (0 : ℝ), (∑ r : Fin 3, ∑ p : Fin 3, c₁ r * c₂ p *
        (1 - Real.cos (s * ξ)) * Real.cos (D r p * ξ)) / ξ ^ 4 =
      (Real.pi / 2) * ∑ r : Fin 3, ∑ p : Fin 3, c₁ r * cubicStencilKernel (D r p) s * c₂ p := by
  have halg : ∀ z ξ : ℝ, (1 - Real.cos (s * ξ)) * Real.cos (z * ξ) - (1 / 2 : ℝ) * s ^ 2 * ξ ^ 2 =
      (1 / 2 : ℝ) * (2 * (Real.cos (z * ξ) - 1 + (z * ξ) ^ 2 / 2) -
        (Real.cos ((z + s) * ξ) - 1 + ((z + s) * ξ) ^ 2 / 2) -
        (Real.cos ((z - s) * ξ) - 1 + ((z - s) * ξ) ^ 2 / 2)) := fun z ξ ↦ by
    have hcos : Real.cos ((z + s) * ξ) + Real.cos ((z - s) * ξ) =
        2 * Real.cos (z * ξ) * Real.cos (s * ξ) := by
      rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
    linear_combination (1 / 2 : ℝ) * hcos
  have hcancel : ∀ ξ : ℝ,
      ∑ r : Fin 3, ∑ p : Fin 3, c₁ r * c₂ p * ((1 / 2 : ℝ) * s ^ 2 * ξ ^ 2) = 0 := fun ξ ↦ by
    simp_rw [← Finset.sum_mul]; rw [← Finset.sum_mul_sum, hc₁, zero_mul, zero_mul]
  have hfun : (fun ξ : ℝ ↦ (∑ r : Fin 3, ∑ p : Fin 3, c₁ r * c₂ p *
        (1 - Real.cos (s * ξ)) * Real.cos (D r p * ξ)) / ξ ^ 4) =
      fun ξ ↦ ∑ r : Fin 3, ∑ p : Fin 3, (c₁ r * c₂ p / 2) *
        (2 * fourierTestKern (D r p) ξ - fourierTestKern (D r p + s) ξ -
          fourierTestKern (D r p - s) ξ) := by
    ext ξ; rw [← sub_zero (∑ r : Fin 3, ∑ p : Fin 3, _), ← hcancel ξ]
    simp_rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show (c₁ r * c₂ p * (1 - Real.cos (s * ξ)) * Real.cos (D r p * ξ) - c₁ r * c₂ p *
      ((1 / 2 : ℝ) * s ^ 2 * ξ ^ 2)) / ξ ^ 4 = (c₁ r * c₂ p / ξ ^ 4) * ((1 - Real.cos (s * ξ)) *
        Real.cos (D r p * ξ) - (1 / 2 : ℝ) * s ^ 2 * ξ ^ 2) by ring, halg (D r p) ξ]
    simp only [fourierTestKern]; ring
  have hint_term : ∀ r p : Fin 3, IntegrableOn (fun ξ : ℝ ↦ (c₁ r * c₂ p / 2) *
      (2 * fourierTestKern (D r p) ξ - fourierTestKern (D r p + s) ξ -
        fourierTestKern (D r p - s) ξ)) (Set.Ioi 0) volume := fun r p ↦
    (((integrableOn_cos_mul_sub_one_add_sq_div_pow_four _).const_mul 2).sub
      (integrableOn_cos_mul_sub_one_add_sq_div_pow_four _)).sub
      (integrableOn_cos_mul_sub_one_add_sq_div_pow_four _) |>.const_mul _
  rw [hfun, integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun p _ ↦ hint_term r p,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun p _ ↦ hint_term r p, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [integral_const_mul, integral_stencil_diff]; ring

/-- Stencil Fourier frequency integral evaluation:
`∫_{0}^∞ ξ^{-4} f_{jk}(ξ) dξ = (π / 2) * I_{jk}(s)`. -/
theorem integral_nonuniform_fourier_kernel_eq {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N) (s : ℝ) :
    ∫ ξ in Set.Ioi (0 : ℝ),
      (∑ r : Fin 3, ∑ p : Fin 3, secondDiffStencil y j r * secondDiffStencil y k p *
        (1 - Real.cos (s * ξ)) * Real.cos (nodeDistMatrix y j k r p * ξ)) / ξ ^ 4 =
      (Real.pi / 2) * nonuniformIEntry y j k s := by
  rw [nonuniformIEntry_eq_sum]
  exact integral_fourier_kernel_stencil (secondDiffStencil y j) (secondDiffStencil y k)
    (sum_secondDiffStencil_eq_zero y j) (fun r p ↦ nodeDistMatrix y j k r p) s

end ScalarIntegral

/-! ### 4. Parseval + Fubini Assembly -/

section StiffnessAssembly

private lemma integrable_inner_of_memLp {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x : ℝ ↦ ⟪f x, g x⟫_ℂ) volume := by
  refine (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2]

private lemma integral_even_eq_two_mul_Ioi {G : ℝ → ℝ} (hG_int : Integrable G volume)
    (hG_even : ∀ ξ : ℝ, G (-ξ) = G ξ) : ∫ ξ : ℝ, G ξ = 2 * ∫ ξ in Set.Ioi (0 : ℝ), G ξ := by
  have hsplit : ∫ ξ : ℝ, G ξ = (∫ ξ in Set.Iic 0, G ξ) + ∫ ξ in Set.Ioi 0, G ξ :=
    (intervalIntegral.integral_Iic_add_Ioi hG_int.integrableOn hG_int.integrableOn).symm
  have hneg : ∫ ξ in Set.Ioi (0 : ℝ), G (-ξ) = ∫ ξ in Set.Iio (0 : ℝ), G ξ := by
    rw [← show Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) by ext ξ; simp,
      ← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding G _]
  have hleft : ∫ ξ in Set.Iic (0 : ℝ), G ξ = ∫ ξ in Set.Ioi (0 : ℝ), G ξ := by
    rw [integral_Iic_eq_integral_Iio, ← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ hG_even ξ
  linarith

private lemma inner_triple_mul (a₁ a₂ b₁ b₂ c₁ c₂ : ℂ) :
    ⟪a₁ * (b₁ * c₁), a₂ * (b₂ * c₂)⟫_ℂ =
      (starRingEnd ℂ a₁ * a₂) * (starRingEnd ℂ b₁ * b₂) * (c₂ * starRingEnd ℂ c₁) := by
  rw [RCLike.inner_apply, map_mul, map_mul]; ring

private lemma complex_inner_hatFourier_re {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j k : Fin N) (s : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Complex.re ⟪MeasureTheory.bochnerFourier
          (fun x : ℝ ↦ (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x : ℂ)) ξ,
        MeasureTheory.bochnerFourier
          (fun x : ℝ ↦ (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x : ℂ)) ξ⟫_ℂ =
      (1 / Real.pi) * ((∑ r : Fin 3, ∑ p : Fin 3, secondDiffStencil y j r *
        secondDiffStencil y k p * (1 - Real.cos (s * ξ)) *
          Real.cos (nodeDistMatrix y j k r p * ξ)) / ξ ^ 4) := by
  rw [bochnerFourier_nonlocalInteriorHat_shift_diff hy j s ξ,
    bochnerFourier_nonlocalInteriorHat_shift_diff hy k s ξ,
    bochnerFourier_nonlocalInteriorHat hy j hξ, bochnerFourier_nonlocalInteriorHat hy k hξ,
    inner_triple_mul]
  have hmod : starRingEnd ℂ (Complex.exp ((s * ξ : ℝ) * Complex.I) - 1) *
      (Complex.exp ((s * ξ : ℝ) * Complex.I) - 1) = ((2 * (1 - Real.cos (s * ξ)) : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, map_sub, map_add, map_one,
      map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    have h1 : (Real.cos (s * ξ) : ℂ) ^ 2 + (Real.sin (s * ξ) : ℂ) ^ 2 = 1 :=
      mod_cast Real.cos_sq_add_sin_sq (s * ξ)
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination h1 - (Real.sin (s * ξ) : ℂ) ^ 2 * Complex.I_sq
  have hc_sq : starRingEnd ℂ (-(1 / ((Real.sqrt (2 * Real.pi) : ℂ) * (ξ : ℂ) ^ 2))) *
      (-(1 / ((Real.sqrt (2 * Real.pi) : ℂ) * (ξ : ℂ) ^ 2))) =
        1 / ((2 * Real.pi : ℂ) * (ξ : ℂ) ^ 4) := by
    have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = (2 * Real.pi : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt Real.two_pi_pos.le]; push_cast; rfl
    simp only [map_neg, map_div₀, map_one, map_mul, Complex.conj_ofReal, map_pow]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne',
      Complex.ofReal_ne_zero.mpr hξ, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; rw [hsq]
  have hcross : (∑ p : Fin 3, (secondDiffStencil y k p : ℂ) *
        Complex.exp (-((y (hatStencilNode k p) * ξ : ℝ) : ℂ) * Complex.I)) *
      starRingEnd ℂ (∑ r : Fin 3, (secondDiffStencil y j r : ℂ) *
        Complex.exp (-((y (hatStencilNode j r) * ξ : ℝ) : ℂ) * Complex.I)) =
      ∑ r : Fin 3, ∑ p : Fin 3, ((secondDiffStencil y j r * secondDiffStencil y k p : ℝ) : ℂ) *
        Complex.exp (((y (hatStencilNode j r) - y (hatStencilNode k p)) * ξ : ℝ) * Complex.I) := by
    rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, mul_mul_mul_comm, ← Complex.exp_add]; push_cast
    rw [mul_comm (secondDiffStencil y k p : ℂ)]; congr 2; ring
  have hcos_dist : ∀ r p : Fin 3, Real.cos ((y (hatStencilNode j r) - y (hatStencilNode k p)) * ξ) =
      Real.cos (nodeDistMatrix y j k r p * ξ) := fun r p ↦ by
    rw [nodeDistMatrix_apply, nodeDist_apply]
    rcases abs_choice (y (hatStencilNode j r) - y (hatStencilNode k p)) with h | h
    exacts [by rw [h], by rw [h, neg_mul, Real.cos_neg]]
  rw [hmod, hc_sq, hcross,
    show (((2 * (1 - Real.cos (s * ξ)) : ℝ) : ℂ) * (1 / ((2 * Real.pi : ℂ) * (ξ : ℂ) ^ 4))) =
      (((2 * (1 - Real.cos (s * ξ)) / (2 * Real.pi * ξ ^ 4) : ℝ)) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hcos_dist,
    Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by
    field_simp [Real.pi_ne_zero]

/-- Parseval identity for shifted hat-basis inner products:
`∫_ℝ (φ_j(x + s) - φ_j(x)) (φ_k(x + s) - φ_k(x)) dx = I_{jk}(s)` (`\label{AuvM}`–`\label{abasis}`).
-/
theorem integral_hat_shift_diff_mul {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j k : Fin N) (s : ℝ) :
    ∫ x : ℝ, (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) =
      nonuniformIEntry y j k s := by
  let f (i : Fin N) : ℝ → ℂ := fun x ↦
    (nonlocalInteriorHat y i (x + s) - nonlocalInteriorHat y i x : ℂ)
  have hint (i : Fin N) := integrable_nonlocalInteriorHat_shift_diff hy i s
  have hL2 (i : Fin N) := memLp_nonlocalInteriorHat_shift_diff hy i s
  have hre_rhs : Complex.re (∫ x : ℝ, ⟪f j x, f k x⟫_ℂ) =
      ∫ x : ℝ, (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (integrable_inner_of_memLp (hL2 j) (hL2 k))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [RCLike.inner_apply, mul_comm])
  let G : ℝ → ℝ := fun ξ ↦ (1 / Real.pi) * ((∑ r : Fin 3, ∑ p : Fin 3,
    secondDiffStencil y j r * secondDiffStencil y k p * (1 - Real.cos (s * ξ)) *
      Real.cos (nodeDistMatrix y j k r p * ξ)) / ξ ^ 4)
  have hF_int : Integrable (fun ξ : ℝ ↦ ⟪bochnerFourier (f j) ξ, bochnerFourier (f k) ξ⟫_ℂ)
      volume := integrable_inner_of_memLp
    ((hint j).memLp_bochnerFourier_two (hL2 j)) ((hint k).memLp_bochnerFourier_two (hL2 k))
  have hG_ae :
      (fun ξ : ℝ ↦ Complex.re ⟪bochnerFourier (f j) ξ, bochnerFourier (f k) ξ⟫_ℂ) =ᵐ[volume] G := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ξ hξ
    exact complex_inner_hatFourier_re hy j k s (by simpa using hξ)
  have hG_even : ∀ ξ : ℝ, G (-ξ) = G ξ := fun ξ ↦ by
    simp only [G, mul_neg, Real.cos_neg, show (-ξ) ^ 4 = ξ ^ 4 by ring]
  rw [← hre_rhs, ← (hint j).integral_inner_bochnerFourier_eq (hL2 j) (hint k) (hL2 k),
    show Complex.re (∫ ξ : ℝ, ⟪bochnerFourier (f j) ξ, bochnerFourier (f k) ξ⟫_ℂ) =
      ∫ ξ : ℝ, G ξ from by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hF_int]
      exact integral_congr_ae hG_ae,
    integral_even_eq_two_mul_Ioi ((Complex.reCLM.integrable_comp hF_int).congr hG_ae) hG_even,
    show ∫ ξ in Set.Ioi (0 : ℝ), G ξ = (1 / Real.pi) * ∫ ξ in Set.Ioi (0 : ℝ), _ from
      integral_const_mul _ _, integral_nonuniform_fourier_kernel_eq]
  field_simp [Real.pi_ne_zero]

/-- Full-line nonlocal FEM stiffness matrix equals the Fourier semi-analytic matrix
`(S_δ)_{jk} = ∫_0^δ c_j g(D_j^k; s) c_k^⊤ ρ(s) ds`. -/
theorem nonlocalStiffnessℝ_eq_fourierStiffnessMatrix {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {ρ : ℝ → ℝ} (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    nonlocalStiffnessℝ δ ρ y = fourierStiffnessMatrix y δ ρ := by
  ext j k
  rw [nonlocalStiffnessℝ_apply, nonlocalBilinℝ_apply, fourierStiffnessMatrix_apply]
  let Δ (i : Fin N) (x s : ℝ) := nonlocalInteriorHat y i (x + s) - nonlocalInteriorHat y i x
  have hprod := integrable_nonlocalBilin_shift_univ hδ
    (hasCompactSupport_nonlocalInteriorHat hy j) (nonlocalInteriorHat_lipschitzWith hy j)
    (hasCompactSupport_nonlocalInteriorHat hy k) (nonlocalInteriorHat_lipschitzWith hy k) hρ_int
  have hswap : (∫ x : ℝ, ∫ s in (-δ)..δ, Δ j x s * Δ k x s * ρ |s|) =
      ∫ s in (-δ)..δ, (∫ x : ℝ, Δ j x s * Δ k x s) * ρ |s| := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    rw [integral_integral_swap (f := fun x s ↦ Δ j x s * Δ k x s * ρ |s|) hprod]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ integral_mul_const _ _
  have hpt : ∀ s : ℝ, ∫ x : ℝ, Δ j x s * Δ k x s = nonuniformIEntry y j k s :=
    integral_hat_shift_diff_mul hy j k
  have hfold : (∫ s in (-δ)..δ, nonuniformIEntry y j k s * ρ |s|) =
      2 * ∫ s in (0 : ℝ)..δ, nonuniformIEntry y j k s * ρ s := by
    have hInt : IntervalIntegrable (fun s ↦ nonuniformIEntry y j k s * ρ |s|) volume (-δ) δ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hprod.integral_prod_right.congr (Filter.Eventually.of_forall fun s ↦ by
          dsimp only; rw [integral_mul_const, hpt s]))
    have hL : IntervalIntegrable (fun s ↦ nonuniformIEntry y j k s * ρ |s|) volume (-δ) 0 :=
      hInt.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hδ⟩)))
    have hR : IntervalIntegrable (fun s ↦ nonuniformIEntry y j k s * ρ |s|) volume 0 δ :=
      hInt.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hδ⟩)))
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ)
      (fun s ↦ nonuniformIEntry y j k s * ρ |s|)
    simp only [neg_zero, nonuniformIEntry_neg, abs_neg] at hneg
    have hpos : ∫ s in (0 : ℝ)..δ, nonuniformIEntry y j k s * ρ |s| =
        ∫ s in (0 : ℝ)..δ, nonuniformIEntry y j k s * ρ s := intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun s hs ↦ by rw [Set.uIoc_of_le hδ] at hs; rw [abs_of_pos hs.1])
    linarith [intervalIntegral.integral_add_adjacent_intervals hL hR]
  change (1 / 2 : ℝ) * (∫ x : ℝ, ∫ s in (-δ)..δ, Δ j x s * Δ k x s * ρ |s|) = _
  rw [hswap]; simp_rw [hpt]; rw [hfold]; ring

/-- Non-degenerate witness on `[0, 1]` with `N = 2` nonuniform interior nodes (`1 / 4`, `3 / 4`)
and `smallHorizonFracKernel (1 / 2) 1`, confirming `nonlocalStiffnessℝ = fourierStiffnessMatrix`
and strict positive definiteness. -/
theorem exists_fourierStiffness_eq_witness :
    ∃ (y : Fin 4 → ℝ), Order.IsStrictIntervalSubdivision y 0 1 ∧
      nonlocalStiffnessℝ (1 / 2) (smallHorizonFracKernel (1 / 2) 1) y =
        fourierStiffnessMatrix y (1 / 2) (smallHorizonFracKernel (1 / 2) 1) ∧
      (fourierStiffnessMatrix y (1 / 2) (smallHorizonFracKernel (1 / 2) 1)).PosDef := by
  let y : Fin 4 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1 / 4 | 2 => 3 / 4 | 3 => 1
  have hy_mono : StrictMono y := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [y] <;> norm_num
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ smallHorizonFracKernel (1 / 2) 1 s :=
    fun s hs ↦ (smallHorizonFracKernel_pos hδ (by norm_num) hs.1).le
  have hρ_int := intervalIntegrable_sq_mul_smallHorizonFracKernel hδ (by norm_num : (1 : ℝ) < 2)
  have hρ_pos :
      0 < volume {s ∈ Set.Ioo (0 : ℝ) (1 / 2) | 0 < smallHorizonFracKernel (1 / 2) 1 s} := by
    rw [show {s ∈ Set.Ioo (0 : ℝ) (1 / 2) | 0 < smallHorizonFracKernel (1 / 2) 1 s} =
        Set.Ioo 0 (1 / 2) from Set.ext fun s ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, smallHorizonFracKernel_pos hδ (by norm_num) h.1⟩⟩, Real.volume_Ioo]
    positivity
  have heq := nonlocalStiffnessℝ_eq_fourierStiffnessMatrix hδ.le hρ_int hy_mono
  exact ⟨y, Order.isStrictIntervalSubdivision_iff.mpr ⟨hy_mono, rfl, rfl⟩, heq,
    heq ▸ posDef_nonlocalStiffnessℝ hδ hρ hρ_int hρ_pos hy_mono⟩

end StiffnessAssembly

end Papers.arxiv_2407_08988
