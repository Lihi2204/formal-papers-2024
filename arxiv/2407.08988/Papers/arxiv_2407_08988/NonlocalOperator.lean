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

public import PaperLib.Analysis.PDE.Nonlocal
public import PaperLib.Analysis.SpecialFunctions.RieszMellin
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Nonlocal Operators, Radial Kernels, `P¹₀` Spaces, and SPD Stiffness Matrices

Nonlocal diffusion operators, radial interaction kernels, conforming `P¹₀` finite element spaces on
nonuniform interval partitions, bounded-domain and full-line bilinear forms and stiffness matrices,
nonlocal Green integration by parts, and strict positive definiteness (`PosDef`) from Sections 1–2
of Hongbin Chen, Changtao Sheng, and Li-Lian Wang, *FEM on nonuniform meshes for nonlocal Laplacian:
Semi-analytic Implementation in One Dimension* (`arXiv:2407.08988v1`).

## Main declarations

1. **Radial & Fractional Kernels**:
   `cutoffRadialKernel`, `isSymmetricNonnegKernel_cutoffRadialKernel`, `fracKernelConst`,
   `fracKernelConst_eq_two_rpow_Gamma`, `fracKernel`, `truncFracKernel`, `smallHorizonFracKernel`,
   `intervalIntegrable_sq_mul_smallHorizonFracKernel`, `integral_sq_mul_smallHorizonFracKernel`,
   `intervalIntegrable_sq_mul_truncFracKernel`.
2. **Nonlocal Operator**:
   `nonlocalLaplacian`, `nonlocalLaplacian_eq_neg_half_nonlocalOperator`.
3. **Conforming `P¹₀` Finite Element Space**:
   `nonlocalInteriorHat`, `nonlocalInteriorHat_eq_left_of_mem_Icc`,
   `nonlocalInteriorHat_eq_right_of_mem_Icc`, `nonlocalInteriorHat_eq_zero_of_notMem`,
   `nonlocalInteriorHat_eq_zero_of_notMem_domain`, `nonlocalInteriorHat_knot`,
   `continuous_nonlocalInteriorHat`, `nonlocalInteriorHat_lipschitzWith`,
   `hasCompactSupport_nonlocalInteriorHat`, `nonlocalFESpace`,
   `linearIndependent_nonlocalInteriorHat`, `nonlocalFEBasis`, `finrank_nonlocalFESpace`,
   `nonlocalInteriorHat_mem_p1Submodule`, `mem_nonlocalFESpace_iff_mem_p1Submodule`.
4. **Bilinear Forms, Stiffness Matrices & Green Bridge**:
   `nonlocalBilinΩ`, `nonlocalStiffnessΩ`, `nonlocalBilinℝ`, `nonlocalStiffnessℝ`,
   `nonlocalBilinℝ_eq_nonlocalDirichletForm`,
   `nonlocalBilinℝ_eq_neg_two_mul_integral_nonlocalLaplacian_mul`.
5. **Integrability, Quadratic Forms & Strict Positive Definiteness**:
   `integrableOn_sq_mul_abs_kernel`, `integrable_nonlocalBilin_shift_univ`,
   `integrable_nonlocalBilin_shift_uIoc`, `integrable_nonlocalBilin_prod_cutoffRadialKernel`,
   `dotProduct_nonlocalStiffnessℝ_mulVec`, `dotProduct_nonlocalStiffnessΩ_mulVec`,
   `posSemidef_nonlocalStiffnessℝ`, `posSemidef_nonlocalStiffnessΩ`,
   `posDef_nonlocalStiffnessΩ`, `posDef_nonlocalStiffnessℝ`,
   `exists_nonlocalStiffness_posDef_witness`.

## Source correspondence

`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`):
- Section 1, `\label{1DNonL}`–`\label{NonLOper}` (lines 135–147): `nonlocalLaplacian` and its
  bridge to `TauCeti.PDE.nonlocalOperator` via `cutoffRadialKernel`.
- Section 2, `\label{partition1}`–`\label{AuvM}` (lines 209–293): `nonlocalInteriorHat`,
  `nonlocalFESpace`, `nonlocalBilinΩ`, `nonlocalBilinℝ`, `nonlocalStiffnessΩ`, `nonlocalStiffnessℝ`.
- Section 2, `\label{fracker3}`–`\label{fracker}` (lines 391–397): `fracKernelConst`,
  `fracKernel`, `truncFracKernel`.
- Section 2.1, `\label{fracker0}` (lines 466–471): `smallHorizonFracKernel` and its unit
  second-moment normalization.

## Formalization Notes

None for the kernel, operator, finite-element space, and stiffness definitions formalized here;
note that `\label{VariationalF}`–`\label{Sjkform}` integrate `x` over `\Omega = (a, b)` whereas
`\label{AuvM}` extends `x` to `\mathbb{R}` even though `\phi_j(x + s)` can remain nonzero for
`x \in (a - \delta, a) \cup (b, b + \delta)`, so both `nonlocalBilinΩ`/`nonlocalStiffnessΩ` and
`nonlocalBilinℝ`/`nonlocalStiffnessℝ` are maintained distinctly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix PaperLib
open scoped BigOperators NNReal

namespace Papers.arxiv_2407_08988

private lemma ae_ne_restrict (S : Set ℝ) (c : ℝ) : ∀ᵐ s ∂(volume.restrict S), s ≠ c :=
  ae_restrict_of_ae (ae_iff.mpr (by simp))

/-! ### 1. Radial & Fractional Kernels -/

section Kernels

/-- Truncated symmetric radial kernel `K(x, y) = ρ |x - y|` on `0 < |x - y| < δ`, `0` elsewhere. -/
def cutoffRadialKernel (δ : ℝ) (ρ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if 0 < |x - y| ∧ |x - y| < δ then ρ |x - y| else 0

@[simp, grind =]
theorem cutoffRadialKernel_apply (δ : ℝ) (ρ : ℝ → ℝ) (x y : ℝ) :
    cutoffRadialKernel δ ρ x y = if 0 < |x - y| ∧ |x - y| < δ then ρ |x - y| else 0 := rfl

/-- Symmetry `cutoffRadialKernel δ ρ x y = cutoffRadialKernel δ ρ y x`. -/
theorem cutoffRadialKernel_symm (δ : ℝ) (ρ : ℝ → ℝ) (x y : ℝ) :
    cutoffRadialKernel δ ρ x y = cutoffRadialKernel δ ρ y x := by
  simp only [cutoffRadialKernel_apply, abs_sub_comm]

/-- Diagonal vanishing `cutoffRadialKernel δ ρ x x = 0`. -/
theorem cutoffRadialKernel_self (δ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    cutoffRadialKernel δ ρ x x = 0 := by
  simp [cutoffRadialKernel_apply]

/-- Nonnegativity of `cutoffRadialKernel δ ρ` when `ρ ≥ 0` on `(0, δ)`. -/
theorem cutoffRadialKernel_nonneg {δ : ℝ} {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s)
    (x y : ℝ) : 0 ≤ cutoffRadialKernel δ ρ x y := by
  rw [cutoffRadialKernel_apply]
  split_ifs with h
  · exact hρ |x - y| h
  · exact le_rfl

/-- `cutoffRadialKernel δ ρ` satisfies `TauCeti.PDE.IsSymmetricNonnegKernel` when `ρ ≥ 0` on
`(0, δ)`. -/
theorem isSymmetricNonnegKernel_cutoffRadialKernel {δ : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s) :
    TauCeti.PDE.IsSymmetricNonnegKernel (cutoffRadialKernel δ ρ) :=
  (TauCeti.PDE.isSymmetricNonnegKernel_iff).mpr
    ⟨cutoffRadialKernel_symm δ ρ, cutoffRadialKernel_nonneg hρ⟩

/-- Normalization constant `C_α` of the 1D fractional Laplacian kernel,
defined as `Real.fracLaplacianConst α`. -/
def fracKernelConst (α : ℝ) : ℝ := Real.fracLaplacianConst α

theorem fracKernelConst_def (α : ℝ) : fracKernelConst α = Real.fracLaplacianConst α := rfl

/-- Legendre-duplication formula `C_α = 2^(α - 1) α Γ((1 + α)/2) / (√π Γ(1 - α/2))` for
`0 < α < 2`. -/
theorem fracKernelConst_eq_two_rpow_Gamma {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    fracKernelConst α =
      2 ^ (α - 1) * α * Real.Gamma ((1 + α) / 2) / (√Real.pi * Real.Gamma (1 - α / 2)) := by
  rw [fracKernelConst_def]
  have hdef : Real.fracLaplacianConst α = α * Real.rieszFluxConst α := by
    rw [Real.rieszFluxConst_def]; field_simp [hα₀.ne']
  rw [hdef, Real.rieszFluxConst_eq_two_rpow_Gamma hα₀ hα₂]; ring

/-- Positivity `0 < fracKernelConst α` for `0 < α < 2`. -/
theorem fracKernelConst_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) : 0 < fracKernelConst α :=
  Real.fracLaplacianConst_pos hα₀ hα₂

/-- Special value `fracKernelConst 1 = 1 / π`. -/
theorem fracKernelConst_one : fracKernelConst 1 = 1 / Real.pi :=
  Real.fracLaplacianConst_one

/-- Full-space fractional Laplacian kernel `ρ_∞(s) = C_α / s ^ (1 + α)`. -/
def fracKernel (α s : ℝ) : ℝ := fracKernelConst α / s ^ (1 + α)

@[simp, grind =]
theorem fracKernel_apply (α s : ℝ) : fracKernel α s = fracKernelConst α / s ^ (1 + α) := rfl

/-- Strict positivity of `fracKernel α s` for `0 < α < 2` and `0 < s`. -/
theorem fracKernel_pos {α s : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hs : 0 < s) :
    0 < fracKernel α s :=
  div_pos (fracKernelConst_pos hα₀ hα₂) (Real.rpow_pos_of_pos hs _)

/-- Nonnegativity of `fracKernel α s` for `0 < α < 2` and `0 ≤ s`. -/
theorem fracKernel_nonneg {α s : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hs : 0 ≤ s) :
    0 ≤ fracKernel α s :=
  div_nonneg (fracKernelConst_pos hα₀ hα₂).le (Real.rpow_nonneg hs _)

/-- Horizon-truncated fractional kernel `ρ_δ(s) = ρ_∞(s) χ_{(0, δ)}(s)`. -/
def truncFracKernel (δ α s : ℝ) : ℝ :=
  if 0 < s ∧ s < δ then fracKernel α s else 0

@[simp, grind =]
theorem truncFracKernel_apply (δ α s : ℝ) :
    truncFracKernel δ α s = if 0 < s ∧ s < δ then fracKernel α s else 0 := rfl

/-- Nonnegativity of `truncFracKernel δ α s` for `0 < α < 2`. -/
theorem truncFracKernel_nonneg {δ α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (s : ℝ) :
    0 ≤ truncFracKernel δ α s := by
  rw [truncFracKernel_apply]
  split_ifs with hs
  · exact (fracKernel_pos hα₀ hα₂ hs.1).le
  · exact le_rfl

/-- `cutoffRadialKernel` agrees identically for `truncFracKernel δ α` and `fracKernel α`. -/
theorem cutoffRadialKernel_truncFracKernel (δ α x y : ℝ) :
    cutoffRadialKernel δ (truncFracKernel δ α) x y = cutoffRadialKernel δ (fracKernel α) x y := by
  rw [cutoffRadialKernel_apply, cutoffRadialKernel_apply]
  split_ifs with h <;> simp [truncFracKernel_apply, h]

/-- Second-moment integrability of `truncFracKernel δ α` on `[0, δ]` for `0 ≤ δ`, `α < 2`. -/
theorem intervalIntegrable_sq_mul_truncFracKernel {δ α : ℝ} (hδ : 0 ≤ δ) (hα₂ : α < 2) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * truncFracKernel δ α s) volume 0 δ := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact IntervalIntegrable.refl
  refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - α)).const_mul
    (fracKernelConst α)).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_ne_restrict (Set.uIoc 0 δ) δ]
    with s hs_mem hs_ne
  rw [Set.uIoc_of_le hδ] at hs_mem
  have hs_oo : 0 < s ∧ s < δ := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
  rw [truncFracKernel_apply, ite_eq_left hs_oo, fracKernel_apply]
  calc fracKernelConst α * s ^ (1 - α)
      = fracKernelConst α * (s ^ (2 : ℝ) / s ^ (1 + α)) := by
        rw [← Real.rpow_sub hs_oo.1]; ring_nf
    _ = s ^ 2 * (fracKernelConst α / s ^ (1 + α)) := by
        rw [Real.rpow_two]; ring

/-- Normalized small-horizon fractional kernel `((2 - α) / δ ^ (2 - α)) / s ^ (1 + α)`. -/
def smallHorizonFracKernel (δ α s : ℝ) : ℝ :=
  ((2 - α) / δ ^ (2 - α)) / s ^ (1 + α)

@[simp, grind =]
theorem smallHorizonFracKernel_apply (δ α s : ℝ) :
    smallHorizonFracKernel δ α s = ((2 - α) / δ ^ (2 - α)) / s ^ (1 + α) := rfl

/-- Strict positivity of `smallHorizonFracKernel δ α s` for `0 < δ`, `α < 2`, and `0 < s`. -/
theorem smallHorizonFracKernel_pos {δ α s : ℝ} (hδ : 0 < δ) (hα : α < 2) (hs : 0 < s) :
    0 < smallHorizonFracKernel δ α s :=
  div_pos (div_pos (by linarith) (Real.rpow_pos_of_pos hδ _)) (Real.rpow_pos_of_pos hs _)

/-- Nonnegativity of `smallHorizonFracKernel δ α s` for `0 < δ`, `α ≤ 2`, and `0 ≤ s`. -/
theorem smallHorizonFracKernel_nonneg {δ α s : ℝ} (hδ : 0 < δ) (hα : α ≤ 2) (hs : 0 ≤ s) :
    0 ≤ smallHorizonFracKernel δ α s :=
  div_nonneg (div_nonneg (by linarith) (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hs _)

/-- Second-moment integrability of `smallHorizonFracKernel δ α` on `[0, δ]` for `0 < δ`, `α < 2`. -/
theorem intervalIntegrable_sq_mul_smallHorizonFracKernel {δ α : ℝ} (hδ : 0 < δ) (hα : α < 2) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * smallHorizonFracKernel δ α s) volume 0 δ := by
  refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - α)).const_mul
    ((2 - α) / δ ^ (2 - α))).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Set.uIoc_of_le hδ.le] at hs
  rw [smallHorizonFracKernel_apply]
  calc ((2 - α) / δ ^ (2 - α)) * s ^ (1 - α)
      = ((2 - α) / δ ^ (2 - α)) * (s ^ (2 : ℝ) / s ^ (1 + α)) := by
        rw [← Real.rpow_sub hs.1]; ring_nf
    _ = s ^ 2 * (((2 - α) / δ ^ (2 - α)) / s ^ (1 + α)) := by
        rw [Real.rpow_two]; ring

/-- Unit second-moment normalization `∫ s in 0..δ, s ^ 2 * smallHorizonFracKernel δ α s = 1` for
`0 < δ` and `α < 2`. -/
theorem integral_sq_mul_smallHorizonFracKernel {δ α : ℝ} (hδ : 0 < δ) (hα : α < 2) :
    ∫ s in (0 : ℝ)..δ, s ^ 2 * smallHorizonFracKernel δ α s = 1 := by
  have hcongr : ∀ s ∈ Set.uIoc 0 δ,
      s ^ 2 * smallHorizonFracKernel δ α s = ((2 - α) / δ ^ (2 - α)) * s ^ (1 - α) := by
    intro s hs; rw [Set.uIoc_of_le hδ.le] at hs
    rw [smallHorizonFracKernel_apply]
    calc s ^ 2 * (((2 - α) / δ ^ (2 - α)) / s ^ (1 + α))
        = ((2 - α) / δ ^ (2 - α)) * (s ^ (2 : ℝ) / s ^ (1 + α)) := by
          rw [Real.rpow_two]; ring
      _ = ((2 - α) / δ ^ (2 - α)) * s ^ (1 - α) := by
          rw [← Real.rpow_sub hs.1]; ring_nf
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 - α))]
  have hpow : (1 - α) + 1 = 2 - α := by ring
  have h2α : 2 - α ≠ 0 := by linarith
  have hδpow : δ ^ (2 - α) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  rw [hpow, Real.zero_rpow h2α, sub_zero]
  field_simp [h2α, hδpow]

end Kernels

/-! ### 2. Nonlocal Operator and Bridge to `TauCeti.PDE` -/

section NonlocalOperator

/-- Pointwise 1D nonlocal Laplacian `L_δ u(x) = (1 / 2) ∫_{-δ}^δ (u(x + s) - u(x)) ρ|s| ds`. -/
def nonlocalLaplacian (δ : ℝ) (ρ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (-δ)..δ, (u (x + s) - u x) * ρ |s|

@[simp, grind =]
theorem nonlocalLaplacian_apply (δ : ℝ) (ρ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalLaplacian δ ρ u x = (1 / 2 : ℝ) * ∫ s in (-δ)..δ, (u (x + s) - u x) * ρ |s| := rfl

/-- `nonlocalLaplacian` vanishes identically on the zero function. -/
theorem nonlocalLaplacian_zero (δ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    nonlocalLaplacian δ ρ 0 x = 0 := by simp

/-- `nonlocalLaplacian` vanishes identically on any constant function. -/
theorem nonlocalLaplacian_const (δ : ℝ) (ρ : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    nonlocalLaplacian δ ρ (fun _ ↦ c) x = 0 := by simp

private lemma indicator_Ioc_ae_eq_indicator_abs (δ : ℝ) (f : ℝ → ℝ) :
    (Set.Ioc (-δ) δ).indicator f =ᵐ[volume]
      ({s : ℝ | 0 < |s| ∧ |s| < δ}).indicator f := by
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) ((Set.toFinite ({0, δ} : Set ℝ)).measure_zero volume)
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
  by_contra hnot
  push Not at hnot
  apply hs
  have hmem : s ∈ Set.Ioc (-δ) δ ↔ 0 < |s| ∧ |s| < δ := by
    simp only [Set.mem_Ioc, abs_pos, abs_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hnot.1, h1, lt_of_le_of_ne h2 hnot.2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2.le⟩⟩
  by_cases h : s ∈ Set.Ioc (-δ) δ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h)]

/-- Exact bridge between `nonlocalLaplacian` and `TauCeti.PDE.nonlocalOperator` (`0 ≤ δ`):
`nonlocalLaplacian δ ρ u x = -(1 / 2) * nonlocalOperator volume (cutoffRadialKernel δ ρ) u x`. -/
theorem nonlocalLaplacian_eq_neg_half_nonlocalOperator {δ : ℝ} (hδ : 0 ≤ δ) (ρ u : ℝ → ℝ) (x : ℝ) :
    nonlocalLaplacian δ ρ u x =
      -(1 / 2 : ℝ) * TauCeti.PDE.nonlocalOperator volume (cutoffRadialKernel δ ρ) u x := by
  rw [nonlocalLaplacian_apply, TauCeti.PDE.nonlocalOperator_apply,
    intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
    integral_congr_ae (indicator_Ioc_ae_eq_indicator_abs δ _)]
  have htrans : ∫ y : ℝ, (u x - u y) * cutoffRadialKernel δ ρ x y =
      ∫ s : ℝ, (u x - u (x + s)) * cutoffRadialKernel δ ρ x (x + s) :=
    (integral_add_left_eq_self (fun y : ℝ ↦ (u x - u y) * cutoffRadialKernel δ ρ x y) x).symm
  rw [htrans, neg_mul, ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [cutoffRadialKernel_apply, show x - (x + s) = -s by ring, abs_neg]
  by_cases hs : 0 < |s| ∧ |s| < δ
  · have hmem : s ∈ {s : ℝ | 0 < |s| ∧ |s| < δ} := hs
    rw [Set.indicator_of_mem hmem, ite_eq_left hs]; ring
  · have hmem : s ∉ {s : ℝ | 0 < |s| ∧ |s| < δ} := hs
    rw [Set.indicator_of_notMem hmem, ite_eq_right hs, mul_zero, neg_zero]

end NonlocalOperator

/-! ### 3. Conforming `P¹₀` Finite Element Space -/

section FiniteElementSpace

private lemma abs_sub_le_of_split_on {f : ℝ → ℝ} {P : ℝ → Prop} {c C : ℝ}
    (hL : ∀ x, P x → x ≤ c → ∀ z, P z → z ≤ c → |f x - f z| ≤ C * |x - z|)
    (hR : ∀ x, P x → c ≤ x → ∀ z, P z → c ≤ z → |f x - f z| ≤ C * |x - z|) (hc : P c) :
    ∀ x, P x → ∀ z, P z → |f x - f z| ≤ C * |x - z| := by
  intro x hx z hz
  wlog hxz : x ≤ z
  · simpa [abs_sub_comm] using this hL hR hc z hz x hx (le_of_not_ge hxz)
  rcases le_total z c with hzc | hcz
  · exact hL x hx (hxz.trans hzc) z hz hzc
  · rcases le_total x c with hxc | hcx
    · calc |f x - f z| ≤ |f x - f c| + |f c - f z| := abs_sub_le _ _ _
        _ ≤ C * |x - c| + C * |c - z| :=
          add_le_add (hL x hx hxc c hc le_rfl) (hR c hc le_rfl z hz hcz)
        _ = C * |x - z| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxc), abs_of_nonpos (sub_nonpos.mpr hcz),
            abs_of_nonpos (sub_nonpos.mpr hxz)]; ring
    · exact hR x hx hcx z hz hcz

/-- Compatibility alias for `FreeKnotSpline.hatBasis`. -/
abbrev FiniteElement.globalHatBasis {N : ℕ} (y : Fin (N + 2) → ℝ) (i : Fin (N + 2))
    (x : ℝ) : ℝ :=
  FreeKnotSpline.hatBasis y i x

/-- Interior `P¹₀` hat basis function `φ_j` on `(N + 2)`-node mesh `y`,
defined as `FiniteElement.globalHatBasis y j.succ.castSucc`. -/
def nonlocalInteriorHat {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin N) (x : ℝ) : ℝ :=
  FiniteElement.globalHatBasis y j.succ.castSucc x

@[simp, grind =]
theorem nonlocalInteriorHat_apply {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin N) (x : ℝ) :
    nonlocalInteriorHat y j x = FiniteElement.globalHatBasis y j.succ.castSucc x := rfl

/-- Left-cell affine formula `(x - x_{j-1}) / (x_j - x_{j-1})` on `[x_{j-1}, x_j]`. -/
theorem nonlocalInteriorHat_eq_left_of_mem_Icc {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (y j.castSucc.castSucc) (y j.succ.castSucc)) :
    nonlocalInteriorHat y j x =
      (x - y j.castSucc.castSucc) / (y j.succ.castSucc - y j.castSucc.castSucc) := by
  have hx' : x ∈ FiniteElement.elemCell y j.castSucc := by
    rw [FiniteElement.elemCell_def, Fin.succ_castSucc]; exact hx
  have h := FiniteElement.hatBasis_eq_linearLagrangeShape hy j.castSucc 1 hx'
  rw [FiniteElement.p1LocalToGlobal_one, Fin.succ_castSucc,
    FiniteElement.linearLagrangeShape_one] at h
  exact h

/-- Right-cell affine formula `(x_{j+1} - x) / (x_{j+1} - x_j)` on `[x_j, x_{j+1}]`. -/
theorem nonlocalInteriorHat_eq_right_of_mem_Icc {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (y j.succ.castSucc) (y j.succ.succ)) :
    nonlocalInteriorHat y j x =
      (y j.succ.succ - x) / (y j.succ.succ - y j.succ.castSucc) := by
  have hx' : x ∈ FiniteElement.elemCell y j.succ := FiniteElement.mem_elemCell_iff.mpr hx
  have h := FiniteElement.hatBasis_eq_linearLagrangeShape hy j.succ 0 hx'
  rw [FiniteElement.p1LocalToGlobal_zero, FiniteElement.linearLagrangeShape_zero] at h
  exact h

/-- Kronecker delta property at interior nodes: `φ_j(x_k) = δ_{jk}` for `j, k : Fin N`. -/
theorem nonlocalInteriorHat_knot {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (j k : Fin N) :
    nonlocalInteriorHat y j (y k.succ.castSucc) = if j = k then 1 else 0 := by
  rw [nonlocalInteriorHat_apply, FiniteElement.globalHatBasis, FreeKnotSpline.hatBasis_knot hy]
  simp

/-- `nonlocalInteriorHat y j` vanishes outside `[x_{j-1}, x_{j+1}]`. -/
theorem nonlocalInteriorHat_eq_zero_of_notMem {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) {x : ℝ} (hx : x ∉ Set.Icc (y j.castSucc.castSucc) (y j.succ.succ)) :
    nonlocalInteriorHat y j x = 0 := by
  by_cases hx_ab : x ∈ Set.Icc (y 0) (y (Fin.last (N + 1)))
  · have hsub : Order.IsIntervalSubdivision y (y 0) (y (Fin.last (N + 1))) :=
      Order.isIntervalSubdivision_iff.mpr ⟨hy.monotone, rfl, rfl⟩
    rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N), Set.mem_iUnion] at hx_ab
    obtain ⟨e, he⟩ := hx_ab
    have h1 : j.succ.castSucc ≠ e.castSucc := fun heq ↦ by
      have : e = j.succ := Fin.castSucc_injective _ heq.symm; subst this
      exact hx ⟨(hy (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)).le.trans he.1,
        he.2⟩
    have h2 : j.succ.castSucc ≠ e.succ := fun heq ↦ by
      have : e = j.castSucc := Fin.succ_injective _ (by rw [Fin.succ_castSucc]; exact heq.symm)
      subst this
      exact hx ⟨he.1, he.2.trans (by
        rw [Fin.succ_castSucc]; exact (hy j.succ.castSucc_lt_succ).le)⟩
    exact FreeKnotSpline.hatBasis_eq_zero_of_mem_Icc_of_ne hy h1 h2 he
  · exact FreeKnotSpline.hatBasis_eq_zero_of_notMem y j.succ.castSucc hx_ab

/-- `nonlocalInteriorHat y j` vanishes outside `(x_{j-1}, x_{j+1})`. -/
theorem nonlocalInteriorHat_eq_zero_of_notMem_Ioo {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) {x : ℝ} (hx : x ∉ Set.Ioo (y j.castSucc.castSucc) (y j.succ.succ)) :
    nonlocalInteriorHat y j x = 0 := by
  by_cases hx_icc : x ∈ Set.Icc (y j.castSucc.castSucc) (y j.succ.succ)
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with hle | hge
    · rw [le_antisymm hle hx_icc.1, nonlocalInteriorHat_apply, FiniteElement.globalHatBasis,
        FreeKnotSpline.hatBasis_knot hy]
      exact ite_eq_right (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ).ne'
    · rw [le_antisymm hx_icc.2 hge, nonlocalInteriorHat_apply, FiniteElement.globalHatBasis,
        FreeKnotSpline.hatBasis_knot hy]
      exact ite_eq_right Fin.castSucc_lt_succ.ne
  · exact nonlocalInteriorHat_eq_zero_of_notMem hy j hx_icc

/-- On an interval subdivision `y` of `[a, b]`, `nonlocalInteriorHat y j` vanishes outside
`(a, b)`. -/
theorem nonlocalInteriorHat_eq_zero_of_notMem_domain {N : ℕ} {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (j : Fin N) {x : ℝ} (hx : x ∉ Set.Ioo a b) :
    nonlocalInteriorHat y j x = 0 := by
  refine nonlocalInteriorHat_eq_zero_of_notMem_Ioo hy.strictMono j fun hmem ↦ hx ?_
  have h0 : a ≤ y j.castSucc.castSucc :=
    hy.isIntervalSubdivision.apply_zero ▸ hy.strictMono.monotone (Fin.zero_le _)
  have hl : y j.succ.succ ≤ b :=
    hy.isIntervalSubdivision.apply_last ▸ hy.strictMono.monotone (Fin.le_last _)
  exact ⟨h0.trans_lt hmem.1, hmem.2.trans_le hl⟩

/-- Nonnegativity `0 ≤ nonlocalInteriorHat y j x` and upper bound `≤ 1`. -/
theorem nonlocalInteriorHat_nonneg {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) (x : ℝ) : 0 ≤ nonlocalInteriorHat y j x :=
  FreeKnotSpline.hatBasis_nonneg hy j.succ.castSucc x

/-- Upper bound `nonlocalInteriorHat y j x ≤ 1`. -/
theorem nonlocalInteriorHat_le_one {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) (x : ℝ) : nonlocalInteriorHat y j x ≤ 1 :=
  FreeKnotSpline.hatBasis_le_one hy j.succ.castSucc x

/-- Global continuity on `ℝ` of `nonlocalInteriorHat y j`. -/
theorem continuous_nonlocalInteriorHat {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) : Continuous (nonlocalInteriorHat y j) := by
  have hi0 : j.succ.castSucc ≠ 0 := by rw [Fin.ne_iff_vne]; simp [Fin.val_castSucc, Fin.val_succ]
  have hil : j.succ.castSucc ≠ Fin.last (N + 1) := by
    rw [Fin.ne_iff_vne]; simp [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega
  exact FreeKnotSpline.continuous_hatBasis hy hi0 hil

/-- Explicit global Lipschitz constant `max (h_j⁻¹) (h_{j+1}⁻¹)` for `nonlocalInteriorHat y j`. -/
theorem nonlocalInteriorHat_abs_sub_le {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) (x z : ℝ) :
    |nonlocalInteriorHat y j x - nonlocalInteriorHat y j z| ≤
      max (y j.succ.castSucc - y j.castSucc.castSucc)⁻¹
        (y j.succ.succ - y j.succ.castSucc)⁻¹ * |x - z| := by
  let xL := y j.castSucc.castSucc; let xM := y j.succ.castSucc; let xR := y j.succ.succ
  let C := max (xM - xL)⁻¹ (xR - xM)⁻¹
  have hLM : xL < xM := hy (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)
  have hMR : xM < xR := hy j.succ.castSucc_lt_succ
  have hC : 0 ≤ C := le_max_of_le_left (inv_nonneg.mpr (sub_pos.mpr hLM).le)
  have hz0 : ∀ u, u ≤ xL ∨ xR ≤ u → nonlocalInteriorHat y j u = 0 := fun u hu ↦
    nonlocalInteriorHat_eq_zero_of_notMem_Ioo hy j fun h ↦
      hu.elim (not_lt_of_ge · h.1) (not_lt_of_ge · h.2)
  refine abs_sub_le_of_split_on (P := fun _ ↦ True) (c := xL) ?_ ?_ trivial x trivial z trivial
  · intro u _ hu v _ hv
    rw [hz0 u (Or.inl hu), hz0 v (Or.inl hv), sub_self, abs_zero]
    exact mul_nonneg hC (abs_nonneg _)
  · refine fun u _ huL v _ hvL ↦
      abs_sub_le_of_split_on (P := (xL ≤ ·)) (c := xM) ?_ ?_ hLM.le u huL v hvL
    · intro u huL huM v hvL hvM
      rw [nonlocalInteriorHat_eq_left_of_mem_Icc hy j ⟨huL, huM⟩,
        nonlocalInteriorHat_eq_left_of_mem_Icc hy j ⟨hvL, hvM⟩]
      have heq : (u - xL) / (xM - xL) - (v - xL) / (xM - xL) = (xM - xL)⁻¹ * (u - v) := by
        field_simp [(sub_pos.mpr hLM).ne']; ring
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hLM))]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    · refine fun u huL huM v hvL hvM ↦ abs_sub_le_of_split_on
        (P := fun u ↦ xL ≤ u ∧ xM ≤ u) (c := xR) ?_ ?_ ⟨(hLM.trans hMR).le, hMR.le⟩
        u ⟨huL, huM⟩ v ⟨hvL, hvM⟩
      · intro u ⟨_, huM⟩ huR v ⟨_, hvM⟩ hvR
        rw [nonlocalInteriorHat_eq_right_of_mem_Icc hy j ⟨huM, huR⟩,
          nonlocalInteriorHat_eq_right_of_mem_Icc hy j ⟨hvM, hvR⟩]
        have heq : (xR - u) / (xR - xM) - (xR - v) / (xR - xM) = -(xR - xM)⁻¹ * (u - v) := by
          field_simp [(sub_pos.mpr hMR).ne']; ring
        rw [heq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (sub_pos.mpr hMR))]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      · intro u _ huR v _ hvR
        rw [hz0 u (Or.inr huR), hz0 v (Or.inr hvR), sub_self, abs_zero]
        exact mul_nonneg hC (abs_nonneg _)

/-- `nonlocalInteriorHat y j` is globally `LipschitzWith` on `ℝ`. -/
theorem nonlocalInteriorHat_lipschitzWith {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) :
    LipschitzWith (Real.toNNReal (max (y j.succ.castSucc - y j.castSucc.castSucc)⁻¹
      (y j.succ.succ - y j.succ.castSucc)⁻¹)) (nonlocalInteriorHat y j) := by
  refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
  have hL : 0 < y j.succ.castSucc - y j.castSucc.castSucc := sub_pos.mpr (by
    rw [← Fin.succ_castSucc]; exact hy j.castSucc.castSucc_lt_succ)
  have hnn : 0 ≤ max (y j.succ.castSucc - y j.castSucc.castSucc)⁻¹
      (y j.succ.succ - y j.succ.castSucc)⁻¹ := le_max_of_le_left (inv_nonneg.mpr hL.le)
  simpa only [Real.dist_eq, Real.coe_toNNReal _ hnn] using nonlocalInteriorHat_abs_sub_le hy j x z

/-- `nonlocalInteriorHat y j` has compact support contained in `[x_{j-1}, x_{j+1}]`. -/
theorem hasCompactSupport_nonlocalInteriorHat {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j : Fin N) : HasCompactSupport (nonlocalInteriorHat y j) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
    by_contra fun hnot ↦ hx (nonlocalInteriorHat_eq_zero_of_notMem hy j hnot)

/-- Conforming `P¹₀` finite element subspace `V_h^0 = span {φ_1, …, φ_N}`. -/
def nonlocalFESpace {N : ℕ} (y : Fin (N + 2) → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (nonlocalInteriorHat y))

theorem nonlocalFESpace_def {N : ℕ} (y : Fin (N + 2) → ℝ) :
    nonlocalFESpace y = Submodule.span ℝ (Set.range (nonlocalInteriorHat y)) := rfl

theorem nonlocalInteriorHat_mem_nonlocalFESpace {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin N) :
    nonlocalInteriorHat y j ∈ nonlocalFESpace y :=
  Submodule.subset_span ⟨j, rfl⟩

/-- Characterization of `nonlocalFESpace y` by explicit linear combinations of `φ_j`. -/
theorem mem_nonlocalFESpace_iff_exists_expansion {N : ℕ} {y : Fin (N + 2) → ℝ} {u : ℝ → ℝ} :
    u ∈ nonlocalFESpace y ↔
      ∃ c : Fin N → ℝ, u = fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x := by
  rw [nonlocalFESpace_def, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨c, by ext x; simp⟩

/-- Linear independence over `ℝ` of `{nonlocalInteriorHat y j : j : Fin N}`. -/
theorem linearIndependent_nonlocalInteriorHat {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    LinearIndependent ℝ (nonlocalInteriorHat y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have he := congr_fun hc (y k.succ.castSucc)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [Finset.sum_eq_single k] at he
  · rw [nonlocalInteriorHat_knot hy k k, ite_eq_left rfl, mul_one] at he; exact he
  · exact fun j _ hjk ↦ by rw [nonlocalInteriorHat_knot hy j k, ite_eq_right hjk, mul_zero]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Canonical `ℝ`-basis of `nonlocalFESpace y` indexed by `Fin N`. -/
def nonlocalFEBasis {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    Module.Basis (Fin N) ℝ (nonlocalFESpace y) :=
  Module.Basis.mk
    (v := fun j ↦ ⟨nonlocalInteriorHat y j, nonlocalInteriorHat_mem_nonlocalFESpace y j⟩)
    (LinearIndependent.of_comp (Submodule.subtype _) (linearIndependent_nonlocalInteriorHat hy))
    (by
      rintro ⟨u, hu⟩ -
      obtain ⟨c, rfl⟩ := mem_nonlocalFESpace_iff_exists_expansion.mp hu
      rw [show (⟨fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x, hu⟩ :
          nonlocalFESpace y) = ∑ j : Fin N, c j •
            ⟨nonlocalInteriorHat y j, nonlocalInteriorHat_mem_nonlocalFESpace y j⟩ from
        Subtype.ext (by ext x; simp)]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

@[simp, grind =]
theorem nonlocalFEBasis_apply {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (j : Fin N)
    (x : ℝ) : (nonlocalFEBasis hy j : ℝ → ℝ) x = nonlocalInteriorHat y j x := by
  rw [nonlocalFEBasis, Module.Basis.mk_apply]

/-- Dimension `Module.finrank ℝ (nonlocalFESpace y) = N`. -/
theorem finrank_nonlocalFESpace {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    Module.finrank ℝ (nonlocalFESpace y) = N := by
  rw [Module.finrank_eq_card_basis (nonlocalFEBasis hy), Fintype.card_fin]

/-- Any `u ∈ nonlocalFESpace y` on a subdivision of `[a, b]` vanishes outside `(a, b)`. -/
theorem eq_zero_of_notMem_domain_of_mem_nonlocalFESpace {N : ℕ} {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) {u : ℝ → ℝ} (hu : u ∈ nonlocalFESpace y)
    {x : ℝ} (hx : x ∉ Set.Ioo a b) : u x = 0 := by
  obtain ⟨c, rfl⟩ := mem_nonlocalFESpace_iff_exists_expansion.mp hu
  exact Finset.sum_eq_zero fun j _ ↦
    by rw [nonlocalInteriorHat_eq_zero_of_notMem_domain hy j hx, mul_zero]

/-- Any `u ∈ nonlocalFESpace y` is continuous on `ℝ`. -/
theorem continuous_of_mem_nonlocalFESpace {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    {u : ℝ → ℝ} (hu : u ∈ nonlocalFESpace y) : Continuous u := by
  obtain ⟨c, rfl⟩ := mem_nonlocalFESpace_iff_exists_expansion.mp hu
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_nonlocalInteriorHat hy j)

/-- Any `u ∈ nonlocalFESpace y` has compact support on `ℝ`. -/
theorem hasCompactSupport_of_mem_nonlocalFESpace {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {u : ℝ → ℝ} (hu : u ∈ nonlocalFESpace y) : HasCompactSupport u := by
  obtain ⟨c, rfl⟩ := mem_nonlocalFESpace_iff_exists_expansion.mp hu
  rw [show (fun x : ℝ ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x) =
      ∑ j : Fin N, (fun _ : ℝ ↦ c j) • nonlocalInteriorHat y j by ext x; simp]
  exact HasCompactSupport.finset_sum fun j _ ↦
    (hasCompactSupport_nonlocalInteriorHat hy j).smul_left

/-- Any `u ∈ nonlocalFESpace y` is globally Lipschitz on `ℝ`. -/
theorem exists_lipschitzWith_of_mem_nonlocalFESpace {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {u : ℝ → ℝ} (hu : u ∈ nonlocalFESpace y) :
    ∃ K : ℝ≥0, LipschitzWith K u := by
  obtain ⟨c, rfl⟩ := mem_nonlocalFESpace_iff_exists_expansion.mp hu
  let C : Fin N → ℝ := fun j ↦
    max (y j.succ.castSucc - y j.castSucc.castSucc)⁻¹ (y j.succ.succ - y j.succ.castSucc)⁻¹
  have hC_nn : ∀ j, 0 ≤ C j := fun j ↦ le_max_of_le_left (inv_nonneg.mpr (sub_pos.mpr (by
    rw [← Fin.succ_castSucc]; exact hy j.castSucc.castSucc_lt_succ)).le)
  have hK_nn : 0 ≤ ∑ j : Fin N, |c j| * C j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hC_nn j)
  refine ⟨Real.toNNReal (∑ j : Fin N, |c j| * C j), LipschitzWith.of_dist_le_mul fun x z ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK_nn]
  calc |∑ j, c j * nonlocalInteriorHat y j x - ∑ j, c j * nonlocalInteriorHat y j z|
      = |∑ j, c j * (nonlocalInteriorHat y j x - nonlocalInteriorHat y j z)| := by
        rw [← Finset.sum_sub_distrib]
        exact congrArg abs (Finset.sum_congr rfl fun j _ ↦ by ring)
    _ ≤ ∑ j, |c j * (nonlocalInteriorHat y j x - nonlocalInteriorHat y j z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |c j| * (C j * |x - z|) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (nonlocalInteriorHat_abs_sub_le hy j x z) (abs_nonneg _)
    _ = (∑ j, |c j| * C j) * |x - z| := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every interior hat basis function embeds into `FiniteElement.p1Submodule y`. -/
theorem nonlocalInteriorHat_mem_p1Submodule {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin N) :
    (fun x ↦ (nonlocalInteriorHat y j x : ℂ)) ∈ FiniteElement.p1Submodule y := by
  rw [FiniteElement.p1Submodule_def]
  exact Submodule.subset_span ⟨j.succ.castSucc, rfl⟩

/-- `u ∈ nonlocalFESpace y` iff its complexification lies in `FiniteElement.p1Submodule y` with
homogeneous Dirichlet endpoint values at `y 0` and `y (Fin.last (N + 1))`. -/
theorem mem_nonlocalFESpace_iff_mem_p1Submodule {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {u : ℝ → ℝ} :
    u ∈ nonlocalFESpace y ↔
      (fun x ↦ (u x : ℂ)) ∈ FiniteElement.p1Submodule y ∧
        u (y 0) = 0 ∧ u (y (Fin.last (N + 1))) = 0 := by
  constructor
  · intro hu; obtain ⟨c, rfl⟩ := mem_nonlocalFESpace_iff_exists_expansion.mp hu
    have hmem : (fun x ↦ ((∑ j : Fin N, c j * nonlocalInteriorHat y j x : ℝ) : ℂ)) ∈
        FiniteElement.p1Submodule y := by
      rw [show (fun x ↦ ((∑ j : Fin N, c j * nonlocalInteriorHat y j x : ℝ) : ℂ)) =
          ∑ j : Fin N, (c j : ℂ) • fun x ↦ (nonlocalInteriorHat y j x : ℂ) from by
        ext x; simp [Complex.ofReal_sum]]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (nonlocalInteriorHat_mem_p1Submodule y j)
    refine ⟨hmem, Finset.sum_eq_zero fun j _ ↦ ?_, Finset.sum_eq_zero fun j _ ↦ ?_⟩
    · have hne : j.succ.castSucc ≠ 0 := by
        rw [Fin.ne_iff_vne]; simp [Fin.val_castSucc, Fin.val_succ]
      rw [nonlocalInteriorHat_apply, FiniteElement.globalHatBasis,
        FreeKnotSpline.hatBasis_knot hy, ite_eq_right hne, mul_zero]
    · have hne : j.succ.castSucc ≠ Fin.last (N + 1) := by
        rw [Fin.ne_iff_vne]; simp [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega
      rw [nonlocalInteriorHat_apply, FiniteElement.globalHatBasis,
        FreeKnotSpline.hatBasis_knot hy, ite_eq_right hne, mul_zero]
  · rintro ⟨hu_p1, hu0, hul⟩
    obtain ⟨p, hp⟩ := FiniteElement.mem_p1Submodule_iff_exists_expansion.mp hu_p1
    have hp_knot : ∀ i : Fin (N + 2), p i = (u (y i) : ℂ) := fun i ↦ by
      have h := (congr_fun hp (y i)).symm
      rwa [FiniteElement.globalHatExpansion_knot hy p i] at h
    refine mem_nonlocalFESpace_iff_exists_expansion.mpr ⟨fun j ↦ u (y j.succ.castSucc), ?_⟩
    ext x
    have hx := congrArg Complex.re (congr_fun hp x)
    simp only [FiniteElement.globalHatExpansion_apply, hp_knot, Complex.re_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hx
    rw [hx, Fin.sum_univ_succ, hu0, zero_mul, zero_add, Fin.sum_univ_castSucc,
      Fin.succ_last, hul, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc, nonlocalInteriorHat_apply]

end FiniteElementSpace

/-! ### 4. Bilinear Forms, Stiffness Matrices & Green Bridge -/

section BilinearForms

/-- Bounded-domain nonlocal bilinear form `A_δ(u, v)` on `Ω = (a, b)`. -/
def nonlocalBilinΩ (a b δ : ℝ) (ρ : ℝ → ℝ) (u v : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in a..b, ∫ s in (-δ)..δ, (u (x + s) - u x) * (v (x + s) - v x) * ρ |s|

@[simp, grind =]
theorem nonlocalBilinΩ_apply (a b δ : ℝ) (ρ u v : ℝ → ℝ) :
    nonlocalBilinΩ a b δ ρ u v = (1 / 2 : ℝ) *
      ∫ x in a..b, ∫ s in (-δ)..δ, (u (x + s) - u x) * (v (x + s) - v x) * ρ |s| := rfl

/-- Symmetry `nonlocalBilinΩ a b δ ρ u v = nonlocalBilinΩ a b δ ρ v u`. -/
theorem nonlocalBilinΩ_comm (a b δ : ℝ) (ρ u v : ℝ → ℝ) :
    nonlocalBilinΩ a b δ ρ u v = nonlocalBilinΩ a b δ ρ v u := by
  simp only [nonlocalBilinΩ_apply]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Bounded-domain nonlocal stiffness matrix `(S_δ)_{jk} = A_δ(φ_j, φ_k)`. -/
def nonlocalStiffnessΩ {N : ℕ} (a b δ : ℝ) (ρ : ℝ → ℝ) (y : Fin (N + 2) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ nonlocalBilinΩ a b δ ρ (nonlocalInteriorHat y j) (nonlocalInteriorHat y k)

@[simp, grind =]
theorem nonlocalStiffnessΩ_apply {N : ℕ} (a b δ : ℝ) (ρ : ℝ → ℝ) (y : Fin (N + 2) → ℝ)
    (j k : Fin N) :
    nonlocalStiffnessΩ a b δ ρ y j k =
      nonlocalBilinΩ a b δ ρ (nonlocalInteriorHat y j) (nonlocalInteriorHat y k) := rfl

/-- Symmetry of `nonlocalStiffnessΩ a b δ ρ y`. -/
theorem isSymm_nonlocalStiffnessΩ {N : ℕ} (a b δ : ℝ) (ρ : ℝ → ℝ) (y : Fin (N + 2) → ℝ) :
    (nonlocalStiffnessΩ a b δ ρ y).IsSymm := by
  ext _ _
  exact nonlocalBilinΩ_comm a b δ ρ _ _

/-- Full-line nonlocal bilinear form `(1 / 2) ∫_ℝ ∫_{-δ}^δ (u(x+s) - u(x))(v(x+s) - v(x)) ρ|s|`. -/
def nonlocalBilinℝ (δ : ℝ) (ρ : ℝ → ℝ) (u v : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : ℝ, ∫ s in (-δ)..δ, (u (x + s) - u x) * (v (x + s) - v x) * ρ |s|

@[simp, grind =]
theorem nonlocalBilinℝ_apply (δ : ℝ) (ρ u v : ℝ → ℝ) :
    nonlocalBilinℝ δ ρ u v = (1 / 2 : ℝ) *
      ∫ x : ℝ, ∫ s in (-δ)..δ, (u (x + s) - u x) * (v (x + s) - v x) * ρ |s| := rfl

/-- Symmetry `nonlocalBilinℝ δ ρ u v = nonlocalBilinℝ δ ρ v u`. -/
theorem nonlocalBilinℝ_comm (δ : ℝ) (ρ u v : ℝ → ℝ) :
    nonlocalBilinℝ δ ρ u v = nonlocalBilinℝ δ ρ v u := by
  simp only [nonlocalBilinℝ_apply]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Full-line nonlocal stiffness matrix on `ℝ`. -/
def nonlocalStiffnessℝ {N : ℕ} (δ : ℝ) (ρ : ℝ → ℝ) (y : Fin (N + 2) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ nonlocalBilinℝ δ ρ (nonlocalInteriorHat y j) (nonlocalInteriorHat y k)

@[simp, grind =]
theorem nonlocalStiffnessℝ_apply {N : ℕ} (δ : ℝ) (ρ : ℝ → ℝ) (y : Fin (N + 2) → ℝ) (j k : Fin N) :
    nonlocalStiffnessℝ δ ρ y j k =
      nonlocalBilinℝ δ ρ (nonlocalInteriorHat y j) (nonlocalInteriorHat y k) := rfl

/-- Symmetry of `nonlocalStiffnessℝ δ ρ y`. -/
theorem isSymm_nonlocalStiffnessℝ {N : ℕ} (δ : ℝ) (ρ : ℝ → ℝ) (y : Fin (N + 2) → ℝ) :
    (nonlocalStiffnessℝ δ ρ y).IsSymm := by
  ext _ _
  exact nonlocalBilinℝ_comm δ ρ _ _

/-- Exact bridge between `nonlocalBilinℝ` and `TauCeti.PDE.nonlocalDirichletForm` under `0 ≤ δ`
and product integrability against `cutoffRadialKernel δ ρ`. -/
theorem nonlocalBilinℝ_eq_nonlocalDirichletForm {δ : ℝ} (hδ : 0 ≤ δ) (ρ u v : ℝ → ℝ)
    (hint : Integrable (fun z : ℝ × ℝ ↦
      (u z.1 - u z.2) * (v z.1 - v z.2) * cutoffRadialKernel δ ρ z.1 z.2) (volume.prod volume)) :
    nonlocalBilinℝ δ ρ u v =
      TauCeti.PDE.nonlocalDirichletForm volume (cutoffRadialKernel δ ρ) u v := by
  let F : ℝ × ℝ → ℝ := fun z ↦
    (u z.1 - u z.2) * (v z.1 - v z.2) * cutoffRadialKernel δ ρ z.1 z.2
  have hmp := measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
  have hint' : Integrable (fun p : ℝ × ℝ ↦ F (p.1, p.1 + p.2)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding).mpr hint
  have hcomp : ∫ p : ℝ × ℝ, F (p.1, p.1 + p.2) ∂(volume.prod volume) =
      ∫ z : ℝ × ℝ, F z ∂(volume.prod volume) :=
    hmp.integral_comp' (f := MeasurableEquiv.shearAddRight ℝ) F
  rw [TauCeti.PDE.nonlocalDirichletForm_apply, ← hcomp, integral_prod _ hint', nonlocalBilinℝ_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
    integral_congr_ae (indicator_Ioc_ae_eq_indicator_abs δ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [F]
  rw [cutoffRadialKernel_apply, show x - (x + s) = -s by ring, abs_neg]
  by_cases hs : 0 < |s| ∧ |s| < δ
  · have hmem : s ∈ {s : ℝ | 0 < |s| ∧ |s| < δ} := hs
    rw [Set.indicator_of_mem hmem, ite_eq_left hs]; ring
  · have hmem : s ∉ {s : ℝ | 0 < |s| ∧ |s| < δ} := hs
    rw [Set.indicator_of_notMem hmem, ite_eq_right hs, mul_zero]

/-- Green integration-by-parts bridge: `nonlocalBilinℝ δ ρ u v = -2 * ∫ x, L_δ u(x) v(x)` via
`TauCeti.PDE.IsSymmetricNonnegKernel.integrable_bilin_and_integral_nonlocalOperator_mul_eq`. -/
theorem nonlocalBilinℝ_eq_neg_two_mul_integral_nonlocalLaplacian_mul {δ : ℝ} (hδ : 0 ≤ δ)
    {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s) {u v : ℝ → ℝ}
    (hF : Integrable (fun z : ℝ × ℝ ↦
      (u z.1 - u z.2) * v z.1 * cutoffRadialKernel δ ρ z.1 z.2) (volume.prod volume)) :
    nonlocalBilinℝ δ ρ u v = -2 * ∫ x : ℝ, nonlocalLaplacian δ ρ u x * v x := by
  have hK := isSymmetricNonnegKernel_cutoffRadialKernel hρ
  obtain ⟨hint, -, hgreen⟩ := hK.integrable_bilin_and_integral_nonlocalOperator_mul_eq hF
  rw [nonlocalBilinℝ_eq_nonlocalDirichletForm hδ ρ u v hint, ← hgreen]
  have hslice : (fun x : ℝ ↦ nonlocalLaplacian δ ρ u x * v x) = fun x : ℝ ↦
      -(1 / 2 : ℝ) * (TauCeti.PDE.nonlocalOperator volume (cutoffRadialKernel δ ρ) u x * v x) := by
    ext x; rw [nonlocalLaplacian_eq_neg_half_nonlocalOperator hδ ρ u x]; ring
  rw [hslice, integral_const_mul]; ring

end BilinearForms

/-! ### 5. Integrability, Quadratic Forms, and Strict Positive Definiteness -/

section PositiveDefiniteness

/-- Symmetric second-moment integrability of `s ↦ s ^ 2 * ρ |s|` on `(-δ, δ]` from `[0, δ]`. -/
theorem integrableOn_sq_mul_abs_kernel {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * ρ |s|) (Set.Ioc (-δ) δ) volume := by
  have hpos : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ |s|) volume 0 δ := by
    refine hρ_int.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact Filter.Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le hδ] at hs; rw [abs_of_pos hs.1]
  have hneg' := hρ_int
  rw [IntervalIntegrable.iff_comp_neg, neg_zero] at hneg'
  have hneg : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ |s|) volume (-δ) 0 := by
    refine hneg'.symm.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact Filter.Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le (neg_nonpos.mpr hδ)] at hs; rw [neg_sq, abs_of_nonpos hs.2]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hneg.trans hpos)

private lemma aestronglyMeasurable_abs_kernel {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) :
    AEStronglyMeasurable (fun s : ℝ ↦ ρ |s|) (volume.restrict (Set.Ioc (-δ) δ)) := by
  refine ((measurable_id.pow_const 2).inv.aestronglyMeasurable.mul
    (integrableOn_sq_mul_abs_kernel hδ hρ_int).aestronglyMeasurable).congr ?_
  filter_upwards [ae_ne_restrict (Set.Ioc (-δ) δ) 0] with s hs
  exact inv_mul_cancel_left₀ (pow_ne_zero 2 hs) (ρ |s|)

private lemma intervalIntegrable_nonlocalBilin_slice {δ : ℝ} (hδ : 0 ≤ δ) {ρ u v : ℝ → ℝ}
    {Ku Kv : ℝ≥0} (hu_lip : LipschitzWith Ku u) (hv_lip : LipschitzWith Kv v)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) (x : ℝ) :
    IntervalIntegrable (fun s ↦ (u (x + s) - u x) * (v (x + s) - v x) * ρ |s|) volume (-δ) δ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  have hcont : Continuous fun s : ℝ ↦ (u (x + s) - u x) * (v (x + s) - v x) :=
    ((hu_lip.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).mul
      ((hv_lip.continuous.comp (continuous_const.add continuous_id)).sub continuous_const)
  refine Integrable.mono'
    ((integrableOn_sq_mul_abs_kernel hδ hρ_int).norm.const_mul ((Ku : ℝ) * Kv))
    (hcont.aestronglyMeasurable.mul (aestronglyMeasurable_abs_kernel hδ hρ_int))
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hdu : |u (x + s) - u x| ≤ Ku * |s| := by
    simpa [Real.dist_eq, add_sub_cancel_left] using hu_lip.dist_le_mul (x + s) x
  have hdv : |v (x + s) - v x| ≤ Kv * |s| := by
    simpa [Real.dist_eq, add_sub_cancel_left] using hv_lip.dist_le_mul (x + s) x
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s)]
  calc |u (x + s) - u x| * |v (x + s) - v x| * |ρ (|s|)|
      ≤ (Ku * |s|) * (Kv * |s|) * |ρ (|s|)| := mul_le_mul_of_nonneg_right
        (mul_le_mul hdu hdv (abs_nonneg _) (mul_nonneg Ku.coe_nonneg (abs_nonneg _))) (abs_nonneg _)
    _ = ((Ku : ℝ) * Kv) * (s ^ 2 * |ρ (|s|)|) := by rw [← sq_abs s]; ring

/-- Joint integrability of `(x, s) ↦ (u(x+s) - u(x))(v(x+s) - v(x)) ρ|s|` on `ℝ × (-δ, δ]`
for compactly supported Lipschitz functions `u, v`. -/
theorem integrable_nonlocalBilin_shift_univ {δ : ℝ} (hδ : 0 ≤ δ) {ρ u v : ℝ → ℝ}
    {Ku Kv : ℝ≥0} (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith Ku u)
    (hv_supp : HasCompactSupport v) (hv_lip : LipschitzWith Kv v)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) :
    Integrable (fun p : ℝ × ℝ ↦ (u (p.1 + p.2) - u p.1) * (v (p.1 + p.2) - v p.1) * ρ |p.2|)
      (volume.prod (volume.restrict (Set.Ioc (-δ) δ))) := by
  obtain ⟨Ru, hRu⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hu_supp.isCompact.isBounded
  obtain ⟨Rv, hRv⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hv_supp.isCompact.isBounded
  let R := max (max Ru Rv) 0
  have hRu' : tsupport u ⊆ Metric.closedBall 0 R :=
    hRu.trans (Metric.closedBall_subset_closedBall ((le_max_left Ru Rv).trans (le_max_left _ 0)))
  have hRv' : tsupport v ⊆ Metric.closedBall 0 R :=
    hRv.trans (Metric.closedBall_subset_closedBall ((le_max_right Ru Rv).trans (le_max_left _ 0)))
  have hmaj : Integrable (fun p : ℝ × ℝ ↦
      (Set.Icc (-(R + δ)) (R + δ)).indicator (fun _ ↦ (Ku : ℝ) * Kv) p.1 * ‖p.2 ^ 2 * ρ |p.2|‖)
      (volume.prod (volume.restrict (Set.Ioc (-δ) δ))) :=
    (continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc).mul_prod
      (integrableOn_sq_mul_abs_kernel hδ hρ_int).norm
  have hcont : Continuous fun p : ℝ × ℝ ↦ (u (p.1 + p.2) - u p.1) * (v (p.1 + p.2) - v p.1) :=
    ((hu_lip.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hu_lip.continuous.comp continuous_fst)).mul
      ((hv_lip.continuous.comp (continuous_fst.add continuous_snd)).sub
        (hv_lip.continuous.comp continuous_fst))
  refine Integrable.mono' hmaj (hcont.aestronglyMeasurable.mul
    ((aestronglyMeasurable_abs_kernel hδ hρ_int).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  have hp2 : |p.2| ≤ δ := abs_le.mpr ⟨hp.1.le, hp.2⟩
  by_cases hp1 : p.1 ∈ Set.Icc (-(R + δ)) (R + δ)
  · rw [Set.indicator_of_mem hp1]
    have hdu : |u (p.1 + p.2) - u p.1| ≤ Ku * |p.2| := by
      simpa [Real.dist_eq, add_sub_cancel_left] using hu_lip.dist_le_mul (p.1 + p.2) p.1
    have hdv : |v (p.1 + p.2) - v p.1| ≤ Kv * |p.2| := by
      simpa [Real.dist_eq, add_sub_cancel_left] using hv_lip.dist_le_mul (p.1 + p.2) p.1
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg p.2)]
    calc |u (p.1 + p.2) - u p.1| * |v (p.1 + p.2) - v p.1| * |ρ (|p.2|)|
        ≤ (Ku * |p.2|) * (Kv * |p.2|) * |ρ (|p.2|)| := mul_le_mul_of_nonneg_right
          (mul_le_mul hdu hdv (abs_nonneg _) (mul_nonneg Ku.coe_nonneg (abs_nonneg _)))
          (abs_nonneg _)
      _ = ((Ku : ℝ) * Kv) * (p.2 ^ 2 * |ρ (|p.2|)|) := by rw [← sq_abs p.2]; ring
  · have hgt : R + δ < |p.1| := lt_of_not_ge (mt abs_le.mp hp1)
    have hzero {w : ℝ → ℝ} (hw : tsupport w ⊆ Metric.closedBall 0 R) {z : ℝ} (hz : R < |z|) :
        w z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      not_le_of_gt hz (by simpa [Metric.mem_closedBall, Real.dist_eq] using hw hm)
    have htri : |p.1 - 0| ≤ |p.1 - (p.1 + p.2)| + |(p.1 + p.2) - 0| := abs_sub_le _ _ _
    simp only [sub_zero, sub_add_cancel_left, abs_neg] at htri
    have hp12 : R < |p.1 + p.2| := by linarith
    have hu1 : u p.1 = 0 := hzero hRu' (by linarith)
    have hu2 : u (p.1 + p.2) = 0 := hzero hRu' hp12
    have hv1 : v p.1 = 0 := hzero hRv' (by linarith)
    have hv2 : v (p.1 + p.2) = 0 := hzero hRv' hp12
    rw [hu1, hu2, hv1, hv2, Set.indicator_of_notMem hp1]
    simp

/-- Joint integrability of `(x, s) ↦ (u(x+s) - u(x))(v(x+s) - v(x)) ρ|s|` on
`uIoc a b × (-δ, δ]`. -/
theorem integrable_nonlocalBilin_shift_uIoc {a b δ : ℝ} (hδ : 0 ≤ δ) {ρ u v : ℝ → ℝ}
    {Ku Kv : ℝ≥0} (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith Ku u)
    (hv_supp : HasCompactSupport v) (hv_lip : LipschitzWith Kv v)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) :
    Integrable (fun p : ℝ × ℝ ↦ (u (p.1 + p.2) - u p.1) * (v (p.1 + p.2) - v p.1) * ρ |p.2|)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.Ioc (-δ) δ))) :=
  (integrable_nonlocalBilin_shift_univ hδ hu_supp hu_lip hv_supp hv_lip hρ_int).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)

/-- Joint product integrability against `cutoffRadialKernel δ ρ` on `ℝ × ℝ`. -/
theorem integrable_nonlocalBilin_prod_cutoffRadialKernel {δ : ℝ} (hδ : 0 ≤ δ) {ρ u v : ℝ → ℝ}
    {Ku Kv : ℝ≥0} (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith Ku u)
    (hv_supp : HasCompactSupport v) (hv_lip : LipschitzWith Kv v)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) :
    Integrable (fun z : ℝ × ℝ ↦
      (u z.1 - u z.2) * (v z.1 - v z.2) * cutoffRadialKernel δ ρ z.1 z.2)
      (volume.prod volume) := by
  rw [← (measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)).integrable_comp_emb
    (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding]
  have hint_shift : Integrable
      ((Set.univ ×ˢ Set.Ioc (-δ) δ).indicator fun p : ℝ × ℝ ↦
        (u (p.1 + p.2) - u p.1) * (v (p.1 + p.2) - v p.1) * ρ |p.2|)
      (volume.prod volume) := by
    rw [integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioc),
      IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact integrable_nonlocalBilin_shift_univ hδ hu_supp hu_lip hv_supp hv_lip hρ_int
  refine hint_shift.congr ?_
  have hnull : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ ({0, δ} : Set ℝ) := by
    rw [ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) ((Set.toFinite ({0, δ} : Set ℝ)).measure_zero volume)
    simp only [Set.mem_ofPred_eq, not_not] at hs
    exact hs
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hnull] with p hp
  dsimp only [Function.comp_apply]
  have hmem : p ∈ Set.univ ×ˢ Set.Ioc (-δ) δ ↔ 0 < |p.2| ∧ |p.2| < δ := by
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioc, abs_pos, abs_lt]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp
    exact ⟨fun h ↦ ⟨hp.1, h.1, lt_of_le_of_ne h.2 hp.2⟩, fun h ↦ ⟨h.2.1, h.2.2.le⟩⟩
  rw [cutoffRadialKernel_apply, show p.1 - (p.1 + p.2) = -p.2 by ring, abs_neg]
  by_cases h : p ∈ Set.univ ×ˢ Set.Ioc (-δ) δ
  · rw [Set.indicator_of_mem h, ite_eq_left (hmem.mp h)]; ring
  · rw [Set.indicator_of_notMem h, ite_eq_right (mt hmem.mpr h), mul_zero]

private lemma nonlocalBilin_slice_expansion {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (c : Fin N → ℝ) (x : ℝ) :
    (∫ s in (-δ)..δ, ((∑ j : Fin N, c j * nonlocalInteriorHat y j (x + s)) -
        (∑ j : Fin N, c j * nonlocalInteriorHat y j x)) *
        ((∑ k : Fin N, c k * nonlocalInteriorHat y k (x + s)) -
        (∑ k : Fin N, c k * nonlocalInteriorHat y k x)) * ρ |s|) =
      ∑ j : Fin N, ∑ k : Fin N, c j * c k * ∫ s in (-δ)..δ,
        (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s| := by
  have hslice : ∀ j k : Fin N,
      IntervalIntegrable (fun s ↦
        (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|) volume (-δ) δ :=
    fun j k ↦ intervalIntegrable_nonlocalBilin_slice hδ
      (nonlocalInteriorHat_lipschitzWith hy j) (nonlocalInteriorHat_lipschitzWith hy k) hρ_int x
  have hsum : ∀ s : ℝ,
      ((∑ j : Fin N, c j * nonlocalInteriorHat y j (x + s)) -
        (∑ j : Fin N, c j * nonlocalInteriorHat y j x)) *
        ((∑ k : Fin N, c k * nonlocalInteriorHat y k (x + s)) -
        (∑ k : Fin N, c k * nonlocalInteriorHat y k x)) * ρ |s| =
      ∑ j : Fin N, ∑ k : Fin N, c j * c k *
        ((nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|) := fun s ↦ by
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [intervalIntegral.integral_congr fun s _ ↦ hsum s]
  rw [intervalIntegral.integral_finsetSum
    (f := fun j s ↦ ∑ k : Fin N, c j * c k *
      ((nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|))
    fun j _ ↦ intervalIntegrable_iff.mpr (integrable_finsetSum Finset.univ fun k _ ↦
      ((hslice j k).const_mul (c j * c k)).def')]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hslice j k).const_mul (c j * c k)]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- Quadratic form expansion `c ⬝ᵥ (nonlocalStiffnessΩ a b δ ρ y *ᵥ c) = nonlocalBilinΩ a b δ ρ u u`
for `u = ∑ j, c j * φ_j`. -/
theorem dotProduct_nonlocalStiffnessΩ_mulVec {N : ℕ} (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (c : Fin N → ℝ) :
    c ⬝ᵥ (nonlocalStiffnessΩ a b δ ρ y *ᵥ c) =
      nonlocalBilinΩ a b δ ρ (fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x)
        (fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x) := by
  have hint : ∀ j k : Fin N,
      IntervalIntegrable (fun x ↦ ∫ s in (-δ)..δ,
        (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|) volume a b :=
    fun j k ↦ by
    have hprod := integrable_nonlocalBilin_shift_uIoc (a := a) (b := b) hδ
      (hasCompactSupport_nonlocalInteriorHat hy j) (nonlocalInteriorHat_lipschitzWith hy j)
      (hasCompactSupport_nonlocalInteriorHat hy k) (nonlocalInteriorHat_lipschitzWith hy k) hρ_int
    rw [intervalIntegrable_iff, IntegrableOn]
    simpa only [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
      using hprod.integral_prod_left
  rw [nonlocalBilinΩ_apply]
  simp_rw [nonlocalBilin_slice_expansion hδ hρ_int hy c]
  rw [intervalIntegral.integral_finsetSum
      (f := fun j x ↦ ∑ k : Fin N, c j * c k * ∫ s in (-δ)..δ,
        (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|)
      fun j _ ↦ intervalIntegrable_iff.mpr (integrable_finsetSum Finset.univ fun k _ ↦
        ((hint j k).const_mul (c j * c k)).def'),
    Finset.mul_sum]
  symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hint j k).const_mul (c j * c k),
    Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, nonlocalStiffnessΩ_apply,
    nonlocalBilinΩ_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]; ring

/-- Quadratic form expansion `c ⬝ᵥ (nonlocalStiffnessℝ δ ρ y *ᵥ c) = nonlocalBilinℝ δ ρ u u`
for `u = ∑ j, c j * φ_j`. -/
theorem dotProduct_nonlocalStiffnessℝ_mulVec {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (c : Fin N → ℝ) :
    c ⬝ᵥ (nonlocalStiffnessℝ δ ρ y *ᵥ c) =
      nonlocalBilinℝ δ ρ (fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x)
        (fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x) := by
  have hint : ∀ j k : Fin N,
      Integrable (fun x : ℝ ↦ ∫ s in (-δ)..δ,
        (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|) volume :=
    fun j k ↦ by
    have hprod := integrable_nonlocalBilin_shift_univ hδ
      (hasCompactSupport_nonlocalInteriorHat hy j) (nonlocalInteriorHat_lipschitzWith hy j)
      (hasCompactSupport_nonlocalInteriorHat hy k) (nonlocalInteriorHat_lipschitzWith hy k) hρ_int
    simpa only [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
      using hprod.integral_prod_left
  rw [nonlocalBilinℝ_apply]
  simp_rw [nonlocalBilin_slice_expansion hδ hρ_int hy c]
  rw [integral_finsetSum Finset.univ
      (f := fun j x ↦ ∑ k : Fin N, c j * c k * ∫ s in (-δ)..δ,
        (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
        (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|)
      fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hint j k).const_mul (c j * c k),
    Finset.mul_sum]
  symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hint j k).const_mul (c j * c k), Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, nonlocalStiffnessℝ_apply,
    nonlocalBilinℝ_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]; ring

private lemma nonlocalBilin_inner_nonneg {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s) (u : ℝ → ℝ) (x : ℝ) :
    0 ≤ ∫ s in (-δ)..δ, (u (x + s) - u x) ^ 2 * ρ |s| := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_restrict (Set.Ioc (-δ) δ) δ]
    with s hs hs_ne
  by_cases hs0 : s = 0
  · simp [hs0]
  · exact mul_nonneg (sq_nonneg _)
      (hρ |s| ⟨abs_pos.mpr hs0, abs_lt.mpr ⟨hs.1, lt_of_le_of_ne hs.2 hs_ne⟩⟩)

/-- Positive semidefiniteness of `nonlocalStiffnessΩ a b δ ρ y`. -/
theorem posSemidef_nonlocalStiffnessΩ {N : ℕ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (nonlocalStiffnessΩ a b δ ρ y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_nonlocalStiffnessΩ a b δ ρ y), fun c ↦ ?_⟩
  let u : ℝ → ℝ := fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x
  rw [star_trivial, dotProduct_nonlocalStiffnessΩ_mulVec a b hδ hρ_int hy c, nonlocalBilinΩ_apply]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab fun x _ ↦ ?_)
  simpa only [← sq] using nonlocalBilin_inner_nonneg hδ hρ u x

/-- Positive semidefiniteness of `nonlocalStiffnessℝ δ ρ y`. -/
theorem posSemidef_nonlocalStiffnessℝ {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℝ → ℝ}
    (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (nonlocalStiffnessℝ δ ρ y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_nonlocalStiffnessℝ δ ρ y), fun c ↦ ?_⟩
  let u : ℝ → ℝ := fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x
  rw [star_trivial, dotProduct_nonlocalStiffnessℝ_mulVec hδ hρ_int hy c, nonlocalBilinℝ_apply]
  have hnn : ∀ x : ℝ, 0 ≤ ∫ s in (-δ)..δ, (u (x + s) - u x) * (u (x + s) - u x) * ρ |s| :=
    fun x ↦ by simpa only [← sq] using nonlocalBilin_inner_nonneg hδ hρ u x
  exact mul_nonneg (by norm_num) (integral_nonneg hnn)

/-- Strict positive definiteness (`PosDef`) of `nonlocalStiffnessΩ a b δ ρ y` under `0 < δ`,
`Order.IsStrictIntervalSubdivision y a b`, `0 ≤ ρ` on `(0, δ)`, second-moment integrability, and
positive measure of `{s ∈ (0, δ) | 0 < ρ s}`. -/
theorem posDef_nonlocalStiffnessΩ {N : ℕ} {a b δ : ℝ} (hδ : 0 < δ)
    {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    (hρ_pos : 0 < volume {s ∈ Set.Ioo 0 δ | 0 < ρ s})
    {y : Fin (N + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y a b) :
    (nonlocalStiffnessΩ a b δ ρ y).PosDef := by
  have hab : a < b := hy.lt_of_pos (Nat.succ_pos N)
  have hpsd := posSemidef_nonlocalStiffnessΩ hab.le hδ.le hρ hρ_int hy.strictMono
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.1, fun c hc ↦ lt_of_le_of_ne (by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg c) (fun hzero ↦ ?_)⟩
  let u : ℝ → ℝ := fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x
  have hu_mem : u ∈ nonlocalFESpace y := mem_nonlocalFESpace_iff_exists_expansion.mpr ⟨c, rfl⟩
  have hu_cont : Continuous u := continuous_of_mem_nonlocalFESpace hy.strictMono hu_mem
  have hu_supp : HasCompactSupport u :=
    hasCompactSupport_of_mem_nonlocalFESpace hy.strictMono hu_mem
  obtain ⟨Ku, hu_lip⟩ := exists_lipschitzWith_of_mem_nonlocalFESpace hy.strictMono hu_mem
  have hu_out : ∀ x ∉ Set.Ioo a b, u x = 0 :=
    fun x hx ↦ eq_zero_of_notMem_domain_of_mem_nonlocalFESpace hy hu_mem hx
  rw [star_trivial, dotProduct_nonlocalStiffnessΩ_mulVec a b hδ.le hρ_int hy.strictMono c] at hzero
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (u (p.1 + p.2) - u p.1) ^ 2 * ρ |p.2|)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc (-δ) δ))) := by
    simpa only [sq, Set.uIoc_of_le hab.le] using
      integrable_nonlocalBilin_shift_uIoc (a := a) (b := b) hδ.le hu_supp hu_lip hu_supp hu_lip
        hρ_int
  let H : ℝ → ℝ := fun s ↦ (∫ x in Set.Ioc a b, (u (x + s) - u x) ^ 2) * ρ |s|
  have hH_eq : ∀ s : ℝ, ∫ x in Set.Ioc a b, (u (x + s) - u x) ^ 2 * ρ |s| = H s :=
    fun s ↦ integral_mul_const (ρ |s|) _
  have hH_int0 : ∫ s in Set.Ioc (-δ) δ, H s = 0 := by
    have h1 : ∫ x in Set.Ioc a b, ∫ s in Set.Ioc (-δ) δ, (u (x + s) - u x) ^ 2 * ρ |s| = 0 := by
      simp only [nonlocalBilinΩ_apply, intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_of_le (by linarith : -δ ≤ δ), ← sq] at hzero
      linarith
    rw [← h1]
    simp_rw [← hH_eq]
    exact (integral_integral_swap (f := fun x s ↦ (u (x + s) - u x) ^ 2 * ρ |s|) hprod).symm
  have hH_int : IntegrableOn H (Set.Ioc (-δ) δ) volume :=
    hprod.integral_prod_right.congr (Filter.Eventually.of_forall hH_eq)
  have hH_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-δ) δ)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_restrict (Set.Ioc (-δ) δ) δ]
      with s hs hs_ne
    by_cases hs0 : s = 0
    · simp [H, hs0]
    · exact mul_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)
        (hρ |s| ⟨abs_pos.mpr hs0, abs_lt.mpr ⟨hs.1, lt_of_le_of_ne hs.2 hs_ne⟩⟩)
  have hH_ae : ∀ᵐ s ∂volume, s ∈ Set.Ioc (-δ) δ → H s = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).mp
      ((integral_eq_zero_iff_of_nonneg_ae hH_nn hH_int).mp hH_int0)
  have hZ_null : volume {s ∈ Set.Ioo 0 δ | H s ≠ 0} = 0 := by
    rw [ae_iff] at hH_ae
    refine measure_mono_null (fun s hs ↦ ?_) hH_ae
    simp only [Set.mem_ofPred_eq, not_imp] at hs ⊢
    exact ⟨⟨(neg_lt_zero.mpr hδ).trans hs.1.1, hs.1.2.le⟩, hs.2⟩
  have hex_s : ∃ s₀ ∈ Set.Ioo 0 δ, 0 < ρ s₀ ∧ H s₀ = 0 := by
    by_contra hnone; push Not at hnone
    have hsub : {s ∈ Set.Ioo 0 δ | 0 < ρ s} ⊆ {s ∈ Set.Ioo 0 δ | H s ≠ 0} :=
      fun s hs ↦ ⟨hs.1, hnone s hs.1 hs.2⟩
    exact hρ_pos.ne' (measure_mono_null hsub hZ_null)
  obtain ⟨s₀, hs₀_mem, hs₀_pos, hs₀_eq⟩ := hex_s
  dsimp only [H] at hs₀_eq
  rw [abs_of_pos hs₀_mem.1] at hs₀_eq
  have hint_x0 : ∫ x in a..b, (u (x + s₀) - u x) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact (mul_eq_zero.mp hs₀_eq).resolve_right hs₀_pos.ne'
  have hshift : ∀ x ∈ Set.Icc a b, u (x + s₀) = u x := fun x hx ↦ by
    have hcont_diff : ContinuousOn (fun t : ℝ ↦ (u (t + s₀) - u t) ^ 2) (Set.Icc a b) :=
      (((hu_cont.comp (continuous_id.add continuous_const)).sub hu_cont).pow 2).continuousOn
    by_contra hne
    exact (intervalIntegral.integral_pos hab hcont_diff
      (fun _ _ ↦ sq_nonneg _) ⟨x, hx, sq_pos_iff.mpr (sub_ne_zero.mpr hne)⟩).ne' hint_x0
  have hstep : ∀ n : ℕ, ∀ x : ℝ, a ≤ x → b < x + (n : ℝ) * s₀ → u x = 0 := by
    intro n; induction n with
    | zero =>
      intro x _ hbx; rw [Nat.cast_zero, zero_mul, add_zero] at hbx
      exact hu_out x fun hx ↦ not_lt_of_gt hbx hx.2
    | succ n ih =>
      intro x hax hbx
      by_cases hxb : b ≤ x
      · exact hu_out x fun hx ↦ not_lt_of_ge hxb hx.2
      · rw [← hshift x ⟨hax, (not_le.mp hxb).le⟩]
        exact ih (x + s₀) (by linarith [hs₀_mem.1]) (by rw [Nat.cast_succ] at hbx; linarith)
  have hk0 : ∃ k₀ : Fin N, c k₀ ≠ 0 := by by_contra hall; push Not at hall; exact hc (funext hall)
  obtain ⟨k₀, hk₀⟩ := hk0
  have hk_mem : y k₀.succ.castSucc ∈ Set.Ioo a b := by
    refine ⟨hy.isIntervalSubdivision.apply_zero ▸
        hy.strictMono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_pos k₀)),
      hy.isIntervalSubdivision.apply_last ▸ hy.strictMono (Fin.lt_def.mpr ?_)⟩
    simp [Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - y k₀.succ.castSucc) / s₀)
  have hu0 := hstep n (y k₀.succ.castSucc) hk_mem.1.le (by linarith [(div_lt_iff₀ hs₀_mem.1).mp hn])
  have huk : u (y k₀.succ.castSucc) = c k₀ := by
    dsimp only [u]; rw [Finset.sum_eq_single k₀]
    · rw [nonlocalInteriorHat_knot hy.strictMono, ite_eq_left rfl, mul_one]
    · exact fun j _ hjk ↦ by rw [nonlocalInteriorHat_knot hy.strictMono, ite_eq_right hjk, mul_zero]
    · exact fun hm ↦ absurd (Finset.mem_univ k₀) hm
  exact hk₀ (huk.symm.trans hu0)

/-- Strict positive definiteness (`PosDef`) of `nonlocalStiffnessℝ δ ρ y` under `0 < δ`,
`StrictMono y`, `0 ≤ ρ` on `(0, δ)`, second-moment integrability, and positive measure of
`{s ∈ (0, δ) | 0 < ρ s}`. -/
theorem posDef_nonlocalStiffnessℝ {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ s)
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    (hρ_pos : 0 < volume {s ∈ Set.Ioo 0 δ | 0 < ρ s})
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (nonlocalStiffnessℝ δ ρ y).PosDef := by
  have hsub : Order.IsStrictIntervalSubdivision y (y 0) (y (Fin.last (N + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hy, rfl, rfl⟩
  have hω := posDef_nonlocalStiffnessΩ hδ hρ hρ_int hρ_pos hsub
  have hpsd := posSemidef_nonlocalStiffnessℝ hδ.le hρ hρ_int hy
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.1, fun c hc ↦ ?_⟩
  have hω_pos : 0 < c ⬝ᵥ (nonlocalStiffnessΩ (y 0) (y (Fin.last (N + 1))) δ ρ y *ᵥ c) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hω).2 hc
  rw [star_trivial]
  refine lt_of_lt_of_le hω_pos ?_
  rw [dotProduct_nonlocalStiffnessΩ_mulVec _ _ hδ.le hρ_int hy c,
    dotProduct_nonlocalStiffnessℝ_mulVec hδ.le hρ_int hy c, nonlocalBilinΩ_apply,
    nonlocalBilinℝ_apply, intervalIntegral.integral_of_le (hy.monotone (Fin.zero_le _))]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let u : ℝ → ℝ := fun x ↦ ∑ j : Fin N, c j * nonlocalInteriorHat y j x
  have hu_mem : u ∈ nonlocalFESpace y := mem_nonlocalFESpace_iff_exists_expansion.mpr ⟨c, rfl⟩
  have hu_supp : HasCompactSupport u := hasCompactSupport_of_mem_nonlocalFESpace hy hu_mem
  obtain ⟨Ku, hu_lip⟩ := exists_lipschitzWith_of_mem_nonlocalFESpace hy hu_mem
  have hint : Integrable (fun x : ℝ ↦ ∫ s in (-δ)..δ, (u (x + s) - u x) ^ 2 * ρ |s|) volume := by
    simpa only [sq, intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)] using
      (integrable_nonlocalBilin_shift_univ hδ.le hu_supp hu_lip hu_supp hu_lip
        hρ_int).integral_prod_left
  simpa only [← sq] using setIntegral_le_integral hint
    (Filter.Eventually.of_forall fun x ↦ nonlocalBilin_inner_nonneg hδ.le hρ u x)

/-- Concrete non-vacuous `PosDef` witness on `[0, 1]` with `N = 1` interior node and
`smallHorizonFracKernel (1 / 2) 1`. -/
theorem exists_nonlocalStiffness_posDef_witness :
    ∃ (y : Fin 3 → ℝ), Order.IsStrictIntervalSubdivision y 0 1 ∧
      (nonlocalStiffnessΩ 0 1 (1 / 2) (smallHorizonFracKernel (1 / 2) 1) y).PosDef ∧
      (nonlocalStiffnessℝ (1 / 2) (smallHorizonFracKernel (1 / 2) 1) y).PosDef := by
  let y : Fin 3 → ℝ := fun i ↦ (i : ℝ) / 2
  have hy_mono : StrictMono y := fun i j hij ↦ by
    dsimp only [y]; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)
  have hy_sub : Order.IsStrictIntervalSubdivision y 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hy_mono, by simp [y], by norm_num [y]⟩
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ smallHorizonFracKernel (1 / 2) 1 s :=
    fun s hs ↦ (smallHorizonFracKernel_pos hδ (by norm_num) hs.1).le
  have hρ_int := intervalIntegrable_sq_mul_smallHorizonFracKernel hδ (by norm_num : (1 : ℝ) < 2)
  have hρ_pos :
      0 < volume {s ∈ Set.Ioo (0 : ℝ) (1 / 2) | 0 < smallHorizonFracKernel (1 / 2) 1 s} := by
    rw [show {s ∈ Set.Ioo (0 : ℝ) (1 / 2) | 0 < smallHorizonFracKernel (1 / 2) 1 s} =
        Set.Ioo 0 (1 / 2) from Set.ext fun s ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, smallHorizonFracKernel_pos hδ (by norm_num) h.1⟩⟩,
      Real.volume_Ioo]
    positivity
  exact ⟨y, hy_sub, posDef_nonlocalStiffnessΩ hδ hρ hρ_int hρ_pos hy_sub,
    posDef_nonlocalStiffnessℝ hδ hρ hρ_int hρ_pos hy_mono⟩

end PositiveDefiniteness

end Papers.arxiv_2407_08988
