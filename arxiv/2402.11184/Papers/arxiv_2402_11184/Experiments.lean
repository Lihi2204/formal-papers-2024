module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Dovod Khojasteh Slakuyeh, "A
   modified version of the PRESB preconditioner for a class of non-Hermitian complex systems of
   linear equations", arXiv:2402.11184 (v1), https://arxiv.org/abs/2402.11184v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_11184/README.md.
-/

public import Papers.arxiv_2402_11184.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic
public import Mathlib.Topology.ContinuousOn

import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue

/-!
# Numerical Experiments Setup, Comparison Preconditioners, and `Q_1` Instantiation

Formalization of the Section 4 numerical-experiment setup of Axelsson and
Salkuyeh (`arXiv:2402.11184v1`), covering the 2D and 3D piecewise-polynomial desired-state target
functions, the block-diagonal (`P_{BD}`) and block alternating splitting
(`P_{BAS}`) comparison preconditioners together with the complex PRESB subsystem identities,
and the concrete 2D `Q_1` bilinear finite-element non-vacuity instantiation on uniform grids
(including the `h = 2⁻⁴`, `450 × 450` benchmark system) under standard Lean axioms.

## Main declarations

- Desired-state target functions:
  `targetFunction2D`, `targetFunction2D_def`, `targetFunction2D_nonneg`,
  `targetFunction2D_eq_zero_of_not_mem`, `targetFunction2D_quarter`,
  `continuousOn_targetFunction2D`, `targetFunction3D`, `targetFunction3D_def`,
  `targetFunction3D_nonneg`, `targetFunction3D_eq_zero_of_not_mem`, `targetFunction3D_quarter`,
  `continuousOn_targetFunction3D`.
- Comparison preconditioners (`P_{BD}`, `P_{BAS}`, `J(α)`, `α`) and PRESB subsystems:
  `bdPreconditioner`, `bdPreconditioner_def`, `posDef_bdPreconditioner`, `isUnit_bdPreconditioner`,
  `basInvolutoryFactor`, `basInvolutoryFactor_def`, `basOptimalAlpha`, `basOptimalAlpha_def`,
  `basOptimalAlpha_pos`, `basInvolutoryFactor_mul_self`, `isUnit_basInvolutoryFactor`,
  `basPreconditioner`, `basPreconditioner_def`, `isUnit_basPreconditioner`,
  `presb_subsystem_add`, `presb_subsystem_add_conjTranspose`.
- Concrete `Q_1` bilinear finite-element non-vacuity instantiation:
  `q1OptSystemMatrix`, `q1OptSystemMatrix_def`, `q1OptSystemMatrix_nonvacuity`,
  `q1OptSystemMatrix_card_fifteen`, `q1OptSystemMatrix_nonvacuity_fifteen`.

## Source correspondence

- `DKS-OA-Mod.tex`, `\label{Eq20}` (lines 435–451):
  `targetFunction2D`, `targetFunction3D`, nonnegativity, support, quarter-point values, and
  continuity on the open unit square `(0, 1)²` and open unit cube `(0, 1)³`.
- `DKS-OA-Mod.tex`, Section `\label{Sec4}` (lines 460–486):
  `bdPreconditioner`, `posDef_bdPreconditioner`, `isUnit_bdPreconditioner`,
  `basInvolutoryFactor`, `basOptimalAlpha`, `basOptimalAlpha_pos`,
  `basInvolutoryFactor_mul_self`, `isUnit_basInvolutoryFactor`, `basPreconditioner`,
  `isUnit_basPreconditioner`, `presb_subsystem_add`, `presb_subsystem_add_conjTranspose`.
- `DKS-OA-Mod.tex`, Section `\label{Sec4}` (lines 454, 496):
  `q1OptSystemMatrix`, `q1OptSystemMatrix_nonvacuity`, `q1OptSystemMatrix_card_fifteen`,
  `q1OptSystemMatrix_nonvacuity_fifteen`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2402_11184

/-! ### 1. Two- and three-dimensional desired-state target functions -/

section TargetFunctions

/-- Two-dimensional desired state `y_d(x, y)` on `Ω = (0, 1)²`, equal to
`(2 x - 1)² (2 y - 1)²` on `(0, 1 / 2) × (0, 1 / 2)` and `0` elsewhere. -/
def targetFunction2D (x y : ℝ) : ℝ :=
  if x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ y ∈ Set.Ioo (0 : ℝ) (1 / 2) then
    (2 * x - 1) ^ 2 * (2 * y - 1) ^ 2
  else 0

/-- Definitional expansion of `targetFunction2D`. -/
theorem targetFunction2D_def (x y : ℝ) :
    targetFunction2D x y =
      if x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ y ∈ Set.Ioo (0 : ℝ) (1 / 2) then
        (2 * x - 1) ^ 2 * (2 * y - 1) ^ 2
      else 0 :=
  rfl

/-- Nonnegativity of `targetFunction2D` at every point `(x, y) ∈ ℝ²`. -/
theorem targetFunction2D_nonneg (x y : ℝ) : 0 ≤ targetFunction2D x y := by
  rw [targetFunction2D_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- `targetFunction2D` vanishes outside `(0, 1 / 2) × (0, 1 / 2)`. -/
theorem targetFunction2D_eq_zero_of_not_mem {x y : ℝ}
    (h : ¬ (x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ y ∈ Set.Ioo (0 : ℝ) (1 / 2))) :
    targetFunction2D x y = 0 := by
  rw [targetFunction2D_def, ite_eq_right_iff]
  exact fun hmem ↦ absurd hmem h

/-- Value of `targetFunction2D` at the sub-square center `(1 / 4, 1 / 4)`. -/
theorem targetFunction2D_quarter : targetFunction2D (1 / 4) (1 / 4) = 1 / 16 := by
  rw [targetFunction2D_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num, by norm_num⟩ h]
  norm_num

/-- Three-dimensional desired state `y_d(x, y, z)` on `Ω = (0, 1)³`, equal to
`(2 x - 1)² (2 y - 1)² (2 z - 1)²` on `(0, 1 / 2)³` and `0` elsewhere. -/
def targetFunction3D (x y z : ℝ) : ℝ :=
  if x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ y ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      z ∈ Set.Ioo (0 : ℝ) (1 / 2) then
    (2 * x - 1) ^ 2 * (2 * y - 1) ^ 2 * (2 * z - 1) ^ 2
  else 0

/-- Definitional expansion of `targetFunction3D`. -/
theorem targetFunction3D_def (x y z : ℝ) :
    targetFunction3D x y z =
      if x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ y ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
          z ∈ Set.Ioo (0 : ℝ) (1 / 2) then
        (2 * x - 1) ^ 2 * (2 * y - 1) ^ 2 * (2 * z - 1) ^ 2
      else 0 :=
  rfl

/-- Nonnegativity of `targetFunction3D` at every point `(x, y, z) ∈ ℝ³`. -/
theorem targetFunction3D_nonneg (x y z : ℝ) : 0 ≤ targetFunction3D x y z := by
  rw [targetFunction3D_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- `targetFunction3D` vanishes outside `(0, 1 / 2) × (0, 1 / 2) × (0, 1 / 2)`. -/
theorem targetFunction3D_eq_zero_of_not_mem {x y z : ℝ}
    (h : ¬ (x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ y ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      z ∈ Set.Ioo (0 : ℝ) (1 / 2))) :
    targetFunction3D x y z = 0 := by
  rw [targetFunction3D_def, ite_eq_right_iff]
  exact fun hmem ↦ absurd hmem h

/-- Value of `targetFunction3D` at the sub-cube center `(1 / 4, 1 / 4, 1 / 4)`. -/
theorem targetFunction3D_quarter :
    targetFunction3D (1 / 4) (1 / 4) (1 / 4) = 1 / 64 := by
  rw [targetFunction3D_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num, by norm_num, by norm_num⟩ h]
  norm_num

private def halfLineBump (t : ℝ) : ℝ :=
  if t < 1 / 2 then (2 * t - 1) ^ 2 else 0

private lemma continuous_halfLineBump : Continuous halfLineBump := by
  have hpoly : Continuous fun t : ℝ ↦ (2 * t - 1) ^ 2 := by fun_prop
  have hzero : Continuous fun _ : ℝ ↦ (0 : ℝ) := continuous_const
  have hleft : ContinuousOn halfLineBump (Set.Iic (1 / 2 : ℝ)) := by
    refine hpoly.continuousOn.congr fun t ht ↦ ?_
    dsimp only [halfLineBump]
    by_cases hlt : t < 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      have heq : t = 1 / 2 := le_antisymm ht (not_lt.mp hlt)
      subst heq
      norm_num
  have hright : ContinuousOn halfLineBump (Set.Ici (1 / 2 : ℝ)) := by
    refine hzero.continuousOn.congr fun t ht ↦ ?_
    dsimp only [halfLineBump]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]
  have hunion : ContinuousOn halfLineBump (Set.Iic (1 / 2 : ℝ) ∪ Set.Ici (1 / 2 : ℝ)) :=
    hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
  rw [Set.Iic_union_Ici, continuousOn_univ] at hunion
  exact hunion

private lemma halfLineBump_eq_of_pos {t : ℝ} (ht : 0 < t) :
    halfLineBump t = if t ∈ Set.Ioo (0 : ℝ) (1 / 2) then (2 * t - 1) ^ 2 else 0 := by
  dsimp only [halfLineBump]
  by_cases hlt : t < 1 / 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hlt⟩ h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 hlt]

/-- `targetFunction2D` is continuous across the open unit square `(0, 1)²` (gluing continuously
along the internal interfaces `x = 1 / 2` and `y = 1 / 2`). -/
theorem continuousOn_targetFunction2D :
    ContinuousOn (fun p : ℝ × ℝ ↦ targetFunction2D p.1 p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ halfLineBump p.1 * halfLineBump p.2) :=
    (continuous_halfLineBump.comp continuous_fst).mul
      (continuous_halfLineBump.comp continuous_snd)
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  dsimp only
  rw [targetFunction2D_def, halfLineBump_eq_of_pos hp.1.1, halfLineBump_eq_of_pos hp.2.1]
  by_cases hx : p.1 ∈ Set.Ioo (0 : ℝ) (1 / 2)
  · by_cases hy : p.2 ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy,
        ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx, zero_mul]

/-- `targetFunction3D` is continuous across the open unit cube `(0, 1)³` (gluing continuously
along the internal interfaces `x = 1 / 2`, `y = 1 / 2`, and `z = 1 / 2`). -/
theorem continuousOn_targetFunction3D :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ targetFunction3D p.1 p.2.1 p.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      halfLineBump p.1 * halfLineBump p.2.1 * halfLineBump p.2.2) :=
    ((continuous_halfLineBump.comp continuous_fst).mul
      (continuous_halfLineBump.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_halfLineBump.comp (continuous_snd.comp continuous_snd))
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  rcases hp with ⟨hx, hy, hz⟩
  dsimp only
  rw [targetFunction3D_def, halfLineBump_eq_of_pos hx.1, halfLineBump_eq_of_pos hy.1,
    halfLineBump_eq_of_pos hz.1]
  by_cases hx' : p.1 ∈ Set.Ioo (0 : ℝ) (1 / 2)
  · by_cases hy' : p.2.1 ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · by_cases hz' : p.2.2 ∈ Set.Ioo (0 : ℝ) (1 / 2)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx', hy', hz'⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hx' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hy' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hz' h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hz',
          ite_eq_left_iff.mpr fun h ↦ absurd hx' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hy' h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hz', mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hy',
        ite_eq_left_iff.mpr fun h ↦ absurd hx' h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hy', mul_zero, zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx',
      ite_eq_right_iff.mpr fun h ↦ absurd h hx', zero_mul, zero_mul]

end TargetFunctions

/-! ### 2. Comparison preconditioners (`P_{BD}`, `P_{BAS}`) and complex PRESB subsystems -/

section ComparisonPreconditioners

/-- Block-diagonal (BD) preconditioner
`P_{BD} = fromBlocks ((1 + ω √ν) M + √ν K) 0 0 ((1 + ω √ν) M + √ν K)`. -/
def bdPreconditioner {n : Type*} (M K : Matrix n n ℝ) (ν ω : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks ((1 + ω * Real.sqrt ν) • M + Real.sqrt ν • K) 0 0
    ((1 + ω * Real.sqrt ν) • M + Real.sqrt ν • K)

/-- Definitional expansion of `bdPreconditioner`. -/
theorem bdPreconditioner_def {n : Type*} (M K : Matrix n n ℝ) (ν ω : ℝ) :
    bdPreconditioner M K ν ω =
      fromBlocks ((1 + ω * Real.sqrt ν) • M + Real.sqrt ν • K) 0 0
        ((1 + ω * Real.sqrt ν) • M + Real.sqrt ν • K) :=
  rfl

private lemma finsupp_sum_sum {α : Type*} (x : α ⊕ α →₀ ℝ) (f : α ⊕ α → ℝ → ℝ)
    (hf : ∀ i, f i 0 = 0) :
    x.sum f =
      (x.comapDomain Sum.inl Sum.inl_injective.injOn).sum (fun i a ↦ f (Sum.inl i) a) +
      (x.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun i a ↦ f (Sum.inr i) a) := by
  classical
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum]
  have hsupp : x.support ⊆
      (x.comapDomain Sum.inl Sum.inl_injective.injOn).support.image Sum.inl ∪
      (x.comapDomain Sum.inr Sum.inr_injective.injOn).support.image Sum.inr := by
    intro u hu
    rw [Finsupp.mem_support_iff] at hu
    rcases u with i | i
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i, Finsupp.mem_support_iff.mpr (by simpa [Finsupp.comapDomain_apply] using hu), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finsupp.mem_support_iff.mpr (by simpa [Finsupp.comapDomain_apply] using hu), rfl⟩)
  rw [Finset.sum_subset hsupp
      (fun u _ hu ↦ by rw [Finsupp.notMem_support_iff.mp hu]; exact hf u),
    Finset.sum_union, Finset.sum_image, Finset.sum_image]
  · simp [Finsupp.comapDomain_apply]
  · exact fun _ _ _ _ h ↦ Sum.inr.inj h
  · exact fun _ _ _ _ h ↦ Sum.inl.inj h
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨b, _, h⟩
    cases h

private lemma posDef_fromBlocks_diag {n : Type*} {D : Matrix n n ℝ} (hD : D.PosDef) :
    (fromBlocks D 0 0 D).PosDef := by
  refine ⟨Matrix.IsHermitian.fromBlocks hD.isHermitian (by simp) hD.isHermitian, fun x hx ↦ ?_⟩
  let xl : n →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let xr : n →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
  have hsplit :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (fromBlocks D 0 0 D) i j * xj) =
        (xl.sum fun i xi ↦ xl.sum fun j xj ↦ star xi * D i j * xj) +
        (xr.sum fun i xi ↦ xr.sum fun j xj ↦ star xi * D i j * xj) := by
    rw [finsupp_sum_sum x _ (fun i ↦ by simp)]
    congr 1
    · refine Finsupp.sum_congr fun i _ ↦ ?_
      change (x.sum fun j xj ↦ star (xl i) * (fromBlocks D 0 0 D) (Sum.inl i) j * xj) = _
      rw [finsupp_sum_sum x _ (fun j ↦ by simp)]
      simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂, xl]
    · refine Finsupp.sum_congr fun i _ ↦ ?_
      change (x.sum fun j xj ↦ star (xr i) * (fromBlocks D 0 0 D) (Sum.inr i) j * xj) = _
      rw [finsupp_sum_sum x _ (fun j ↦ by simp)]
      simp [fromBlocks_apply₂₁, fromBlocks_apply₂₂, xr]
  rw [hsplit]
  have hne : xl ≠ 0 ∨ xr ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hx
    ext u
    rcases u with i | i
    · exact DFunLike.congr_fun hboth.1 i
    · exact DFunLike.congr_fun hboth.2 i
  rcases hne with hl | hr
  · have h2 : 0 ≤ xr.sum fun i xi ↦ xr.sum fun j xj ↦ star xi * D i j * xj :=
      hD.posSemidef.2 xr
    exact add_pos_of_pos_of_nonneg (hD.2 hl) h2
  · have h1 : 0 ≤ xl.sum fun i xi ↦ xl.sum fun j xj ↦ star xi * D i j * xj :=
      hD.posSemidef.2 xl
    exact add_pos_of_nonneg_of_pos h1 (hD.2 hr)

/-- Symmetric positive definiteness of `bdPreconditioner M K ν ω` when `M` is SPD, `K` is PSD,
and `0 ≤ ω`. -/
theorem posDef_bdPreconditioner {n : Type*} {M K : Matrix n n ℝ} (hM : M.PosDef)
    (hK : K.PosSemidef) (ν : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    (bdPreconditioner M K ν ω).PosDef := by
  have hsqrt : 0 ≤ Real.sqrt ν := Real.sqrt_nonneg ν
  have hc : 0 < 1 + ω * Real.sqrt ν := by
    have : 0 ≤ ω * Real.sqrt ν := mul_nonneg hω hsqrt
    linarith
  rw [bdPreconditioner_def]
  exact posDef_fromBlocks_diag ((hM.smul hc).add_posSemidef (hK.smul hsqrt))

/-- Invertibility (`IsUnit`) of `bdPreconditioner M K ν ω` when `M` is SPD, `K` is PSD,
and `0 ≤ ω`. -/
theorem isUnit_bdPreconditioner {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosSemidef) (ν : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    IsUnit (bdPreconditioner M K ν ω) :=
  (posDef_bdPreconditioner hM hK ν hω).isUnit

/-- Block alternating splitting (BAS) coupling matrix `J(α)`. -/
def basInvolutoryFactor (n : Type*) [DecidableEq n] (α ν ω : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  (1 / (Complex.ofReal α * (2 + Complex.ofReal (ν * ω ^ 2)))) •
    fromBlocks 1
      ((1 + Complex.ofReal (ν * ω ^ 2) - Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1)
      ((1 + Complex.ofReal (ν * ω ^ 2) + Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1)
      (-1)

/-- Definitional expansion of `basInvolutoryFactor`. -/
theorem basInvolutoryFactor_def (n : Type*) [DecidableEq n] (α ν ω : ℝ) :
    basInvolutoryFactor n α ν ω =
      (1 / (Complex.ofReal α * (2 + Complex.ofReal (ν * ω ^ 2)))) •
        fromBlocks 1
          ((1 + Complex.ofReal (ν * ω ^ 2) - Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1)
          ((1 + Complex.ofReal (ν * ω ^ 2) + Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1)
          (-1) :=
  rfl

/-- Recommended BAS splitting parameter `α = (1 + ν ω²) / (1 + ω √ν)`. -/
def basOptimalAlpha (ν ω : ℝ) : ℝ :=
  (1 + ν * ω ^ 2) / (1 + ω * Real.sqrt ν)

/-- Definitional expansion of `basOptimalAlpha`. -/
theorem basOptimalAlpha_def (ν ω : ℝ) :
    basOptimalAlpha ν ω = (1 + ν * ω ^ 2) / (1 + ω * Real.sqrt ν) :=
  rfl

/-- Strict positivity of `basOptimalAlpha ν ω` whenever `0 ≤ ν` and `0 ≤ ω`. -/
theorem basOptimalAlpha_pos {ν ω : ℝ} (hν : 0 ≤ ν) (hω : 0 ≤ ω) :
    0 < basOptimalAlpha ν ω := by
  rw [basOptimalAlpha_def]
  have hsqrt : 0 ≤ Real.sqrt ν := Real.sqrt_nonneg ν
  have hnum : 0 < 1 + ν * ω ^ 2 := by positivity
  have hden : 0 < 1 + ω * Real.sqrt ν := by
    have : 0 ≤ ω * Real.sqrt ν := mul_nonneg hω hsqrt
    linarith
  exact div_pos hnum hden

/-- Block alternating splitting (BAS) preconditioner
`P_{BAS} = (1 + α) J(α) diag(α M + √ν K, α M + √ν K)`. -/
def basPreconditioner {n : Type*} [Fintype n] [DecidableEq n] (M K : Matrix n n ℝ)
    (α ν ω : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  ((1 + Complex.ofReal α) : ℂ) •
    (basInvolutoryFactor n α ν ω *
      fromBlocks ((α • M + Real.sqrt ν • K).map Complex.ofReal) 0 0
        ((α • M + Real.sqrt ν • K).map Complex.ofReal))

/-- Definitional expansion of `basPreconditioner`. -/
theorem basPreconditioner_def {n : Type*} [Fintype n] [DecidableEq n] (M K : Matrix n n ℝ)
    (α ν ω : ℝ) :
    basPreconditioner M K α ν ω =
      ((1 + Complex.ofReal α) : ℂ) •
        (basInvolutoryFactor n α ν ω *
          fromBlocks ((α • M + Real.sqrt ν • K).map Complex.ofReal) 0 0
            ((α • M + Real.sqrt ν • K).map Complex.ofReal)) :=
  rfl

/-- Squaring identity `J(α)² = ((1 + ν ω²) / (α² (2 + ν ω²))) • 1` for `α ≠ 0` and `0 ≤ ν`. -/
theorem basInvolutoryFactor_mul_self (n : Type*) [Fintype n] [DecidableEq n]
    {α ν : ℝ} (hα : α ≠ 0) (hν : 0 ≤ ν) (ω : ℝ) :
    basInvolutoryFactor n α ν ω * basInvolutoryFactor n α ν ω =
      ((1 + Complex.ofReal (ν * ω ^ 2)) /
        (Complex.ofReal α ^ 2 * (2 + Complex.ofReal (ν * ω ^ 2)))) • 1 := by
  have hsq : (Complex.ofReal (Real.sqrt ν)) ^ 2 = Complex.ofReal ν := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hν]
  have h2ne : (2 + Complex.ofReal (ν * ω ^ 2) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 2 + ν * ω ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hαne : (Complex.ofReal α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [basInvolutoryFactor_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, fromBlocks_multiply]
  have h11 :
      (1 : Matrix n n ℂ) * 1 +
        ((1 + Complex.ofReal (ν * ω ^ 2) - Complex.I * Complex.ofReal (ω * Real.sqrt ν)) •
          (1 : Matrix n n ℂ)) *
          ((1 + Complex.ofReal (ν * ω ^ 2) + Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1) =
        ((1 + Complex.ofReal (ν * ω ^ 2)) * (2 + Complex.ofReal (ν * ω ^ 2))) •
          (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_smul, smul_smul,
        Matrix.smul_apply, smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
      linear_combination (Complex.ofReal ω) ^ 2 * hsq -
        (Complex.ofReal ω) ^ 2 * (Complex.ofReal (Real.sqrt ν)) ^ 2 * Complex.I_sq
    · simp [hij]
  have h22 :
      ((1 + Complex.ofReal (ν * ω ^ 2) + Complex.I * Complex.ofReal (ω * Real.sqrt ν)) •
        (1 : Matrix n n ℂ)) *
        ((1 + Complex.ofReal (ν * ω ^ 2) - Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1) +
        (-1 : Matrix n n ℂ) * (-1) =
        ((1 + Complex.ofReal (ν * ω ^ 2)) * (2 + Complex.ofReal (ν * ω ^ 2))) •
          (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, neg_mul_neg, Matrix.one_apply_eq, Matrix.mul_smul, smul_smul,
        Matrix.smul_apply, smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
      linear_combination (Complex.ofReal ω) ^ 2 * hsq -
        (Complex.ofReal ω) ^ 2 * (Complex.ofReal (Real.sqrt ν)) ^ 2 * Complex.I_sq
    · simp [hij]
  have h12 :
      (1 : Matrix n n ℂ) *
        ((1 + Complex.ofReal (ν * ω ^ 2) - Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1) +
        ((1 + Complex.ofReal (ν * ω ^ 2) - Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1) *
          (-1 : Matrix n n ℂ) = 0 := by
    rw [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, add_neg_cancel]
  have h21 :
      ((1 + Complex.ofReal (ν * ω ^ 2) + Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1) *
        (1 : Matrix n n ℂ) +
        (-1 : Matrix n n ℂ) *
          ((1 + Complex.ofReal (ν * ω ^ 2) + Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • 1) =
        0 := by
    rw [Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul, add_neg_cancel]
  rw [h11, h12, h21, h22]
  ext (i | i) (j | j)
  · by_cases hij : i = j
    · subst hij
      simp only [fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      field_simp [hαne, h2ne]
    · simp [hij]
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij
      simp only [fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      field_simp [hαne, h2ne]
    · simp [hij]

/-- Invertibility (`IsUnit`) of `basInvolutoryFactor n α ν ω` for `α ≠ 0` and `0 ≤ ν`. -/
theorem isUnit_basInvolutoryFactor (n : Type*) [Fintype n] [DecidableEq n]
    {α ν : ℝ} (hα : α ≠ 0) (hν : 0 ≤ ν) (ω : ℝ) :
    IsUnit (basInvolutoryFactor n α ν ω) := by
  have h1ne : (1 + Complex.ofReal (ν * ω ^ 2) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + ν * ω ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have h2ne : (2 + Complex.ofReal (ν * ω ^ 2) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 2 + ν * ω ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hαne : (Complex.ofReal α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  let c : ℂ :=
    (Complex.ofReal α ^ 2 * (2 + Complex.ofReal (ν * ω ^ 2))) / (1 + Complex.ofReal (ν * ω ^ 2))
  refine ⟨⟨basInvolutoryFactor n α ν ω, c • basInvolutoryFactor n α ν ω, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, basInvolutoryFactor_mul_self n hα hν ω, smul_smul]
    have hc : c * ((1 + Complex.ofReal (ν * ω ^ 2)) /
        (Complex.ofReal α ^ 2 * (2 + Complex.ofReal (ν * ω ^ 2)))) = 1 := by
      dsimp only [c]
      field_simp [h1ne, h2ne, hαne]
    rw [hc, one_smul]
  · rw [Matrix.smul_mul, basInvolutoryFactor_mul_self n hα hν ω, smul_smul]
    have hc : c * ((1 + Complex.ofReal (ν * ω ^ 2)) /
        (Complex.ofReal α ^ 2 * (2 + Complex.ofReal (ν * ω ^ 2)))) = 1 := by
      dsimp only [c]
      field_simp [h1ne, h2ne, hαne]
    rw [hc, one_smul]

/-- Invertibility (`IsUnit`) of `basPreconditioner M K α ν ω` when `M` is SPD, `K` is PSD,
`0 < α`, and `0 ≤ ν`. -/
theorem isUnit_basPreconditioner {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosSemidef) {α ν : ℝ}
    (hα : 0 < α) (hν : 0 ≤ ν) (ω : ℝ) :
    IsUnit (basPreconditioner M K α ν ω) := by
  have h1α : ((1 + Complex.ofReal α) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + α := by linarith
    exact_mod_cast hpos.ne'
  have hD : (α • M + Real.sqrt ν • K).PosDef :=
    (hM.smul hα).add_posSemidef (hK.smul (Real.sqrt_nonneg ν))
  have hDc : IsUnit ((α • M + Real.sqrt ν • K).map Complex.ofReal) := hD.isUnit_map_ofReal
  rw [basPreconditioner_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact IsUnit.mul (Ne.isUnit (pow_ne_zero _ h1α))
    ((Matrix.isUnit_iff_isUnit_det _).mp
      ((isUnit_basInvolutoryFactor n hα.ne' hν ω).mul
        (isUnit_fromBlocks_zero₁₂.mpr ⟨hDc, hDc⟩)))

/-- First complex PRESB subsystem identity `F + G = (1 + i ω √ν) M + √ν K`
(`DKS-OA-Mod.tex`, line 484). -/
theorem presb_subsystem_add {n : Type*} (M K : Matrix n n ℝ) (ν ω : ℝ) :
    M.map Complex.ofReal +
        Real.sqrt ν •
          (K.map Complex.ofReal + (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal) =
      (1 + Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • M.map Complex.ofReal +
        Real.sqrt ν • K.map Complex.ofReal := by
  ext i j
  simp [Complex.real_smul]
  ring

/-- Second complex PRESB subsystem identity `F + Gᴴ = (1 - i ω √ν) M + √ν K` for symmetric
`M` and `K` (`DKS-OA-Mod.tex`, line 485). -/
theorem presb_subsystem_add_conjTranspose {n : Type*} {M K : Matrix n n ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    M.map Complex.ofReal +
        (Real.sqrt ν •
          (K.map Complex.ofReal + (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal))ᴴ =
      (1 - Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • M.map Complex.ofReal +
        Real.sqrt ν • K.map Complex.ofReal := by
  ext i j
  simp [hM.apply, hK.apply, Complex.real_smul]
  ring

end ComparisonPreconditioners

/-! ### 3. Concrete `Q_1` bilinear finite-element non-vacuity instantiation -/

section Q1Instantiation

/-- Two-dimensional `Q_1` bilinear finite-element optimality block system matrix on an
`m × m` interior uniform grid with mesh width `h` (`\label{Sec4}`, line 454). -/
def q1OptSystemMatrix (m : ℕ) (h ν ω : ℝ) :
    Matrix ((Fin m × Fin m) ⊕ (Fin m × Fin m)) ((Fin m × Fin m) ⊕ (Fin m × Fin m)) ℂ :=
  blockSystemMatrix ((Matrix.q1Mass2D m h).map Complex.ofReal)
    (Real.sqrt ν •
      ((Matrix.q1Stiffness2D m h).map Complex.ofReal +
        (Complex.I * Complex.ofReal ω) • (Matrix.q1Mass2D m h).map Complex.ofReal))

/-- Definitional expansion of `q1OptSystemMatrix`. -/
theorem q1OptSystemMatrix_def (m : ℕ) (h ν ω : ℝ) :
    q1OptSystemMatrix m h ν ω =
      blockSystemMatrix ((Matrix.q1Mass2D m h).map Complex.ofReal)
        (Real.sqrt ν •
          ((Matrix.q1Stiffness2D m h).map Complex.ofReal +
            (Complex.I * Complex.ofReal ω) • (Matrix.q1Mass2D m h).map Complex.ofReal)) :=
  rfl

/-- Joint non-vacuity and invertibility theorem on the concrete 2D `Q_1` bilinear finite-element
discretization: for every `m ≥ 1`, nonzero mesh width `h ≠ 0`, `0 ≤ ν`, and `0 ≤ ω`, the block
index space is nontrivial, the mass and stiffness matrices are SPD, and the system matrix together
with all four preconditioners (`MPRESB`, `PRESB`, `P_{BD}`, `P_{BAS}` at optimal `α`) are
invertible (`IsUnit`). -/
theorem q1OptSystemMatrix_nonvacuity (m : ℕ) (hm : 1 ≤ m) {h ν ω : ℝ}
    (hh : h ≠ 0) (hν : 0 ≤ ν) (hω : 0 ≤ ω) :
    Nontrivial ((Fin m × Fin m) ⊕ (Fin m × Fin m)) ∧
    (Matrix.q1Mass2D m h).PosDef ∧
    (Matrix.q1Stiffness2D m h).PosDef ∧
    IsUnit (q1OptSystemMatrix m h ν ω) ∧
    IsUnit (mpresbMatrix ((Matrix.q1Mass2D m h).map Complex.ofReal)
      (Real.sqrt ν •
        ((Matrix.q1Stiffness2D m h).map Complex.ofReal +
          (Complex.I * Complex.ofReal ω) • (Matrix.q1Mass2D m h).map Complex.ofReal))) ∧
    IsUnit (presbMatrix ((Matrix.q1Mass2D m h).map Complex.ofReal)
      (Real.sqrt ν •
        ((Matrix.q1Stiffness2D m h).map Complex.ofReal +
          (Complex.I * Complex.ofReal ω) • (Matrix.q1Mass2D m h).map Complex.ofReal))) ∧
    IsUnit (bdPreconditioner (Matrix.q1Mass2D m h) (Matrix.q1Stiffness2D m h) ν ω) ∧
    IsUnit (basPreconditioner (Matrix.q1Mass2D m h) (Matrix.q1Stiffness2D m h)
      (basOptimalAlpha ν ω) ν ω) := by
  let M := Matrix.q1Mass2D m h
  let K := Matrix.q1Stiffness2D m h
  let G : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
    Real.sqrt ν • (K.map Complex.ofReal + (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal)
  have hM : M.PosDef := Matrix.posDef_q1Mass2D_of_ne_zero m hh
  have hK : K.PosDef := Matrix.posDef_q1Stiffness2D_of_ne_zero m hh
  have hG_herm : G + Gᴴ = (2 * Real.sqrt ν) • K.map Complex.ofReal := by
    have h1 : M.map Complex.ofReal + G =
        (1 + Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • M.map Complex.ofReal +
          Real.sqrt ν • K.map Complex.ofReal :=
      presb_subsystem_add M K ν ω
    have h2 : M.map Complex.ofReal + Gᴴ =
        (1 - Complex.I * Complex.ofReal (ω * Real.sqrt ν)) • M.map Complex.ofReal +
          Real.sqrt ν • K.map Complex.ofReal :=
      presb_subsystem_add_conjTranspose
        (Matrix.isSymm_q1Mass2D m h) (Matrix.isSymm_q1Stiffness2D m h) ν ω
    have hsum : (M.map Complex.ofReal + G) + (M.map Complex.ofReal + Gᴴ) =
        M.map Complex.ofReal + M.map Complex.ofReal + (G + Gᴴ) := by
      abel
    rw [h1, h2] at hsum
    ext i j
    have hij := congr_fun₂ hsum i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at hij ⊢
    linear_combination -hij
  have hG_acc : G.IsAccretive := by
    rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, hG_herm]
    exact (hK.posSemidef.map_ofReal).smul (mul_nonneg (by norm_num) (Real.sqrt_nonneg ν))
  have hnt : Nontrivial ((Fin m × Fin m) ⊕ (Fin m × Fin m)) :=
    ⟨⟨Sum.inl (⟨0, hm⟩, ⟨0, hm⟩), Sum.inr (⟨0, hm⟩, ⟨0, hm⟩), Sum.inl_ne_inr⟩⟩
  refine ⟨hnt, hM, hK, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q1OptSystemMatrix_def]
    exact isUnit_blockSystemMatrix hM.map_ofReal G
  · exact isUnit_mpresbMatrix hM.map_ofReal hG_acc
  · exact isUnit_presbMatrix hM.map_ofReal hG_acc
  · exact isUnit_bdPreconditioner hM hK.posSemidef ν hω
  · exact isUnit_basPreconditioner hM hK.posSemidef (basOptimalAlpha_pos hν hω) hν ω

/-- Matrix dimension `2 m² = 450` of the `h = 2⁻⁴` (`m = 15`) benchmark system
(`DKS-OA-Mod.tex`, line 496). -/
theorem q1OptSystemMatrix_card_fifteen :
    Fintype.card ((Fin 15 × Fin 15) ⊕ (Fin 15 × Fin 15)) = 450 := by
  simp

/-- Concrete `h = 2⁻⁴` (`m = 15`, `450 × 450`), `ω = 10`, `ν = 10⁻²` benchmark instantiation
(`DKS-OA-Mod.tex`, line 496). -/
theorem q1OptSystemMatrix_nonvacuity_fifteen :
    Fintype.card ((Fin 15 × Fin 15) ⊕ (Fin 15 × Fin 15)) = 450 ∧
    IsUnit (q1OptSystemMatrix 15 ((2 : ℝ) ^ (-4 : ℤ)) ((10 : ℝ) ^ (-2 : ℤ)) 10) ∧
    IsUnit (mpresbMatrix ((Matrix.q1Mass2D 15 ((2 : ℝ) ^ (-4 : ℤ))).map Complex.ofReal)
      (Real.sqrt ((10 : ℝ) ^ (-2 : ℤ)) •
        ((Matrix.q1Stiffness2D 15 ((2 : ℝ) ^ (-4 : ℤ))).map Complex.ofReal +
          (Complex.I * Complex.ofReal 10) •
            (Matrix.q1Mass2D 15 ((2 : ℝ) ^ (-4 : ℤ))).map Complex.ofReal))) ∧
    IsUnit (presbMatrix ((Matrix.q1Mass2D 15 ((2 : ℝ) ^ (-4 : ℤ))).map Complex.ofReal)
      (Real.sqrt ((10 : ℝ) ^ (-2 : ℤ)) •
        ((Matrix.q1Stiffness2D 15 ((2 : ℝ) ^ (-4 : ℤ))).map Complex.ofReal +
          (Complex.I * Complex.ofReal 10) •
            (Matrix.q1Mass2D 15 ((2 : ℝ) ^ (-4 : ℤ))).map Complex.ofReal))) ∧
    IsUnit (bdPreconditioner (Matrix.q1Mass2D 15 ((2 : ℝ) ^ (-4 : ℤ)))
      (Matrix.q1Stiffness2D 15 ((2 : ℝ) ^ (-4 : ℤ))) ((10 : ℝ) ^ (-2 : ℤ)) 10) ∧
    IsUnit (basPreconditioner (Matrix.q1Mass2D 15 ((2 : ℝ) ^ (-4 : ℤ)))
      (Matrix.q1Stiffness2D 15 ((2 : ℝ) ^ (-4 : ℤ)))
      (basOptimalAlpha ((10 : ℝ) ^ (-2 : ℤ)) 10) ((10 : ℝ) ^ (-2 : ℤ)) 10) := by
  have h := q1OptSystemMatrix_nonvacuity 15 (by omega)
    (show ((2 : ℝ) ^ (-4 : ℤ)) ≠ 0 by norm_num)
    (show (0 : ℝ) ≤ (10 : ℝ) ^ (-2 : ℤ) by norm_num)
    (show (0 : ℝ) ≤ 10 by norm_num)
  exact ⟨q1OptSystemMatrix_card_fifteen, h.2.2.2⟩

end Q1Instantiation

end Papers.arxiv_2402_11184
