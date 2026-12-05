/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gradient-Structured Full-Order Models, Conservation/Dissipation Laws, and Snapshots

Formalization of Sections 2.1–2.2 (`\label{sec:rom}`, lines 322–412) of Yuwei Geng, Jasdeep Singh,
Lili Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven
Reduced-Order Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`). Intrusive *SP-G* ROMs and Section 2 witnesses
live in `Papers.«arxiv-2401.12138».IntrusiveSPGROM` and
`Papers.«arxiv-2401.12138».GradientROMWitnesses`.

## Main declarations

- **Canonical symplectic matrix & gradient FOM (`\eqref{eq:ham_fom}`)**:
  `Papers.«arxiv-2401.12138».canonicalSymplecticMat`,
  `Papers.«arxiv-2401.12138».canonicalSymplecticMat_transpose`,
  `Papers.«arxiv-2401.12138».canonicalSymplecticMat_eq_neg_J`,
  `Papers.«arxiv-2401.12138».canonicalSymplecticMat_mem_symplecticGroup`,
  `Papers.«arxiv-2401.12138».fomRhs`, `Papers.«arxiv-2401.12138».IsGradientFOMTrajectoryOn`,
  `Papers.«arxiv-2401.12138».isPortHamiltonian_of_skewSymm`,
  `Papers.«arxiv-2401.12138».H_eq_H_of_conservative_of_nonneg`,
  `Papers.«arxiv-2401.12138».hasDerivAt_H_comp_fomTrajectory`,
  `Papers.«arxiv-2401.12138».dotProduct_mulVec_skewSymm_eq_zero`,
  `Papers.«arxiv-2401.12138».hasDerivAt_H_comp_conservative`,
  `Papers.«arxiv-2401.12138».H_sub_H_eq_integral`,
  `Papers.«arxiv-2401.12138».H_sub_H_eq_integral_conservative`,
  `Papers.«arxiv-2401.12138».H_eq_H_of_skewSymm`.
- **Negative (semi-)definiteness and dissipative laws**:
  `Papers.«arxiv-2401.12138».IsNegSemidef`, `Papers.«arxiv-2401.12138».IsNegDef`,
  `Papers.«arxiv-2401.12138».isNegSemidef_iff_neg_add_transpose_posSemidef`,
  `Papers.«arxiv-2401.12138».isNegDef_iff_neg_add_transpose_posDef`,
  `Papers.«arxiv-2401.12138».neg_posSemidef_imp_isNegSemidef`,
  `Papers.«arxiv-2401.12138».neg_posDef_imp_isNegDef`,
  `Papers.«arxiv-2401.12138».H_antitoneOn_of_isNegSemidef`,
  `Papers.«arxiv-2401.12138».H_le_H_of_isNegSemidef`,
  `Papers.«arxiv-2401.12138».H_sub_H_eq_integral_nonpos`,
  `Papers.«arxiv-2401.12138».H_sub_H_eq_integral_nonpos_of_continuous`,
  `Papers.«arxiv-2401.12138».H_strictAntiOn_of_isNegDef`,
  `Papers.«arxiv-2401.12138».H_lt_H_of_isNegDef`,
  `Papers.«arxiv-2401.12138».H_lt_H_of_isNegDef_of_continuous`.
- **Snapshot matrices & reduced-state ansatz (`\eqref{eq:data_y}`–`\eqref{eq:lin}`)**:
  `Papers.«arxiv-2401.12138».snapshotMatrix`, `Papers.«arxiv-2401.12138».parametricSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».parametricSnapshotMatrix_submatrix_fst`,
  `Papers.«arxiv-2401.12138».fromCols_snapshotMatrix`, `Papers.«arxiv-2401.12138».linearAnsatz`,
  `Papers.«arxiv-2401.12138».affineAnsatz`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{sec:rom}` (lines 322–412):
  - `\label{ss:FOM}`, `\eqref{eq:ham_fom}` (lines 333–368): `fomRhs`, `canonicalSymplecticMat`,
    `IsGradientFOMTrajectoryOn`, `hasDerivAt_H_comp_fomTrajectory`,
    `hasDerivAt_H_comp_conservative`, `H_sub_H_eq_integral_conservative`, `H_eq_H_of_skewSymm`,
    `IsNegSemidef`, `IsNegDef`, `H_antitoneOn_of_isNegSemidef`, `H_sub_H_eq_integral_nonpos`,
    `H_strictAntiOn_of_isNegDef`, `H_lt_H_of_isNegDef_of_continuous`.
  - `\label{ss:intrusiveROM}`, `\eqref{eq:data_y}`–`\eqref{eq:data_y2}` (lines 384–398):
    `snapshotMatrix`, `parametricSnapshotMatrix`, `parametricSnapshotMatrix_submatrix_fst`,
    `fromCols_snapshotMatrix`.
  - Linear and centered ansatz `\eqref{eq:lin}` (lines 403–412): `linearAnsatz`, `affineAnsatz`,
    `affineAnsatz_zero_eq_linearAnsatz`.

## Formalization notes

On Section `\label{ss:FOM}`, line 365: the remark that $H(\mathbf{y})$
is strictly decreasing when $\mathbf{D}$ is negative definite implicitly assumes the trajectory is
not at an equilibrium $\nabla_{\mathbf{y}} H(\mathbf{y}(t)) = \mathbf{0}$; see
`Papers.«arxiv-2401.12138».not_strictAnti_of_isNegDef_at_equilibrium_fin_two` for sharpness and the
non-vanishing gradient hypotheses in `H_strictAntiOn_of_isNegDef` and
`H_lt_H_of_isNegDef_of_continuous`.
-/

public section

open Matrix MeasureTheory intervalIntegral
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### 1. Gradient-Structured Full-Order Model and Conservation / Dissipation Laws -/

private lemma isHermitian_neg_add_transpose {n : Type*} (D : Matrix n n ℝ) :
    (-(D + Dᵀ)).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_add,
    transpose_transpose, add_comm]

/-- Canonical symplectic matrix `[[0, I], [-I, 0]]` on `n ⊕ n`. -/
def canonicalSymplecticMat (n : Type*) [DecidableEq n] :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Definitional expansion of `canonicalSymplecticMat`. -/
theorem canonicalSymplecticMat_def (n : Type*) [DecidableEq n] :
    canonicalSymplecticMat n = Matrix.fromBlocks 0 1 (-1) 0 := by
  rfl

@[simp, grind =] theorem canonicalSymplecticMat_toBlocks₁₁ (n : Type*) [DecidableEq n] :
    (canonicalSymplecticMat n).toBlocks₁₁ = 0 := by
  rfl

@[simp, grind =] theorem canonicalSymplecticMat_toBlocks₁₂ (n : Type*) [DecidableEq n] :
    (canonicalSymplecticMat n).toBlocks₁₂ = 1 := by
  rfl

@[simp, grind =] theorem canonicalSymplecticMat_toBlocks₂₁ (n : Type*) [DecidableEq n] :
    (canonicalSymplecticMat n).toBlocks₂₁ = -1 := by
  rfl

@[simp, grind =] theorem canonicalSymplecticMat_toBlocks₂₂ (n : Type*) [DecidableEq n] :
    (canonicalSymplecticMat n).toBlocks₂₂ = 0 := by
  rfl

@[simp, grind =] theorem canonicalSymplecticMat_apply_inl_inl (n : Type*) [DecidableEq n]
    (i j : n) :
    canonicalSymplecticMat n (Sum.inl i) (Sum.inl j) = 0 := by
  rfl

@[simp, grind =] theorem canonicalSymplecticMat_apply_inl_inr (n : Type*) [DecidableEq n]
    (i j : n) :
    canonicalSymplecticMat n (Sum.inl i) (Sum.inr j) = (1 : Matrix n n ℝ) i j := by
  rfl

@[simp, grind =] theorem canonicalSymplecticMat_apply_inr_inl (n : Type*) [DecidableEq n]
    (i j : n) :
    canonicalSymplecticMat n (Sum.inr i) (Sum.inl j) = -(1 : Matrix n n ℝ) i j := by
  rfl

@[simp, grind =] theorem canonicalSymplecticMat_apply_inr_inr (n : Type*) [DecidableEq n]
    (i j : n) :
    canonicalSymplecticMat n (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

/-- The canonical symplectic matrix is skew-symmetric: `Jᵀ = -J`. -/
theorem canonicalSymplecticMat_transpose (n : Type*) [DecidableEq n] :
    (canonicalSymplecticMat n)ᵀ = -canonicalSymplecticMat n := by
  rw [canonicalSymplecticMat_def, fromBlocks_transpose, fromBlocks_neg,
    transpose_zero, transpose_one, transpose_neg, transpose_one, neg_zero, neg_neg]

/-- Action of `canonicalSymplecticMat` on a split state-gradient vector `(q, p)`. -/
theorem canonicalSymplecticMat_mulVec {n : Type*} [Fintype n] [DecidableEq n] (q p : n → ℝ) :
    canonicalSymplecticMat n *ᵥ Sum.elim q p = Sum.elim p (-q) := by
  rw [canonicalSymplecticMat_def, fromBlocks_mulVec]
  ext (i | i) <;> simp [neg_mulVec]

/-- `canonicalSymplecticMat n` squares to `-1`. -/
theorem canonicalSymplecticMat_mul_self (n : Type*) [Fintype n] [DecidableEq n] :
    canonicalSymplecticMat n * canonicalSymplecticMat n = -1 := by
  rw [canonicalSymplecticMat_def, fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Bridge to Mathlib's canonical symplectic form `Matrix.J`:
`canonicalSymplecticMat n = -Matrix.J n ℝ`. -/
theorem canonicalSymplecticMat_eq_neg_J (n : Type*) [DecidableEq n] :
    canonicalSymplecticMat n = -Matrix.J n ℝ := by
  rw [canonicalSymplecticMat_def, Matrix.J, fromBlocks_neg, neg_zero, neg_neg]

/-- `canonicalSymplecticMat n` lies in Mathlib's `Matrix.symplecticGroup n ℝ`. -/
theorem canonicalSymplecticMat_mem_symplecticGroup (n : Type*) [Fintype n] [DecidableEq n] :
    canonicalSymplecticMat n ∈ Matrix.symplecticGroup n ℝ := by
  rw [canonicalSymplecticMat_eq_neg_J]
  exact SymplecticGroup.neg_mem (SymplecticGroup.J_mem n ℝ)

section FullOrderModel

variable {n : Type*} [Fintype n]

/-- Right-hand side vector field `D *ᵥ gradH y` of the gradient-structured full-order model. -/
def fomRhs (D : Matrix n n ℝ) (gradH : (n → ℝ) → (n → ℝ)) (y : n → ℝ) : n → ℝ :=
  D *ᵥ gradH y

/-- Definitional expansion of `fomRhs`. -/
theorem fomRhs_def (D : Matrix n n ℝ) (gradH : (n → ℝ) → (n → ℝ)) (y : n → ℝ) :
    fomRhs D gradH y = D *ᵥ gradH y := by
  rfl

@[simp, grind =] theorem fomRhs_apply (D : Matrix n n ℝ) (gradH : (n → ℝ) → (n → ℝ))
    (y : n → ℝ) (i : n) : fomRhs D gradH y i = (D *ᵥ gradH y) i := by
  rfl

@[simp, grind =] theorem fomRhs_zero_left (gradH : (n → ℝ) → (n → ℝ)) (y : n → ℝ) :
    fomRhs (0 : Matrix n n ℝ) gradH y = 0 := by
  rw [fomRhs_def, zero_mulVec]

/-- Predicate that a curve `y : ℝ → n → ℝ` solves the gradient-structured FOM
`\dot{y} = D *ᵥ gradH y` on `s`. -/
def IsGradientFOMTrajectoryOn (D : Matrix n n ℝ) (gradH : (n → ℝ) → (n → ℝ))
    (y : ℝ → n → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt y (D *ᵥ gradH (y t)) t

/-- Definitional expansion of `IsGradientFOMTrajectoryOn`. -/
theorem isGradientFOMTrajectoryOn_def (D : Matrix n n ℝ) (gradH : (n → ℝ) → (n → ℝ))
    (y : ℝ → n → ℝ) (s : Set ℝ) :
    IsGradientFOMTrajectoryOn D gradH y s ↔ ∀ t ∈ s, HasDerivAt y (D *ᵥ gradH (y t)) t :=
  Iff.rfl

@[simp, grind =] theorem isGradientFOMTrajectoryOn_iff {D : Matrix n n ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {s : Set ℝ} :
    IsGradientFOMTrajectoryOn D gradH y s ↔ ∀ t ∈ s, HasDerivAt y (D *ᵥ gradH (y t)) t :=
  Iff.rfl

/-- Restriction of a gradient-structured FOM trajectory to a subset `s₁ ⊆ s₂`. -/
theorem IsGradientFOMTrajectoryOn.mono {D : Matrix n n ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    {y : ℝ → n → ℝ} {s₁ s₂ : Set ℝ} (h : IsGradientFOMTrajectoryOn D gradH y s₂)
    (hs : s₁ ⊆ s₂) : IsGradientFOMTrajectoryOn D gradH y s₁ :=
  fun t ht ↦ h t (hs ht)

/-- Any gradient-structured FOM trajectory on `s` is continuous on `s`. -/
theorem IsGradientFOMTrajectoryOn.continuousOn {D : Matrix n n ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    {y : ℝ → n → ℝ} {s : Set ℝ} (h : IsGradientFOMTrajectoryOn D gradH y s) :
    ContinuousOn y s :=
  fun t ht ↦ (h t ht).continuousAt.continuousWithinAt

/-- Pointwise time derivative of `H ∘ y` along a gradient-structured FOM trajectory:
`d/dt H(y(t)) = gradH(y(t)) ⬝ᵥ D *ᵥ gradH(y(t))`. -/
theorem hasDerivAt_H_comp_fomTrajectory {D : Matrix n n ℝ} {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {s : Set ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ H (y τ)) (gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) t :=
  Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM (htraj t ht) (hH (y t))

/-- Skew-symmetric quadratic form vanishes identically: if `Dᵀ = -D`, then `v ⬝ᵥ D *ᵥ v = 0`. -/
theorem dotProduct_mulVec_skewSymm_eq_zero {D : Matrix n n ℝ} (hD : Dᵀ = -D) (v : n → ℝ) :
    v ⬝ᵥ D *ᵥ v = 0 := by
  have h1 : v ⬝ᵥ D *ᵥ v = -(v ⬝ᵥ D *ᵥ v) := by
    calc v ⬝ᵥ D *ᵥ v
        = (Dᵀ *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = ((-D) *ᵥ v) ⬝ᵥ v := by rw [hD]
      _ = -(v ⬝ᵥ D *ᵥ v) := by rw [neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Time derivative of `H ∘ y` vanishes pointwise when `D` is skew-symmetric. -/
theorem hasDerivAt_H_comp_conservative {D : Matrix n n ℝ} (hD : Dᵀ = -D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {s : Set ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ H (y τ)) 0 t := by
  simpa only [dotProduct_mulVec_skewSymm_eq_zero hD] using
    hasDerivAt_H_comp_fomTrajectory hH htraj ht

/-- General integral energy balance along a gradient-structured FOM trajectory when the power
integrand is interval integrable on `t₁..t₂`. -/
theorem H_sub_H_eq_integral {D : Matrix n n ℝ} {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    {y : ℝ → n → ℝ} {t₁ t₂ : ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.uIcc t₁ t₂))
    (hint : IntervalIntegrable (fun t ↦ gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) volume t₁ t₂) :
    H (y t₂) - H (y t₁) = ∫ t in t₁..t₂, gradH (y t) ⬝ᵥ D *ᵥ gradH (y t) :=
  (integral_eq_sub_of_hasDerivAt
    (fun _ ht ↦ hasDerivAt_H_comp_fomTrajectory hH htraj ht) hint).symm

/-- Integral energy conservation for a skew-symmetric FOM (`Dᵀ = -D`):
`H(y(t₂)) - H(y(t₁)) = ∫ t in t₁..t₂, (∇H(y(t)))ᵀ D ∇H(y(t)) dt = 0`. -/
theorem H_sub_H_eq_integral_conservative {D : Matrix n n ℝ} (hD : Dᵀ = -D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {t₁ t₂ : ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.uIcc t₁ t₂)) :
    H (y t₂) - H (y t₁) = (∫ t in t₁..t₂, gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) ∧
      (∫ t in t₁..t₂, gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) = 0 := by
  have hzero : (fun t ↦ gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) = fun _ ↦ 0 := by
    ext t; exact dotProduct_mulVec_skewSymm_eq_zero hD (gradH (y t))
  have hint : IntervalIntegrable (fun t ↦ gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) volume t₁ t₂ := by
    rw [hzero]; exact intervalIntegrable_const
  refine ⟨H_sub_H_eq_integral hH htraj hint, ?_⟩
  rw [hzero, intervalIntegral.integral_zero]

/-- Energy conservation for a skew-symmetric FOM (`Dᵀ = -D`) without requiring `0 ≤ H`:
`H (y t₂) = H (y t₁)` whenever `y` is a trajectory on `Set.uIcc t₁ t₂`. -/
theorem H_eq_H_of_skewSymm {D : Matrix n n ℝ} (hD : Dᵀ = -D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {t₁ t₂ : ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.uIcc t₁ t₂)) :
    H (y t₂) = H (y t₁) := by
  have hbal := H_sub_H_eq_integral_conservative hD hH htraj
  linarith

/-- Bridge to `Dynamics.IsPortHamiltonian` when `D` is skew-symmetric and `0 ≤ H`. -/
theorem isPortHamiltonian_of_skewSymm {D : Matrix n n ℝ} (hD : Dᵀ = -D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (hH_nonneg : ∀ x, 0 ≤ H x) :
    Dynamics.IsPortHamiltonian D 0 H gradH :=
  (Dynamics.isPortHamiltonian_iff).mpr ⟨hD, Matrix.PosSemidef.zero, hH, hH_nonneg⟩

/-- Bridge converting a gradient FOM trajectory to an unforced port-Hamiltonian trajectory
with zero dissipation and zero input matrix. -/
theorem isPortHamiltonianTrajectoryOn_of_isGradientFOMTrajectoryOn {m : Type*} [Fintype m]
    {D : Matrix n n ℝ} {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {s : Set ℝ}
    (htraj : IsGradientFOMTrajectoryOn D gradH y s) (u : ℝ → m → ℝ) :
    Dynamics.IsPortHamiltonianTrajectoryOn D 0 (0 : Matrix n m ℝ) gradH y u s := by
  rw [Dynamics.isPortHamiltonianTrajectoryOn_iff]
  intro t ht
  have hvec : Dynamics.phVectorField D 0 (0 : Matrix n m ℝ) gradH (y t) (u t) =
      D *ᵥ gradH (y t) := by
    rw [Dynamics.phVectorField_def, sub_zero, zero_mulVec, add_zero]
  rw [hvec]
  exact htraj t ht

/-- Bridge deriving FOM energy conservation directly from `Dynamics.H_eq_H_of_conservative`
when the Hamiltonian satisfies `0 ≤ H x`. -/
theorem H_eq_H_of_conservative_of_nonneg {D : Matrix n n ℝ} (hD : Dᵀ = -D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {t₁ t₂ : ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (hH_nonneg : ∀ x, 0 ≤ H x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.uIcc t₁ t₂)) :
    H (y t₂) = H (y t₁) :=
  Dynamics.H_eq_H_of_conservative (m := Fin 0) (u := fun _ _ ↦ 0)
    (isPortHamiltonian_of_skewSymm hD hH hH_nonneg)
    (isPortHamiltonianTrajectoryOn_of_isGradientFOMTrajectoryOn htraj (fun _ _ ↦ 0))

/-- A (not necessarily symmetric) real matrix `D` is negative semi-definite if
`v ⬝ᵥ D *ᵥ v ≤ 0` for every vector `v`. -/
def IsNegSemidef (D : Matrix n n ℝ) : Prop :=
  ∀ v : n → ℝ, v ⬝ᵥ D *ᵥ v ≤ 0

/-- Definitional expansion of `IsNegSemidef`. -/
theorem isNegSemidef_def (D : Matrix n n ℝ) :
    IsNegSemidef D ↔ ∀ v : n → ℝ, v ⬝ᵥ D *ᵥ v ≤ 0 :=
  Iff.rfl

@[simp, grind =] theorem isNegSemidef_iff {D : Matrix n n ℝ} :
    IsNegSemidef D ↔ ∀ v : n → ℝ, v ⬝ᵥ D *ᵥ v ≤ 0 :=
  Iff.rfl

/-- A (not necessarily symmetric) real matrix `D` is negative definite if
`v ⬝ᵥ D *ᵥ v < 0` for every nonzero vector `v`. -/
def IsNegDef (D : Matrix n n ℝ) : Prop :=
  ∀ v : n → ℝ, v ≠ 0 → v ⬝ᵥ D *ᵥ v < 0

/-- Definitional expansion of `IsNegDef`. -/
theorem isNegDef_def (D : Matrix n n ℝ) :
    IsNegDef D ↔ ∀ v : n → ℝ, v ≠ 0 → v ⬝ᵥ D *ᵥ v < 0 :=
  Iff.rfl

@[simp, grind =] theorem isNegDef_iff {D : Matrix n n ℝ} :
    IsNegDef D ↔ ∀ v : n → ℝ, v ≠ 0 → v ⬝ᵥ D *ᵥ v < 0 :=
  Iff.rfl

/-- Every negative definite matrix is negative semi-definite. -/
theorem IsNegDef.isNegSemidef {D : Matrix n n ℝ} (hD : IsNegDef D) : IsNegSemidef D := by
  intro v
  by_cases hv : v = 0
  · subst hv; simp
  · exact (hD v hv).le

private lemma dotProduct_mulVec_neg_add_transpose (D : Matrix n n ℝ) (v : n → ℝ) :
    star v ⬝ᵥ (-(D + Dᵀ)) *ᵥ v = -2 * (v ⬝ᵥ D *ᵥ v) := by
  have htr : v ⬝ᵥ Dᵀ *ᵥ v = v ⬝ᵥ D *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  simp only [star_trivial, neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add, htr]
  ring

/-- A real matrix `D` is negative semi-definite if and only if its symmetrized negation
`-(D + Dᵀ)` is `Matrix.PosSemidef`. -/
theorem isNegSemidef_iff_neg_add_transpose_posSemidef (D : Matrix n n ℝ) :
    IsNegSemidef D ↔ (-(D + Dᵀ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, isNegSemidef_iff]
  refine ⟨fun h ↦ ⟨isHermitian_neg_add_transpose D, fun v ↦ ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩
  · rw [dotProduct_mulVec_neg_add_transpose]; linarith [h v]
  · have hv := h v; rw [dotProduct_mulVec_neg_add_transpose] at hv; linarith

/-- A real matrix `D` is negative definite if and only if its symmetrized negation
`-(D + Dᵀ)` is `Matrix.PosDef`. -/
theorem isNegDef_iff_neg_add_transpose_posDef (D : Matrix n n ℝ) :
    IsNegDef D ↔ (-(D + Dᵀ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, isNegDef_iff]
  refine ⟨fun h ↦ ⟨isHermitian_neg_add_transpose D, fun v hv ↦ ?_⟩, fun ⟨_, h⟩ v hv ↦ ?_⟩
  · rw [dotProduct_mulVec_neg_add_transpose]; linarith [h v hv]
  · have hv' := h hv; rw [dotProduct_mulVec_neg_add_transpose] at hv'; linarith

/-- Bridge from Mathlib's symmetric `(-D).PosSemidef` to `IsNegSemidef D`. -/
theorem neg_posSemidef_imp_isNegSemidef {D : Matrix n n ℝ} (hD : (-D).PosSemidef) :
    IsNegSemidef D := fun v ↦ by
  have hv : 0 ≤ star v ⬝ᵥ (-D) *ᵥ v := hD.dotProduct_mulVec_nonneg v
  simpa only [star_trivial, neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff] using hv

/-- Bridge from Mathlib's symmetric `(-D).PosDef` to `IsNegDef D`. -/
theorem neg_posDef_imp_isNegDef {D : Matrix n n ℝ} (hD : (-D).PosDef) :
    IsNegDef D := fun v hv ↦ by
  have hpos : 0 < star v ⬝ᵥ (-D) *ᵥ v := hD.dotProduct_mulVec_pos hv
  simpa only [star_trivial, neg_mulVec, dotProduct_neg, Left.neg_pos_iff] using hpos

/-- For a negative semi-definite matrix `D`, `t ↦ H (y t)` is antitone on any convex set `s`
on which `y` solves the FOM. -/
theorem H_antitoneOn_of_isNegSemidef {D : Matrix n n ℝ} (hD : IsNegSemidef D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y s) :
    AntitoneOn (fun t ↦ H (y t)) s := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hs
    (f' := fun t ↦ gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) ?_ ?_ ?_
  · exact fun t ht ↦
      (hasDerivAt_H_comp_fomTrajectory hH htraj ht).continuousAt.continuousWithinAt
  · exact fun t ht ↦
      (hasDerivAt_H_comp_fomTrajectory hH htraj (interior_subset ht)).hasDerivWithinAt
  · exact fun t _ ↦ hD (gradH (y t))

/-- Monotone energy decay `H (y t₂) ≤ H (y t₁)` for `t₁ ≤ t₂` along a FOM trajectory with
negative semi-definite `D`. -/
theorem H_le_H_of_isNegSemidef {D : Matrix n n ℝ} (hD : IsNegSemidef D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.Icc t₁ t₂)) :
    H (y t₂) ≤ H (y t₁) :=
  H_antitoneOn_of_isNegSemidef hD (convex_Icc t₁ t₂) hH htraj
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

/-- Integral energy dissipation balance for a negative semi-definite FOM on `[t₁, t₂]`. -/
theorem H_sub_H_eq_integral_nonpos {D : Matrix n n ℝ} (hD : IsNegSemidef D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.Icc t₁ t₂))
    (hint : IntervalIntegrable (fun t ↦ gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) volume t₁ t₂) :
    H (y t₂) - H (y t₁) = (∫ t in t₁..t₂, gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) ∧
      (∫ t in t₁..t₂, gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) ≤ 0 := by
  have hbal := H_sub_H_eq_integral hH (by rwa [Set.uIcc_of_le ht]) hint
  have hnonneg : 0 ≤ ∫ t in t₁..t₂, -(gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) :=
    intervalIntegral.integral_nonneg ht fun t _ ↦ neg_nonneg.mpr (hD (gradH (y t)))
  rw [intervalIntegral.integral_neg] at hnonneg
  exact ⟨hbal, by linarith⟩

/-- Integral energy dissipation balance for a negative semi-definite FOM on `[t₁, t₂]` with
automatic integrability from continuity of `gradH ∘ y`. -/
theorem H_sub_H_eq_integral_nonpos_of_continuous {D : Matrix n n ℝ} (hD : IsNegSemidef D)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.Icc t₁ t₂))
    (hcont : ContinuousOn (fun t ↦ gradH (y t)) (Set.Icc t₁ t₂)) :
    H (y t₂) - H (y t₁) = (∫ t in t₁..t₂, gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) ∧
      (∫ t in t₁..t₂, gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) ≤ 0 := by
  have hDcont : ContinuousOn (fun t ↦ D *ᵥ gradH (y t)) (Set.Icc t₁ t₂) := by
    simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
      (Dynamics.mulVecCLM D).continuous.comp_continuousOn hcont
  exact H_sub_H_eq_integral_nonpos hD ht hH htraj
    ((Dynamics.continuousOn_dotProduct hcont hDcont).intervalIntegrable_of_Icc ht)

/-- For a negative definite matrix `D`, `t ↦ H (y t)` is strictly antitone on `[t₁, t₂]`
provided the gradient `gradH (y t)` does not vanish on `[t₁, t₂]`. -/
theorem H_strictAntiOn_of_isNegDef {D : Matrix n n ℝ} (hD : IsNegDef D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {t₁ t₂ : ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.Icc t₁ t₂))
    (hgrad : ∀ t ∈ Set.Icc t₁ t₂, gradH (y t) ≠ 0) :
    StrictAntiOn (fun t ↦ H (y t)) (Set.Icc t₁ t₂) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₁ t₂)
    (f' := fun t ↦ gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) ?_ ?_ ?_
  · exact fun t ht ↦
      (hasDerivAt_H_comp_fomTrajectory hH htraj ht).continuousAt.continuousWithinAt
  · exact fun t ht ↦
      (hasDerivAt_H_comp_fomTrajectory hH htraj (interior_subset ht)).hasDerivWithinAt
  · exact fun t ht ↦ hD (gradH (y t)) (hgrad t (interior_subset ht))

/-- Strict energy decrease `H (y t₂) < H (y t₁)` for `t₁ < t₂` when `D` is negative definite and
`gradH (y t) ≠ 0` throughout `[t₁, t₂]`. -/
theorem H_lt_H_of_isNegDef {D : Matrix n n ℝ} (hD : IsNegDef D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.Icc t₁ t₂))
    (hgrad : ∀ t ∈ Set.Icc t₁ t₂, gradH (y t) ≠ 0) :
    H (y t₂) < H (y t₁) :=
  H_strictAntiOn_of_isNegDef hD hH htraj hgrad
    (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht

/-- Sharp strict energy decrease for negative definite `D`: if `t₁ < t₂`, `gradH ∘ y` is
continuous on `[t₁, t₂]`, and `gradH (y t) ≠ 0` at some `t ∈ [t₁, t₂]`, then
`H (y t₂) < H (y t₁)`. -/
theorem H_lt_H_of_isNegDef_of_continuous {D : Matrix n n ℝ} (hD : IsNegDef D) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn D gradH y (Set.Icc t₁ t₂))
    (hcont : ContinuousOn (fun t ↦ gradH (y t)) (Set.Icc t₁ t₂))
    (hne : ∃ t ∈ Set.Icc t₁ t₂, gradH (y t) ≠ 0) :
    H (y t₂) < H (y t₁) := by
  have hDcont : ContinuousOn (fun t ↦ D *ᵥ gradH (y t)) (Set.Icc t₁ t₂) := by
    simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
      (Dynamics.mulVecCLM D).continuous.comp_continuousOn hcont
  have hpow : ContinuousOn (fun t ↦ -(gradH (y t) ⬝ᵥ D *ᵥ gradH (y t))) (Set.Icc t₁ t₂) :=
    (Dynamics.continuousOn_dotProduct hcont hDcont).neg
  have hint : IntervalIntegrable (fun t ↦ gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) volume t₁ t₂ :=
    (Dynamics.continuousOn_dotProduct hcont hDcont).intervalIntegrable_of_Icc ht.le
  have hbal := H_sub_H_eq_integral hH (by rwa [Set.uIcc_of_le ht.le]) hint
  obtain ⟨t₀, ht₀, hgt₀⟩ := hne
  have hpos : 0 < ∫ t in t₁..t₂, -(gradH (y t) ⬝ᵥ D *ᵥ gradH (y t)) :=
    intervalIntegral.integral_pos ht hpow (fun t _ ↦ neg_nonneg.mpr (hD.isNegSemidef _))
      ⟨t₀, ht₀, neg_pos.mpr (hD _ hgt₀)⟩
  rw [intervalIntegral.integral_neg] at hpos
  linarith

end FullOrderModel

/-! ### 2. Snapshot Matrices and Linear / Centered State Ansatz -/

section SnapshotsAndAnsatz

/-- Non-parametric snapshot matrix `Y = [y(t⁰), …, y(tˢ)]` with columns indexed by `ι`. -/
def snapshotMatrix {n ι : Type*} (y : ι → n → ℝ) : Matrix n ι ℝ :=
  Matrix.of fun i j ↦ y j i

/-- Definitional expansion of `snapshotMatrix`. -/
theorem snapshotMatrix_def {n ι : Type*} (y : ι → n → ℝ) :
    snapshotMatrix y = Matrix.of fun i j ↦ y j i := by
  rfl

@[simp, grind =] theorem snapshotMatrix_apply {n ι : Type*} (y : ι → n → ℝ) (i : n) (j : ι) :
    snapshotMatrix y i j = y j i := by
  rfl

@[simp, grind =] theorem snapshotMatrix_col {n ι : Type*} (y : ι → n → ℝ) (j : ι) :
    (snapshotMatrix y).col j = y j := by
  rfl

/-- Projecting a snapshot matrix onto `Phi` equals taking snapshots of projected vectors. -/
theorem transpose_mul_snapshotMatrix {n r ι : Type*} [Fintype n] (Phi : Matrix n r ℝ)
    (y : ι → n → ℝ) :
    Phiᵀ * snapshotMatrix y = snapshotMatrix (fun j ↦ Phiᵀ *ᵥ y j) := by
  ext i j
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- Concatenation of two snapshot matrices equals `snapshotMatrix` of `Sum.elim`. -/
theorem fromCols_snapshotMatrix {n ι₁ ι₂ : Type*} (y₁ : ι₁ → n → ℝ) (y₂ : ι₂ → n → ℝ) :
    Matrix.fromCols (snapshotMatrix y₁) (snapshotMatrix y₂) = snapshotMatrix (Sum.elim y₁ y₂) := by
  ext i (j | j) <;> rfl

/-- Parametric snapshot matrix `Y = [Y(μ⁰), …, Y(μᵖ)]` concatenating parameter blocks `ι₁` and
time indices `ι₂`. -/
def parametricSnapshotMatrix {n ι₁ ι₂ : Type*} (y : ι₁ → ι₂ → n → ℝ) :
    Matrix n (ι₁ × ι₂) ℝ :=
  Matrix.of fun i k ↦ y k.1 k.2 i

/-- Definitional expansion of `parametricSnapshotMatrix`. -/
theorem parametricSnapshotMatrix_def {n ι₁ ι₂ : Type*} (y : ι₁ → ι₂ → n → ℝ) :
    parametricSnapshotMatrix y = Matrix.of fun i k ↦ y k.1 k.2 i := by
  rfl

@[simp, grind =] theorem parametricSnapshotMatrix_apply {n ι₁ ι₂ : Type*}
    (y : ι₁ → ι₂ → n → ℝ) (i : n) (k : ι₁ × ι₂) :
    parametricSnapshotMatrix y i k = y k.1 k.2 i := by
  rfl

@[simp, grind =] theorem parametricSnapshotMatrix_col {n ι₁ ι₂ : Type*}
    (y : ι₁ → ι₂ → n → ℝ) (k : ι₁ × ι₂) :
    (parametricSnapshotMatrix y).col k = y k.1 k.2 := by
  rfl

/-- Extracting the `i₁`-th parameter block from `parametricSnapshotMatrix y` recovers
`snapshotMatrix (y i₁)`. -/
theorem parametricSnapshotMatrix_submatrix_fst {n ι₁ ι₂ : Type*}
    (y : ι₁ → ι₂ → n → ℝ) (i₁ : ι₁) :
    (parametricSnapshotMatrix y).submatrix id (fun j : ι₂ ↦ (i₁, j)) = snapshotMatrix (y i₁) := by
  rfl

/-- `parametricSnapshotMatrix y` equals `snapshotMatrix (Function.uncurry y)`. -/
theorem parametricSnapshotMatrix_eq_snapshotMatrix_uncurry {n ι₁ ι₂ : Type*}
    (y : ι₁ → ι₂ → n → ℝ) :
    parametricSnapshotMatrix y = snapshotMatrix (Function.uncurry y) := by
  rfl

/-- Projecting a parametric snapshot matrix onto `Phi` distributes across parameter blocks. -/
theorem transpose_mul_parametricSnapshotMatrix {n r ι₁ ι₂ : Type*} [Fintype n]
    (Phi : Matrix n r ℝ) (y : ι₁ → ι₂ → n → ℝ) :
    Phiᵀ * parametricSnapshotMatrix y =
      parametricSnapshotMatrix (fun k₁ k₂ ↦ Phiᵀ *ᵥ y k₁ k₂) := by
  ext i k
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- Linear reduced-order state ansatz `\widehat{y} = Φ y_r`. -/
def linearAnsatz {n r : Type*} [Fintype r] (Phi : Matrix n r ℝ) (yr : r → ℝ) : n → ℝ :=
  Phi *ᵥ yr

/-- Definitional expansion of `linearAnsatz`. -/
theorem linearAnsatz_def {n r : Type*} [Fintype r] (Phi : Matrix n r ℝ) (yr : r → ℝ) :
    linearAnsatz Phi yr = Phi *ᵥ yr := by
  rfl

@[simp, grind =] theorem linearAnsatz_apply {n r : Type*} [Fintype r] (Phi : Matrix n r ℝ)
    (yr : r → ℝ) (i : n) : linearAnsatz Phi yr i = (Phi *ᵥ yr) i := by
  rfl

@[simp, grind =] theorem linearAnsatz_zero {n r : Type*} [Fintype r] (Phi : Matrix n r ℝ) :
    linearAnsatz Phi 0 = 0 := by
  rw [linearAnsatz_def, mulVec_zero]

/-- Centered (affine) reduced-order state ansatz `\widehat{y} = \bar{y} + Φ y_r`. -/
def affineAnsatz {n r : Type*} [Fintype r] (ybar : n → ℝ) (Phi : Matrix n r ℝ)
    (yr : r → ℝ) : n → ℝ :=
  ybar + Phi *ᵥ yr

/-- Definitional expansion of `affineAnsatz`. -/
theorem affineAnsatz_def {n r : Type*} [Fintype r] (ybar : n → ℝ) (Phi : Matrix n r ℝ)
    (yr : r → ℝ) : affineAnsatz ybar Phi yr = ybar + Phi *ᵥ yr := by
  rfl

@[simp, grind =] theorem affineAnsatz_apply {n r : Type*} [Fintype r] (ybar : n → ℝ)
    (Phi : Matrix n r ℝ) (yr : r → ℝ) (i : n) :
    affineAnsatz ybar Phi yr i = ybar i + (Phi *ᵥ yr) i := by
  rfl

@[simp, grind =] theorem affineAnsatz_zero_eq_linearAnsatz {n r : Type*} [Fintype r]
    (Phi : Matrix n r ℝ) (yr : r → ℝ) :
    affineAnsatz 0 Phi yr = linearAnsatz Phi yr := by
  rw [affineAnsatz_def, linearAnsatz_def, zero_add]

@[simp, grind =] theorem affineAnsatz_zero_right {n r : Type*} [Fintype r] (ybar : n → ℝ)
    (Phi : Matrix n r ℝ) : affineAnsatz ybar Phi 0 = ybar := by
  rw [affineAnsatz_def, mulVec_zero, add_zero]

end SnapshotsAndAnsatz

end Papers.arxiv_2401_12138
