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

public import Papers.arxiv_2401_12138.BarrierGradientDescent
public import Papers.arxiv_2401_12138.IntrusiveSPGROM

/-!
# Gradient-Preserving Operator Inference Framework, Snapshots, and Optimization Formulations

Formalization of Section 3.1 (`\label{ss:GP-OPINF-overview}`, lines 461–534), the
dissipative formulation `\eqref{eq:opt3}` / Section 3.3 `\eqref{eq:sdp}` (lines 523, 720–740),
and Section 4 projected-state gradient snapshot matrix `\eqref{eq:F2}` (line 920) of Yuwei Geng,
Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference:
Data-Driven Reduced-Order Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`).

## Main declarations

- **GP-OpInf ROM vector field, trajectories, and energy laws (`Framework`)**:
  `Papers.«arxiv-2401.12138».gpOpInfRhs`, `Papers.«arxiv-2401.12138».gpOpInfRhs_def`,
  `Papers.«arxiv-2401.12138».gpOpInfRhs_apply`, `Papers.«arxiv-2401.12138».gpOpInfRhs_eq_fomRhs`,
  `Papers.«arxiv-2401.12138».IsGPOpInfTrajectoryOn`,
  `Papers.«arxiv-2401.12138».isGPOpInfTrajectoryOn_def`,
  `Papers.«arxiv-2401.12138».isGPOpInfTrajectoryOn_iff`,
  `Papers.«arxiv-2401.12138».isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn`,
  `Papers.«arxiv-2401.12138».IsGPOpInfTrajectoryOn.mono`,
  `Papers.«arxiv-2401.12138».gpOpInf_H_eq_H_of_skewSymm`,
  `Papers.«arxiv-2401.12138».gpOpInf_H_antitoneOn_of_isNegSemidef`,
  `Papers.«arxiv-2401.12138».gpOpInf_H_le_H_of_isNegSemidef`,
  `Papers.«arxiv-2401.12138».gpOpInf_H_lt_H_of_isNegDef`,
  `Papers.«arxiv-2401.12138».gpOpInf_H_lt_H_of_isNegDef_of_continuous`.
- **Gradient snapshot matrices (`GradientSnapshots`)**:
  `Papers.«arxiv-2401.12138».gradSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».gradSnapshotMatrix_def`,
  `Papers.«arxiv-2401.12138».gradSnapshotMatrix_apply`,
  `Papers.«arxiv-2401.12138».gradSnapshotMatrix_col`,
  `Papers.«arxiv-2401.12138».transpose_mul_gradSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».parametricGradSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».parametricGradSnapshotMatrix_def`,
  `Papers.«arxiv-2401.12138».parametricGradSnapshotMatrix_apply`,
  `Papers.«arxiv-2401.12138».parametricGradSnapshotMatrix_col`,
  `Papers.«arxiv-2401.12138».parametricGradSnapshotMatrix_submatrix_fst`,
  `Papers.«arxiv-2401.12138».transpose_mul_parametricGradSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».projGradSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».projGradSnapshotMatrix_def`,
  `Papers.«arxiv-2401.12138».projGradSnapshotMatrix_apply`,
  `Papers.«arxiv-2401.12138».projGradSnapshotMatrix_col`,
  `Papers.«arxiv-2401.12138».transpose_mul_projGradSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».parametricProjGradSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».parametricProjGradSnapshotMatrix_def`,
  `Papers.«arxiv-2401.12138».parametricProjGradSnapshotMatrix_apply`,
  `Papers.«arxiv-2401.12138».parametricProjGradSnapshotMatrix_col`,
  `Papers.«arxiv-2401.12138».parametricProjGradSnapshotMatrix_submatrix_fst`,
  `Papers.«arxiv-2401.12138».transpose_mul_parametricProjGradSnapshotMatrix`.
- **Second-order finite-difference time derivative (`FiniteDifferenceTimeDeriv`)**:
  `Papers.«arxiv-2401.12138».secondOrderFD`, `Papers.«arxiv-2401.12138».secondOrderFD_def`,
  `Papers.«arxiv-2401.12138».secondOrderFD_zero`,
  `Papers.«arxiv-2401.12138».secondOrderFD_interior`,
  `Papers.«arxiv-2401.12138».secondOrderFD_last`,
  `Papers.«arxiv-2401.12138».mulVec_secondOrderFD`,
  `Papers.«arxiv-2401.12138».secondOrderFD_exact_quadratic`,
  `Papers.«arxiv-2401.12138».secondOrderFD_exact_affine`,
  `Papers.«arxiv-2401.12138».snapshotTimeDerivMatrix`,
  `Papers.«arxiv-2401.12138».snapshotTimeDerivMatrix_def`,
  `Papers.«arxiv-2401.12138».snapshotTimeDerivMatrix_apply`,
  `Papers.«arxiv-2401.12138».snapshotTimeDerivMatrix_col`,
  `Papers.«arxiv-2401.12138».secondOrderFDSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».secondOrderFDSnapshotMatrix_def`,
  `Papers.«arxiv-2401.12138».secondOrderFDSnapshotMatrix_apply`,
  `Papers.«arxiv-2401.12138».secondOrderFDSnapshotMatrix_col`,
  `Papers.«arxiv-2401.12138».transpose_mul_secondOrderFDSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».parametricSecondOrderFDSnapshotMatrix`,
  `Papers.«arxiv-2401.12138».parametricSecondOrderFDSnapshotMatrix_def`,
  `Papers.«arxiv-2401.12138».parametricSecondOrderFDSnapshotMatrix_apply`,
  `Papers.«arxiv-2401.12138».parametricSecondOrderFDSnapshotMatrix_col`,
  `Papers.«arxiv-2401.12138».parametricSecondOrderFDSnapshotMatrix_submatrix_fst`,
  `Papers.«arxiv-2401.12138».transpose_mul_parametricSecondOrderFDSnapshotMatrix`.
- **Optimization formulations (`OptimizationProblems`)**:
  `Papers.«arxiv-2401.12138».IsSkewSymmMinimizer`,
  `Papers.«arxiv-2401.12138».isSkewSymmMinimizer_def`,
  `Papers.«arxiv-2401.12138».isSkewSymmMinimizer_iff`,
  `Papers.«arxiv-2401.12138».isSkewSymmMinimizer_iff_frobFitObj`,
  `Papers.«arxiv-2401.12138».IsRegSkewMinimizer`,
  `Papers.«arxiv-2401.12138».isRegSkewMinimizer_def`,
  `Papers.«arxiv-2401.12138».isRegSkewMinimizer_iff`,
  `Papers.«arxiv-2401.12138».IsDissipativeMinimizer`,
  `Papers.«arxiv-2401.12138».isDissipativeMinimizer_def`,
  `Papers.«arxiv-2401.12138».isDissipativeMinimizer_iff`,
  `Papers.«arxiv-2401.12138».isDissipativeMinimizer_iff_frobFitObj`,
  `Papers.«arxiv-2401.12138».isDissipativeMinimizer_iff_augmentedBarrierObj_zero`.

## Source correspondence

- `manuscript_R1.tex`, strictly before `\end{document}`:
  - `\eqref{eq:ham_rom_opinf}` (L467–474): `gpOpInfRhs`, `IsGPOpInfTrajectoryOn`, `gpOpInf_H_*`.
  - `\eqref{eq:F}` (L477–484, L498–508): `gradSnapshotMatrix`, `parametricGradSnapshotMatrix`,
    `transpose_mul_*`.
  - `\eqref{eq:dt}` (L487–495): `secondOrderFD`, `secondOrderFD_exact_quadratic`,
    `secondOrderFDSnapshotMatrix`, `parametricSecondOrderFDSnapshotMatrix`.
  - `\eqref{eq:optc}` (L517), `\eqref{eq:opt3}` (L523), `\eqref{eq:opt}` (L579), and Section 3.3
    `\eqref{eq:sdp}` (L724–740): `IsSkewSymmMinimizer`, `IsRegSkewMinimizer`,
    `IsDissipativeMinimizer`.
  - Section 4 `\eqref{eq:F2}` (L920): `projGradSnapshotMatrix`,
    `parametricProjGradSnapshotMatrix`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2401_12138

/-! ### 1. GP-OpInf Reduced Model and Energy Laws -/

section Framework

variable {n r : Type*} [Fintype n] [Fintype r]

/-- Right-hand side vector field `D_r *ᵥ reducedGradH gradH Phi yr` of the *GP-OpInf*
reduced-order model. -/
def gpOpInfRhs (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ)
    (yr : r → ℝ) : r → ℝ := Dr *ᵥ reducedGradH gradH Phi yr

theorem gpOpInfRhs_def (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ)
    (yr : r → ℝ) : gpOpInfRhs Dr gradH Phi yr = Dr *ᵥ reducedGradH gradH Phi yr := by
  rfl

@[simp, grind =] theorem gpOpInfRhs_apply (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ))
    (Phi : Matrix n r ℝ) (yr : r → ℝ) (i : r) :
    gpOpInfRhs Dr gradH Phi yr i = (Dr *ᵥ reducedGradH gradH Phi yr) i := by
  rfl

/-- `gpOpInfRhs` coincides with `fomRhs Dr (reducedGradH gradH Phi)`. -/
theorem gpOpInfRhs_eq_fomRhs (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ))
    (Phi : Matrix n r ℝ) (yr : r → ℝ) :
    gpOpInfRhs Dr gradH Phi yr = fomRhs Dr (reducedGradH gradH Phi) yr := by
  rw [gpOpInfRhs_def, fomRhs_def]

/-- Predicate that `yr : ℝ → r → ℝ` solves the *GP-OpInf* ROM ODE
`\dot{y}_r = D_r \nabla_{y_r} H_r(y_r)` on `s`. -/
def IsGPOpInfTrajectoryOn (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ)
    (yr : ℝ → r → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt yr (gpOpInfRhs Dr gradH Phi (yr t)) t

theorem isGPOpInfTrajectoryOn_def (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ))
    (Phi : Matrix n r ℝ) (yr : ℝ → r → ℝ) (s : Set ℝ) :
    IsGPOpInfTrajectoryOn Dr gradH Phi yr s ↔
      ∀ t ∈ s, HasDerivAt yr (gpOpInfRhs Dr gradH Phi (yr t)) t := Iff.rfl

@[simp, grind =] theorem isGPOpInfTrajectoryOn_iff {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {Phi : Matrix n r ℝ} {yr : ℝ → r → ℝ} {s : Set ℝ} :
    IsGPOpInfTrajectoryOn Dr gradH Phi yr s ↔
      ∀ t ∈ s, HasDerivAt yr (gpOpInfRhs Dr gradH Phi (yr t)) t := Iff.rfl

/-- Equivalence between `IsGPOpInfTrajectoryOn` and `IsGradientFOMTrajectoryOn` for the reduced
operator `Dr` and reduced gradient `reducedGradH gradH Phi`. -/
theorem isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn {Dr : Matrix r r ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {Phi : Matrix n r ℝ} {yr : ℝ → r → ℝ} {s : Set ℝ} :
    IsGPOpInfTrajectoryOn Dr gradH Phi yr s ↔
      IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr s := by
  rw [isGPOpInfTrajectoryOn_iff, isGradientFOMTrajectoryOn_iff]
  simp only [gpOpInfRhs_def]

/-- Restriction of a *GP-OpInf* ROM trajectory to a subset `s₁ ⊆ s₂`. -/
theorem IsGPOpInfTrajectoryOn.mono {Dr : Matrix r r ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    {Phi : Matrix n r ℝ} {yr : ℝ → r → ℝ} {s₁ s₂ : Set ℝ}
    (h : IsGPOpInfTrajectoryOn Dr gradH Phi yr s₂) (hs : s₁ ⊆ s₂) :
    IsGPOpInfTrajectoryOn Dr gradH Phi yr s₁ := fun t ht ↦ h t (hs ht)

/-- Conservative *GP-OpInf* energy conservation: when `Drᵀ = -Dr`, `reducedH H Phi` is constant
along any *GP-OpInf* ROM trajectory. -/
theorem gpOpInf_H_eq_H_of_skewSymm {Dr : Matrix r r ℝ} (hDr : Drᵀ = -Dr) {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (Phi : Matrix n r ℝ) {yr : ℝ → r → ℝ} {t₁ t₂ : ℝ}
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGPOpInfTrajectoryOn Dr gradH Phi yr (Set.uIcc t₁ t₂)) :
    reducedH H Phi (yr t₂) = reducedH H Phi (yr t₁) :=
  H_eq_H_of_skewSymm hDr (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z)))
    (isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn.mp htraj)

/-- Dissipative *GP-OpInf* energy monotonicity on convex sets: when `IsNegSemidef Dr`,
`t ↦ reducedH H Phi (yr t)` is antitone along any *GP-OpInf* ROM trajectory on `s`. -/
theorem gpOpInf_H_antitoneOn_of_isNegSemidef {Dr : Matrix r r ℝ} (hDr : IsNegSemidef Dr)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} (Phi : Matrix n r ℝ) {yr : ℝ → r → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGPOpInfTrajectoryOn Dr gradH Phi yr s) :
    AntitoneOn (fun t ↦ reducedH H Phi (yr t)) s :=
  H_antitoneOn_of_isNegSemidef hDr hs (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z)))
    (isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn.mp htraj)

/-- Dissipative *GP-OpInf* energy decay: when `IsNegSemidef Dr` and `t₁ ≤ t₂`,
`reducedH H Phi (yr t₂) ≤ reducedH H Phi (yr t₁)`. -/
theorem gpOpInf_H_le_H_of_isNegSemidef {Dr : Matrix r r ℝ} (hDr : IsNegSemidef Dr)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} (Phi : Matrix n r ℝ) {yr : ℝ → r → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGPOpInfTrajectoryOn Dr gradH Phi yr (Set.Icc t₁ t₂)) :
    reducedH H Phi (yr t₂) ≤ reducedH H Phi (yr t₁) :=
  H_le_H_of_isNegSemidef hDr ht (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z)))
    (isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn.mp htraj)

/-- Strictly dissipative *GP-OpInf* energy decrease when `IsNegDef Dr` and `reducedGradH` does
not vanish on `[t₁, t₂]`. -/
theorem gpOpInf_H_lt_H_of_isNegDef {Dr : Matrix r r ℝ} (hDr : IsNegDef Dr)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} (Phi : Matrix n r ℝ) {yr : ℝ → r → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGPOpInfTrajectoryOn Dr gradH Phi yr (Set.Icc t₁ t₂))
    (hgrad : ∀ t ∈ Set.Icc t₁ t₂, reducedGradH gradH Phi (yr t) ≠ 0) :
    reducedH H Phi (yr t₂) < reducedH H Phi (yr t₁) :=
  H_lt_H_of_isNegDef hDr ht (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z)))
    (isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn.mp htraj) hgrad

/-- Strictly dissipative *GP-OpInf* energy decrease under continuous reduced gradient nonzero at
some point of `[t₁, t₂]`. -/
theorem gpOpInf_H_lt_H_of_isNegDef_of_continuous {Dr : Matrix r r ℝ} (hDr : IsNegDef Dr)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} (Phi : Matrix n r ℝ) {yr : ℝ → r → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGPOpInfTrajectoryOn Dr gradH Phi yr (Set.Icc t₁ t₂))
    (hcont : ContinuousOn (fun t ↦ reducedGradH gradH Phi (yr t)) (Set.Icc t₁ t₂))
    (hne : ∃ t ∈ Set.Icc t₁ t₂, reducedGradH gradH Phi (yr t) ≠ 0) :
    reducedH H Phi (yr t₂) < reducedH H Phi (yr t₁) :=
  H_lt_H_of_isNegDef_of_continuous hDr ht (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z)))
    (isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn.mp htraj) hcont hne

end Framework

/-! ### 2. Gradient Snapshots and Second-Order Finite-Difference Time Derivatives -/

section GradientSnapshots

/-- Non-parametric gradient snapshot matrix `F = [∇_y H(y(t⁰)), ..., ∇_y H(y(tˢ))]`. -/
def gradSnapshotMatrix {n ι : Type*} (gradH : (n → ℝ) → (n → ℝ)) (y : ι → n → ℝ) :
    Matrix n ι ℝ := snapshotMatrix (fun j ↦ gradH (y j))

theorem gradSnapshotMatrix_def {n ι : Type*} (gradH : (n → ℝ) → (n → ℝ)) (y : ι → n → ℝ) :
    gradSnapshotMatrix gradH y = snapshotMatrix (fun j ↦ gradH (y j)) := by
  rfl

@[simp, grind =] theorem gradSnapshotMatrix_apply {n ι : Type*} (gradH : (n → ℝ) → (n → ℝ))
    (y : ι → n → ℝ) (i : n) (j : ι) : gradSnapshotMatrix gradH y i j = gradH (y j) i := by
  rw [gradSnapshotMatrix_def, snapshotMatrix_apply]

@[simp, grind =] theorem gradSnapshotMatrix_col {n ι : Type*} (gradH : (n → ℝ) → (n → ℝ))
    (y : ι → n → ℝ) (j : ι) : (gradSnapshotMatrix gradH y).col j = gradH (y j) := by
  rw [gradSnapshotMatrix_def, snapshotMatrix_col]

/-- Projecting `gradSnapshotMatrix` onto `Phi` evaluates `Phiᵀ *ᵥ gradH (y j)` columnwise. -/
theorem transpose_mul_gradSnapshotMatrix {n r ι : Type*} [Fintype n] (Phi : Matrix n r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (y : ι → n → ℝ) :
    Phiᵀ * gradSnapshotMatrix gradH y = snapshotMatrix (fun j ↦ Phiᵀ *ᵥ gradH (y j)) := by
  rw [gradSnapshotMatrix_def, transpose_mul_snapshotMatrix]

/-- Parametric gradient snapshot matrix `F = [F(μ⁰), ..., F(μᵖ)]`. -/
def parametricGradSnapshotMatrix {n ι₁ ι₂ : Type*} (gradH : ι₁ → (n → ℝ) → (n → ℝ))
    (y : ι₁ → ι₂ → n → ℝ) : Matrix n (ι₁ × ι₂) ℝ :=
  parametricSnapshotMatrix (fun k₁ k₂ ↦ gradH k₁ (y k₁ k₂))

theorem parametricGradSnapshotMatrix_def {n ι₁ ι₂ : Type*} (gradH : ι₁ → (n → ℝ) → (n → ℝ))
    (y : ι₁ → ι₂ → n → ℝ) :
    parametricGradSnapshotMatrix gradH y =
      parametricSnapshotMatrix (fun k₁ k₂ ↦ gradH k₁ (y k₁ k₂)) := by
  rfl

@[simp, grind =] theorem parametricGradSnapshotMatrix_apply {n ι₁ ι₂ : Type*}
    (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (y : ι₁ → ι₂ → n → ℝ) (i : n) (k : ι₁ × ι₂) :
    parametricGradSnapshotMatrix gradH y i k = gradH k.1 (y k.1 k.2) i := by
  rw [parametricGradSnapshotMatrix_def, parametricSnapshotMatrix_apply]

@[simp, grind =] theorem parametricGradSnapshotMatrix_col {n ι₁ ι₂ : Type*}
    (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (y : ι₁ → ι₂ → n → ℝ) (k : ι₁ × ι₂) :
    (parametricGradSnapshotMatrix gradH y).col k = gradH k.1 (y k.1 k.2) := by
  rw [parametricGradSnapshotMatrix_def, parametricSnapshotMatrix_col]

/-- Extracting parameter block `i₁` from `parametricGradSnapshotMatrix` gives
`gradSnapshotMatrix (gradH i₁) (y i₁)`. -/
theorem parametricGradSnapshotMatrix_submatrix_fst {n ι₁ ι₂ : Type*}
    (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (y : ι₁ → ι₂ → n → ℝ) (i₁ : ι₁) :
    (parametricGradSnapshotMatrix gradH y).submatrix id (fun j : ι₂ ↦ (i₁, j)) =
      gradSnapshotMatrix (gradH i₁) (y i₁) := by
  rw [parametricGradSnapshotMatrix_def, parametricSnapshotMatrix_submatrix_fst,
    gradSnapshotMatrix_def]

/-- Projecting `parametricGradSnapshotMatrix` onto `Phi` distributes across parameter blocks. -/
theorem transpose_mul_parametricGradSnapshotMatrix {n r ι₁ ι₂ : Type*} [Fintype n]
    (Phi : Matrix n r ℝ) (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (y : ι₁ → ι₂ → n → ℝ) :
    Phiᵀ * parametricGradSnapshotMatrix gradH y =
      parametricSnapshotMatrix (fun k₁ k₂ ↦ Phiᵀ *ᵥ gradH k₁ (y k₁ k₂)) := by
  rw [parametricGradSnapshotMatrix_def, transpose_mul_parametricSnapshotMatrix]

/-- Projected-state gradient snapshot matrix
`F = [∇_y H(Φ Φᵀ y(t⁰)), ..., ∇_y H(Φ Φᵀ y(tˢ))]`. -/
def projGradSnapshotMatrix {n r ι : Type*} [Fintype n] [Fintype r]
    (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) (y : ι → n → ℝ) : Matrix n ι ℝ :=
  snapshotMatrix (fun j ↦ gradH ((Phi * Phiᵀ) *ᵥ y j))

theorem projGradSnapshotMatrix_def {n r ι : Type*} [Fintype n] [Fintype r]
    (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) (y : ι → n → ℝ) :
    projGradSnapshotMatrix gradH Phi y =
      snapshotMatrix (fun j ↦ gradH ((Phi * Phiᵀ) *ᵥ y j)) := by
  rfl

@[simp, grind =] theorem projGradSnapshotMatrix_apply {n r ι : Type*} [Fintype n] [Fintype r]
    (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) (y : ι → n → ℝ) (i : n) (j : ι) :
    projGradSnapshotMatrix gradH Phi y i j = gradH ((Phi * Phiᵀ) *ᵥ y j) i := by
  rw [projGradSnapshotMatrix_def, snapshotMatrix_apply]

@[simp, grind =] theorem projGradSnapshotMatrix_col {n r ι : Type*} [Fintype n] [Fintype r]
    (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) (y : ι → n → ℝ) (j : ι) :
    (projGradSnapshotMatrix gradH Phi y).col j = gradH ((Phi * Phiᵀ) *ᵥ y j) := by
  rw [projGradSnapshotMatrix_def, snapshotMatrix_col]

/-- Left-multiplying `projGradSnapshotMatrix` by `Phiᵀ` yields snapshots of the reduced
gradient `reducedGradH gradH Phi (Phiᵀ *ᵥ y j)`. -/
theorem transpose_mul_projGradSnapshotMatrix {n r ι : Type*} [Fintype n] [Fintype r]
    (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) (y : ι → n → ℝ) :
    Phiᵀ * projGradSnapshotMatrix gradH Phi y =
      snapshotMatrix (fun j ↦ reducedGradH gradH Phi (Phiᵀ *ᵥ y j)) := by
  rw [projGradSnapshotMatrix_def, transpose_mul_snapshotMatrix]
  congr 1; funext j; rw [reducedGradH_def, mulVec_mulVec]

/-- Parametric projected-state gradient snapshot matrix formed by evaluating `gradH k₁` at
`(Phi * Phiᵀ) *ᵥ y k₁ k₂`. -/
def parametricProjGradSnapshotMatrix {n r ι₁ ι₂ : Type*} [Fintype n] [Fintype r]
    (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) (y : ι₁ → ι₂ → n → ℝ) :
    Matrix n (ι₁ × ι₂) ℝ :=
  parametricSnapshotMatrix (fun k₁ k₂ ↦ gradH k₁ ((Phi * Phiᵀ) *ᵥ y k₁ k₂))

theorem parametricProjGradSnapshotMatrix_def {n r ι₁ ι₂ : Type*} [Fintype n] [Fintype r]
    (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) (y : ι₁ → ι₂ → n → ℝ) :
    parametricProjGradSnapshotMatrix gradH Phi y =
      parametricSnapshotMatrix (fun k₁ k₂ ↦ gradH k₁ ((Phi * Phiᵀ) *ᵥ y k₁ k₂)) := by
  rfl

@[simp, grind =] theorem parametricProjGradSnapshotMatrix_apply {n r ι₁ ι₂ : Type*}
    [Fintype n] [Fintype r] (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ)
    (y : ι₁ → ι₂ → n → ℝ) (i : n) (k : ι₁ × ι₂) :
    parametricProjGradSnapshotMatrix gradH Phi y i k = gradH k.1 ((Phi * Phiᵀ) *ᵥ y k.1 k.2) i := by
  rw [parametricProjGradSnapshotMatrix_def, parametricSnapshotMatrix_apply]

@[simp, grind =] theorem parametricProjGradSnapshotMatrix_col {n r ι₁ ι₂ : Type*}
    [Fintype n] [Fintype r] (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ)
    (y : ι₁ → ι₂ → n → ℝ) (k : ι₁ × ι₂) :
    (parametricProjGradSnapshotMatrix gradH Phi y).col k =
      gradH k.1 ((Phi * Phiᵀ) *ᵥ y k.1 k.2) := by
  rw [parametricProjGradSnapshotMatrix_def, parametricSnapshotMatrix_col]

/-- Extracting parameter block `i₁` from `parametricProjGradSnapshotMatrix` recovers
`projGradSnapshotMatrix (gradH i₁) Phi (y i₁)`. -/
theorem parametricProjGradSnapshotMatrix_submatrix_fst {n r ι₁ ι₂ : Type*}
    [Fintype n] [Fintype r] (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ)
    (y : ι₁ → ι₂ → n → ℝ) (i₁ : ι₁) :
    (parametricProjGradSnapshotMatrix gradH Phi y).submatrix id (fun j : ι₂ ↦ (i₁, j)) =
      projGradSnapshotMatrix (gradH i₁) Phi (y i₁) := by
  rw [parametricProjGradSnapshotMatrix_def, parametricSnapshotMatrix_submatrix_fst,
    projGradSnapshotMatrix_def]

/-- Left-multiplying `parametricProjGradSnapshotMatrix` by `Phiᵀ` yields parametric snapshots of
`reducedGradH`. -/
theorem transpose_mul_parametricProjGradSnapshotMatrix {n r ι₁ ι₂ : Type*}
    [Fintype n] [Fintype r] (gradH : ι₁ → (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ)
    (y : ι₁ → ι₂ → n → ℝ) :
    Phiᵀ * parametricProjGradSnapshotMatrix gradH Phi y =
      parametricSnapshotMatrix (fun k₁ k₂ ↦ reducedGradH (gradH k₁) Phi (Phiᵀ *ᵥ y k₁ k₂)) := by
  rw [parametricProjGradSnapshotMatrix_def, transpose_mul_parametricSnapshotMatrix]
  congr 1; funext k₁ k₂; rw [reducedGradH_def, mulVec_mulVec]

end GradientSnapshots

section FiniteDifferenceTimeDeriv

/-- Second-order finite-difference time derivative operator `\mathcal{D}_t` on uniform grid
spacing `dt` and snapshots `y : Fin (s + 1) → n → ℝ` with `2 ≤ s`, using one-sided three-point
stencils at `j = 0, s` and centered differences in the interior. -/
def secondOrderFD {n : Type*} {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (y : Fin (s + 1) → n → ℝ) (j : Fin (s + 1)) : n → ℝ :=
  if j.val = 0 then
    (2 * dt)⁻¹ • ((-3 : ℝ) • y 0 + (4 : ℝ) • y ⟨1, by omega⟩ - y ⟨2, by omega⟩)
  else if _hlast : j.val = s then
    (2 * dt)⁻¹ • (y ⟨s - 2, by omega⟩ - (4 : ℝ) • y ⟨s - 1, by omega⟩ +
      (3 : ℝ) • y ⟨s, Nat.lt_succ_self s⟩)
  else
    (2 * dt)⁻¹ • (y ⟨j.val + 1, by omega⟩ - y ⟨j.val - 1, by omega⟩)

theorem secondOrderFD_def {n : Type*} {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (y : Fin (s + 1) → n → ℝ) (j : Fin (s + 1)) :
    secondOrderFD hs dt y j =
      if j.val = 0 then
        (2 * dt)⁻¹ • ((-3 : ℝ) • y 0 + (4 : ℝ) • y ⟨1, by omega⟩ - y ⟨2, by omega⟩)
      else if _hlast : j.val = s then
        (2 * dt)⁻¹ • (y ⟨s - 2, by omega⟩ - (4 : ℝ) • y ⟨s - 1, by omega⟩ +
          (3 : ℝ) • y ⟨s, Nat.lt_succ_self s⟩)
      else
        (2 * dt)⁻¹ • (y ⟨j.val + 1, by omega⟩ - y ⟨j.val - 1, by omega⟩) := by
  rfl

/-- Left boundary formula (`j = 0`) for `secondOrderFD`. -/
@[simp, grind =] theorem secondOrderFD_zero {n : Type*} {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (y : Fin (s + 1) → n → ℝ) :
    secondOrderFD hs dt y 0 =
      (2 * dt)⁻¹ • ((-3 : ℝ) • y 0 + (4 : ℝ) • y ⟨1, by omega⟩ - y ⟨2, by omega⟩) := by
  rw [secondOrderFD_def]; simp only [Fin.val_zero, ↓reduceIte]

/-- Interior central-difference formula (`0 < j.val < s`) for `secondOrderFD`. -/
theorem secondOrderFD_interior {n : Type*} {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (y : Fin (s + 1) → n → ℝ) {j : Fin (s + 1)} (hj0 : 0 < j.val) (hjs : j.val < s) :
    secondOrderFD hs dt y j =
      (2 * dt)⁻¹ • (y ⟨j.val + 1, by omega⟩ - y ⟨j.val - 1, by omega⟩) := by
  rw [secondOrderFD_def]; simp only [hj0.ne', hjs.ne, ↓reduceDIte, ↓reduceIte]

/-- Right boundary formula (`j = s`) for `secondOrderFD`. -/
@[simp, grind =] theorem secondOrderFD_last {n : Type*} {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (y : Fin (s + 1) → n → ℝ) :
    secondOrderFD hs dt y ⟨s, Nat.lt_succ_self s⟩ =
      (2 * dt)⁻¹ • (y ⟨s - 2, by omega⟩ - (4 : ℝ) • y ⟨s - 1, by omega⟩ +
        (3 : ℝ) • y ⟨s, Nat.lt_succ_self s⟩) := by
  rw [secondOrderFD_def]; have hs0 : s ≠ 0 := by omega
  simp only [hs0, ↓reduceDIte, ↓reduceIte]

/-- Matrix multiplication `A *ᵥ ·` commutes with `secondOrderFD`. -/
theorem mulVec_secondOrderFD {m n : Type*} [Fintype n] {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (A : Matrix m n ℝ) (y : Fin (s + 1) → n → ℝ) (j : Fin (s + 1)) :
    A *ᵥ secondOrderFD hs dt y j = secondOrderFD hs dt (fun k ↦ A *ᵥ y k) j := by
  rw [secondOrderFD_def, secondOrderFD_def]
  split_ifs <;> simp only [mulVec_smul, mulVec_add, mulVec_sub]

/-- Second-order exactness of `secondOrderFD`: on quadratic curves `y(t) = a + t • b + t^2 • c`
sampled at `t_j = t₀ + j * dt` (`dt ≠ 0`), `secondOrderFD` reproduces `b + (2 * t_j) • c`. -/
theorem secondOrderFD_exact_quadratic {n : Type*} {s : ℕ} (hs : 2 ≤ s) {t0 dt : ℝ}
    (hdt : dt ≠ 0) (a b c : n → ℝ) :
    let y : Fin (s + 1) → n → ℝ := fun k ↦
      a + (t0 + (k : ℝ) * dt) • b + ((t0 + (k : ℝ) * dt) ^ 2) • c
    ∀ j : Fin (s + 1), secondOrderFD hs dt y j = b + (2 * (t0 + (j : ℝ) * dt)) • c := by
  intro y j; ext i; rw [secondOrderFD_def]
  split_ifs with h0 hlast
  · have hj0 : j = 0 := Fin.ext h0; subst hj0
    simp only [y, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Fin.val_zero,
      Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, Nat.cast_ofNat]
    field_simp [hdt]; ring
  · have hjs : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext hlast; subst hjs
    have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hs2 : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by rw [Nat.cast_sub hs, Nat.cast_ofNat]
    simp only [y, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hs1, hs2]
    field_simp [hdt]; ring
  · have hj_ge : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr h0
    have hj1 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by rw [Nat.cast_sub hj_ge, Nat.cast_one]
    have hj2 : ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    simp only [y, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hj1, hj2]
    field_simp [hdt]; ring

/-- First-order exactness of `secondOrderFD` on affine trajectories
`y_j = a + (t₀ + j * dt) • b`. -/
theorem secondOrderFD_exact_affine {n : Type*} {s : ℕ} (hs : 2 ≤ s) {t0 dt : ℝ}
    (hdt : dt ≠ 0) (a b : n → ℝ) (j : Fin (s + 1)) :
    secondOrderFD hs dt (fun k ↦ a + (t0 + (k : ℝ) * dt) • b) j = b := by
  simpa using secondOrderFD_exact_quadratic hs hdt a b 0 j

/-- General snapshot time-derivative matrix `Ẏ = [D_t[y](t⁰), ..., D_t[y](tˢ)]`. -/
def snapshotTimeDerivMatrix {n ι : Type*} (Dt : (ι → n → ℝ) → (ι → n → ℝ))
    (y : ι → n → ℝ) : Matrix n ι ℝ := snapshotMatrix (Dt y)

theorem snapshotTimeDerivMatrix_def {n ι : Type*} (Dt : (ι → n → ℝ) → (ι → n → ℝ))
    (y : ι → n → ℝ) : snapshotTimeDerivMatrix Dt y = snapshotMatrix (Dt y) := by
  rfl

@[simp, grind =] theorem snapshotTimeDerivMatrix_apply {n ι : Type*}
    (Dt : (ι → n → ℝ) → (ι → n → ℝ)) (y : ι → n → ℝ) (i : n) (j : ι) :
    snapshotTimeDerivMatrix Dt y i j = Dt y j i := by
  rw [snapshotTimeDerivMatrix_def, snapshotMatrix_apply]

@[simp, grind =] theorem snapshotTimeDerivMatrix_col {n ι : Type*}
    (Dt : (ι → n → ℝ) → (ι → n → ℝ)) (y : ι → n → ℝ) (j : ι) :
    (snapshotTimeDerivMatrix Dt y).col j = Dt y j := by
  rw [snapshotTimeDerivMatrix_def, snapshotMatrix_col]

/-- Second-order finite-difference snapshot matrix `Ẏ` built from `secondOrderFD`. -/
def secondOrderFDSnapshotMatrix {n : Type*} {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (y : Fin (s + 1) → n → ℝ) : Matrix n (Fin (s + 1)) ℝ :=
  snapshotTimeDerivMatrix (secondOrderFD hs dt) y

theorem secondOrderFDSnapshotMatrix_def {n : Type*} {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (y : Fin (s + 1) → n → ℝ) :
    secondOrderFDSnapshotMatrix hs dt y = snapshotTimeDerivMatrix (secondOrderFD hs dt) y := by
  rfl

@[simp, grind =] theorem secondOrderFDSnapshotMatrix_apply {n : Type*} {s : ℕ} (hs : 2 ≤ s)
    (dt : ℝ) (y : Fin (s + 1) → n → ℝ) (i : n) (j : Fin (s + 1)) :
    secondOrderFDSnapshotMatrix hs dt y i j = secondOrderFD hs dt y j i := by
  rw [secondOrderFDSnapshotMatrix_def, snapshotTimeDerivMatrix_apply]

@[simp, grind =] theorem secondOrderFDSnapshotMatrix_col {n : Type*} {s : ℕ} (hs : 2 ≤ s)
    (dt : ℝ) (y : Fin (s + 1) → n → ℝ) (j : Fin (s + 1)) :
    (secondOrderFDSnapshotMatrix hs dt y).col j = secondOrderFD hs dt y j := by
  rw [secondOrderFDSnapshotMatrix_def, snapshotTimeDerivMatrix_col]

/-- Projecting `secondOrderFDSnapshotMatrix` onto `Phi` commutes with second-order finite
differentiation. -/
theorem transpose_mul_secondOrderFDSnapshotMatrix {n r : Type*} [Fintype n] {s : ℕ} (hs : 2 ≤ s)
    (dt : ℝ) (Phi : Matrix n r ℝ) (y : Fin (s + 1) → n → ℝ) :
    Phiᵀ * secondOrderFDSnapshotMatrix hs dt y =
      secondOrderFDSnapshotMatrix hs dt (fun j ↦ Phiᵀ *ᵥ y j) := by
  rw [secondOrderFDSnapshotMatrix_def, snapshotTimeDerivMatrix_def, transpose_mul_snapshotMatrix]
  congr 1; funext j; exact mulVec_secondOrderFD hs dt Phiᵀ y j

/-- Parametric second-order finite-difference snapshot matrix `Ẏ = [Ẏ(μ⁰), ..., Ẏ(μᵖ)]`. -/
def parametricSecondOrderFDSnapshotMatrix {n ι₁ : Type*} {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (y : ι₁ → Fin (s + 1) → n → ℝ) : Matrix n (ι₁ × Fin (s + 1)) ℝ :=
  parametricSnapshotMatrix (fun k₁ ↦ secondOrderFD hs dt (y k₁))

theorem parametricSecondOrderFDSnapshotMatrix_def {n ι₁ : Type*} {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    (y : ι₁ → Fin (s + 1) → n → ℝ) :
    parametricSecondOrderFDSnapshotMatrix hs dt y =
      parametricSnapshotMatrix (fun k₁ ↦ secondOrderFD hs dt (y k₁)) := by
  rfl

@[simp, grind =] theorem parametricSecondOrderFDSnapshotMatrix_apply {n ι₁ : Type*} {s : ℕ}
    (hs : 2 ≤ s) (dt : ℝ) (y : ι₁ → Fin (s + 1) → n → ℝ) (i : n) (k : ι₁ × Fin (s + 1)) :
    parametricSecondOrderFDSnapshotMatrix hs dt y i k = secondOrderFD hs dt (y k.1) k.2 i := by
  rw [parametricSecondOrderFDSnapshotMatrix_def, parametricSnapshotMatrix_apply]

@[simp, grind =] theorem parametricSecondOrderFDSnapshotMatrix_col {n ι₁ : Type*} {s : ℕ}
    (hs : 2 ≤ s) (dt : ℝ) (y : ι₁ → Fin (s + 1) → n → ℝ) (k : ι₁ × Fin (s + 1)) :
    (parametricSecondOrderFDSnapshotMatrix hs dt y).col k = secondOrderFD hs dt (y k.1) k.2 := by
  rw [parametricSecondOrderFDSnapshotMatrix_def, parametricSnapshotMatrix_col]

/-- Extracting parameter block `i₁` from `parametricSecondOrderFDSnapshotMatrix` recovers
`secondOrderFDSnapshotMatrix hs dt (y i₁)`. -/
theorem parametricSecondOrderFDSnapshotMatrix_submatrix_fst {n ι₁ : Type*} {s : ℕ} (hs : 2 ≤ s)
    (dt : ℝ) (y : ι₁ → Fin (s + 1) → n → ℝ) (i₁ : ι₁) :
    (parametricSecondOrderFDSnapshotMatrix hs dt y).submatrix id (fun j ↦ (i₁, j)) =
      secondOrderFDSnapshotMatrix hs dt (y i₁) := by
  rw [parametricSecondOrderFDSnapshotMatrix_def, parametricSnapshotMatrix_submatrix_fst,
    secondOrderFDSnapshotMatrix_def, snapshotTimeDerivMatrix_def]

/-- Projecting `parametricSecondOrderFDSnapshotMatrix` onto `Phi` distributes across parameter
blocks and commutes with `secondOrderFD`. -/
theorem transpose_mul_parametricSecondOrderFDSnapshotMatrix {n r ι₁ : Type*} [Fintype n] {s : ℕ}
    (hs : 2 ≤ s) (dt : ℝ) (Phi : Matrix n r ℝ) (y : ι₁ → Fin (s + 1) → n → ℝ) :
    Phiᵀ * parametricSecondOrderFDSnapshotMatrix hs dt y =
      parametricSecondOrderFDSnapshotMatrix hs dt (fun k₁ k₂ ↦ Phiᵀ *ᵥ y k₁ k₂) := by
  rw [parametricSecondOrderFDSnapshotMatrix_def, transpose_mul_parametricSnapshotMatrix]
  congr 1; funext k₁ k₂; exact mulVec_secondOrderFD hs dt Phiᵀ (y k₁) k₂

end FiniteDifferenceTimeDeriv

/-! ### 3. GP-OpInf Optimization Formulations -/

section OptimizationProblems

variable {r s : Type*} [Fintype r] [Fintype s]

/-- Global minimizer of the conservative *GP-OpInf* problem minimizing `(1 / 2) ‖Ẏ_r - X F_r‖_F²`
over skew-symmetric matrices `Xᵀ = -X`. -/
def IsSkewSymmMinimizer (Ydotr Fr : Matrix r s ℝ) (Dr : Matrix r r ℝ) : Prop :=
  Drᵀ = -Dr ∧ ∀ X : Matrix r r ℝ, Xᵀ = -X →
    (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr ≤ (1 / 2 : ℝ) * frobFitObj Ydotr Fr X

theorem isSkewSymmMinimizer_def (Ydotr Fr : Matrix r s ℝ) (Dr : Matrix r r ℝ) :
    IsSkewSymmMinimizer Ydotr Fr Dr ↔
      Drᵀ = -Dr ∧ ∀ X : Matrix r r ℝ, Xᵀ = -X →
        (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr ≤ (1 / 2 : ℝ) * frobFitObj Ydotr Fr X := Iff.rfl

@[simp, grind =] theorem isSkewSymmMinimizer_iff {Ydotr Fr : Matrix r s ℝ}
    {Dr : Matrix r r ℝ} :
    IsSkewSymmMinimizer Ydotr Fr Dr ↔
      Drᵀ = -Dr ∧ ∀ X : Matrix r r ℝ, Xᵀ = -X →
        (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr ≤ (1 / 2 : ℝ) * frobFitObj Ydotr Fr X := Iff.rfl

/-- Equivalence between minimizing `(1/2) * frobFitObj` and minimizing `frobFitObj` over
skew-symmetric matrices. -/
theorem isSkewSymmMinimizer_iff_frobFitObj {Ydotr Fr : Matrix r s ℝ} {Dr : Matrix r r ℝ} :
    IsSkewSymmMinimizer Ydotr Fr Dr ↔
      Drᵀ = -Dr ∧ ∀ X : Matrix r r ℝ, Xᵀ = -X →
        frobFitObj Ydotr Fr Dr ≤ frobFitObj Ydotr Fr X := by
  rw [isSkewSymmMinimizer_iff]
  exact ⟨fun ⟨hD, h⟩ ↦ ⟨hD, fun X hX ↦ by linarith [h X hX]⟩,
    fun ⟨hD, h⟩ ↦ ⟨hD, fun X hX ↦ by linarith [h X hX]⟩⟩

/-- Global minimizer of the regularized conservative *GP-OpInf* problem minimizing
`(1 / 2) ‖Ẏ_r - X F_r‖_F² + (eps / 2) ‖X‖_F²` over skew-symmetric matrices `Xᵀ = -X`. -/
def IsRegSkewMinimizer (Ydotr Fr : Matrix r s ℝ) (eps : ℝ) (Dr : Matrix r r ℝ) : Prop :=
  Drᵀ = -Dr ∧ ∀ X : Matrix r r ℝ, Xᵀ = -X →
    (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr + (eps / 2) * ‖Dr‖ ^ 2 ≤
      (1 / 2 : ℝ) * frobFitObj Ydotr Fr X + (eps / 2) * ‖X‖ ^ 2

theorem isRegSkewMinimizer_def (Ydotr Fr : Matrix r s ℝ) (eps : ℝ) (Dr : Matrix r r ℝ) :
    IsRegSkewMinimizer Ydotr Fr eps Dr ↔
      Drᵀ = -Dr ∧ ∀ X : Matrix r r ℝ, Xᵀ = -X →
        (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr + (eps / 2) * ‖Dr‖ ^ 2 ≤
          (1 / 2 : ℝ) * frobFitObj Ydotr Fr X + (eps / 2) * ‖X‖ ^ 2 := Iff.rfl

@[simp, grind =] theorem isRegSkewMinimizer_iff {Ydotr Fr : Matrix r s ℝ} {eps : ℝ}
    {Dr : Matrix r r ℝ} :
    IsRegSkewMinimizer Ydotr Fr eps Dr ↔
      Drᵀ = -Dr ∧ ∀ X : Matrix r r ℝ, Xᵀ = -X →
        (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr + (eps / 2) * ‖Dr‖ ^ 2 ≤
          (1 / 2 : ℝ) * frobFitObj Ydotr Fr X + (eps / 2) * ‖X‖ ^ 2 := Iff.rfl

/-- Global minimizer of the dissipative *GP-OpInf* problem minimizing `(1 / 2) ‖Ẏ_r - X F_r‖_F²`
over negative semi-definite matrices `IsNegSemidef X`. -/
def IsDissipativeMinimizer (Ydotr Fr : Matrix r s ℝ) (Dr : Matrix r r ℝ) : Prop :=
  IsNegSemidef Dr ∧ ∀ X : Matrix r r ℝ, IsNegSemidef X →
    (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr ≤ (1 / 2 : ℝ) * frobFitObj Ydotr Fr X

theorem isDissipativeMinimizer_def (Ydotr Fr : Matrix r s ℝ) (Dr : Matrix r r ℝ) :
    IsDissipativeMinimizer Ydotr Fr Dr ↔
      IsNegSemidef Dr ∧ ∀ X : Matrix r r ℝ, IsNegSemidef X →
        (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr ≤ (1 / 2 : ℝ) * frobFitObj Ydotr Fr X := Iff.rfl

@[simp, grind =] theorem isDissipativeMinimizer_iff {Ydotr Fr : Matrix r s ℝ}
    {Dr : Matrix r r ℝ} :
    IsDissipativeMinimizer Ydotr Fr Dr ↔
      IsNegSemidef Dr ∧ ∀ X : Matrix r r ℝ, IsNegSemidef X →
        (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr ≤ (1 / 2 : ℝ) * frobFitObj Ydotr Fr X := Iff.rfl

/-- Equivalence between `IsDissipativeMinimizer Ydotr Fr Dr` and minimizing `frobFitObj Ydotr Fr`
over negative semi-definite matrices. -/
theorem isDissipativeMinimizer_iff_frobFitObj {Ydotr Fr : Matrix r s ℝ} {Dr : Matrix r r ℝ} :
    IsDissipativeMinimizer Ydotr Fr Dr ↔
      IsNegSemidef Dr ∧ ∀ X : Matrix r r ℝ, IsNegSemidef X →
        frobFitObj Ydotr Fr Dr ≤ frobFitObj Ydotr Fr X := by
  rw [isDissipativeMinimizer_iff]
  exact ⟨fun ⟨hD, h⟩ ↦ ⟨hD, fun X hX ↦ by linarith [h X hX]⟩,
    fun ⟨hD, h⟩ ↦ ⟨hD, fun X hX ↦ by linarith [h X hX]⟩⟩

/-- Equivalence between `IsDissipativeMinimizer Ydotr Fr Dr` and minimizing the zero-barrier
augmented objective `augmentedBarrierObj Ydotr Fr 0`. -/
theorem isDissipativeMinimizer_iff_augmentedBarrierObj_zero [DecidableEq r]
    {Ydotr Fr : Matrix r s ℝ} {Dr : Matrix r r ℝ} :
    IsDissipativeMinimizer Ydotr Fr Dr ↔
      IsNegSemidef Dr ∧ ∀ X : Matrix r r ℝ, IsNegSemidef X →
        augmentedBarrierObj Ydotr Fr 0 Dr ≤ augmentedBarrierObj Ydotr Fr 0 X := by
  simpa only [augmentedBarrierObj_zero] using
    (isDissipativeMinimizer_iff_frobFitObj (Ydotr := Ydotr) (Fr := Fr) (Dr := Dr))

end OptimizationProblems

end Papers.arxiv_2401_12138
