module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Misspecified Nuisance Models and Symmetric Parametrization

This module provides the foundational definitions and API lemmas for the formalization of
Heather Battey and Nancy Reid's paper *"On the role of parametrization in models with a
misspecified nuisance component"* (`arXiv:2402.05708`).

## Main declarations

- `expectedScorePsi`, `expectedScoreLambda`, `expectedCrossDeriv`: expected score and
  cross-partial derivative operators under a true probability measure `μ`.
- `IsMOrthogonalAt`, `IsGlobalMOrthogonal`, `IsLocalMOrthogonalPsi`,
  `IsLocalMOrthogonalLambda`, `HasParameterCut`, `IsScoreLimit`: parameter `m`-orthogonality
  (global and local), parameter cuts, and limiting MLE score equations.
- `blockInfo`, `schurComplementInfo`, `outerScoreMatrix`, `neymanScore`: block Fisher
  information, Schur complement, outer-product score matrix, and Neyman-orthogonal score.
- `IsTransformationModel`, `IsPsiSymmetricParam`, `IsAntisymmetricScore`: transformation
  models, `ψ`-symmetric parametrizations, and induced antisymmetry of the score derivative.

## Source correspondence

- `main.tex:136-138`: `IsScoreLimit`.
- `main.tex:159-165` (Definition of parameter `m`-orthogonality and parameter cut):
  `IsMOrthogonalAt`, `IsGlobalMOrthogonal`, `IsLocalMOrthogonalPsi`,
  `IsLocalMOrthogonalLambda`, `HasParameterCut`.
- `main.tex:195-211`: `blockInfo`, `expectedScorePsi`,
  `expectedScoreLambda`.
- `main.tex:270-305`:
  `IsTransformationModel`, `IsPsiSymmetricParam`.
- `main.tex:335-337`: `IsAntisymmetricScore`.
- `main.tex:584-586`, `654-662`:
  `outerScoreMatrix`, `neymanScore`, `schurComplementInfo`.

## Source notes

None in this definitions module; see `Papers/arxiv_2402_05708/README.md` (`## Formalization Notes`)
for clarifications in source propositions and remarks.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory

public section

section Orthogonality

variable {E F 𝒴 : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [MeasurableSpace 𝒴]

/-- The expected partial derivative (score) of the log-likelihood `ℓ` with respect to the
interest parameter `ψ`, evaluated at `(ψ, lam)` under the true measure `μ`. -/
noncomputable def expectedScorePsi (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (ψ : E) (lam : F) : E →L[ℝ] ℝ :=
  ∫ y, fderiv ℝ (fun ψ' ↦ ℓ ψ' lam y) ψ ∂μ

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Definition lemma for `expectedScorePsi`. -/
theorem expectedScorePsi_def (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ) (ψ : E) (lam : F) :
    expectedScorePsi μ ℓ ψ lam = ∫ y, fderiv ℝ (fun ψ' ↦ ℓ ψ' lam y) ψ ∂μ := by rfl

/-- The expected partial derivative (score) of the log-likelihood `ℓ` with respect to the
nuisance parameter `lam`, evaluated at `(ψ, lam)` under the true measure `μ`. -/
noncomputable def expectedScoreLambda (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (ψ : E) (lam : F) : F →L[ℝ] ℝ :=
  ∫ y, fderiv ℝ (fun lam' ↦ ℓ ψ lam' y) lam ∂μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Definition lemma for `expectedScoreLambda`. -/
theorem expectedScoreLambda_def (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ) (ψ : E) (lam : F) :
    expectedScoreLambda μ ℓ ψ lam = ∫ y, fderiv ℝ (fun lam' ↦ ℓ ψ lam' y) lam ∂μ := by rfl

/-- The expected cross-partial derivative `𝔼_m[∇²_{ψλ} ℓ(ψ, λ)]`, viewing the `ψ`-score as a
function of the nuisance parameter `lam`. -/
noncomputable def expectedCrossDeriv (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (ψ : E) (lam : F) : F →L[ℝ] (E →L[ℝ] ℝ) :=
  ∫ y, fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam ∂μ

/-- Definition lemma for `expectedCrossDeriv`. -/
theorem expectedCrossDeriv_def (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ) (ψ : E) (lam : F) :
    expectedCrossDeriv μ ℓ ψ lam =
      ∫ y, fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam ∂μ := by rfl

/-- The expected cross-partial derivative under an assumed model family `ν ψ lam`. -/
noncomputable def assumedCrossDeriv (ν : E → F → Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (ψ : E) (lam : F) : F →L[ℝ] (E →L[ℝ] ℝ) :=
  expectedCrossDeriv (ν ψ lam) ℓ ψ lam

/-- Definition lemma for `assumedCrossDeriv`. -/
theorem assumedCrossDeriv_def (ν : E → F → Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (ψ : E) (lam : F) :
    assumedCrossDeriv ν ℓ ψ lam = expectedCrossDeriv (ν ψ lam) ℓ ψ lam := by rfl

/-- Parameter `m`-orthogonality at a point `(ψ, lam)`: `𝔼_m[∇²_{ψλ} ℓ(ψ, lam)] = 0`. -/
def IsMOrthogonalAt (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ) (ψ : E) (lam : F) : Prop :=
  expectedCrossDeriv μ ℓ ψ lam = 0

/-- Unfolding lemma for `IsMOrthogonalAt`. -/
@[simp]
theorem isMOrthogonalAt_iff (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ) (ψ : E) (lam : F) :
    IsMOrthogonalAt μ ℓ ψ lam ↔ expectedCrossDeriv μ ℓ ψ lam = 0 := by rfl

/-- Global parameter `m`-orthogonality `Ψ ⊥_m Λ` on `Ψ × Λ`. -/
def IsGlobalMOrthogonal (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (Ψ : Set E) (Λ : Set F) : Prop :=
  ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, IsMOrthogonalAt μ ℓ ψ lam

/-- Unfolding lemma for `IsGlobalMOrthogonal`. -/
@[simp]
theorem isGlobalMOrthogonal_iff (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (Ψ : Set E) (Λ : Set F) :
    IsGlobalMOrthogonal μ ℓ Ψ Λ ↔ ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, IsMOrthogonalAt μ ℓ ψ lam := by rfl

/-- Local parameter `m`-orthogonality `ψ ⊥_m Λ` at a fixed `ψ` for all `lam ∈ Λ`. -/
def IsLocalMOrthogonalPsi (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (ψ : E) (Λ : Set F) : Prop :=
  ∀ lam ∈ Λ, IsMOrthogonalAt μ ℓ ψ lam

/-- Unfolding lemma for `IsLocalMOrthogonalPsi`. -/
@[simp]
theorem isLocalMOrthogonalPsi_iff (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (ψ : E) (Λ : Set F) :
    IsLocalMOrthogonalPsi μ ℓ ψ Λ ↔ ∀ lam ∈ Λ, IsMOrthogonalAt μ ℓ ψ lam := by rfl

/-- Local parameter `m`-orthogonality `Ψ ⊥_m lam` at a fixed `lam` for all `ψ ∈ Ψ`. -/
def IsLocalMOrthogonalLambda (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (Ψ : Set E) (lam : F) : Prop :=
  ∀ ψ ∈ Ψ, IsMOrthogonalAt μ ℓ ψ lam

/-- Unfolding lemma for `IsLocalMOrthogonalLambda`. -/
@[simp]
theorem isLocalMOrthogonalLambda_iff (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (Ψ : Set E) (lam : F) :
    IsLocalMOrthogonalLambda μ ℓ Ψ lam ↔ ∀ ψ ∈ Ψ, IsMOrthogonalAt μ ℓ ψ lam := by rfl

/-- A parameter cut on `Ψ × Λ`: the pointwise cross-partial derivative `∇²_{ψλ} ℓ(ψ, lam; y)`
vanishes identically in `(ψ, lam, y)`. -/
def HasParameterCut (ℓ : E → F → 𝒴 → ℝ) (Ψ : Set E) (Λ : Set F) : Prop :=
  ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ y : 𝒴,
    fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam = 0

omit [MeasurableSpace 𝒴] in
/-- Unfolding lemma for `HasParameterCut`. -/
@[simp]
theorem hasParameterCut_iff (ℓ : E → F → 𝒴 → ℝ) (Ψ : Set E) (Λ : Set F) :
    HasParameterCut ℓ Ψ Λ ↔
      ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ y : 𝒴,
        fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam = 0 := by rfl

/-- The MLE probability limit `(ψ₀, lam₀) ∈ Ψ × Λ` solving `𝔼_m[∇_{(ψ, λ)} ℓ(ψ₀, lam₀)] = 0`. -/
def IsScoreLimit (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (Ψ : Set E) (Λ : Set F) (ψ₀ : E) (lam₀ : F) : Prop :=
  ψ₀ ∈ Ψ ∧ lam₀ ∈ Λ ∧ expectedScorePsi μ ℓ ψ₀ lam₀ = 0 ∧ expectedScoreLambda μ ℓ ψ₀ lam₀ = 0

/-- Unfolding lemma for `IsScoreLimit`. -/
@[simp]
theorem isScoreLimit_iff (μ : Measure 𝒴) (ℓ : E → F → 𝒴 → ℝ)
    (Ψ : Set E) (Λ : Set F) (ψ₀ : E) (lam₀ : F) :
    IsScoreLimit μ ℓ Ψ Λ ψ₀ lam₀ ↔
      ψ₀ ∈ Ψ ∧ lam₀ ∈ Λ ∧ expectedScorePsi μ ℓ ψ₀ lam₀ = 0 ∧
        expectedScoreLambda μ ℓ ψ₀ lam₀ = 0 := by rfl

end Orthogonality

section BlockInfoAndNeyman

variable {p q : Type*}

/-- The `2 × 2` block Fisher information matrix built from the four block submatrices
`i_{ψψ}`, `i_{ψλ}`, `i_{λψ}`, and `i_{λλ}`. -/
def blockInfo (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Matrix.fromBlocks i_pp i_pl i_lp i_ll

/-- Definition lemma for `blockInfo`. -/
theorem blockInfo_def (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ) :
    blockInfo i_pp i_pl i_lp i_ll = Matrix.fromBlocks i_pp i_pl i_lp i_ll := by rfl

/-- Top-left block projection of `blockInfo`. -/
@[simp]
theorem blockInfo_toBlocks₁₁ (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ) :
    (blockInfo i_pp i_pl i_lp i_ll).toBlocks₁₁ = i_pp := by rfl

/-- Top-right block projection of `blockInfo`. -/
@[simp]
theorem blockInfo_toBlocks₁₂ (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ) :
    (blockInfo i_pp i_pl i_lp i_ll).toBlocks₁₂ = i_pl := by rfl

/-- Bottom-left block projection of `blockInfo`. -/
@[simp]
theorem blockInfo_toBlocks₂₁ (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ) :
    (blockInfo i_pp i_pl i_lp i_ll).toBlocks₂₁ = i_lp := by rfl

/-- Bottom-right block projection of `blockInfo`. -/
@[simp]
theorem blockInfo_toBlocks₂₂ (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ) :
    (blockInfo i_pp i_pl i_lp i_ll).toBlocks₂₂ = i_ll := by rfl

/-- The adjusted (partial) Fisher information for `ψ` adjusting for estimation of `λ`:
`i_{ψψ.λ} = i_{ψψ} - i_{ψλ} i_{λλ}⁻¹ i_{λψ}`. -/
noncomputable def schurComplementInfo [Fintype q] [DecidableEq q]
    (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ) : Matrix p p ℝ :=
  i_pp - i_pl * i_ll⁻¹ * i_lp

/-- Definition lemma for `schurComplementInfo`. -/
theorem schurComplementInfo_def [Fintype q] [DecidableEq q]
    (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ) :
    schurComplementInfo i_pp i_pl i_lp i_ll = i_pp - i_pl * i_ll⁻¹ * i_lp := by rfl

/-- The expected outer product of score vectors `q = 𝔼_m[(∇ ℓ)(∇ ℓ)^T]` on a probability space. -/
noncomputable def outerScoreMatrix {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (sPsi : 𝒴 → p → ℝ) (sLam : 𝒴 → q → ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  let q₁₁ : Matrix p p ℝ := Matrix.of fun j k ↦ ∫ y, sPsi y j * sPsi y k ∂μ
  let q₁₂ : Matrix p q ℝ := Matrix.of fun j k ↦ ∫ y, sPsi y j * sLam y k ∂μ
  let q₂₁ : Matrix q p ℝ := Matrix.of fun j k ↦ ∫ y, sLam y j * sPsi y k ∂μ
  let q₂₂ : Matrix q q ℝ := Matrix.of fun j k ↦ ∫ y, sLam y j * sLam y k ∂μ
  Matrix.fromBlocks q₁₁ q₁₂ q₂₁ q₂₂

/-- Definition lemma for `outerScoreMatrix`. -/
theorem outerScoreMatrix_def {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (sPsi : 𝒴 → p → ℝ) (sLam : 𝒴 → q → ℝ) :
    outerScoreMatrix μ sPsi sLam =
      Matrix.fromBlocks
        (Matrix.of fun j k ↦ ∫ y, sPsi y j * sPsi y k ∂μ)
        (Matrix.of fun j k ↦ ∫ y, sPsi y j * sLam y k ∂μ)
        (Matrix.of fun j k ↦ ∫ y, sLam y j * sPsi y k ∂μ)
        (Matrix.of fun j k ↦ ∫ y, sLam y j * sLam y k ∂μ) := by rfl

/-- Top-left block projection of `outerScoreMatrix`. -/
@[simp]
theorem outerScoreMatrix_toBlocks₁₁ {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (sPsi : 𝒴 → p → ℝ) (sLam : 𝒴 → q → ℝ) :
    (outerScoreMatrix μ sPsi sLam).toBlocks₁₁ =
      Matrix.of fun j k ↦ ∫ y, sPsi y j * sPsi y k ∂μ := by rfl

/-- Top-right block projection of `outerScoreMatrix`. -/
@[simp]
theorem outerScoreMatrix_toBlocks₁₂ {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (sPsi : 𝒴 → p → ℝ) (sLam : 𝒴 → q → ℝ) :
    (outerScoreMatrix μ sPsi sLam).toBlocks₁₂ =
      Matrix.of fun j k ↦ ∫ y, sPsi y j * sLam y k ∂μ := by rfl

/-- Bottom-left block projection of `outerScoreMatrix`. -/
@[simp]
theorem outerScoreMatrix_toBlocks₂₁ {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (sPsi : 𝒴 → p → ℝ) (sLam : 𝒴 → q → ℝ) :
    (outerScoreMatrix μ sPsi sLam).toBlocks₂₁ =
      Matrix.of fun j k ↦ ∫ y, sLam y j * sPsi y k ∂μ := by rfl

/-- Bottom-right block projection of `outerScoreMatrix`. -/
@[simp]
theorem outerScoreMatrix_toBlocks₂₂ {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (sPsi : 𝒴 → p → ℝ) (sLam : 𝒴 → q → ℝ) :
    (outerScoreMatrix μ sPsi sLam).toBlocks₂₂ =
      Matrix.of fun j k ↦ ∫ y, sLam y j * sLam y k ∂μ := by rfl

/-- The Neyman-orthogonal score `s_N = ℓ_ψ - i_{ψλ} i_{λλ}⁻¹ ℓ_λ`. -/
noncomputable def neymanScore [Fintype q] [DecidableEq q]
    (i_pl : Matrix p q ℝ) (i_ll : Matrix q q ℝ)
    (lPsi : p → ℝ) (lLam : q → ℝ) : p → ℝ :=
  lPsi - (i_pl * i_ll⁻¹).mulVec lLam

/-- Definition lemma for `neymanScore`. -/
theorem neymanScore_def [Fintype q] [DecidableEq q]
    (i_pl : Matrix p q ℝ) (i_ll : Matrix q q ℝ)
    (lPsi : p → ℝ) (lLam : q → ℝ) :
    neymanScore i_pl i_ll lPsi lLam = lPsi - (i_pl * i_ll⁻¹).mulVec lLam := by rfl

/-- Componentwise evaluation of `neymanScore`. -/
@[simp]
theorem neymanScore_apply [Fintype q] [DecidableEq q]
    (i_pl : Matrix p q ℝ) (i_ll : Matrix q q ℝ)
    (lPsi : p → ℝ) (lLam : q → ℝ) (j : p) :
    neymanScore i_pl i_ll lPsi lLam j = lPsi j - (i_pl * i_ll⁻¹).mulVec lLam j := by rfl

end BlockInfoAndNeyman

section SymmetricParametrization

/-- A transformation model `𝒫_G` on sample space `𝒴` and parameter space `Γ` under the action
of a group `G`: shifting the parameter by `g ∈ G` agrees with pushing forward the probability
measure along `y ↦ g • y`. -/
def IsTransformationModel (G : Type*) {𝒴 Γ : Type*} [Group G] [MulAction G 𝒴]
    [MulAction G Γ] [MeasurableSpace 𝒴] (P : Γ → Measure 𝒴) : Prop :=
  ∀ (g : G) (γ : Γ), (P γ).map (fun y ↦ g • y) = P (g • γ)

/-- Unfolding lemma for `IsTransformationModel`. -/
@[simp]
theorem isTransformationModel_iff (G : Type*) {𝒴 Γ : Type*} [Group G] [MulAction G 𝒴]
    [MulAction G Γ] [MeasurableSpace 𝒴] (P : Γ → Measure 𝒴) :
    IsTransformationModel G P ↔
      ∀ (g : G) (γ : Γ), (P γ).map (fun y ↦ g • y) = P (g • γ) := by rfl

/-- `ψ`-symmetric parametrization (Definition `defSymmetric`) of conditional densities `f₁, f₀`
relative to a baseline density `fU` and group action `g : Ψ → G`, with positive Jacobian factors
`J₁, J₀` satisfying `J₁ ψ y₁ * J₀ ψ y₀ = 1`. -/
def IsPsiSymmetricParam {G Ψ 𝒴 Γ : Type*} [Group G] [MulAction G 𝒴] [MulAction G Γ]
    (g : Ψ → G) (f₁ f₀ fU : Γ → 𝒴 → ℝ) (J₁ J₀ : Ψ → 𝒴 → ℝ) : Prop :=
  (∀ ψ y₁, 0 < J₁ ψ y₁) ∧
  (∀ ψ y₀, 0 < J₀ ψ y₀) ∧
  (∀ ψ y₁ y₀, J₁ ψ y₁ * J₀ ψ y₀ = 1) ∧
  (∀ ψ γ y₁, f₁ (g ψ • γ) y₁ = fU γ ((g ψ)⁻¹ • y₁) * J₁ ψ y₁) ∧
  (∀ ψ γ y₀, f₀ ((g ψ)⁻¹ • γ) y₀ = fU γ (g ψ • y₀) * J₀ ψ y₀)

/-- Unfolding lemma for `IsPsiSymmetricParam`. -/
@[simp]
theorem isPsiSymmetricParam_iff {G Ψ 𝒴 Γ : Type*} [Group G] [MulAction G 𝒴] [MulAction G Γ]
    (g : Ψ → G) (f₁ f₀ fU : Γ → 𝒴 → ℝ) (J₁ J₀ : Ψ → 𝒴 → ℝ) :
    IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀ ↔
      (∀ ψ y₁, 0 < J₁ ψ y₁) ∧
      (∀ ψ y₀, 0 < J₀ ψ y₀) ∧
      (∀ ψ y₁ y₀, J₁ ψ y₁ * J₀ ψ y₀ = 1) ∧
      (∀ ψ γ y₁, f₁ (g ψ • γ) y₁ = fU γ ((g ψ)⁻¹ • y₁) * J₁ ψ y₁) ∧
      (∀ ψ γ y₀, f₀ ((g ψ)⁻¹ • γ) y₀ = fU γ (g ψ • y₀) * J₀ ψ y₀) := by rfl

/-- Induced antisymmetry (Definition `defAntisymm`) of the log-likelihood score derivative `dℓ`
when expressed in the standardized coordinates `u₁ = g⁻¹ • y₁`, `u₀ = g • y₀`
(equivalently `y₁ = g • u₁`, `y₀ = g⁻¹ • u₀`). -/
def IsAntisymmetricScore {G Ψ 𝒴 Γ : Type*} [Group G] [MulAction G 𝒴]
    (g : Ψ → G) (dℓ : Ψ → Γ → 𝒴 → 𝒴 → ℝ) : Prop :=
  ∀ ψ γ u₁ u₀,
    dℓ ψ γ (g ψ • u₁) ((g ψ)⁻¹ • u₀) = -dℓ ψ γ (g ψ • u₀) ((g ψ)⁻¹ • u₁)

/-- Unfolding lemma for `IsAntisymmetricScore`. -/
@[simp]
theorem isAntisymmetricScore_iff {G Ψ 𝒴 Γ : Type*} [Group G] [MulAction G 𝒴]
    (g : Ψ → G) (dℓ : Ψ → Γ → 𝒴 → 𝒴 → ℝ) :
    IsAntisymmetricScore g dℓ ↔
      ∀ ψ γ u₁ u₀,
        dℓ ψ γ (g ψ • u₁) ((g ψ)⁻¹ • u₀) = -dℓ ψ γ (g ψ • u₀) ((g ψ)⁻¹ • u₁) := by rfl

end SymmetricParametrization

end

end Papers.arxiv_2402_05708
