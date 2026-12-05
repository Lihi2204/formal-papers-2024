module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "Continuous bi-g-frames for operators in Hilbert spaces", arXiv:2404.09743,
   https://arxiv.org/abs/2404.09743. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries for Continuous bi-g-Frames and Continuous K-bi-g-Frames

Core definitions, operator-integral constructions, and Section 2 operator-theoretic
preliminaries for *Continuous bi-g-frames for operators in Hilbert spaces*
(`arXiv:2404.09743`).

## Main declarations

- `Papers.arxiv_2404_09743.IsContinuousGBessel`,
  `Papers.arxiv_2404_09743.IsContinuousGFrame`: continuous `g`-Bessel sequences and
  continuous `g`-frames for a Hilbert space `H` with respect to `{K ω}_{ω ∈ Ω}`.
- `Papers.arxiv_2404_09743.IsContinuousBiGBessel`,
  `Papers.arxiv_2404_09743.IsContinuousBiGFrame`,
  `Papers.arxiv_2404_09743.IsTightContinuousBiGFrame`,
  `Papers.arxiv_2404_09743.IsParsevalContinuousBiGFrame`: continuous bi-`g`-Bessel
  sequences and continuous bi-`g`-frames (Definition 3.1).
- `Papers.arxiv_2404_09743.IsContinuousKBiGFrame`,
  `Papers.arxiv_2404_09743.IsTightContinuousKBiGFrame`,
  `Papers.arxiv_2404_09743.IsParsevalContinuousKBiGFrame`: continuous `K`-bi-`g`-frames
  and tight / Parseval specializations (Definitions 6.1 and 6.4).
- `Papers.arxiv_2404_09743.IsControlledContinuousGFrame`,
  `Papers.arxiv_2404_09743.IsBiControlledContinuousGFrame`,
  `Papers.arxiv_2404_09743.IsControlledContinuousKGFrame`,
  `Papers.arxiv_2404_09743.IsBiControlledContinuousKGFrame`: controlled continuous
  `g`-frames and `K`-`g`-frames (Remarks 3.2 and 6.2).
- `Papers.arxiv_2404_09743.opIntegral`, `Papers.arxiv_2404_09743.biGFrameOp`: the
  bounded linear operator `f ↦ ∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ`.
- `Papers.arxiv_2404_09743.injective_closedRange_iff_norm_sq_le`,
  `Papers.arxiv_2404_09743.douglas_factorization_tfae`,
  `Papers.arxiv_2404_09743.perturbed_identity_invertible_bounds`: Section 2 preliminaries
  (Abramovich–Aliprantis characterization, Douglas factorization, and Casazza–Christensen
  perturbation lemma).

## Source correspondence

- `main.tex`, Section 2 (`main.tex:82-129`), Definition 3.1
  (`\label{c-bi-g-frame}`, `main.tex:143-154`), Section 4 (`main.tex:203-205`),
  Definition 6.1 (`\label{K-bi-g-frame}`, `main.tex:368-373`), and Definition 6.4
  (`\label{Def Tight}`, `main.tex:427-434`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later
sections of `arXiv:2404.09743`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09743

open MeasureTheory Filter Topology
open scoped InnerProductSpace InnerProduct

/-! ### Core Frame and bi-g-Frame Definitions -/

section CoreDefinitions

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)]

/-- A family `Φ = {Φ_ω ∈ B(H, K_ω)}_{ω ∈ Ω}` is a continuous `g`-Bessel sequence with upper
bound `B > 0` if `ω ↦ ‖Φ_ω f‖ ^ 2` is integrable and `∫ ω, ‖Φ_ω f‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2`
for every `f ∈ H`. -/
def IsContinuousGBessel (μ : Measure Ω) (Φ : ∀ ω : Ω, H →L[𝕜] K ω) (B : ℝ) : Prop :=
  0 < B ∧ ∀ f : H,
    Integrable (fun ω ↦ ‖Φ ω f‖ ^ 2) μ ∧
      ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2

/-- Characterization of `IsContinuousGBessel`. -/
theorem isContinuousGBessel_iff {μ : Measure Ω} {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {B : ℝ} :
    IsContinuousGBessel μ Φ B ↔
      0 < B ∧ ∀ f : H,
        Integrable (fun ω ↦ ‖Φ ω f‖ ^ 2) μ ∧
          ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2 :=
  Iff.rfl

/-- A family `Φ = {Φ_ω ∈ B(H, K_ω)}_{ω ∈ Ω}` is a continuous `g`-frame for `H` with respect to
`{K_ω}` with bounds `0 < A ≤ B` if `ω ↦ ‖Φ_ω f‖ ^ 2` is integrable and
`A * ‖f‖ ^ 2 ≤ ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2` for all `f ∈ H`. -/
def IsContinuousGFrame (μ : Measure Ω) (Φ : ∀ ω : Ω, H →L[𝕜] K ω) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : H,
    Integrable (fun ω ↦ ‖Φ ω f‖ ^ 2) μ ∧
      A * ‖f‖ ^ 2 ≤ ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ ∧
      ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2

/-- Characterization of `IsContinuousGFrame`. -/
theorem isContinuousGFrame_iff {μ : Measure Ω} {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ} :
    IsContinuousGFrame μ Φ A B ↔
      0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun ω ↦ ‖Φ ω f‖ ^ 2) μ ∧
          A * ‖f‖ ^ 2 ≤ ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ ∧
          ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2 :=
  Iff.rfl

variable [CompleteSpace H] [∀ ω, CompleteSpace (K ω)]

/-- A pair `(Φ, Ψ)` is a continuous bi-`g`-Bessel sequence with bound `B > 0` if
`ω ↦ Ψ_ω^* Φ_ω f` is Bochner-integrable and `‖∫ ω, ⟪Φ_ω f, Ψ_ω f⟫_𝕜 ∂μ‖ ≤ B * ‖f‖ ^ 2`
for every `f ∈ H`. -/
def IsContinuousBiGBessel (μ : Measure Ω) (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω) (B : ℝ) : Prop :=
  0 < B ∧ ∀ f : H,
    Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ ∧
      ‖∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ‖ ≤ B * ‖f‖ ^ 2

/-- Characterization of `IsContinuousBiGBessel`. -/
theorem isContinuousBiGBessel_iff {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {B : ℝ} :
    IsContinuousBiGBessel μ Φ Ψ B ↔
      0 < B ∧ ∀ f : H,
        Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ ∧
          ‖∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ‖ ≤ B * ‖f‖ ^ 2 :=
  Iff.rfl

/-- A pair `(Φ, Ψ)` is a continuous bi-`g`-frame for `H` with respect to `{K_ω}` with bounds
`0 < A ≤ B` if `ω ↦ Ψ_ω^* Φ_ω f` is Bochner-integrable and `∫ ω, ⟪Φ_ω f, Ψ_ω f⟫_𝕜 ∂μ` is real
and satisfies `A * ‖f‖ ^ 2 ≤ ∫ ω, ⟪Φ_ω f, Ψ_ω f⟫_𝕜 ∂μ ≤ B * ‖f‖ ^ 2` for every `f ∈ H`
(Definition 3.1). -/
def IsContinuousBiGFrame (μ : Measure Ω) (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : H,
    Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ ∧
      RCLike.im (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) = 0 ∧
      A * ‖f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) ∧
      RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Characterization of `IsContinuousBiGFrame`. -/
theorem isContinuousBiGFrame_iff {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ} :
    IsContinuousBiGFrame μ Φ Ψ A B ↔
      0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ ∧
          RCLike.im (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) = 0 ∧
          A * ‖f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 :=
  Iff.rfl

/-- A pair `(Φ, Ψ)` is a tight continuous bi-`g`-frame with bound `A > 0` if it is a
continuous bi-`g`-frame with lower and upper bounds equal to `A`. -/
def IsTightContinuousBiGFrame (μ : Measure Ω) (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω) (A : ℝ) : Prop :=
  IsContinuousBiGFrame μ Φ Ψ A A

/-- A pair `(Φ, Ψ)` is a Parseval continuous bi-`g`-frame if it is a tight continuous
bi-`g`-frame with bound `1`. -/
def IsParsevalContinuousBiGFrame (μ : Measure Ω) (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω) : Prop :=
  IsTightContinuousBiGFrame μ Φ Ψ 1

/-- Given `KOp ∈ B(H)`, a pair `(Φ, Ψ)` is a continuous `KOp`-bi-`g`-frame for `H` with respect
to `{K_ω}` with bounds `0 < A ≤ B` if `ω ↦ Ψ_ω^* Φ_ω f` is Bochner-integrable and
`∫ ω, ⟪Φ_ω f, Ψ_ω f⟫_𝕜 ∂μ` is real and satisfies
`A * ‖KOp^* f‖ ^ 2 ≤ ∫ ω, ⟪Φ_ω f, Ψ_ω f⟫_𝕜 ∂μ ≤ B * ‖f‖ ^ 2` for every `f ∈ H`
(Definition 6.1). -/
def IsContinuousKBiGFrame (μ : Measure Ω) (KOp : H →L[𝕜] H)
    (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : H,
    Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ ∧
      RCLike.im (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) = 0 ∧
      A * ‖KOp.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) ∧
      RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Characterization of `IsContinuousKBiGFrame`. -/
theorem isContinuousKBiGFrame_iff {μ : Measure Ω} {KOp : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ} :
    IsContinuousKBiGFrame μ KOp Φ Ψ A B ↔
      0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ ∧
          RCLike.im (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) = 0 ∧
          A * ‖KOp.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 :=
  Iff.rfl

/-- Given `KOp ∈ B(H)`, a pair `(Φ, Ψ)` is a tight continuous `KOp`-bi-`g`-frame with bound
`A > 0` if `∫ ω, ⟪Φ_ω f, Ψ_ω f⟫_𝕜 ∂μ = A * ‖KOp^* f‖ ^ 2` for every `f ∈ H` (Definition 6.4). -/
def IsTightContinuousKBiGFrame (μ : Measure Ω) (KOp : H →L[𝕜] H)
    (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω) (A : ℝ) : Prop :=
  0 < A ∧ ∀ f : H,
    Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ ∧
      ∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ = ((A * ‖KOp.adjoint f‖ ^ 2 : ℝ) : 𝕜)

/-- Characterization of `IsTightContinuousKBiGFrame`. -/
theorem isTightContinuousKBiGFrame_iff {μ : Measure Ω} {KOp : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A : ℝ} :
    IsTightContinuousKBiGFrame μ KOp Φ Ψ A ↔
      0 < A ∧ ∀ f : H,
        Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ ∧
          ∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ = ((A * ‖KOp.adjoint f‖ ^ 2 : ℝ) : 𝕜) :=
  Iff.rfl

/-- A pair `(Φ, Ψ)` is a Parseval continuous `KOp`-bi-`g`-frame if it is a tight continuous
`KOp`-bi-`g`-frame with bound `1` (Definition 6.4). -/
def IsParsevalContinuousKBiGFrame (μ : Measure Ω) (KOp : H →L[𝕜] H)
    (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω) : Prop :=
  IsTightContinuousKBiGFrame μ KOp Φ Ψ 1

/-- A family `Φ` is a continuous `C`-controlled `g`-frame for `H` (`C : H ≃L[𝕜] H`) with
bounds `A, B` if `(Φ, Φ ∘ C)` is a continuous bi-`g`-frame with bounds `A, B` (Remark 3.2). -/
def IsControlledContinuousGFrame (μ : Measure Ω) (C : H ≃L[𝕜] H)
    (Φ : ∀ ω : Ω, H →L[𝕜] K ω) (A B : ℝ) : Prop :=
  IsContinuousBiGFrame μ Φ (fun ω ↦ (Φ ω).comp (C : H →L[𝕜] H)) A B

/-- Characterization of `IsControlledContinuousGFrame`. -/
theorem isControlledContinuousGFrame_iff {μ : Measure Ω} {C : H ≃L[𝕜] H}
    {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ} :
    IsControlledContinuousGFrame μ C Φ A B ↔
      IsContinuousBiGFrame μ Φ (fun ω ↦ (Φ ω).comp (C : H →L[𝕜] H)) A B :=
  Iff.rfl

/-- A family `Φ` is a continuous `(C₁, C₂)`-controlled `g`-frame for `H` (`C₁, C₂ : H ≃L[𝕜] H`)
with bounds `A, B` if `(Φ ∘ C₁, Φ ∘ C₂)` is a continuous bi-`g`-frame with bounds `A, B`
(Remark 3.2). -/
def IsBiControlledContinuousGFrame (μ : Measure Ω) (C₁ C₂ : H ≃L[𝕜] H)
    (Φ : ∀ ω : Ω, H →L[𝕜] K ω) (A B : ℝ) : Prop :=
  IsContinuousBiGFrame μ (fun ω ↦ (Φ ω).comp (C₁ : H →L[𝕜] H))
    (fun ω ↦ (Φ ω).comp (C₂ : H →L[𝕜] H)) A B

/-- Characterization of `IsBiControlledContinuousGFrame`. -/
theorem isBiControlledContinuousGFrame_iff {μ : Measure Ω} {C₁ C₂ : H ≃L[𝕜] H}
    {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ} :
    IsBiControlledContinuousGFrame μ C₁ C₂ Φ A B ↔
      IsContinuousBiGFrame μ (fun ω ↦ (Φ ω).comp (C₁ : H →L[𝕜] H))
        (fun ω ↦ (Φ ω).comp (C₂ : H →L[𝕜] H)) A B :=
  Iff.rfl

/-- A family `Φ` is a `C`-controlled continuous `KOp`-`g`-frame for `H` (`C : H ≃L[𝕜] H`) with
bounds `A, B` if `(Φ, Φ ∘ C)` is a continuous `KOp`-bi-`g`-frame with bounds `A, B`
(Remark 6.2). -/
def IsControlledContinuousKGFrame (μ : Measure Ω) (KOp : H →L[𝕜] H) (C : H ≃L[𝕜] H)
    (Φ : ∀ ω : Ω, H →L[𝕜] K ω) (A B : ℝ) : Prop :=
  IsContinuousKBiGFrame μ KOp Φ (fun ω ↦ (Φ ω).comp (C : H →L[𝕜] H)) A B

/-- Characterization of `IsControlledContinuousKGFrame`. -/
theorem isControlledContinuousKGFrame_iff {μ : Measure Ω} {KOp : H →L[𝕜] H} {C : H ≃L[𝕜] H}
    {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ} :
    IsControlledContinuousKGFrame μ KOp C Φ A B ↔
      IsContinuousKBiGFrame μ KOp Φ (fun ω ↦ (Φ ω).comp (C : H →L[𝕜] H)) A B :=
  Iff.rfl

/-- A family `Φ` is a `(C₁, C₂)`-controlled continuous `KOp`-`g`-frame for `H`
(`C₁, C₂ : H ≃L[𝕜] H`) with bounds `A, B` if `(Φ ∘ C₁, Φ ∘ C₂)` is a continuous
`KOp`-bi-`g`-frame with bounds `A, B` (Remark 6.2). -/
def IsBiControlledContinuousKGFrame (μ : Measure Ω) (KOp : H →L[𝕜] H) (C₁ C₂ : H ≃L[𝕜] H)
    (Φ : ∀ ω : Ω, H →L[𝕜] K ω) (A B : ℝ) : Prop :=
  IsContinuousKBiGFrame μ KOp (fun ω ↦ (Φ ω).comp (C₁ : H →L[𝕜] H))
    (fun ω ↦ (Φ ω).comp (C₂ : H →L[𝕜] H)) A B

/-- Characterization of `IsBiControlledContinuousKGFrame`. -/
theorem isBiControlledContinuousKGFrame_iff {μ : Measure Ω} {KOp : H →L[𝕜] H}
    {C₁ C₂ : H ≃L[𝕜] H} {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ} :
    IsBiControlledContinuousKGFrame μ KOp C₁ C₂ Φ A B ↔
      IsContinuousKBiGFrame μ KOp (fun ω ↦ (Φ ω).comp (C₁ : H →L[𝕜] H))
        (fun ω ↦ (Φ ω).comp (C₂ : H →L[𝕜] H)) A B :=
  Iff.rfl

end CoreDefinitions

/-! ### Bochner Inner-Product Identities and Operator-Integral Construction -/

section OperatorIntegral

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)] [∀ ω, CompleteSpace (K ω)]

/-- If `ω ↦ Ψ_ω^* Φ_ω f` is Bochner-integrable, then `ω ↦ ⟪Φ_ω f, Ψ_ω g⟫_𝕜` is integrable
for every `g ∈ H`. -/
theorem integrable_inner_pair {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {f : H}
    (hint : Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ) (g : H) :
    Integrable (fun ω ↦ ⟪Φ ω f, Ψ ω g⟫_𝕜) μ := by
  have h1 : Integrable (fun ω ↦ ⟪g, (Ψ ω).adjoint (Φ ω f)⟫_𝕜) μ :=
    (innerSL 𝕜 g).integrable_comp hint
  have h2 : Integrable (fun ω ↦ (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) ⟪g, (Ψ ω).adjoint (Φ ω f)⟫_𝕜) μ :=
    ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) : 𝕜 →L[ℝ] 𝕜).integrable_comp h1
  refine h2.congr (.of_forall fun ω ↦ ?_)
  simp [ContinuousLinearMap.adjoint_inner_right]

variable [NormedSpace ℝ H]

/-- Inner product of the operator integral `∫ ω, Ψ_ω^* Φ_ω f ∂μ` with `g ∈ H` equals
`∫ ω, ⟪Φ_ω f, Ψ_ω g⟫_𝕜 ∂μ`. -/
theorem inner_integral_adjoint_left {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {f : H}
    (hint : Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ) (g : H) :
    ⟪∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ, g⟫_𝕜 = ∫ ω, ⟪Φ ω f, Ψ ω g⟫_𝕜 ∂μ := by
  rw [← integral_inner_left hint g]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← inner_conj_symm, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- Inner product of `g ∈ H` with the operator integral `∫ ω, Ψ_ω^* Φ_ω f ∂μ` equals
`∫ ω, ⟪Ψ_ω g, Φ_ω f⟫_𝕜 ∂μ`. -/
theorem inner_integral_adjoint_right {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {f : H}
    (hint : Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ) (g : H) :
    ⟪g, ∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ⟫_𝕜 = ∫ ω, ⟪Ψ ω g, Φ ω f⟫_𝕜 ∂μ := by
  rw [← integral_inner hint g]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  exact ContinuousLinearMap.adjoint_inner_right (Ψ ω) g (Φ ω f)

/-- Bounded operator `f ↦ ∫ ω, (Ψ_ω).adjoint (Φ_ω f) ∂μ` associated to a pair `(Φ, Ψ)` whose
operator integral is Bochner-integrable and linearly bounded. -/
def opIntegral (μ : Measure Ω) (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω)
    (hint : ∀ f : H, Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : H, ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ ≤ C * ‖f‖) :
    H →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ
      map_add' := fun f g ↦ by
        simp only [map_add]
        exact integral_add (hint f) (hint g)
      map_smul' := fun c f ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) }
    hbdd.choose
    hbdd.choose_spec.2

/-- Evaluation of `opIntegral`. -/
@[simp, grind =]
theorem opIntegral_apply (μ : Measure Ω) (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω)
    (hint : ∀ f : H, Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : H, ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ ≤ C * ‖f‖)
    (f : H) :
    opIntegral μ Φ Ψ hint hbdd f = ∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ := by
  simp [opIntegral]

/-- Norm bound on `opIntegral`. -/
theorem opNorm_opIntegral_le (μ : Measure Ω) (Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω)
    (hint : ∀ f : H, Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : H, ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ ≤ C * ‖f‖) :
    ‖opIntegral μ Φ Ψ hint hbdd‖ ≤ hbdd.choose :=
  LinearMap.mkContinuous_norm_le _ hbdd.choose_spec.1 hbdd.choose_spec.2

end OperatorIntegral

/-! ### Complex Polarization and the Continuous bi-g-Frame Operator -/

section ComplexFrameOperator

variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace ℂ (K ω)]

/-- Polarization bound: if `T : H →ₗ[ℂ] H` satisfies `0 ≤ RCLike.re ⟪T x, x⟫_ℂ ≤ B * ‖x‖ ^ 2`
and `RCLike.im ⟪T x, x⟫_ℂ = 0` for all `x ∈ H` with `0 ≤ B`, then `‖T x‖ ≤ 4 * B * ‖x‖`. -/
private lemma norm_linearMap_le_four_mul_of_real_quad_bound
    (T : H →ₗ[ℂ] H) {B : ℝ} (hB : 0 ≤ B)
    (him : ∀ x : H, RCLike.im ⟪T x, x⟫_ℂ = 0)
    (hlo : ∀ x : H, 0 ≤ RCLike.re ⟪T x, x⟫_ℂ)
    (hhi : ∀ x : H, RCLike.re ⟪T x, x⟫_ℂ ≤ B * ‖x‖ ^ 2) (x : H) :
    ‖T x‖ ≤ 4 * B * ‖x‖ := by
  have hquad : ∀ z : H, ‖⟪T z, z⟫_ℂ‖ ≤ B * ‖z‖ ^ 2 := by
    intro z
    have hre : ⟪T z, z⟫_ℂ = (RCLike.re ⟪T z, z⟫_ℂ : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [RCLike.im_to_complex, Complex.ofReal_im] using him z
    rw [hre, Complex.norm_real, Real.norm_of_nonneg (hlo z)]
    exact hhi z
  have hbilin : ∀ u v : H, ‖⟪T u, v⟫_ℂ‖ ≤ B * (‖v + u‖ ^ 2 + ‖v - u‖ ^ 2 +
      ‖v + Complex.I • u‖ ^ 2 + ‖v - Complex.I • u‖ ^ 2) / 4 := by
    intro u v
    have hpol := inner_map_polarization T v u
    have h4 : (4 : ℝ) * ‖⟪T u, v⟫_ℂ‖ = ‖(4 : ℂ) * ⟪T u, v⟫_ℂ‖ := by
      rw [norm_mul]
      norm_num
    have hsum : ‖(4 : ℂ) * ⟪T u, v⟫_ℂ‖ ≤
        B * (‖v + u‖ ^ 2 + ‖v - u‖ ^ 2 +
          ‖v + Complex.I • u‖ ^ 2 + ‖v - Complex.I • u‖ ^ 2) := by
      rw [hpol, mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
      calc ‖⟪T (v + u), v + u⟫_ℂ - ⟪T (v - u), v - u⟫_ℂ +
              Complex.I * ⟪T (v + Complex.I • u), v + Complex.I • u⟫_ℂ -
              Complex.I * ⟪T (v - Complex.I • u), v - Complex.I • u⟫_ℂ‖
          ≤ ‖⟪T (v + u), v + u⟫_ℂ - ⟪T (v - u), v - u⟫_ℂ +
              Complex.I * ⟪T (v + Complex.I • u), v + Complex.I • u⟫_ℂ‖ +
            ‖Complex.I * ⟪T (v - Complex.I • u), v - Complex.I • u⟫_ℂ‖ := norm_sub_le _ _
        _ ≤ ‖⟪T (v + u), v + u⟫_ℂ - ⟪T (v - u), v - u⟫_ℂ‖ +
              ‖Complex.I * ⟪T (v + Complex.I • u), v + Complex.I • u⟫_ℂ‖ +
              ‖Complex.I * ⟪T (v - Complex.I • u), v - Complex.I • u⟫_ℂ‖ := by
            gcongr
            exact norm_add_le _ _
        _ ≤ ‖⟪T (v + u), v + u⟫_ℂ‖ + ‖⟪T (v - u), v - u⟫_ℂ‖ +
              ‖Complex.I * ⟪T (v + Complex.I • u), v + Complex.I • u⟫_ℂ‖ +
              ‖Complex.I * ⟪T (v - Complex.I • u), v - Complex.I • u⟫_ℂ‖ := by
            gcongr
            exact norm_sub_le _ _
        _ ≤ B * ‖v + u‖ ^ 2 + B * ‖v - u‖ ^ 2 +
              B * ‖v + Complex.I • u‖ ^ 2 + B * ‖v - Complex.I • u‖ ^ 2 := by
            have hi1 : ‖Complex.I * ⟪T (v + Complex.I • u), v + Complex.I • u⟫_ℂ‖ =
                ‖⟪T (v + Complex.I • u), v + Complex.I • u⟫_ℂ‖ := by
              rw [norm_mul, Complex.norm_I, one_mul]
            have hi2 : ‖Complex.I * ⟪T (v - Complex.I • u), v - Complex.I • u⟫_ℂ‖ =
                ‖⟪T (v - Complex.I • u), v - Complex.I • u⟫_ℂ‖ := by
              rw [norm_mul, Complex.norm_I, one_mul]
            rw [hi1, hi2]
            gcongr <;> exact hquad _
        _ = B * (‖v + u‖ ^ 2 + ‖v - u‖ ^ 2 +
              ‖v + Complex.I • u‖ ^ 2 + ‖v - Complex.I • u‖ ^ 2) := by ring
    linarith
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hTx : T x = 0
    · simp [hTx, mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * B) (norm_nonneg x)]
    · set y : H := (‖x‖ / ‖T x‖ : ℝ) • T x
      have hy_norm : ‖y‖ = ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg x) (norm_nonneg (T x))),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hTx)]
      have hterm : ∀ w : H, ‖w‖ = ‖x‖ → ‖y + w‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
        intro w hw
        have htri : ‖y + w‖ ≤ 2 * ‖x‖ := by
          calc ‖y + w‖ ≤ ‖y‖ + ‖w‖ := norm_add_le y w
            _ = 2 * ‖x‖ := by rw [hy_norm, hw]; ring
        calc ‖y + w‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by gcongr
          _ = 4 * ‖x‖ ^ 2 := by ring
      have hb := hbilin x y
      have h1 : ‖y + x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := hterm x rfl
      have h2 : ‖y - x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
        rw [sub_eq_add_neg]
        exact hterm (-x) (norm_neg x)
      have h3 : ‖y + Complex.I • x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 :=
        hterm (Complex.I • x) (by simp [norm_smul])
      have h4 : ‖y - Complex.I • x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
        rw [sub_eq_add_neg]
        exact hterm (-(Complex.I • x)) (by simp [norm_smul])
      have hnum : B * (‖y + x‖ ^ 2 + ‖y - x‖ ^ 2 +
          ‖y + Complex.I • x‖ ^ 2 + ‖y - Complex.I • x‖ ^ 2) / 4 ≤ 4 * B * ‖x‖ ^ 2 := by
        have hsum4 : ‖y + x‖ ^ 2 + ‖y - x‖ ^ 2 +
            ‖y + Complex.I • x‖ ^ 2 + ‖y - Complex.I • x‖ ^ 2 ≤ 16 * ‖x‖ ^ 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsum4 hB
        linarith
      have hinner_eq : ‖⟪T x, y⟫_ℂ‖ = ‖x‖ * ‖T x‖ := by
        simp only [y]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, norm_mul,
          RCLike.norm_ofReal,
          abs_of_nonneg (div_nonneg (norm_nonneg x) (norm_nonneg (T x))),
          inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg (T x)), sq, div_mul_eq_mul_div, ← mul_assoc,
          mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hTx)]
      have hle : ‖T x‖ * ‖x‖ ≤ (4 * B * ‖x‖) * ‖x‖ := by
        calc ‖T x‖ * ‖x‖ = ‖x‖ * ‖T x‖ := mul_comm _ _
          _ = ‖⟪T x, y⟫_ℂ‖ := hinner_eq.symm
          _ ≤ 4 * B * ‖x‖ ^ 2 := hb.trans hnum
          _ = (4 * B * ‖x‖) * ‖x‖ := by ring
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hx)

variable [CompleteSpace H] [∀ ω, CompleteSpace (K ω)]

/-- Automatic linear norm bound on `f ↦ ∫ ω, Ψ_ω^* Φ_ω f ∂μ` for any continuous bi-`g`-frame
`(Φ, Ψ)` on a complex Hilbert space. -/
theorem norm_integral_adjoint_le_of_isContinuousBiGFrame
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (f : H) :
    ‖∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ‖ ≤ 4 * B * ‖f‖ := by
  rcases h with ⟨hA, hAB, hf⟩
  let T : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ ∫ ω, (Ψ ω).adjoint (Φ ω x) ∂μ
      map_add' := fun x y ↦ by
        simp only [map_add]
        exact integral_add (hf x).1 (hf y).1
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c (fun ω ↦ (Ψ ω).adjoint (Φ ω x)) }
  have hB : 0 ≤ B := (hA.trans_le hAB).le
  refine norm_linearMap_le_four_mul_of_real_quad_bound T hB
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) f
  · have hEq := inner_integral_adjoint_left (hf x).1 x
    change RCLike.im ⟪∫ ω, (Ψ ω).adjoint (Φ ω x) ∂μ, x⟫_ℂ = 0
    rw [hEq]
    exact (hf x).2.1
  · have hEq := inner_integral_adjoint_left (hf x).1 x
    change 0 ≤ RCLike.re ⟪∫ ω, (Ψ ω).adjoint (Φ ω x) ∂μ, x⟫_ℂ
    rw [hEq]
    exact (mul_nonneg hA.le (sq_nonneg ‖x‖)).trans (hf x).2.2.1
  · have hEq := inner_integral_adjoint_left (hf x).1 x
    change RCLike.re ⟪∫ ω, (Ψ ω).adjoint (Φ ω x) ∂μ, x⟫_ℂ ≤ B * ‖x‖ ^ 2
    rw [hEq]
    exact (hf x).2.2.2

/-- The continuous bi-`g`-frame operator `S_{Φ, Ψ} ∈ B(H)` defined by
`S_{Φ, Ψ} f = ∫ ω, Ψ_ω^* Φ_ω f ∂μ` for a continuous bi-`g`-frame `(Φ, Ψ)` (Section 4). -/
def biGFrameOp {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) : H →L[ℂ] H :=
  opIntegral μ Φ Ψ (fun f ↦ (h.2.2 f).1)
    ⟨4 * B, by linarith [h.1, h.2.1], norm_integral_adjoint_le_of_isContinuousBiGFrame h⟩

/-- Evaluation of the continuous bi-`g`-frame operator `biGFrameOp`. -/
@[simp, grind =]
theorem biGFrameOp_apply {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (f : H) :
    biGFrameOp h f = ∫ ω, (Ψ ω).adjoint (Φ ω f) ∂μ := by
  simp [biGFrameOp]

/-- Quadratic form identity `⟪biGFrameOp h f, g⟫_ℂ = ∫ ω, ⟪Φ_ω f, Ψ_ω g⟫_ℂ ∂μ`. -/
theorem inner_biGFrameOp_left {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (f g : H) :
    ⟪biGFrameOp h f, g⟫_ℂ = ∫ ω, ⟪Φ ω f, Ψ ω g⟫_ℂ ∂μ :=
  inner_integral_adjoint_left (h.2.2 f).1 g

/-- Diagonal quadratic form identity `⟪biGFrameOp h f, f⟫_ℂ = ∫ ω, ⟪Φ_ω f, Ψ_ω f⟫_ℂ ∂μ`. -/
theorem inner_biGFrameOp_self {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) (f : H) :
    ⟪biGFrameOp h f, f⟫_ℂ = ∫ ω, ⟪Φ ω f, Ψ ω f⟫_ℂ ∂μ :=
  inner_biGFrameOp_left h f f

end ComplexFrameOperator

/-! ### Section 2 Operator-Theoretic Preliminaries -/

section OperatorPreliminaries

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Abramovich–Aliprantis Characterization (`main.tex:99-101`).** A bounded linear operator
`T : H →L[𝕜] H` is injective with closed range if and only if there exists `c > 0` such that
`c * ‖f‖ ^ 2 ≤ ‖T f‖ ^ 2` for all `f ∈ H`. -/
theorem injective_closedRange_iff_norm_sq_le (T : H →L[𝕜] H) :
    (Function.Injective T ∧ IsClosed (T.range : Set H)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ f : H, c * ‖f‖ ^ 2 ≤ ‖T f‖ ^ 2 := by
  constructor
  · rintro ⟨hinj, hclosed⟩
    have hcomp : CompleteSpace T.range := hclosed.completeSpace_coe
    let T0 : H →L[𝕜] T.range := T.codRestrict T.range fun x ↦ ⟨x, rfl⟩
    have hker : LinearMap.ker (T0 : H →ₗ[𝕜] T.range) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx0 : T x = 0 := Subtype.ext_iff.mp hx
      exact hinj (hx0.trans (map_zero T).symm)
    have hrange : LinearMap.range (T0 : H →ₗ[𝕜] T.range) = ⊤ := by
      rw [Submodule.eq_top_iff']
      rintro ⟨y, x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
    let e : H ≃L[𝕜] T.range := ContinuousLinearEquiv.ofBijective T0 hker hrange
    have hpos : 0 < ‖(e.symm : T.range →L[𝕜] H)‖ + 1 := by positivity
    refine ⟨((‖(e.symm : T.range →L[𝕜] H)‖ + 1) ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hpos), ?_⟩
    intro f
    have hnorm : ‖f‖ ≤ (‖(e.symm : T.range →L[𝕜] H)‖ + 1) * ‖T f‖ := by
      have heq : e.symm (e f) = f := e.symm_apply_apply f
      calc ‖f‖ = ‖e.symm (e f)‖ := by rw [heq]
        _ ≤ ‖(e.symm : T.range →L[𝕜] H)‖ * ‖e f‖ :=
            (e.symm : T.range →L[𝕜] H).le_opNorm _
        _ = ‖(e.symm : T.range →L[𝕜] H)‖ * ‖T f‖ := rfl
        _ ≤ (‖(e.symm : T.range →L[𝕜] H)‖ + 1) * ‖T f‖ := by
            gcongr
            linarith
    have hsq : ‖f‖ ^ 2 ≤ ((‖(e.symm : T.range →L[𝕜] H)‖ + 1) * ‖T f‖) ^ 2 := by gcongr
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hpos)]
    linarith [show ((‖(e.symm : T.range →L[𝕜] H)‖ + 1) * ‖T f‖) ^ 2 =
      (‖(e.symm : T.range →L[𝕜] H)‖ + 1) ^ 2 * ‖T f‖ ^ 2 by ring]
  · rintro ⟨c, hc, hbound⟩
    have hlin : ∀ f : H, Real.sqrt c * ‖f‖ ≤ ‖T f‖ := by
      intro f
      have h1 : (Real.sqrt c * ‖f‖) ^ 2 ≤ ‖T f‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc.le]
        exact hbound f
      nlinarith [norm_nonneg (T f), mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg f)]
    have hinj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have h0 := hlin f
      rw [hf, norm_zero] at h0
      have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      have hfn : ‖f‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hsqrt
      exact norm_le_zero_iff.mp hfn
    refine ⟨hinj, ?_⟩
    rw [isClosed_iff_nhds]
    intro a ha
    have hex : ∀ n : ℕ, ∃ x : H, dist a (T x) < (1 : ℝ) / (n + 1 : ℕ) := by
      intro n
      have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1 : ℕ) := by positivity
      obtain ⟨y, hy_ball, ⟨x, rfl⟩⟩ := ha (Metric.ball a ((1 : ℝ) / (n + 1 : ℕ)))
        (Metric.ball_mem_nhds a hpos)
      rw [Metric.mem_ball, dist_comm] at hy_ball
      exact ⟨x, hy_ball⟩
    have ht_lim : Tendsto (fun n : ℕ ↦ T (hex n).choose) atTop (nhds a) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      calc dist a (T (hex n).choose) < (1 : ℝ) / (n + 1 : ℕ) := (hex n).choose_spec
        _ ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          have h2 : (N : ℝ) ≤ (n + 1 : ℕ) := by
            push_cast
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          nlinarith
    have hcauchy_u : CauchySeq (fun n : ℕ ↦ T (hex n).choose) := ht_lim.cauchySeq
    have hcauchy_pre : CauchySeq (fun n ↦ (hex n).choose) := by
      rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_u (Real.sqrt c * ε) (mul_pos (Real.sqrt_pos.mpr hc) hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm, ← map_sub] at hdist
      rw [dist_eq_norm]
      have hmul : Real.sqrt c * ‖(hex m).choose - (hex n).choose‖ < Real.sqrt c * ε :=
        (hlin _).trans_lt hdist
      exact lt_of_mul_lt_mul_left hmul (Real.sqrt_nonneg c)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy_pre
    have ht : Tendsto (fun n ↦ T (hex n).choose) atTop (nhds (T x)) :=
      (T.continuous.tendsto x).comp hx
    exact ⟨x, tendsto_nhds_unique ht ht_lim⟩

/-- **Douglas's Factorization Theorem (`\label{Doglas th}`, `main.tex:110-118`).** For bounded
operators `T₁, T₂ : H →L[𝕜] H`, the following are equivalent:
1. `T₁.range ≤ T₂.range`;
2. `∃ c ≥ 0, T₁ ∘L T₁.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (T₂ ∘L T₂.adjoint)`;
3. `∃ U : H →L[𝕜] H, T₂ ∘L U = T₁`. -/
theorem douglas_factorization_tfae (T₁ T₂ : H →L[𝕜] H) :
    [T₁.range ≤ T₂.range,
      ∃ c : ℝ, 0 ≤ c ∧ T₁ ∘L T₁.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (T₂ ∘L T₂.adjoint),
      ∃ U : H →L[𝕜] H, T₂ ∘L U = T₁].TFAE := by
  have h5 := ContinuousLinearMap.douglas_range_tfae T₁ T₂
  tfae_have 1 ↔ 2 := h5.out 1 4
  tfae_have 1 ↔ 3 := h5.out 1 5
  tfae_finish

/-- Helper: if `S : H →L[𝕜] H` has a right inverse (`S ∘L R = 1`) and `‖S' - S‖ * ‖R‖ < 1`, then
`S'` also has a right inverse. -/
private lemma exists_right_inv_of_norm_sub_mul_lt_one {S R S' : H →L[𝕜] H}
    (hSR : S ∘L R = 1) (hsmall : ‖S' - S‖ * ‖R‖ < 1) :
    ∃ R' : H →L[𝕜] H, S' ∘L R' = 1 := by
  have hnorm : ‖1 - S' ∘L R‖ < 1 := by
    have heq : 1 - S' ∘L R = (S - S') ∘L R := by
      calc 1 - S' ∘L R = S ∘L R - S' ∘L R := by rw [hSR]
        _ = (S - S') ∘L R := (ContinuousLinearMap.sub_comp S S' R).symm
    rw [heq]
    calc ‖(S - S') ∘L R‖ ≤ ‖S - S'‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le (S - S') R
      _ = ‖S' - S‖ * ‖R‖ := by rw [norm_sub_rev]
      _ < 1 := hsmall
  have hu : IsUnit (S' ∘L R) := by
    have h1 : IsUnit (1 - (1 - S' ∘L R)) := isUnit_one_sub_of_norm_lt_one hnorm
    simpa only [sub_sub_cancel] using h1
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨R ∘L (↑u⁻¹ : H →L[𝕜] H), ?_⟩
  rw [← ContinuousLinearMap.comp_assoc, ← hu_eq]
  exact u.mul_inv

/-- **Casazza–Christensen Perturbation Lemma (`\label{Lemma2.5}`, `main.tex:119-129`).** If
`T : H →L[𝕜] H` and `α, β ∈ [0, 1)` satisfy `‖T f - f‖ ≤ α * ‖f‖ + β * ‖T f‖` for all
`f ∈ H`, then `T` is invertible (`IsUnit T`) and satisfies the two-sided norm bounds
`((1 - α) / (1 + β)) * ‖f‖ ≤ ‖T f‖ ≤ ((1 + α) / (1 - β)) * ‖f‖` and
`((1 - β) / (1 + α)) * ‖f‖ ≤ ‖(Ring.inverse T) f‖ ≤ ((1 + β) / (1 - α)) * ‖f‖`. -/
theorem perturbed_identity_invertible_bounds (T : H →L[𝕜] H) {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hpert : ∀ f : H, ‖T f - f‖ ≤ α * ‖f‖ + β * ‖T f‖) :
    IsUnit T ∧
      ∀ f : H,
        ((1 - α) / (1 + β)) * ‖f‖ ≤ ‖T f‖ ∧
        ‖T f‖ ≤ ((1 + α) / (1 - β)) * ‖f‖ ∧
        ((1 - β) / (1 + α)) * ‖f‖ ≤ ‖Ring.inverse T f‖ ∧
        ‖Ring.inverse T f‖ ≤ ((1 + β) / (1 - α)) * ‖f‖ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hpα : 0 < 1 + α := by linarith
  have hpβ : 0 < 1 + β := by linarith
  have hT_upper : ∀ f : H, ‖T f‖ ≤ ((1 + α) / (1 - β)) * ‖f‖ := by
    intro f
    have h1 : ‖T f‖ - ‖f‖ ≤ ‖T f - f‖ := norm_sub_norm_le (T f) f
    have h2 : (1 - β) * ‖T f‖ ≤ (1 + α) * ‖f‖ := by linarith [hpert f]
    rw [div_mul_eq_mul_div, le_div_iff₀ h1β]
    linarith
  have hT_lower : ∀ f : H, ((1 - α) / (1 + β)) * ‖f‖ ≤ ‖T f‖ := by
    intro f
    have h1 : ‖f‖ - ‖T f‖ ≤ ‖T f - f‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le f (T f)
    have h2 : (1 - α) * ‖f‖ ≤ (1 + β) * ‖T f‖ := by linarith [hpert f]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpβ]
    linarith
  let U : ℝ → (H →L[𝕜] H) := fun t ↦ (1 - (t : 𝕜)) • (1 : H →L[𝕜] H) + (t : 𝕜) • T
  set c : ℝ := min (1 - α) (1 - β)
  have hc : 0 < c := lt_min h1α h1β
  have hU_coercive : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ f : H,
      (c / (1 + β)) * ‖f‖ ≤ ‖U t f‖ := by
    intro t ht0 ht1 f
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hUt_eq : U t f - f = (t : 𝕜) • (T f - f) := by
      simp only [U, add_apply, smul_apply, one_apply_eq_self]
      module
    have hUt_tT : (t : 𝕜) • T f = U t f - (1 - (t : 𝕜)) • f := by
      simp only [U, add_apply, smul_apply, one_apply_eq_self]
      module
    have hnorm_Ut_f : ‖f‖ - ‖U t f‖ ≤ t * ‖T f - f‖ := by
      have h1 : ‖f‖ - ‖U t f‖ ≤ ‖U t f - f‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le f (U t f)
      rw [hUt_eq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0] at h1
      exact h1
    have hnorm_tTf : t * ‖T f‖ ≤ ‖U t f‖ + (1 - t) * ‖f‖ := by
      have h1 : ‖(t : 𝕜) • T f‖ ≤ ‖U t f‖ + ‖(1 - (t : 𝕜)) • f‖ := by
        rw [hUt_tT]
        exact norm_sub_le _ _
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0] at h1
      have h2 : ‖(1 - (t : 𝕜)) • f‖ = (1 - t) * ‖f‖ := by
        have hcast : (1 : 𝕜) - (t : 𝕜) = ((1 - t : ℝ) : 𝕜) := by push_cast; ring
        rw [hcast, norm_smul, RCLike.norm_ofReal, abs_of_nonneg h1t]
      rwa [h2] at h1
    have hpert_t : t * ‖T f - f‖ ≤ t * α * ‖f‖ + β * (t * ‖T f‖) := by
      have h := mul_le_mul_of_nonneg_left (hpert f) ht0
      linarith
    have hcomb : (1 - β - t * (α - β)) * ‖f‖ ≤ (1 + β) * ‖U t f‖ := by
      have hb_mul := mul_le_mul_of_nonneg_left hnorm_tTf hβ0
      linarith
    have hc_le : c ≤ 1 - β - t * (α - β) := by
      have hlin_comb : 1 - β - t * (α - β) = (1 - t) * (1 - β) + t * (1 - α) := by ring
      rw [hlin_comb]
      have hmin1 : c ≤ 1 - β := min_le_right _ _
      have hmin2 : c ≤ 1 - α := min_le_left _ _
      calc c = (1 - t) * c + t * c := by ring
        _ ≤ (1 - t) * (1 - β) + t * (1 - α) := by gcongr
    rw [div_mul_eq_mul_div, div_le_iff₀ hpβ]
    have h1 := mul_le_mul_of_nonneg_right hc_le (norm_nonneg f)
    linarith [h1, hcomb]
  have hU_rightInv : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → (hex : ∃ R : H →L[𝕜] H, U t ∘L R = 1) →
      ∀ f : H, ‖Classical.choose hex f‖ ≤ ((1 + β) / c) * ‖f‖ := by
    intro t ht0 ht1 hex f
    set R := Classical.choose hex
    have hR : U t ∘L R = 1 := Classical.choose_spec hex
    have hco := hU_coercive t ht0 ht1 (R f)
    have hURf : U t (R f) = f := by
      have := DFunLike.congr_fun hR f
      simpa using this
    rw [hURf] at hco
    have h1 : c * ‖R f‖ ≤ ‖f‖ * (1 + β) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpβ] at hco
      exact hco
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  set M : ℝ := ‖T - (1 : H →L[𝕜] H)‖ + 1
  have hM : 0 < M := by positivity
  set δ : ℝ := c / (2 * (1 + β) * M)
  have hδ : 0 < δ := by positivity
  have hstep : ∀ (t s : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 → |s - t| ≤ δ →
      (∃ R : H →L[𝕜] H, U t ∘L R = 1) → (∃ R' : H →L[𝕜] H, U s ∘L R' = 1) := by
    intro t s ht0 ht1 hs0 hs1 hst hex
    set R := Classical.choose hex
    have hR : U t ∘L R = 1 := Classical.choose_spec hex
    have hR_norm : ‖R‖ ≤ (1 + β) / c :=
      ContinuousLinearMap.opNorm_le_bound R (by positivity) (hU_rightInv t ht0 ht1 hex)
    have hdiff : U s - U t = ((s - t : ℝ) : 𝕜) • (T - (1 : H →L[𝕜] H)) := by
      simp only [U]
      ext x
      simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self]
      push_cast
      module
    have hdiff_norm : ‖U s - U t‖ ≤ |s - t| * M := by
      rw [hdiff, norm_smul, RCLike.norm_ofReal]
      have h1 : ‖T - (1 : H →L[𝕜] H)‖ ≤ M := by linarith
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hsmall : ‖U s - U t‖ * ‖R‖ < 1 := by
      calc ‖U s - U t‖ * ‖R‖ ≤ (|s - t| * M) * ((1 + β) / c) :=
            mul_le_mul hdiff_norm hR_norm (norm_nonneg R) (by positivity)
        _ ≤ (δ * M) * ((1 + β) / c) := by gcongr
        _ = 1 / 2 := by
            simp only [δ]
            field_simp [hc.ne', hpβ.ne', hM.ne']
        _ < 1 := by norm_num
    exact exists_right_inv_of_norm_sub_mul_lt_one hR hsmall
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hstep_size : (1 : ℝ) / (N + 1 : ℕ) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have h2 : (N : ℝ) ≤ (N + 1 : ℕ) := by push_cast; linarith
    nlinarith
  have hind : ∀ k : ℕ, k ≤ N + 1 → ∃ R : H →L[𝕜] H, U ((k : ℝ) / (N + 1 : ℕ)) ∘L R = 1 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, ?_⟩
      ext x
      simp [U]
    | succ k ih =>
      have hk0 : k ≤ N + 1 := Nat.le_of_succ_le hk
      have ht0 : 0 ≤ (k : ℝ) / (N + 1 : ℕ) := by positivity
      have ht1 : (k : ℝ) / (N + 1 : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hk0
      have hs0 : 0 ≤ ((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ) := by positivity
      have hs1 : ((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hk
      have hst : |((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ) - (k : ℝ) / (N + 1 : ℕ)| ≤ δ := by
        have heq : ((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ) - (k : ℝ) / (N + 1 : ℕ) =
            (1 : ℝ) / (N + 1 : ℕ) := by
          push_cast
          ring
        rw [heq, abs_of_nonneg (by positivity)]
        exact hstep_size
      exact hstep _ _ ht0 ht1 hs0 hs1 hst (ih hk0)
  have hU1 : U 1 = T := by
    simp [U]
  obtain ⟨R, hTR⟩ := hind (N + 1) le_rfl
  rw [div_self (by positivity), hU1] at hTR
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 := hT_lower f
    rw [hf, norm_zero] at h0
    have hcpos : 0 < (1 - α) / (1 + β) := by positivity
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 hcpos)
  have hRT : R ∘L T = 1 := by
    ext x
    apply hT_inj
    have h1 : T (R (T x)) = T x := by
      have := DFunLike.congr_fun hTR (T x)
      simpa using this
    simpa using h1
  let u : (H →L[𝕜] H)ˣ := ⟨T, R, hTR, hRT⟩
  have hu : IsUnit T := ⟨u, rfl⟩
  have hinv_eq : Ring.inverse T = R := by
    change Ring.inverse (u : H →L[𝕜] H) = R
    rw [Ring.inverse_unit]
    rfl
  refine ⟨hu, fun f ↦ ?_⟩
  rw [hinv_eq]
  have hTRf : T (R f) = f := by
    have := DFunLike.congr_fun hTR f
    simpa using this
  have hinv_lower : ((1 - β) / (1 + α)) * ‖f‖ ≤ ‖R f‖ := by
    have hup := hT_upper (R f)
    rw [hTRf] at hup
    rw [div_mul_eq_mul_div, div_le_iff₀ hpα]
    rw [div_mul_eq_mul_div, le_div_iff₀ h1β] at hup
    linarith
  have hinv_upper : ‖R f‖ ≤ ((1 + β) / (1 - α)) * ‖f‖ := by
    have hlo := hT_lower (R f)
    rw [hTRf] at hlo
    rw [div_mul_eq_mul_div, le_div_iff₀ h1α]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpβ] at hlo
    linarith
  exact ⟨hT_lower f, hT_upper f, hinv_lower, hinv_upper⟩

end OperatorPreliminaries

end Papers.arxiv_2404_09743
