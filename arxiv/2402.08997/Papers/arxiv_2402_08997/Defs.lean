module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "K-biframes in Hilbert spaces", arXiv:2402.08997, https://arxiv.org/abs/2402.08997. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import PaperLib.Analysis.WeakSeries.OrliczPettis
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Definitions and Biframe Operator for `$K$`-Biframes in Hilbert Spaces

This module formalizes the foundational definitions of frames, `$K$`-frames, controlled
`$K$`-frames, `$K$`-biframes, tight and Parseval `$K$`-biframes, and the bounded self-adjoint
positive biframe operator `biframeCLM` on complex Hilbert spaces, following Sections 2 and 3 of
Abdelilah Karara and Mohamed Rossafi, *$K$-biframes in Hilbert spaces* (`arXiv:2402.08997`).

For any pair `(X, Y)` admitting a nonnegative upper quadratic-form bound
`∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ ≤ B * ‖x‖^2` in `ComplexOrder` (without assuming `X` or `Y` are
individually Bessel), complex polarization and Orlicz's theorem yield unconditional norm summability
of `i ↦ ⟪X i, x⟫_ℂ • Y i` for every `x : H`, defining a bounded positive self-adjoint biframe
operator `biframeCLM X Y : H →L[ℂ] H` satisfying `⟪x, biframeCLM X Y x⟫_ℂ = ∑' i, ⟪X i, x⟫_ℂ *
⟪x, Y i⟫_ℂ` and `‖biframeCLM X Y‖ ≤ B`.

## Main declarations (`Papers.arxiv_2402_08997`)

* `IsFrame`, `IsKFrameWith`, `IsKFrame`, `IsControlledKFrameWith`, `IsControlledKFrame`,
  `IsBiControlledKFrameWith`, `IsBiControlledKFrame`: Hilbert frames, `$K$`-frames, and controlled
  `$K$`-frames (Section 2 & Remark 3.2).
* `IsKBiframeWith`, `IsKBiframe`, `IsBiframe`, `IsTightKBiframe`, `IsParsevalKBiframe`:
  `$K$`-biframes, ordinary biframes (`K = 1`), tight `$K$`-biframes, and Parseval `$K$`-biframes
  (Section 3).
* `IsUpperBiframeWith`: one-sided upper biframe bound sufficient for defining the biframe operator.
* `biframeCLM`, `biframeCLM_def`, `inner_biframeCLM_right`, `inner_biframeCLM_left`,
  `isPositive_biframeCLM`, `isSelfAdjoint_biframeCLM`, `opNorm_biframeCLM_le`,
  `biframeCLM_apply_eq_tsum`: bounded biframe operator and its quadratic-form and norm properties.

## Source correspondence (`arXiv:2402.08997`)

* Section 2, Definition 2.1: `IsFrame`, `isFrame_iff`, `isFrame_iff_exists_isHilbertFrame`.
* Section 2, Definition 2.2: `IsKFrameWith`, `IsKFrame`, `isKFrameWith_iff`, `isKFrame_iff`.
* Section 2, Definition 2.6 & Section 3: `biframeCLM`, `biframeCLM_apply_eq_tsum`,
  `inner_biframeCLM_right`, `isPositive_biframeCLM`, `isSelfAdjoint_biframeCLM`,
  `opNorm_biframeCLM_le`.
* Section 3, Definition 3.1: `IsKBiframeWith`, `IsKBiframe`, `IsBiframe`,
  `IsKBiframeWith.isUpperBiframeWith`, `IsKBiframeWith.isKBiframe`, `IsBiframe.isKBiframe_one`.
* Section 3, Remark 3.2: `IsControlledKFrameWith`, `IsControlledKFrame`,
  `IsBiControlledKFrameWith`, `IsBiControlledKFrame`.
* Section 3, Definition 3.4: `IsTightKBiframe`, `IsParsevalKBiframe`,
  `IsTightKBiframe.isKBiframeWith`, `IsTightKBiframe.isKBiframe`.
-/

@[expose] public section

noncomputable section

open Complex Filter InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace NNReal Topology

namespace Papers.arxiv_2402_08997

section FrameDefs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A family `X : ι → H` is a frame for `H` if there exist constants `0 < A ≤ B` such that
`A * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2` for all `x : H`. -/
def IsFrame (X : ι → H) : Prop :=
  ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ X A B

theorem isFrame_def (X : ι → H) :
    IsFrame X = ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ X A B := rfl

@[simp, grind =]
theorem isFrame_iff {X : ι → H} :
    IsFrame X ↔ ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ X A B := Iff.rfl

/-- Explicit equivalence between `IsFrame` and existence of `IsHilbertFrame ℂ` bounds. -/
theorem isFrame_iff_exists_isHilbertFrame {X : ι → H} :
    IsFrame X ↔ ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ x : H,
      Summable (fun i ↦ ‖⟪X i, x⟫_ℂ‖ ^ 2) ∧
        A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2) ∧
        (∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by
  simp only [isFrame_iff, isHilbertFrame_iff]

/-- A family `X : ι → H` is a `K`-frame with bounds `(A, B)` if `0 < A ≤ B` and for every `x : H`,
`A * ‖K† x‖ ^ 2 ≤ ∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2`. -/
def IsKFrameWith [CompleteSpace H] (K : H →L[ℂ] H) (X : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ x : H,
    Summable (fun i ↦ ‖⟪X i, x⟫_ℂ‖ ^ 2) ∧
      A * ‖K.adjoint x‖ ^ 2 ≤ (∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2) ∧
      (∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2

theorem isKFrameWith_def [CompleteSpace H] (K : H →L[ℂ] H) (X : ι → H) (A B : ℝ) :
    IsKFrameWith K X A B =
      (0 < A ∧ A ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ‖⟪X i, x⟫_ℂ‖ ^ 2) ∧
          A * ‖K.adjoint x‖ ^ 2 ≤ (∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2) ∧
          (∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2) := rfl

@[simp, grind =]
theorem isKFrameWith_iff [CompleteSpace H] {K : H →L[ℂ] H} {X : ι → H} {A B : ℝ} :
    IsKFrameWith K X A B ↔
      0 < A ∧ A ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ‖⟪X i, x⟫_ℂ‖ ^ 2) ∧
          A * ‖K.adjoint x‖ ^ 2 ≤ (∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2) ∧
          (∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2) ≤ B * ‖x‖ ^ 2 := Iff.rfl

/-- A family `X : ι → H` is a `K`-frame for `H` if there exist bounds `0 < A ≤ B` with
`IsKFrameWith K X A B`. -/
def IsKFrame [CompleteSpace H] (K : H →L[ℂ] H) (X : ι → H) : Prop :=
  ∃ A B : ℝ, IsKFrameWith K X A B

theorem isKFrame_def [CompleteSpace H] (K : H →L[ℂ] H) (X : ι → H) :
    IsKFrame K X = ∃ A B : ℝ, IsKFrameWith K X A B := rfl

@[simp, grind =]
theorem isKFrame_iff [CompleteSpace H] {K : H →L[ℂ] H} {X : ι → H} :
    IsKFrame K X ↔ ∃ A B : ℝ, IsKFrameWith K X A B := Iff.rfl

/-- Every `(A, B)`-`K`-frame is a `B`-Bessel family. -/
theorem IsKFrameWith.isBesselFamily [CompleteSpace H] {K : H →L[ℂ] H} {X : ι → H} {A B : ℝ}
    (h : IsKFrameWith K X A B) : IsBesselFamily ℂ X B :=
  isBesselFamily_iff.mpr ⟨(h.1.trans_le h.2.1).le, fun x ↦ ⟨(h.2.2 x).1, (h.2.2 x).2.2⟩⟩

/-- A family `X : ι → H` is a `C`-controlled `K`-frame with bounds `(A, B)` for `C ∈ GL(H)` if
`0 < A ≤ B` and `A * ‖K† x‖ ^ 2 ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ ≤ B * ‖x‖ ^ 2` for all `x`. -/
def IsControlledKFrameWith [CompleteSpace H] (K : H →L[ℂ] H) (C : H ≃L[ℂ] H)
    (X : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ x : H,
    Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ) ∧
      ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ ∧
      (∑' i, ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ)

theorem isControlledKFrameWith_def [CompleteSpace H] (K : H →L[ℂ] H) (C : H ≃L[ℂ] H)
    (X : ι → H) (A B : ℝ) :
    IsControlledKFrameWith K C X A B =
      (0 < A ∧ A ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ) ∧
          ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ ∧
          (∑' i, ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem isControlledKFrameWith_iff [CompleteSpace H] {K : H →L[ℂ] H} {C : H ≃L[ℂ] H}
    {X : ι → H} {A B : ℝ} :
    IsControlledKFrameWith K C X A B ↔
      0 < A ∧ A ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ) ∧
          ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ ∧
          (∑' i, ⟪X i, x⟫_ℂ * ⟪x, C (X i)⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ) := Iff.rfl

/-- A family `X : ι → H` is a `C`-controlled `K`-frame if there exist bounds `0 < A ≤ B`. -/
def IsControlledKFrame [CompleteSpace H] (K : H →L[ℂ] H) (C : H ≃L[ℂ] H) (X : ι → H) : Prop :=
  ∃ A B : ℝ, IsControlledKFrameWith K C X A B

theorem isControlledKFrame_def [CompleteSpace H] (K : H →L[ℂ] H) (C : H ≃L[ℂ] H) (X : ι → H) :
    IsControlledKFrame K C X = ∃ A B : ℝ, IsControlledKFrameWith K C X A B := rfl

@[simp, grind =]
theorem isControlledKFrame_iff [CompleteSpace H] {K : H →L[ℂ] H} {C : H ≃L[ℂ] H} {X : ι → H} :
    IsControlledKFrame K C X ↔ ∃ A B : ℝ, IsControlledKFrameWith K C X A B := Iff.rfl

/-- A family `X : ι → H` is a `(C₁, C₂)`-controlled `K`-frame with bounds `(A, B)` for
`C₁, C₂ ∈ GL(H)` if `0 < A ≤ B` and `A * ‖K† x‖ ^ 2 ≤ ∑' i, ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ
≤ B * ‖x‖ ^ 2` for all `x : H`. -/
def IsBiControlledKFrameWith [CompleteSpace H] (K : H →L[ℂ] H) (C₁ C₂ : H ≃L[ℂ] H)
    (X : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ x : H,
    Summable (fun i ↦ ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ) ∧
      ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ ∧
      (∑' i, ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ)

theorem isBiControlledKFrameWith_def [CompleteSpace H] (K : H →L[ℂ] H) (C₁ C₂ : H ≃L[ℂ] H)
    (X : ι → H) (A B : ℝ) :
    IsBiControlledKFrameWith K C₁ C₂ X A B =
      (0 < A ∧ A ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ) ∧
          ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ ∧
          (∑' i, ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem isBiControlledKFrameWith_iff [CompleteSpace H] {K : H →L[ℂ] H} {C₁ C₂ : H ≃L[ℂ] H}
    {X : ι → H} {A B : ℝ} :
    IsBiControlledKFrameWith K C₁ C₂ X A B ↔
      0 < A ∧ A ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ) ∧
          ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ ∧
          (∑' i, ⟪C₁ (X i), x⟫_ℂ * ⟪x, C₂ (X i)⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ) := Iff.rfl

/-- A family `X : ι → H` is a `(C₁, C₂)`-controlled `K`-frame if there exist `0 < A ≤ B`. -/
def IsBiControlledKFrame [CompleteSpace H] (K : H →L[ℂ] H) (C₁ C₂ : H ≃L[ℂ] H)
    (X : ι → H) : Prop :=
  ∃ A B : ℝ, IsBiControlledKFrameWith K C₁ C₂ X A B

theorem isBiControlledKFrame_def [CompleteSpace H] (K : H →L[ℂ] H) (C₁ C₂ : H ≃L[ℂ] H)
    (X : ι → H) :
    IsBiControlledKFrame K C₁ C₂ X = ∃ A B : ℝ, IsBiControlledKFrameWith K C₁ C₂ X A B := rfl

@[simp, grind =]
theorem isBiControlledKFrame_iff [CompleteSpace H] {K : H →L[ℂ] H} {C₁ C₂ : H ≃L[ℂ] H}
    {X : ι → H} :
    IsBiControlledKFrame K C₁ C₂ X ↔ ∃ A B : ℝ, IsBiControlledKFrameWith K C₁ C₂ X A B := Iff.rfl

/-- A pair `(X, Y)` satisfies the one-sided upper biframe condition with bound `B ≥ 0` if
for every `x : H`, `i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ` is summable with sum in `[0, B * ‖x‖^2]` in
`ComplexOrder`. -/
def IsUpperBiframeWith (X Y : ι → H) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ x : H,
    Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
      (0 : ℂ) ≤ (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
      (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ)

theorem isUpperBiframeWith_def (X Y : ι → H) (B : ℝ) :
    IsUpperBiframeWith X Y B =
      (0 ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
          (0 : ℂ) ≤ (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
          (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem isUpperBiframeWith_iff {X Y : ι → H} {B : ℝ} :
    IsUpperBiframeWith X Y B ↔
      0 ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
          (0 : ℂ) ≤ (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
          (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ) := Iff.rfl

/-- Monotonicity in the upper bound `B` for `IsUpperBiframeWith`. -/
theorem IsUpperBiframeWith.mono {X Y : ι → H} {B B' : ℝ}
    (h : IsUpperBiframeWith X Y B) (hBB' : B ≤ B') : IsUpperBiframeWith X Y B' := by
  refine ⟨h.1.trans hBB', fun x ↦ ⟨(h.2 x).1, (h.2 x).2.1, ?_⟩⟩
  refine (h.2 x).2.2.trans ?_
  exact_mod_cast mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖x‖)

end FrameDefs

section BiframeDefs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A pair `(X, Y)` of indexed families in `H` is a `K`-biframe with bounds `(A, B)` if `0 < A ≤ B`
and for all `x : H`, `i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ` is summable and satisfies
`A * ‖K† x‖ ^ 2 ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ ≤ B * ‖x‖ ^ 2` in `ComplexOrder`. -/
def IsKBiframeWith (K : H →L[ℂ] H) (X Y : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ x : H,
    Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
      ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ ∧
      (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ)

theorem isKBiframeWith_def (K : H →L[ℂ] H) (X Y : ι → H) (A B : ℝ) :
    IsKBiframeWith K X Y A B =
      (0 < A ∧ A ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
          ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ ∧
          (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem isKBiframeWith_iff {K : H →L[ℂ] H} {X Y : ι → H} {A B : ℝ} :
    IsKBiframeWith K X Y A B ↔
      0 < A ∧ A ≤ B ∧ ∀ x : H,
        Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
          ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ ∧
          (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ≤ ((B * ‖x‖ ^ 2 : ℝ) : ℂ) := Iff.rfl

/-- A pair `(X, Y)` is a `K`-biframe for `H` if there exist bounds `0 < A ≤ B` satisfying
`IsKBiframeWith K X Y A B`. -/
def IsKBiframe (K : H →L[ℂ] H) (X Y : ι → H) : Prop :=
  ∃ A B : ℝ, IsKBiframeWith K X Y A B

theorem isKBiframe_def (K : H →L[ℂ] H) (X Y : ι → H) :
    IsKBiframe K X Y = ∃ A B : ℝ, IsKBiframeWith K X Y A B := rfl

@[simp, grind =]
theorem isKBiframe_iff {K : H →L[ℂ] H} {X Y : ι → H} :
    IsKBiframe K X Y ↔ ∃ A B : ℝ, IsKBiframeWith K X Y A B := Iff.rfl

/-- An ordinary biframe is a `1`-biframe (`K = I_H`). -/
def IsBiframe (X Y : ι → H) : Prop :=
  IsKBiframe (1 : H →L[ℂ] H) X Y

theorem isBiframe_def (X Y : ι → H) :
    IsBiframe X Y = IsKBiframe (1 : H →L[ℂ] H) X Y := rfl

@[simp, grind =]
theorem isBiframe_iff {X Y : ι → H} :
    IsBiframe X Y ↔ IsKBiframe (1 : H →L[ℂ] H) X Y := Iff.rfl

/-- Every `(A, B)`-`K`-biframe satisfies the one-sided upper biframe bound
`IsUpperBiframeWith X Y B`. -/
theorem IsKBiframeWith.isUpperBiframeWith {K : H →L[ℂ] H} {X Y : ι → H} {A B : ℝ}
    (h : IsKBiframeWith K X Y A B) : IsUpperBiframeWith X Y B := by
  refine ⟨(h.1.trans_le h.2.1).le, fun x ↦ ⟨(h.2.2 x).1, ?_, (h.2.2 x).2.2⟩⟩
  have hnonneg : (0 : ℂ) ≤ ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast mul_nonneg h.1.le (sq_nonneg _)
  exact hnonneg.trans (h.2.2 x).2.1

/-- Extracting `IsKBiframe K X Y` from explicit bounds `IsKBiframeWith K X Y A B`. -/
theorem IsKBiframeWith.isKBiframe {K : H →L[ℂ] H} {X Y : ι → H} {A B : ℝ}
    (h : IsKBiframeWith K X Y A B) : IsKBiframe K X Y := ⟨A, B, h⟩

/-- Every `IsKBiframe K X Y` admits a nonnegative upper biframe bound. -/
theorem IsKBiframe.exists_isUpperBiframeWith {K : H →L[ℂ] H} {X Y : ι → H}
    (h : IsKBiframe K X Y) : ∃ B : ℝ, IsUpperBiframeWith X Y B :=
  let ⟨_, B, hAB⟩ := h; ⟨B, hAB.isUpperBiframeWith⟩

/-- Every ordinary biframe is a `1`-biframe. -/
theorem IsBiframe.isKBiframe_one {X Y : ι → H} (h : IsBiframe X Y) :
    IsKBiframe (1 : H →L[ℂ] H) X Y := h

/-- A pair `(X, Y)` is a tight `K`-biframe with bound `A > 0` if `i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ` is
summable with sum `A * ‖K† x‖ ^ 2` for every `x : H`. -/
def IsTightKBiframe (K : H →L[ℂ] H) (X Y : ι → H) (A : ℝ) : Prop :=
  0 < A ∧ ∀ x : H,
    Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
      (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) = ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ)

theorem isTightKBiframe_def (K : H →L[ℂ] H) (X Y : ι → H) (A : ℝ) :
    IsTightKBiframe K X Y A =
      (0 < A ∧ ∀ x : H,
        Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
          (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) = ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem isTightKBiframe_iff {K : H →L[ℂ] H} {X Y : ι → H} {A : ℝ} :
    IsTightKBiframe K X Y A ↔
      0 < A ∧ ∀ x : H,
        Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) ∧
          (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) = ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) := Iff.rfl

/-- A pair `(X, Y)` is a Parseval `K`-biframe if it is a tight `K`-biframe with bound `A = 1`. -/
def IsParsevalKBiframe (K : H →L[ℂ] H) (X Y : ι → H) : Prop :=
  IsTightKBiframe K X Y 1

theorem isParsevalKBiframe_def (K : H →L[ℂ] H) (X Y : ι → H) :
    IsParsevalKBiframe K X Y = IsTightKBiframe K X Y 1 := rfl

@[simp, grind =]
theorem isParsevalKBiframe_iff {K : H →L[ℂ] H} {X Y : ι → H} :
    IsParsevalKBiframe K X Y ↔ IsTightKBiframe K X Y 1 := Iff.rfl

/-- Every tight `K`-biframe with bound `A` is a `K`-biframe with bounds `(A, max A (A * ‖K‖^2))`.
-/
theorem IsTightKBiframe.isKBiframeWith {K : H →L[ℂ] H} {X Y : ι → H} {A : ℝ}
    (h : IsTightKBiframe K X Y A) : IsKBiframeWith K X Y A (max A (A * ‖K‖ ^ 2)) := by
  refine ⟨h.1, le_max_left _ _, fun x ↦ ⟨(h.2 x).1, by rw [(h.2 x).2], ?_⟩⟩
  rw [(h.2 x).2]
  have hnorm : ‖K.adjoint x‖ ≤ ‖K‖ * ‖x‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using K.adjoint.le_opNorm x
  have hsq : A * ‖K.adjoint x‖ ^ 2 ≤ A * (‖K‖ * ‖x‖) ^ 2 := by
    gcongr
    exact h.1.le
  have hmax : A * ‖K‖ ^ 2 * ‖x‖ ^ 2 ≤ max A (A * ‖K‖ ^ 2) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  exact_mod_cast hsq.trans (by nlinarith [hmax])

/-- Every tight `K`-biframe is a `K`-biframe. -/
theorem IsTightKBiframe.isKBiframe {K : H →L[ℂ] H} {X Y : ι → H} {A : ℝ}
    (h : IsTightKBiframe K X Y A) : IsKBiframe K X Y :=
  h.isKBiframeWith.isKBiframe

/-- Every Parseval `K`-biframe is a `K`-biframe. -/
theorem IsParsevalKBiframe.isKBiframe {K : H →L[ℂ] H} {X Y : ι → H}
    (h : IsParsevalKBiframe K X Y) : IsKBiframe K X Y :=
  IsTightKBiframe.isKBiframe h

end BiframeDefs

/-! ### Unconditional Summability and the Biframe Operator -/

section PolarizationHelpers

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma polarization_biframe_term (u v w x : H) :
    ⟪u, x⟫_ℂ * ⟪w, v⟫_ℂ =
      (1 / 4 : ℂ) *
        (⟪u, x + w⟫_ℂ * ⟪x + w, v⟫_ℂ
          + Complex.I * (⟪u, x + Complex.I • w⟫_ℂ * ⟪x + Complex.I • w, v⟫_ℂ)
          - ⟪u, x - w⟫_ℂ * ⟪x - w, v⟫_ℂ
          - Complex.I * (⟪u, x - Complex.I • w⟫_ℂ * ⟪x - Complex.I • w, v⟫_ℂ)) := by
  simp only [inner_add_right, inner_add_left, inner_sub_right, inner_sub_left,
    inner_smul_right, inner_smul_left, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma summable_inner_mul_inner {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (w x : H) :
    Summable (fun i ↦ ⟪X i, x⟫_ℂ * ⟪w, Y i⟫_ℂ) := by
  have h1 : Summable (fun i ↦ ⟪X i, x + w⟫_ℂ * ⟪x + w, Y i⟫_ℂ) := (hXY.2 (x + w)).1
  have h2 : Summable (fun i ↦
      Complex.I * (⟪X i, x + Complex.I • w⟫_ℂ * ⟪x + Complex.I • w, Y i⟫_ℂ)) :=
    (hXY.2 (x + Complex.I • w)).1.mul_left Complex.I
  have h3 : Summable (fun i ↦ ⟪X i, x - w⟫_ℂ * ⟪x - w, Y i⟫_ℂ) := (hXY.2 (x - w)).1
  have h4 : Summable (fun i ↦
      Complex.I * (⟪X i, x - Complex.I • w⟫_ℂ * ⟪x - Complex.I • w, Y i⟫_ℂ)) :=
    (hXY.2 (x - Complex.I • w)).1.mul_left Complex.I
  have hsum := (((h1.add h2).sub h3).sub h4).mul_left (1 / 4 : ℂ)
  refine hsum.congr fun i ↦ ?_
  exact (polarization_biframe_term (X i) (Y i) w x).symm

private lemma inner_biframe_tsum_polarization {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (w x : H) :
    ∑' i, ⟪X i, x⟫_ℂ * ⟪w, Y i⟫_ℂ =
      (1 / 4 : ℂ) *
        ((∑' i, ⟪X i, x + w⟫_ℂ * ⟪x + w, Y i⟫_ℂ)
          + Complex.I * (∑' i, ⟪X i, x + Complex.I • w⟫_ℂ * ⟪x + Complex.I • w, Y i⟫_ℂ)
          - (∑' i, ⟪X i, x - w⟫_ℂ * ⟪x - w, Y i⟫_ℂ)
          - Complex.I * (∑' i, ⟪X i, x - Complex.I • w⟫_ℂ * ⟪x - Complex.I • w, Y i⟫_ℂ)) := by
  have h1 : Summable (fun i ↦ ⟪X i, x + w⟫_ℂ * ⟪x + w, Y i⟫_ℂ) := (hXY.2 (x + w)).1
  have h2 : Summable (fun i ↦
      Complex.I * (⟪X i, x + Complex.I • w⟫_ℂ * ⟪x + Complex.I • w, Y i⟫_ℂ)) :=
    (hXY.2 (x + Complex.I • w)).1.mul_left Complex.I
  have h3 : Summable (fun i ↦ ⟪X i, x - w⟫_ℂ * ⟪x - w, Y i⟫_ℂ) := (hXY.2 (x - w)).1
  have h4 : Summable (fun i ↦
      Complex.I * (⟪X i, x - Complex.I • w⟫_ℂ * ⟪x - Complex.I • w, Y i⟫_ℂ)) :=
    (hXY.2 (x - Complex.I • w)).1.mul_left Complex.I
  have hfun : (fun i ↦ ⟪X i, x⟫_ℂ * ⟪w, Y i⟫_ℂ) =
      fun i ↦ (1 / 4 : ℂ) *
        (⟪X i, x + w⟫_ℂ * ⟪x + w, Y i⟫_ℂ
          + Complex.I * (⟪X i, x + Complex.I • w⟫_ℂ * ⟪x + Complex.I • w, Y i⟫_ℂ)
          - ⟪X i, x - w⟫_ℂ * ⟪x - w, Y i⟫_ℂ
          - Complex.I * (⟪X i, x - Complex.I • w⟫_ℂ * ⟪x - Complex.I • w, Y i⟫_ℂ)) := by
    ext i
    exact polarization_biframe_term (X i) (Y i) w x
  rw [hfun, tsum_mul_left, ((h1.add h2).sub h3).tsum_sub h4,
    (h1.add h2).tsum_sub h3, h1.tsum_add h2, tsum_mul_left, tsum_mul_left]

private lemma norm_tsum_inner_mul_inner_le {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (w x : H) :
    ‖∑' i, ⟪X i, x⟫_ℂ * ⟪w, Y i⟫_ℂ‖ ≤ B * (‖x‖ ^ 2 + ‖w‖ ^ 2) := by
  have hdiag (z : H) : ‖∑' i, ⟪X i, z⟫_ℂ * ⟪z, Y i⟫_ℂ‖ ≤ B * ‖z‖ ^ 2 := by
    have h0 := (hXY.2 z).2.1
    have hB := (hXY.2 z).2.2
    rw [← Complex.re_eq_norm.mpr h0]
    exact (Complex.le_def.mp hB).1
  have hnorm_I : ‖(Complex.I : ℂ)‖ = 1 := Complex.norm_I
  have hquarter : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hparallelogram : ∀ u v : H,
      ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
    fun u v ↦ parallelogram_law_with_norm ℂ u v
  have hIw : ‖Complex.I • w‖ = ‖w‖ := by
    rw [norm_smul, hnorm_I, one_mul]
  rw [inner_biframe_tsum_polarization hXY w x, norm_mul, hquarter]
  set s₁ := ∑' i, ⟪X i, x + w⟫_ℂ * ⟪x + w, Y i⟫_ℂ
  set s₂ := ∑' i, ⟪X i, x + Complex.I • w⟫_ℂ * ⟪x + Complex.I • w, Y i⟫_ℂ
  set s₃ := ∑' i, ⟪X i, x - w⟫_ℂ * ⟪x - w, Y i⟫_ℂ
  set s₄ := ∑' i, ⟪X i, x - Complex.I • w⟫_ℂ * ⟪x - Complex.I • w, Y i⟫_ℂ
  have htri : ‖s₁ + Complex.I * s₂ - s₃ - Complex.I * s₄‖ ≤
      ‖s₁‖ + ‖s₂‖ + ‖s₃‖ + ‖s₄‖ := by
    calc ‖s₁ + Complex.I * s₂ - s₃ - Complex.I * s₄‖
        ≤ ‖s₁ + Complex.I * s₂ - s₃‖ + ‖Complex.I * s₄‖ := norm_sub_le _ _
      _ ≤ (‖s₁ + Complex.I * s₂‖ + ‖s₃‖) + ‖Complex.I * s₄‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖s₁‖ + ‖Complex.I * s₂‖) + ‖s₃‖) + ‖Complex.I * s₄‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = ‖s₁‖ + ‖s₂‖ + ‖s₃‖ + ‖s₄‖ := by simp only [norm_mul, hnorm_I, one_mul]
  have hbound : ‖s₁‖ + ‖s₂‖ + ‖s₃‖ + ‖s₄‖ ≤ 4 * B * (‖x‖ ^ 2 + ‖w‖ ^ 2) := by
    have h1 := hdiag (x + w)
    have h2 := hdiag (x + Complex.I • w)
    have h3 := hdiag (x - w)
    have h4 := hdiag (x - Complex.I • w)
    have hp1 := hparallelogram x w
    have hp2 := hparallelogram x (Complex.I • w)
    rw [hIw] at hp2
    have hsum_le : ‖s₁‖ + ‖s₂‖ + ‖s₃‖ + ‖s₄‖ ≤
        B * (‖x + w‖ ^ 2 + ‖x - w‖ ^ 2 + (‖x + Complex.I • w‖ ^ 2 + ‖x - Complex.I • w‖ ^ 2)) := by
      have hh : B * (‖x + w‖ ^ 2 + ‖x - w‖ ^ 2 +
            (‖x + Complex.I • w‖ ^ 2 + ‖x - Complex.I • w‖ ^ 2)) =
          B * ‖x + w‖ ^ 2 + B * ‖x + Complex.I • w‖ ^ 2 +
            B * ‖x - w‖ ^ 2 + B * ‖x - Complex.I • w‖ ^ 2 := by ring
      linarith
    rw [hp1, hp2] at hsum_le
    linarith
  have hmul : (1 / 4 : ℝ) * (‖s₁‖ + ‖s₂‖ + ‖s₃‖ + ‖s₄‖) ≤
      (1 / 4 : ℝ) * (4 * B * (‖x‖ ^ 2 + ‖w‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hbound (by norm_num)
  have htri_mul : (1 / 4 : ℝ) * ‖s₁ + Complex.I * s₂ - s₃ - Complex.I * s₄‖ ≤
      (1 / 4 : ℝ) * (‖s₁‖ + ‖s₂‖ + ‖s₃‖ + ‖s₄‖) :=
    mul_le_mul_of_nonneg_left htri (by norm_num)
  linarith

end PolarizationHelpers

section BiframeOperator

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma summable_of_forall_dual_summable {u : ι → H}
    (hu : ∀ f : StrongDual ℂ H, Summable (fun i ↦ f (u i))) : Summable u := by
  classical
  by_contra hnot
  rw [summable_iff_vanishing_norm] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hstep⟩ := hnot
  choose pick hdisj hnorm using hstep
  let U : ℕ → Finset ι := fun k ↦ (fun s ↦ s ∪ pick s)^[k] ∅
  let F : ℕ → Finset ι := fun k ↦ pick (U k)
  have hU_succ (k : ℕ) : U (k + 1) = U k ∪ F k := by
    simp only [U, F, Function.iterate_succ_apply']
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun k ↦ by
    rw [hU_succ]; exact Finset.subset_union_left
  have hF_sub (k : ℕ) : F k ⊆ U (k + 1) := by
    rw [hU_succ]; exact Finset.subset_union_right
  have hF_pair : Pairwise (Function.onFun Disjoint F) := fun j k hjk ↦ by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact (hdisj (U k)).symm.mono_left ((hF_sub j).trans (hU_mono hlt))
    · exact (hdisj (U j)).mono_right ((hF_sub k).trans (hU_mono hgt))
  let v : ℕ → H := fun n ↦ ∑ i ∈ F n, u i
  have hv_wuc : NormedSpace.IsWeaklyUnconditionallyCauchy ℂ v := by
    rw [NormedSpace.isWeaklyUnconditionallyCauchy_iff]
    intro f
    have habs : Summable (fun i : ι ↦ ‖f (u i)‖) := summable_norm_iff.mpr (hu f)
    have hfin (s : Finset ℕ) : ∑ n ∈ s, ‖f (v n)‖ ≤ ∑' i : ι, ‖f (u i)‖ := by
      calc ∑ n ∈ s, ‖f (v n)‖
          = ∑ n ∈ s, ‖∑ i ∈ F n, f (u i)‖ := by simp only [v, map_sum]
        _ ≤ ∑ n ∈ s, ∑ i ∈ F n, ‖f (u i)‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ = ∑ i ∈ s.biUnion F, ‖f (u i)‖ :=
            (Finset.sum_biUnion fun a _ b _ hab ↦ hF_pair hab).symm
        _ ≤ ∑' i : ι, ‖f (u i)‖ := habs.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    exact summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have : UniformConvexSpace H := InnerProductSpace.toUniformConvexSpace
  have hv_wsc : NormedSpace.IsWeaklySeqComplete ℂ H :=
    NormedSpace.isWeaklySeqComplete_of_surjective_inclusionInDoubleDual
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hv_sum : Summable v := hv_wuc.summable_of_isWeaklySeqComplete hv_wsc
  obtain ⟨N, hN⟩ :=
    (hv_sum.tendsto_atTop_zero.norm.eventually (gt_mem_nhds (by simpa using hε))).exists
  exact (hnorm (U N)).not_gt hN

/-- Under an upper biframe bound `IsUpperBiframeWith X Y B`, the synthesis series
`i ↦ ⟪X i, x⟫_ℂ • Y i` is unconditionally norm-summable in `H` for every `x : H`. -/
theorem IsUpperBiframeWith.summable_smul {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (x : H) : Summable (fun i ↦ ⟪X i, x⟫_ℂ • Y i) := by
  refine summable_of_forall_dual_summable fun f ↦ ?_
  let w : H := (InnerProductSpace.toDual ℂ H).symm f
  have hrew : (fun i ↦ f (⟪X i, x⟫_ℂ • Y i)) = fun i ↦ ⟪X i, x⟫_ℂ * ⟪w, Y i⟫_ℂ := by
    ext i
    rw [map_smul, smul_eq_mul,
      show f (Y i) = ⟪w, Y i⟫_ℂ from (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)).symm]
  rw [hrew]
  exact summable_inner_mul_inner hXY w x

private lemma inner_tsum_biframe_eq {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (w x : H) :
    ⟪w, ∑' i, ⟪X i, x⟫_ℂ • Y i⟫_ℂ = ∑' i, ⟪X i, x⟫_ℂ * ⟪w, Y i⟫_ℂ := by
  have hsum := hXY.summable_smul x
  have hmap := ContinuousLinearMap.map_tsum (InnerProductSpace.toDual ℂ H w) hsum
  simp only [toDual_apply_apply, inner_smul_right] at hmap
  exact hmap

/-- Norm bound `‖∑' i, ⟪X i, x⟫_ℂ • Y i‖ ≤ 2 * B * ‖x‖` under an upper biframe bound
`IsUpperBiframeWith X Y B`. -/
lemma norm_tsum_biframe_le {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (x : H) :
    ‖∑' i, ⟪X i, x⟫_ℂ • Y i‖ ≤ 2 * B * ‖x‖ := by
  set y : H := ∑' i, ⟪X i, x⟫_ℂ • Y i
  by_cases hy : y = 0
  · rw [hy, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hXY.1) (norm_nonneg x)
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set w : H := ((‖x‖ / ‖y‖ : ℝ) : ℂ) • y
    have hw_norm : ‖w‖ = ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hypos.le),
        div_mul_cancel₀ _ hypos.ne']
    have hinner : ⟪w, y⟫_ℂ = ((‖x‖ * ‖y‖ : ℝ) : ℂ) := by
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      push_cast
      have hne : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hypos.ne'
      calc (‖x‖ : ℂ) / (‖y‖ : ℂ) * ((‖y‖ : ℂ) ^ 2)
          = ((‖x‖ : ℂ) * (‖y‖ : ℂ) * (‖y‖ : ℂ)) / (‖y‖ : ℂ) := by ring
        _ = (‖x‖ : ℂ) * (‖y‖ : ℂ) := mul_div_cancel_right₀ _ hne
    have hbound := norm_tsum_inner_mul_inner_le hXY w x
    rw [← inner_tsum_biframe_eq hXY w x, hinner, hw_norm, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hypos.le)] at hbound
    have hlin : ‖x‖ * ‖y‖ ≤ ‖x‖ * (2 * B * ‖x‖) := by linarith
    by_cases hx : x = 0
    · have h0 : y = 0 := by
        simp only [y, hx, inner_zero_right, zero_smul, tsum_zero]
      exact False.elim (hy h0)
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact le_of_mul_le_mul_left hlin hxpos

/-- The biframe operator `S_{X,Y} : H →L[ℂ] H` sending `x ↦ ∑' i, ⟪X i, x⟫_ℂ • Y i` whenever
`(X, Y)` satisfies an upper biframe bound `IsUpperBiframeWith X Y B`, and defaulting to `0`
otherwise. -/
def biframeCLM (X Y : ι → H) : H →L[ℂ] H := by
  classical
  exact if h : ∃ B : ℝ, IsUpperBiframeWith X Y B then
    let B : ℝ := Classical.choose h
    have hB : IsUpperBiframeWith X Y B := Classical.choose_spec h
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' i, ⟪X i, x⟫_ℂ • Y i
        map_add' := fun x₁ x₂ ↦ by
          have hs₁ := hB.summable_smul x₁
          have hs₂ := hB.summable_smul x₂
          have hadd : (fun i ↦ ⟪X i, x₁ + x₂⟫_ℂ • Y i) =
              fun i ↦ ⟪X i, x₁⟫_ℂ • Y i + ⟪X i, x₂⟫_ℂ • Y i := by
            ext i; rw [inner_add_right, add_smul]
          rw [hadd, hs₁.tsum_add hs₂]
        map_smul' := fun c x ↦ by
          have hs := hB.summable_smul x
          have hsmul : (fun i ↦ ⟪X i, c • x⟫_ℂ • Y i) =
              fun i ↦ c • (⟪X i, x⟫_ℂ • Y i) := by
            ext i; rw [inner_smul_right, smul_smul]
          rw [hsmul, RingHom.id_apply, hs.tsum_const_smul c] }
      (2 * B) (fun x ↦ norm_tsum_biframe_le hB x)
  else 0

theorem biframeCLM_def (X Y : ι → H) :
    biframeCLM X Y =
      let : Decidable (∃ B : ℝ, IsUpperBiframeWith X Y B) := Classical.propDecidable _
      if h : ∃ B : ℝ, IsUpperBiframeWith X Y B then
        let B : ℝ := Classical.choose h
        have hB : IsUpperBiframeWith X Y B := Classical.choose_spec h
        LinearMap.mkContinuous
          { toFun := fun x ↦ ∑' i, ⟪X i, x⟫_ℂ • Y i
            map_add' := fun x₁ x₂ ↦ by
              have hs₁ := hB.summable_smul x₁
              have hs₂ := hB.summable_smul x₂
              have hadd : (fun i ↦ ⟪X i, x₁ + x₂⟫_ℂ • Y i) =
                  fun i ↦ ⟪X i, x₁⟫_ℂ • Y i + ⟪X i, x₂⟫_ℂ • Y i := by
                ext i; rw [inner_add_right, add_smul]
              rw [hadd, hs₁.tsum_add hs₂]
            map_smul' := fun c x ↦ by
              have hs := hB.summable_smul x
              have hsmul : (fun i ↦ ⟪X i, c • x⟫_ℂ • Y i) =
                  fun i ↦ c • (⟪X i, x⟫_ℂ • Y i) := by
                ext i; rw [inner_smul_right, smul_smul]
              rw [hsmul, RingHom.id_apply, hs.tsum_const_smul c] }
          (2 * B) (fun x ↦ norm_tsum_biframe_le hB x)
      else 0 := by
  classical
  rfl

/-- Evaluation of `biframeCLM X Y x` as the unconditional sum `∑' i, ⟪X i, x⟫_ℂ • Y i` under an
upper biframe bound. -/
theorem biframeCLM_apply_eq_tsum {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (x : H) :
    biframeCLM X Y x = ∑' i, ⟪X i, x⟫_ℂ • Y i := by
  classical
  have hex : ∃ B' : ℝ, IsUpperBiframeWith X Y B' := ⟨B, hXY⟩
  rw [biframeCLM_def]
  simp only [hex, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- When `(X, Y)` admits no upper biframe bound, `biframeCLM X Y` defaults to `0`. -/
theorem biframeCLM_of_not_upper {X Y : ι → H}
    (h : ¬ ∃ B : ℝ, IsUpperBiframeWith X Y B) :
    biframeCLM X Y = 0 := by
  classical
  rw [biframeCLM_def]
  simp only [h, ↓reduceDIte]

/-- Polarization form of the biframe operator:
`⟪w, biframeCLM X Y x⟫_ℂ = ∑' i, ⟪X i, x⟫_ℂ * ⟪w, Y i⟫_ℂ`. -/
theorem inner_biframeCLM_right_gen {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (w x : H) :
    ⟪w, biframeCLM X Y x⟫_ℂ = ∑' i, ⟪X i, x⟫_ℂ * ⟪w, Y i⟫_ℂ := by
  rw [biframeCLM_apply_eq_tsum hXY, inner_tsum_biframe_eq hXY w x]

/-- Quadratic form of the biframe operator:
`⟪x, biframeCLM X Y x⟫_ℂ = ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ`. -/
theorem inner_biframeCLM_right {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (x : H) :
    ⟪x, biframeCLM X Y x⟫_ℂ = ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ :=
  inner_biframeCLM_right_gen hXY x x

/-- Quadratic form of the biframe operator in the left slot:
`⟪biframeCLM X Y x, x⟫_ℂ = ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ`. -/
theorem inner_biframeCLM_left {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (x : H) :
    ⟪biframeCLM X Y x, x⟫_ℂ = ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ := by
  rw [← inner_conj_symm (biframeCLM X Y x) x, inner_biframeCLM_right hXY x]
  have h0 : (0 : ℂ) ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ := (hXY.2 x).2.1
  exact Complex.conj_eq_iff_im.mpr (Complex.le_def.mp h0).2.symm

/-- The biframe operator `biframeCLM X Y` is positive in `H →L[ℂ] H`. -/
@[simp]
theorem isPositive_biframeCLM (X Y : ι → H) : (biframeCLM X Y).IsPositive := by
  by_cases hex : ∃ B : ℝ, IsUpperBiframeWith X Y B
  · obtain ⟨B, hXY⟩ := hex
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have h0 : (0 : ℂ) ≤ ⟪biframeCLM X Y x, x⟫_ℂ := by
      rw [inner_biframeCLM_left hXY x]
      exact (hXY.2 x).2.1
    obtain ⟨hre, him⟩ := Complex.le_def.mp h0
    refine ⟨?_, hre⟩
    have him0 : (⟪biframeCLM X Y x, x⟫_ℂ).im = 0 := by
      simpa only [Complex.zero_im] using him.symm
    exact Complex.ext rfl (by rw [Complex.ofReal_im, him0])
  · rw [biframeCLM_of_not_upper hex]
    exact ContinuousLinearMap.isPositive_zero

/-- The biframe operator `biframeCLM X Y` is nonnegative in the Loewner order. -/
@[simp]
theorem biframeCLM_nonneg (X Y : ι → H) : 0 ≤ biframeCLM X Y :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_biframeCLM X Y)

/-- The biframe operator `biframeCLM X Y` is self-adjoint on `H`. -/
@[simp]
theorem isSelfAdjoint_biframeCLM (X Y : ι → H) : IsSelfAdjoint (biframeCLM X Y) :=
  (isPositive_biframeCLM X Y).isSelfAdjoint

/-- The adjoint of `biframeCLM X Y` equals `biframeCLM X Y`. -/
@[simp, grind =]
theorem adjoint_biframeCLM (X Y : ι → H) : (biframeCLM X Y).adjoint = biframeCLM X Y :=
  (isSelfAdjoint_biframeCLM X Y).adjoint_eq

/-- The biframe operator satisfies `‖biframeCLM X Y‖ ≤ B` whenever `IsUpperBiframeWith X Y B`. -/
theorem opNorm_biframeCLM_le {X Y : ι → H} {B : ℝ} (hXY : IsUpperBiframeWith X Y B) :
    ‖biframeCLM X Y‖ ≤ B := by
  refine (isSelfAdjoint_biframeCLM X Y).opNorm_le_of_bounds (a := 0) (b := B) le_rfl hXY.1 ?_ ?_
  · rw [zero_smul]
    exact biframeCLM_nonneg X Y
  · rw [ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn (isSelfAdjoint_biframeCLM X Y),
      ContinuousLinearMap.upperFormBoundOn_iff]
    intro x _
    have hle := (hXY.2 x).2.2
    rw [← inner_biframeCLM_left hXY x] at hle
    exact (Complex.le_def.mp hle).1

omit [CompleteSpace H] in
private lemma tsum_conj_biframe_eq {u v : ι → H} {x : H}
    (hs : Summable (fun i ↦ ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ))
    (h0 : (0 : ℂ) ≤ ∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ) :
    Summable (fun i ↦ ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ) ∧
      (∑' i, ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ) = ∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ := by
  have hconj : (fun i ↦ ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ) =
      fun i ↦ (starRingEnd ℂ) (⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ) := by
    ext i
    rw [map_mul, mul_comm, inner_conj_symm, inner_conj_symm]
  have hsum : Summable (fun i ↦ ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ) := by
    rw [hconj]
    exact summable_star_iff.mpr hs
  have htsum : ∑' i, ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ = ∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ := by
    rw [hconj]
    calc ∑' i, (starRingEnd ℂ) (⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ)
        = (starRingEnd ℂ) (∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ) := tsum_star.symm
      _ = ∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ :=
          Complex.conj_eq_iff_im.mpr (Complex.le_def.mp h0).2.symm
  exact ⟨hsum, htsum⟩

/-- Symmetry of the biframe operator: `biframeCLM Y X = biframeCLM X Y`. -/
theorem biframeCLM_comm (X Y : ι → H) : biframeCLM Y X = biframeCLM X Y := by
  by_cases hex : ∃ B : ℝ, IsUpperBiframeWith X Y B
  · obtain ⟨B, hXY⟩ := hex
    have hYX : IsUpperBiframeWith Y X B := by
      refine ⟨hXY.1, fun x ↦ ?_⟩
      obtain ⟨hsum, htsum⟩ := tsum_conj_biframe_eq (hXY.2 x).1 (hXY.2 x).2.1
      rw [htsum]
      exact ⟨hsum, (hXY.2 x).2.1, (hXY.2 x).2.2⟩
    refine ContinuousLinearMap.eq_of_diagonal _ _ fun x ↦ ?_
    rw [inner_biframeCLM_right hYX x, inner_biframeCLM_right hXY x]
    exact (tsum_conj_biframe_eq (hXY.2 x).1 (hXY.2 x).2.1).2
  · have hex' : ¬ ∃ B : ℝ, IsUpperBiframeWith Y X B := by
      rintro ⟨B, hYX⟩
      refine hex ⟨B, hYX.1, fun x ↦ ?_⟩
      obtain ⟨hsum, htsum⟩ := tsum_conj_biframe_eq (hYX.2 x).1 (hYX.2 x).2.1
      rw [htsum]
      exact ⟨hsum, (hYX.2 x).2.1, (hYX.2 x).2.2⟩
    rw [biframeCLM_of_not_upper hex', biframeCLM_of_not_upper hex]

end BiframeOperator

end Papers.arxiv_2402_08997

end
