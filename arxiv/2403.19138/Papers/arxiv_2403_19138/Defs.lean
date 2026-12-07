module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nozomi Nakatsuyama, Masatomo Takahashi, "Bertrand types of regular curves and Bertrand framed
curves in the Euclidean 3-space", arXiv:2403.19138 (v2), https://arxiv.org/abs/2403.19138v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.DifferentialGeometry.FramedCurve.SphericalLegendre

/-!
# Core Definitions for Bertrand Types of Regular and Framed Curves

Core definitions for Nakatsuyama and Takahashi, *Bertrand types of regular curves and Bertrand
framed curves in the Euclidean 3-space* (`arXiv:2403.19138v2`), formalized on canonical Euclidean
3-space (`EuclideanSpace ℝ (Fin 3)`), interval Frenet–Serret, and framed-curve carriers under
standard Lean axioms:

- **Section 2.2**:
  `AreBertrandMatesOn`, `IsBertrandCurveOn`, `AreMannheimMatesOn`, `IsMannheimCurveOn`.
- **Section 2.3**: `IsFramedBaseCurveOn`.
- **Section 2.4**:
  `AreFramedBertrandMatesOn`, `IsFramedBertrandCurveOn`, `AreFramedMannheimMatesOn`,
  `IsFramedMannheimCurveOn`.
- **Section 3**:
  `FrenetAxis`, `frenetAxisVec`, `AreRegularBertrandTypeMatesOn`, `IsRegularBertrandTypeOn`.
- **Section 4**:
  `FramedAxis`, `framedAxisVec`, `AreFramedBertrandTypeMatesOn`, `IsFramedBertrandTypeOn`.

## Main declarations

- `Papers.arxiv_2403_19138.AreBertrandMatesOn`, `Papers.arxiv_2403_19138.IsBertrandCurveOn`,
  `Papers.arxiv_2403_19138.AreMannheimMatesOn`, `Papers.arxiv_2403_19138.IsMannheimCurveOn`
- `Papers.arxiv_2403_19138.IsFramedBaseCurveOn`,
  `Papers.arxiv_2403_19138.AreFramedBertrandMatesOn`,
  `Papers.arxiv_2403_19138.IsFramedBertrandCurveOn`,
  `Papers.arxiv_2403_19138.AreFramedMannheimMatesOn`,
  `Papers.arxiv_2403_19138.IsFramedMannheimCurveOn`
- `Papers.arxiv_2403_19138.FrenetAxis`, `Papers.arxiv_2403_19138.frenetAxisVec`,
  `Papers.arxiv_2403_19138.AreRegularBertrandTypeMatesOn`,
  `Papers.arxiv_2403_19138.IsRegularBertrandTypeOn`
- `Papers.arxiv_2403_19138.FramedAxis`, `Papers.arxiv_2403_19138.framedAxisVec`,
  `Papers.arxiv_2403_19138.AreFramedBertrandTypeMatesOn`,
  `Papers.arxiv_2403_19138.IsFramedBertrandTypeOn`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.19138v2`):
- `\label{regular-Bertrand}`: `AreBertrandMatesOn`, `IsBertrandCurveOn`
- `\label{regular-Mannheim}`: `AreMannheimMatesOn`, `IsMannheimCurveOn`
- `\label{framed.curve}`: `InnerProductGeometry.IsFramedCurveOn`, `IsFramedBaseCurveOn`
- `\label{Bertrand.framed}`: `AreFramedBertrandMatesOn`, `IsFramedBertrandCurveOn`
- `\label{Mannheim.framed}`: `AreFramedMannheimMatesOn`, `IsFramedMannheimCurveOn`
- `\label{Bertrand-type-regular}`: `FrenetAxis`, `frenetAxisVec`, `AreRegularBertrandTypeMatesOn`,
  `IsRegularBertrandTypeOn`
- `\label{Bertrand-type-framed}`: `FramedAxis`, `framedAxisVec`, `AreFramedBertrandTypeMatesOn`,
  `IsFramedBertrandTypeOn`

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_19138

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Classical Bertrand and Mannheim Non-Degenerate Curves (Section 2.2) -/

/-- Two space curves `γ, γbar : ℝ → ℝ³` are **Bertrand mates on `I`** if both are non-degenerate
on `I` and there exists a smooth function `lam : ℝ → ℝ` on `I` such that
`γbar t = γ t + lam t • principalNormalWithin γ I t` and
`principalNormalWithin γ I t = ±principalNormalWithin γbar I t` for all `t ∈ I`. -/
@[expose] def AreBertrandMatesOn (I : Set ℝ) (γ γbar : ℝ → ℝ³) : Prop :=
  IsNonDegenerateCurveOn I γ ∧ IsNonDegenerateCurveOn I γbar ∧
    ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
      (∀ t ∈ I, γbar t = γ t + lam t • principalNormalWithin γ I t) ∧
      (∀ t ∈ I, principalNormalWithin γ I t = principalNormalWithin γbar I t ∨
        principalNormalWithin γ I t = -principalNormalWithin γbar I t)

lemma areBertrandMatesOn_def (I : Set ℝ) (γ γbar : ℝ → ℝ³) :
    AreBertrandMatesOn I γ γbar ↔
      IsNonDegenerateCurveOn I γ ∧ IsNonDegenerateCurveOn I γbar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
          (∀ t ∈ I, γbar t = γ t + lam t • principalNormalWithin γ I t) ∧
          (∀ t ∈ I, principalNormalWithin γ I t = principalNormalWithin γbar I t ∨
            principalNormalWithin γ I t = -principalNormalWithin γbar I t) := Iff.rfl

@[simp, grind =] lemma areBertrandMatesOn_iff {I : Set ℝ} {γ γbar : ℝ → ℝ³} :
    AreBertrandMatesOn I γ γbar ↔
      IsNonDegenerateCurveOn I γ ∧ IsNonDegenerateCurveOn I γbar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
          (∀ t ∈ I, γbar t = γ t + lam t • principalNormalWithin γ I t) ∧
          (∀ t ∈ I, principalNormalWithin γ I t = principalNormalWithin γbar I t ∨
            principalNormalWithin γ I t = -principalNormalWithin γbar I t) := Iff.rfl

/-- A space curve `γ : ℝ → ℝ³` is a **Bertrand curve on `I`** if there exists a non-degenerate
curve `γbar : ℝ → ℝ³` on `I`, differing from `γ` at some point of `I`, such that `γ` and `γbar`
are Bertrand mates on `I`. -/
@[expose] def IsBertrandCurveOn (I : Set ℝ) (γ : ℝ → ℝ³) : Prop :=
  ∃ γbar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧ AreBertrandMatesOn I γ γbar

lemma isBertrandCurveOn_def (I : Set ℝ) (γ : ℝ → ℝ³) :
    IsBertrandCurveOn I γ ↔
      ∃ γbar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧ AreBertrandMatesOn I γ γbar := Iff.rfl

@[simp, grind =] lemma isBertrandCurveOn_iff {I : Set ℝ} {γ : ℝ → ℝ³} :
    IsBertrandCurveOn I γ ↔
      ∃ γbar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧ AreBertrandMatesOn I γ γbar := Iff.rfl

/-- Two space curves `γ, γbar : ℝ → ℝ³` are **Mannheim mates on `I`** if both are non-degenerate
on `I` and there exists a smooth function `lam : ℝ → ℝ` on `I` such that
`γbar t = γ t + lam t • principalNormalWithin γ I t` and
`principalNormalWithin γ I t = ±curveBinormalWithin γbar I t` for all `t ∈ I`. -/
@[expose] def AreMannheimMatesOn (I : Set ℝ) (γ γbar : ℝ → ℝ³) : Prop :=
  IsNonDegenerateCurveOn I γ ∧ IsNonDegenerateCurveOn I γbar ∧
    ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
      (∀ t ∈ I, γbar t = γ t + lam t • principalNormalWithin γ I t) ∧
      (∀ t ∈ I, principalNormalWithin γ I t = curveBinormalWithin γbar I t ∨
        principalNormalWithin γ I t = -curveBinormalWithin γbar I t)

lemma areMannheimMatesOn_def (I : Set ℝ) (γ γbar : ℝ → ℝ³) :
    AreMannheimMatesOn I γ γbar ↔
      IsNonDegenerateCurveOn I γ ∧ IsNonDegenerateCurveOn I γbar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
          (∀ t ∈ I, γbar t = γ t + lam t • principalNormalWithin γ I t) ∧
          (∀ t ∈ I, principalNormalWithin γ I t = curveBinormalWithin γbar I t ∨
            principalNormalWithin γ I t = -curveBinormalWithin γbar I t) := Iff.rfl

@[simp, grind =] lemma areMannheimMatesOn_iff {I : Set ℝ} {γ γbar : ℝ → ℝ³} :
    AreMannheimMatesOn I γ γbar ↔
      IsNonDegenerateCurveOn I γ ∧ IsNonDegenerateCurveOn I γbar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
          (∀ t ∈ I, γbar t = γ t + lam t • principalNormalWithin γ I t) ∧
          (∀ t ∈ I, principalNormalWithin γ I t = curveBinormalWithin γbar I t ∨
            principalNormalWithin γ I t = -curveBinormalWithin γbar I t) := Iff.rfl

/-- A space curve `γ : ℝ → ℝ³` is a **Mannheim curve on `I`** if there exists a non-degenerate
curve `γbar : ℝ → ℝ³` on `I`, differing from `γ` at some point of `I`, such that `γ` and `γbar`
are Mannheim mates on `I`. -/
@[expose] def IsMannheimCurveOn (I : Set ℝ) (γ : ℝ → ℝ³) : Prop :=
  ∃ γbar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧ AreMannheimMatesOn I γ γbar

lemma isMannheimCurveOn_def (I : Set ℝ) (γ : ℝ → ℝ³) :
    IsMannheimCurveOn I γ ↔
      ∃ γbar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧ AreMannheimMatesOn I γ γbar := Iff.rfl

@[simp, grind =] lemma isMannheimCurveOn_iff {I : Set ℝ} {γ : ℝ → ℝ³} :
    IsMannheimCurveOn I γ ↔
      ∃ γbar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧ AreMannheimMatesOn I γ γbar := Iff.rfl

/-! ### 2. Framed Base Curves and Framed Bertrand / Mannheim Curves (Sections 2.3–2.4) -/

/-- A map `γ : ℝ → ℝ³` is a **framed base curve on `I`** if there exist normal fields
`ν₁, ν₂ : ℝ → ℝ³` such that `(γ, ν₁, ν₂)` is a framed curve on `I`. -/
@[expose] def IsFramedBaseCurveOn (I : Set ℝ) (γ : ℝ → ℝ³) : Prop :=
  ∃ ν₁ ν₂ : ℝ → ℝ³, IsFramedCurveOn I γ ν₁ ν₂

lemma isFramedBaseCurveOn_def (I : Set ℝ) (γ : ℝ → ℝ³) :
    IsFramedBaseCurveOn I γ ↔ ∃ ν₁ ν₂ : ℝ → ℝ³, IsFramedCurveOn I γ ν₁ ν₂ := Iff.rfl

@[simp, grind =] lemma isFramedBaseCurveOn_iff {I : Set ℝ} {γ : ℝ → ℝ³} :
    IsFramedBaseCurveOn I γ ↔ ∃ ν₁ ν₂ : ℝ → ℝ³, IsFramedCurveOn I γ ν₁ ν₂ := Iff.rfl

/-- Two framed curves `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)` on `I` are **Bertrand mates**
(or `(ν₁, ν₁bar)`-mates) if there exists a smooth function `lam : ℝ → ℝ` on `I` such that
`γbar t = γ t + lam t • ν₁ t` and `ν₁ t = ν₁bar t` for all `t ∈ I`. -/
@[expose] def AreFramedBertrandMatesOn (I : Set ℝ) (γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³) : Prop :=
  IsFramedCurveOn I γ ν₁ ν₂ ∧ IsFramedCurveOn I γbar ν₁bar ν₂bar ∧
    ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
      (∀ t ∈ I, γbar t = γ t + lam t • ν₁ t) ∧
      (∀ t ∈ I, ν₁ t = ν₁bar t)

lemma areFramedBertrandMatesOn_def (I : Set ℝ) (γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³) :
    AreFramedBertrandMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar ↔
      IsFramedCurveOn I γ ν₁ ν₂ ∧ IsFramedCurveOn I γbar ν₁bar ν₂bar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
          (∀ t ∈ I, γbar t = γ t + lam t • ν₁ t) ∧
          (∀ t ∈ I, ν₁ t = ν₁bar t) := Iff.rfl

@[simp, grind =] lemma areFramedBertrandMatesOn_iff {I : Set ℝ}
    {γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³} :
    AreFramedBertrandMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar ↔
      IsFramedCurveOn I γ ν₁ ν₂ ∧ IsFramedCurveOn I γbar ν₁bar ν₂bar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
          (∀ t ∈ I, γbar t = γ t + lam t • ν₁ t) ∧
          (∀ t ∈ I, ν₁ t = ν₁bar t) := Iff.rfl

/-- A framed curve `(γ, ν₁, ν₂)` on `I` is a **Bertrand framed curve** (in the classical sense
of Section 2.4) if there exists a framed curve `(γbar, ν₁bar, ν₂bar)` on `I` with distinct base
curve (`∃ t ∈ I, γbar t ≠ γ t`) such that `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)` are Bertrand
mates on `I`. -/
@[expose] def IsFramedBertrandCurveOn (I : Set ℝ) (γ ν₁ ν₂ : ℝ → ℝ³) : Prop :=
  ∃ γbar ν₁bar ν₂bar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧
    AreFramedBertrandMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar

lemma isFramedBertrandCurveOn_def (I : Set ℝ) (γ ν₁ ν₂ : ℝ → ℝ³) :
    IsFramedBertrandCurveOn I γ ν₁ ν₂ ↔
      ∃ γbar ν₁bar ν₂bar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧
        AreFramedBertrandMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar := Iff.rfl

@[simp, grind =] lemma isFramedBertrandCurveOn_iff {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³} :
    IsFramedBertrandCurveOn I γ ν₁ ν₂ ↔
      ∃ γbar ν₁bar ν₂bar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧
        AreFramedBertrandMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar := Iff.rfl

/-- Two framed curves `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)` on `I` are **Mannheim mates**
(or `(ν₁, ν₂bar)`-mates) if there exists a smooth function `lam : ℝ → ℝ` on `I` such that
`γbar t = γ t + lam t • ν₁ t` and `ν₁ t = ν₂bar t` for all `t ∈ I`. -/
@[expose] def AreFramedMannheimMatesOn (I : Set ℝ) (γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³) : Prop :=
  IsFramedCurveOn I γ ν₁ ν₂ ∧ IsFramedCurveOn I γbar ν₁bar ν₂bar ∧
    ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
      (∀ t ∈ I, γbar t = γ t + lam t • ν₁ t) ∧
      (∀ t ∈ I, ν₁ t = ν₂bar t)

lemma areFramedMannheimMatesOn_def (I : Set ℝ) (γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³) :
    AreFramedMannheimMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar ↔
      IsFramedCurveOn I γ ν₁ ν₂ ∧ IsFramedCurveOn I γbar ν₁bar ν₂bar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
          (∀ t ∈ I, γbar t = γ t + lam t • ν₁ t) ∧
          (∀ t ∈ I, ν₁ t = ν₂bar t) := Iff.rfl

@[simp, grind =] lemma areFramedMannheimMatesOn_iff {I : Set ℝ}
    {γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³} :
    AreFramedMannheimMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar ↔
      IsFramedCurveOn I γ ν₁ ν₂ ∧ IsFramedCurveOn I γbar ν₁bar ν₂bar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
          (∀ t ∈ I, γbar t = γ t + lam t • ν₁ t) ∧
          (∀ t ∈ I, ν₁ t = ν₂bar t) := Iff.rfl

/-- A framed curve `(γ, ν₁, ν₂)` on `I` is a **Mannheim framed curve** (in the classical sense
of Section 2.4) if there exists a framed curve `(γbar, ν₁bar, ν₂bar)` on `I` with distinct base
curve (`∃ t ∈ I, γbar t ≠ γ t`) such that `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)` are Mannheim
mates on `I`. -/
@[expose] def IsFramedMannheimCurveOn (I : Set ℝ) (γ ν₁ ν₂ : ℝ → ℝ³) : Prop :=
  ∃ γbar ν₁bar ν₂bar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧
    AreFramedMannheimMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar

lemma isFramedMannheimCurveOn_def (I : Set ℝ) (γ ν₁ ν₂ : ℝ → ℝ³) :
    IsFramedMannheimCurveOn I γ ν₁ ν₂ ↔
      ∃ γbar ν₁bar ν₂bar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧
        AreFramedMannheimMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar := Iff.rfl

@[simp, grind =] lemma isFramedMannheimCurveOn_iff {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³} :
    IsFramedMannheimCurveOn I γ ν₁ ν₂ ↔
      ∃ γbar ν₁bar ν₂bar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧
        AreFramedMannheimMatesOn I γ ν₁ ν₂ γbar ν₁bar ν₂bar := Iff.rfl

/-! ### 3. Regular Bertrand-Type Curves (Section 3) -/

/-- Selector for the three Frenet frame axes (`t`, `n`, `b`) of a non-degenerate space curve. -/
inductive FrenetAxis
  /-- Unit tangent vector `t`. -/
  | tangent
  /-- Principal normal vector `n`. -/
  | principalNormal
  /-- Binormal vector `b`. -/
  | binormal
  deriving DecidableEq

/-- The Frenet frame vector of `γ` on `I` at `t` corresponding to `a : FrenetAxis`. -/
@[expose] def frenetAxisVec (a : FrenetAxis) (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) : ℝ³ :=
  match a with
  | .tangent => curveTangentWithin γ I t
  | .principalNormal => principalNormalWithin γ I t
  | .binormal => curveBinormalWithin γ I t

lemma frenetAxisVec_def (a : FrenetAxis) (γ : ℝ → ℝ³) (I : Set ℝ) :
    frenetAxisVec a γ I = fun t ↦ match a with
      | .tangent => curveTangentWithin γ I t
      | .principalNormal => principalNormalWithin γ I t
      | .binormal => curveBinormalWithin γ I t := rfl

@[simp, grind =] lemma frenetAxisVec_tangent (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    frenetAxisVec .tangent γ I t = curveTangentWithin γ I t := rfl

@[simp, grind =] lemma frenetAxisVec_principalNormal (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    frenetAxisVec .principalNormal γ I t = principalNormalWithin γ I t := rfl

@[simp, grind =] lemma frenetAxisVec_binormal (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    frenetAxisVec .binormal γ I t = curveBinormalWithin γ I t := rfl

/-- On a non-degenerate curve on `I`, every `frenetAxisVec` vector at `t ∈ I` has norm `1`. -/
theorem norm_frenetAxisVec (a : FrenetAxis) {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {t : ℝ} (ht : t ∈ I) : ‖frenetAxisVec a γ I t‖ = 1 := by
  have hf := isRightHandedFrame3_frenetWithin hγ ht
  cases a <;> [exact hf.norm_t; exact hf.norm_n; exact hf.norm_b]

/-- On a non-degenerate curve on `I`, every `frenetAxisVec` map is `ContDiffOn ℝ ∞` on `I`. -/
theorem contDiffOn_frenetAxisVec (a : FrenetAxis) {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) : ContDiffOn ℝ ∞ (frenetAxisVec a γ I) I := by
  cases a <;> [exact contDiffOn_curveTangentWithin hI hγ;
    exact contDiffOn_principalNormalWithin hI hγ; exact contDiffOn_curveBinormalWithin hI hγ]

/-- Two non-degenerate curves `γ` and `γbar` are **`(v, w)`-mates on `I`** if `γbar = γ + λ • v_γ`
for smooth densely nonzero `λ` on `I` and `v_γ = ± w_{γbar}` on `I`. -/
@[expose] def AreRegularBertrandTypeMatesOn (I : Set ℝ) (v w : FrenetAxis)
    (γ γbar : ℝ → ℝ³) : Prop :=
  IsNonDegenerateCurveOn I γ ∧ IsNonDegenerateCurveOn I γbar ∧
    ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
      (∀ t ∈ I, γbar t = γ t + lam t • frenetAxisVec v γ I t) ∧
      (∀ t ∈ I, frenetAxisVec v γ I t = frenetAxisVec w γbar I t ∨
        frenetAxisVec v γ I t = -frenetAxisVec w γbar I t)

lemma areRegularBertrandTypeMatesOn_def (I : Set ℝ) (v w : FrenetAxis) (γ γbar : ℝ → ℝ³) :
    AreRegularBertrandTypeMatesOn I v w γ γbar ↔
      IsNonDegenerateCurveOn I γ ∧ IsNonDegenerateCurveOn I γbar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
          (∀ t ∈ I, γbar t = γ t + lam t • frenetAxisVec v γ I t) ∧
          (∀ t ∈ I, frenetAxisVec v γ I t = frenetAxisVec w γbar I t ∨
            frenetAxisVec v γ I t = -frenetAxisVec w γbar I t) := Iff.rfl

@[simp, grind =]
lemma areRegularBertrandTypeMatesOn_iff {I : Set ℝ} {v w : FrenetAxis} {γ γbar : ℝ → ℝ³} :
    AreRegularBertrandTypeMatesOn I v w γ γbar ↔
      IsNonDegenerateCurveOn I γ ∧ IsNonDegenerateCurveOn I γbar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
          (∀ t ∈ I, γbar t = γ t + lam t • frenetAxisVec v γ I t) ∧
          (∀ t ∈ I, frenetAxisVec v γ I t = frenetAxisVec w γbar I t ∨
            frenetAxisVec v γ I t = -frenetAxisVec w γbar I t) := Iff.rfl

/-- On any nonempty set `I`, regular `(v, w)`-mates have distinct base curves
(`∃ t ∈ I, γbar t ≠ γ t`). -/
theorem AreRegularBertrandTypeMatesOn.exists_base_ne {I : Set ℝ} {v w : FrenetAxis}
    {γ γbar : ℝ → ℝ³} (hI : I.Nonempty)
    (hm : AreRegularBertrandTypeMatesOn I v w γ γbar) :
    ∃ t ∈ I, γbar t ≠ γ t := by
  rw [areRegularBertrandTypeMatesOn_iff] at hm
  obtain ⟨hγ, _, lam, _, hdnz, hγbar_eq, _⟩ := hm
  obtain ⟨t₀, ht₀⟩ := hI
  have hne_empty : {t ∈ I | lam t ≠ 0}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem := hdnz ht₀
    rw [hemp, closure_empty] at hmem
    exact hmem
  obtain ⟨t, ht, hlam⟩ := hne_empty
  refine ⟨t, ht, fun heq ↦ ?_⟩
  have h0 : lam t • frenetAxisVec v γ I t = 0 := by
    have hsub := congrArg (fun u ↦ u - γ t) (hγbar_eq t ht)
    simpa [heq] using hsub.symm
  rcases smul_eq_zero.mp h0 with h | hv
  · exact hlam h
  · have hn := norm_frenetAxisVec v hγ ht
    rw [hv, norm_zero] at hn; norm_num at hn

/-- A curve `γ` is a **`(v, w)`-Bertrand type curve on `I`** if there exists a distinct
non-degenerate mate `γbar` on `I`. -/
@[expose] def IsRegularBertrandTypeOn (I : Set ℝ) (v w : FrenetAxis) (γ : ℝ → ℝ³) : Prop :=
  ∃ γbar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧ AreRegularBertrandTypeMatesOn I v w γ γbar

lemma isRegularBertrandTypeOn_def (I : Set ℝ) (v w : FrenetAxis) (γ : ℝ → ℝ³) :
    IsRegularBertrandTypeOn I v w γ ↔
      ∃ γbar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧
        AreRegularBertrandTypeMatesOn I v w γ γbar := Iff.rfl

@[simp, grind =]
lemma isRegularBertrandTypeOn_iff {I : Set ℝ} {v w : FrenetAxis} {γ : ℝ → ℝ³} :
    IsRegularBertrandTypeOn I v w γ ↔
      ∃ γbar : ℝ → ℝ³, (∃ t ∈ I, γbar t ≠ γ t) ∧
        AreRegularBertrandTypeMatesOn I v w γ γbar := Iff.rfl

/-! ### 4. Bertrand Framed Curves (Section 4) -/

/-- Selector for the three moving-frame axes (`ν₁`, `ν₂`, `μ = ν₁ × ν₂`) of a framed curve. -/
inductive FramedAxis
  /-- First normal frame vector `ν₁`. -/
  | nu1
  /-- Second normal frame vector `ν₂`. -/
  | nu2
  /-- Generalized tangent frame vector `μ = ν₁ × ν₂`. -/
  | mu
  deriving DecidableEq

/-- The moving-frame vector of `(ν₁, ν₂)` at `t` corresponding to `a : FramedAxis`. -/
@[expose] def framedAxisVec (a : FramedAxis) (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  match a with
  | .nu1 => ν₁ t
  | .nu2 => ν₂ t
  | .mu => framedMu ν₁ ν₂ t

lemma framedAxisVec_def (a : FramedAxis) (ν₁ ν₂ : ℝ → ℝ³) :
    framedAxisVec a ν₁ ν₂ = fun t ↦ match a with
      | .nu1 => ν₁ t
      | .nu2 => ν₂ t
      | .mu => framedMu ν₁ ν₂ t := rfl

@[simp, grind =] lemma framedAxisVec_nu1 (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) :
    framedAxisVec .nu1 ν₁ ν₂ t = ν₁ t := rfl

@[simp, grind =] lemma framedAxisVec_nu2 (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) :
    framedAxisVec .nu2 ν₁ ν₂ t = ν₂ t := rfl

@[simp, grind =] lemma framedAxisVec_mu (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) :
    framedAxisVec .mu ν₁ ν₂ t = framedMu ν₁ ν₂ t := rfl

/-- On a framed curve `(γ, ν₁, ν₂)` on `I`, every `framedAxisVec` vector at `t ∈ I` has norm `1`. -/
theorem norm_framedAxisVec (a : FramedAxis) {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³}
    (hγ : IsFramedCurveOn I γ ν₁ ν₂) {t : ℝ} (ht : t ∈ I) :
    ‖framedAxisVec a ν₁ ν₂ t‖ = 1 := by
  have hf := isRightHandedFrame3_framed hγ ht
  cases a <;> [exact hf.norm_t; exact hf.norm_n; exact hf.norm_b]

/-- On a framed curve `(γ, ν₁, ν₂)` on `I`, every `framedAxisVec` map is `C^∞` on `I`. -/
theorem contDiffOn_framedAxisVec (a : FramedAxis) {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³}
    (hγ : IsFramedCurveOn I γ ν₁ ν₂) :
    ContDiffOn ℝ ∞ (framedAxisVec a ν₁ ν₂) I := by
  cases a <;> [exact hγ.contDiffOn_nu1; exact hγ.contDiffOn_nu2; exact contDiffOn_framedMu hγ]

/-- Two framed curves `(γ, ν₁, ν₂)` and `(γbar, ν₁bar, ν₂bar)` on `I` are **`(v, w)`-mates** if
there exists a smooth function `lam : ℝ → ℝ` densely nonzero on `I` such that
`γbar t = γ t + lam t • v(t)` and `v(t) = wbar(t)` for all `t ∈ I`. -/
@[expose] def AreFramedBertrandTypeMatesOn (I : Set ℝ) (v w : FramedAxis)
    (γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³) : Prop :=
  IsFramedCurveOn I γ ν₁ ν₂ ∧ IsFramedCurveOn I γbar ν₁bar ν₂bar ∧
    ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
      (∀ t ∈ I, γbar t = γ t + lam t • framedAxisVec v ν₁ ν₂ t) ∧
      (∀ t ∈ I, framedAxisVec v ν₁ ν₂ t = framedAxisVec w ν₁bar ν₂bar t)

lemma areFramedBertrandTypeMatesOn_def (I : Set ℝ) (v w : FramedAxis)
    (γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³) :
    AreFramedBertrandTypeMatesOn I v w γ ν₁ ν₂ γbar ν₁bar ν₂bar ↔
      IsFramedCurveOn I γ ν₁ ν₂ ∧ IsFramedCurveOn I γbar ν₁bar ν₂bar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
          (∀ t ∈ I, γbar t = γ t + lam t • framedAxisVec v ν₁ ν₂ t) ∧
          (∀ t ∈ I, framedAxisVec v ν₁ ν₂ t = framedAxisVec w ν₁bar ν₂bar t) := Iff.rfl

@[simp, grind =] lemma areFramedBertrandTypeMatesOn_iff {I : Set ℝ} {v w : FramedAxis}
    {γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³} :
    AreFramedBertrandTypeMatesOn I v w γ ν₁ ν₂ γbar ν₁bar ν₂bar ↔
      IsFramedCurveOn I γ ν₁ ν₂ ∧ IsFramedCurveOn I γbar ν₁bar ν₂bar ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
          (∀ t ∈ I, γbar t = γ t + lam t • framedAxisVec v ν₁ ν₂ t) ∧
          (∀ t ∈ I, framedAxisVec v ν₁ ν₂ t = framedAxisVec w ν₁bar ν₂bar t) := Iff.rfl

/-- On any nonempty set `I`, `(v, w)`-mates have distinct base curves (`∃ t ∈ I, γbar t ≠ γ t`). -/
theorem AreFramedBertrandTypeMatesOn.exists_base_ne {I : Set ℝ} {v w : FramedAxis}
    {γ ν₁ ν₂ γbar ν₁bar ν₂bar : ℝ → ℝ³} (hI : I.Nonempty)
    (hm : AreFramedBertrandTypeMatesOn I v w γ ν₁ ν₂ γbar ν₁bar ν₂bar) :
    ∃ t ∈ I, γbar t ≠ γ t := by
  rw [areFramedBertrandTypeMatesOn_iff] at hm
  obtain ⟨hγ, _, lam, _, hdnz, hγbar_eq, _⟩ := hm
  obtain ⟨t₀, ht₀⟩ := hI
  have hne_empty : {t ∈ I | lam t ≠ 0}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem := hdnz ht₀
    rw [hemp, closure_empty] at hmem
    exact hmem
  obtain ⟨t, ht, hlam⟩ := hne_empty
  refine ⟨t, ht, fun heq ↦ ?_⟩
  have h0 : lam t • framedAxisVec v ν₁ ν₂ t = 0 := by
    have hsub := congrArg (fun u ↦ u - γ t) (hγbar_eq t ht)
    simpa [heq] using hsub.symm
  rcases smul_eq_zero.mp h0 with h | hv
  · exact hlam h
  · have hn := norm_framedAxisVec v hγ ht
    rw [hv, norm_zero] at hn; norm_num at hn

/-- A framed curve `(γ, ν₁, ν₂)` on `I` is a **`(v, w)`-Bertrand framed curve** if there exists a
framed curve `(γbar, ν₁bar, ν₂bar)` on `I` such that they are `(v, w)`-mates on `I`. -/
@[expose] def IsFramedBertrandTypeOn (I : Set ℝ) (v w : FramedAxis) (γ ν₁ ν₂ : ℝ → ℝ³) : Prop :=
  ∃ γbar ν₁bar ν₂bar : ℝ → ℝ³, AreFramedBertrandTypeMatesOn I v w γ ν₁ ν₂ γbar ν₁bar ν₂bar

lemma isFramedBertrandTypeOn_def (I : Set ℝ) (v w : FramedAxis) (γ ν₁ ν₂ : ℝ → ℝ³) :
    IsFramedBertrandTypeOn I v w γ ν₁ ν₂ ↔
      ∃ γbar ν₁bar ν₂bar : ℝ → ℝ³,
        AreFramedBertrandTypeMatesOn I v w γ ν₁ ν₂ γbar ν₁bar ν₂bar := Iff.rfl

@[simp, grind =] lemma isFramedBertrandTypeOn_iff {I : Set ℝ} {v w : FramedAxis}
    {γ ν₁ ν₂ : ℝ → ℝ³} :
    IsFramedBertrandTypeOn I v w γ ν₁ ν₂ ↔
      ∃ γbar ν₁bar ν₂bar : ℝ → ℝ³,
        AreFramedBertrandTypeMatesOn I v w γ ν₁ ν₂ γbar ν₁bar ν₂bar := Iff.rfl

end Papers.arxiv_2403_19138
