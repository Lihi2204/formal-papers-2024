module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Daher, "Caracterisation of Frechet
   differentiability norm for dual complex Banach spaces", arXiv:2403.16213,
   https://arxiv.org/abs/2403.16213v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.SmulyanSmoothness

/-!
# Definitions for Dual Banach Space Differentiability (`arXiv:2403.16213v1`)

Defines the norm differentiability predicates, dual sequential almost-norming condition, and
related terminology from Section 1 of Mohammad Daher, *"Caracterisation of Fréchet differentiability
norm for dual complex Banach spaces"*, `arXiv:2403.16213v1` (`arXiv:2403.16213`), together with
`@[simp]` bridges to the canonical `PaperLib.Analysis.NormedSpace` APIs (`IsFrechetSmoothNorm`,
`IsGateauxSmoothNorm`, `IsSmoothNorm`, and `IsSmulyanSmooth`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16213.IsFrechetDiffBanach`: Fréchet differentiability of the norm on a
  Banach space away from `0`.
* `Papers.arxiv_2403_16213.IsGateauxDiffBanach`: Gâteaux differentiability of the norm on a
  Banach space away from `0`.
* `Papers.arxiv_2403_16213.IsSmoothBanach`: uniqueness of the unit-norm supporting functional
  for every nonzero vector.
* `Papers.arxiv_2403_16213.IsPointwiseStronglySmooth`: strong exposure by unit vectors with
  real-valued pairings, matching Daher's pointwise smoothness definition.
* `Papers.arxiv_2403_16213.DualSeqAlmostNorming`: the dual almost-norming sequence condition
  `(2)` on unit-sphere sequences.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2403.16213v1`, submitted
  2024-03-24).
- `\label{tz}` (`main.tex` lines 132–138): `IsFrechetDiffBanach`,
  `isFrechetDiffBanach_def`, `isFrechetDiffBanach_iff_isFrechetSmoothNorm`.
- Unlabelled Gâteaux definition (`main.tex` lines 140–146): `IsGateauxDiffBanach`,
  `isGateauxDiffBanach_def`, `isGateauxDiffBanach_iff_isGateauxSmoothNorm`,
  `isGateauxDiffBanach_iff_isSmoothNorm`.
- `\label{Sm copy(1)}` (`main.tex` lines 148–153): `IsSmoothBanach`, `isSmoothBanach_def`,
  `isSmoothBanach_iff_isSmoothNorm`.
- `\label{UL}` (`main.tex` lines 155–161): `IsPointwiseStronglySmooth`,
  `isPointwiseStronglySmooth_def`, `isPointwiseStronglySmooth_iff_isSmulyanSmooth`,
  `isPointwiseStronglySmooth_iff_re`, `isPointwiseStronglySmooth_iff_isFrechetSmoothNorm`.
- Condition `(2)` (`main.tex` lines 171–175, 324–328): `DualSeqAlmostNorming`,
  `dualSeqAlmostNorming_def`, `dualSeqAlmostNorming_iff_isSmulyanSmooth_strongDual`.

## Formalization Notes

None (minor notational slips in the source—such as writing `S_X` for `S_Y` in `\label{UL}` and
`S_X` for `S_{X^*}` in the initial statement of `(2)`, corrected in Corollary `\label{wq}`—are
handled directly via standard domain typing).
-/

public section

open Filter RCLike
open scoped Topology

namespace Papers.arxiv_2403_16213

section BanachDiff

/-- A normed space `Y` has a **Fréchet differentiable** norm if at every nonzero `a : Y`,
`(‖a + h‖ + ‖a - h‖ - 2 * ‖a‖) / ‖h‖ → 0` as `h → 0` (`h ≠ 0`). -/
def IsFrechetDiffBanach (Y : Type*) [NormedAddCommGroup Y] : Prop :=
  ∀ a : Y, a ≠ 0 →
    Tendsto (fun h : Y ↦ (‖a + h‖ + ‖a - h‖ - 2 * ‖a‖) / ‖h‖) (𝓝[≠] 0) (𝓝 0)

/-- Defining characterization of `IsFrechetDiffBanach`. -/
theorem isFrechetDiffBanach_def (Y : Type*) [NormedAddCommGroup Y] :
    IsFrechetDiffBanach Y ↔
      ∀ a : Y, a ≠ 0 →
        Tendsto (fun h : Y ↦ (‖a + h‖ + ‖a - h‖ - 2 * ‖a‖) / ‖h‖) (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

/-- Bridge to canonical `NormedSpace.IsFrechetSmoothNorm`. -/
@[simp, grind =]
theorem isFrechetDiffBanach_iff_isFrechetSmoothNorm (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] :
    IsFrechetDiffBanach Y ↔ NormedSpace.IsFrechetSmoothNorm Y := by
  rw [isFrechetDiffBanach_def, NormedSpace.isFrechetSmoothNorm_iff_tendsto_symmDiff]

/-- A real normed space `Y` has a **Gâteaux differentiable** norm if at every nonzero `a : Y`
and direction `h : Y`, the limit `lim_{t → 0, t ≠ 0} (‖a + t • h‖ - ‖a‖) / t` exists in `ℝ`. -/
def IsGateauxDiffBanach (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ a : Y, a ≠ 0 → ∀ h : Y, ∃ L : ℝ,
    Tendsto (fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t) (𝓝[≠] 0) (𝓝 L)

/-- Defining characterization of `IsGateauxDiffBanach`. -/
theorem isGateauxDiffBanach_def (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsGateauxDiffBanach Y ↔
      ∀ a : Y, a ≠ 0 → ∀ h : Y, ∃ L : ℝ,
        Tendsto (fun t : ℝ ↦ (‖a + t • h‖ - ‖a‖) / t) (𝓝[≠] 0) (𝓝 L) :=
  Iff.rfl

/-- Bridge to canonical `NormedSpace.IsGateauxSmoothNorm`. -/
@[simp, grind =]
theorem isGateauxDiffBanach_iff_isGateauxSmoothNorm (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] :
    IsGateauxDiffBanach Y ↔ NormedSpace.IsGateauxSmoothNorm Y := by
  rw [isGateauxDiffBanach_def, NormedSpace.isGateauxSmoothNorm_iff_tendsto_slope]

/-- Bridge from `IsGateauxDiffBanach` to `NormedSpace.IsSmoothNorm`. -/
theorem isGateauxDiffBanach_iff_isSmoothNorm (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] :
    IsGateauxDiffBanach Y ↔ NormedSpace.IsSmoothNorm Y := by
  rw [isGateauxDiffBanach_iff_isGateauxSmoothNorm,
    NormedSpace.isGateauxSmoothNorm_iff_isSmoothNorm]

end BanachDiff

section SmoothAndStronglySmooth

/-- A normed space `Y` over `𝕜` (`ℝ` or `ℂ`) is **smooth** if every nonzero `a : Y` admits a
unique unit-norm continuous `𝕜`-linear functional `z` satisfying `z a = (‖a‖ : 𝕜)`. -/
def IsSmoothBanach (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∀ a : Y, a ≠ 0 → ∃! z : StrongDual 𝕜 Y, ‖z‖ = 1 ∧ z a = (‖a‖ : 𝕜)

/-- Defining characterization of `IsSmoothBanach`. -/
theorem isSmoothBanach_def (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsSmoothBanach 𝕜 Y ↔
      ∀ a : Y, a ≠ 0 → ∃! z : StrongDual 𝕜 Y, ‖z‖ = 1 ∧ z a = (‖a‖ : 𝕜) :=
  Iff.rfl

/-- Bridge from `IsSmoothBanach` to canonical `NormedSpace.IsSmoothNorm`. -/
@[simp, grind =]
theorem isSmoothBanach_iff_isSmoothNorm (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] :
    IsSmoothBanach 𝕜 Y ↔ NormedSpace.IsSmoothNorm Y := by
  rw [isSmoothBanach_def, NormedSpace.isSmoothNorm_iff_rclike_sphere 𝕜]

/-- Pointwise strong-exposure smoothness over `𝕜`: for every unit vector `x : Y`, there is a
unique unit-norm supporting functional `f` strongly exposed in the closed dual unit ball under
real-valued pairings `g x = (r : 𝕜)` with `1 - δ < r`. -/
def IsPointwiseStronglySmooth (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] : Prop :=
  ∀ x : Y, ‖x‖ = 1 →
    ∃! f : StrongDual 𝕜 Y, ‖f‖ = 1 ∧ f x = 1 ∧
      ∀ ε > 0, ∃ δ > 0,
        ∀ g : StrongDual 𝕜 Y, ‖g‖ ≤ 1 → ∀ r : ℝ, g x = (r : 𝕜) → 1 - δ < r → ‖f - g‖ < ε

/-- Defining characterization of `IsPointwiseStronglySmooth`. -/
theorem isPointwiseStronglySmooth_def (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] :
    IsPointwiseStronglySmooth 𝕜 Y ↔
      ∀ x : Y, ‖x‖ = 1 →
        ∃! f : StrongDual 𝕜 Y, ‖f‖ = 1 ∧ f x = 1 ∧
          ∀ ε > 0, ∃ δ > 0,
            ∀ g : StrongDual 𝕜 Y, ‖g‖ ≤ 1 →
              ∀ r : ℝ, g x = (r : 𝕜) → 1 - δ < r → ‖f - g‖ < ε :=
  Iff.rfl

/-- Bridge from `IsPointwiseStronglySmooth` to canonical `NormedSpace.IsSmulyanSmooth`. -/
@[simp, grind =]
theorem isPointwiseStronglySmooth_iff_isSmulyanSmooth (𝕜 Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] :
    IsPointwiseStronglySmooth 𝕜 Y ↔ NormedSpace.IsSmulyanSmooth Y := by
  rw [isPointwiseStronglySmooth_def,
    NormedSpace.isSmulyanSmooth_iff_rclike_realPairing (𝕜 := 𝕜)]

/-- Real-part characterization of `IsPointwiseStronglySmooth`, matching
`isSmulyanSmooth_iff_rclike`. -/
theorem isPointwiseStronglySmooth_iff_re (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] :
    IsPointwiseStronglySmooth 𝕜 Y ↔
      ∀ x : Y, ‖x‖ = 1 →
        ∃! f : StrongDual 𝕜 Y, ‖f‖ = 1 ∧ f x = 1 ∧
          ∀ ε > 0, ∃ δ > 0,
            ∀ g : StrongDual 𝕜 Y, ‖g‖ ≤ 1 → 1 - δ < RCLike.re (g x) → ‖f - g‖ < ε := by
  rw [isPointwiseStronglySmooth_iff_isSmulyanSmooth,
    NormedSpace.isSmulyanSmooth_iff_rclike (𝕜 := 𝕜)]

/-- Bridge from `IsPointwiseStronglySmooth` to canonical `NormedSpace.IsFrechetSmoothNorm`. -/
theorem isPointwiseStronglySmooth_iff_isFrechetSmoothNorm (𝕜 Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] :
    IsPointwiseStronglySmooth 𝕜 Y ↔ NormedSpace.IsFrechetSmoothNorm Y := by
  rw [isPointwiseStronglySmooth_iff_isSmulyanSmooth,
    NormedSpace.isFrechetSmoothNorm_iff_isSmulyanSmooth]

/-- Equivalence between `IsPointwiseStronglySmooth` and `IsFrechetDiffBanach`. -/
theorem isPointwiseStronglySmooth_iff_isFrechetDiffBanach (𝕜 Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] :
    IsPointwiseStronglySmooth 𝕜 Y ↔ IsFrechetDiffBanach Y := by
  rw [isPointwiseStronglySmooth_iff_isFrechetSmoothNorm,
    isFrechetDiffBanach_iff_isFrechetSmoothNorm]

end SmoothAndStronglySmooth

section DualAlmostNorming

/-- Dual sequential almost-norming property: for every unit functional `a : StrongDual 𝕜 X`
and sequences `(x n)`, `(y n)` in the unit sphere of `X` with `a (x n) → 1` and `a (y n) → 1`,
one has `‖x n - y n‖ → 0`. -/
def DualSeqAlmostNorming (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Prop :=
  ∀ (x y : ℕ → X) (a : StrongDual 𝕜 X),
    (∀ n, ‖x n‖ = 1) → (∀ n, ‖y n‖ = 1) → ‖a‖ = 1 →
    Tendsto (fun n ↦ a (x n)) atTop (𝓝 1) →
    Tendsto (fun n ↦ a (y n)) atTop (𝓝 1) →
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0)

/-- Defining characterization of `DualSeqAlmostNorming`. -/
theorem dualSeqAlmostNorming_def (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    DualSeqAlmostNorming 𝕜 X ↔
      ∀ (x y : ℕ → X) (a : StrongDual 𝕜 X),
        (∀ n, ‖x n‖ = 1) → (∀ n, ‖y n‖ = 1) → ‖a‖ = 1 →
        Tendsto (fun n ↦ a (x n)) atTop (𝓝 1) →
        Tendsto (fun n ↦ a (y n)) atTop (𝓝 1) →
        Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Bridge from `DualSeqAlmostNorming` to `NormedSpace.IsSmulyanSmooth (StrongDual 𝕜 X)`. -/
@[simp, grind =]
theorem dualSeqAlmostNorming_iff_isSmulyanSmooth_strongDual (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] :
    DualSeqAlmostNorming 𝕜 X ↔ NormedSpace.IsSmulyanSmooth (StrongDual 𝕜 X) := by
  rw [dualSeqAlmostNorming_def, NormedSpace.isSmulyanSmooth_strongDual_iff_seq]
  exact ⟨fun h a x y ha hx hy hax hay ↦ h x y a hx hy ha hax hay,
    fun h x y a hx hy ha hax hay ↦ h a x y ha hx hy hax hay⟩

/-- Bridge from `DualSeqAlmostNorming` to `NormedSpace.IsFrechetSmoothNorm (StrongDual 𝕜 X)`. -/
theorem dualSeqAlmostNorming_iff_isFrechetSmoothNorm_strongDual (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] :
    DualSeqAlmostNorming 𝕜 X ↔ NormedSpace.IsFrechetSmoothNorm (StrongDual 𝕜 X) := by
  rw [dualSeqAlmostNorming_iff_isSmulyanSmooth_strongDual,
    NormedSpace.isFrechetSmoothNorm_iff_isSmulyanSmooth]

end DualAlmostNorming

end Papers.arxiv_2403_16213

end
