/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Spodarev, "A Fubini-type limit
   theorem for the integrated hyperuniform infinitely divisible moving averages",
   arXiv:2407.06806, https://arxiv.org/abs/2407.06806. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineSobolev
public import PaperLib.Probability.LevyProcess.PoissonIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions for Infinitely Divisible Moving Averages and Hyperuniform Sample Integrals

Core definitions for the formalization of Evgeny Spodarev, *A Fubini-type limit theorem for the
integrated hyperuniform infinitely divisible moving averages* (`arXiv:2407.06806`):

1. **Lévy measures and space-jump intensity measures**: `IsLevyMeasureReal`, `levyControlMeasure`,
   and `levyControlMeasureReal` on `EuclideanSpace ℝ (Fin d) × ℝ` and `ℝ × ℝ`.
2. **Rajput–Rosiński kernel integrability conditions (i)–(iii)**: `rajputRosinskiCondI`,
   `rajputRosinskiCondII`, `rajputRosinskiCondIII`, and their one-dimensional counterparts.
3. **Stationary infinitely divisible moving average random fields**: `shiftKernel`,
   `rosinskiShiftDrift`, `shotNoiseDrift`, and `idMovingAverage` realized via the canonical
   compensated Poisson stochastic integral `ProbabilityTheory.poissonIntegral`.
4. **Sample path and hypercube integrals and corner-sum limit fields**: `samplePathIntegralReal`,
   `sampleBoxIntegral`, `cornerLimitFieldReal`, and `cornerLimitField`.
5. **Antipersistence and hyperuniformity**: `IsAntipersistentKernel` and
   `IsHyperuniformCovariance`.

## Main declarations

* `Papers.arxiv_2407_06806.IsLevyMeasureReal`,
  `Papers.arxiv_2407_06806.levyControlMeasure`,
  `Papers.arxiv_2407_06806.levyControlMeasureReal`.
* `Papers.arxiv_2407_06806.rajputRosinskiCondI`,
  `Papers.arxiv_2407_06806.rajputRosinskiCondII`,
  `Papers.arxiv_2407_06806.rajputRosinskiCondIII`,
  `Papers.arxiv_2407_06806.rajputRosinskiCondIReal`,
  `Papers.arxiv_2407_06806.rajputRosinskiCondIIReal`,
  `Papers.arxiv_2407_06806.rajputRosinskiCondIIIReal`.
* `Papers.arxiv_2407_06806.shiftKernel`,
  `Papers.arxiv_2407_06806.rosinskiShiftDrift`,
  `Papers.arxiv_2407_06806.shotNoiseDrift`,
  `Papers.arxiv_2407_06806.idMovingAverage`,
  `Papers.arxiv_2407_06806.idMovingAverageReal`.
* `Papers.arxiv_2407_06806.samplePathIntegralReal`,
  `Papers.arxiv_2407_06806.sampleBoxIntegral`,
  `Papers.arxiv_2407_06806.cornerLimitFieldReal`,
  `Papers.arxiv_2407_06806.cornerLimitField`.
* `Papers.arxiv_2407_06806.IsAntipersistentKernel`,
  `Papers.arxiv_2407_06806.IsHyperuniformCovariance`.

## Source correspondence

* `main.tex` (`sectNote`, `sectPrelim`, `sectMain`):
  * `(eqCharFLambda)` (line 140): `IsLevyMeasureReal`.
  * Conditions `(i)`–`(iii)` (lines 144–146): `rajputRosinskiCondI`, `rajputRosinskiCondII`,
    `rajputRosinskiCondIII`.
  * `(eqX)`, `(eq:IsomorphRos)`, `(eqX(t)SN)` (lines 128–197):
    `idMovingAverage`, `rosinskiShiftDrift`, `shotNoiseDrift`.
  * `(eqCov)` (line 205), `rem:anipers` (lines 224–235): `IsAntipersistentKernel`,
    `IsHyperuniformCovariance`.
  * `thm:LTMA` (lines 212–222) and `thm:LTMAd` (lines 288–297):
    `samplePathIntegralReal`, `sampleBoxIntegral`, `cornerLimitFieldReal`, `cornerLimitField`
    (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2407_06806

/-! ### Lévy measures and space-jump control measures -/

/-- A Borel measure `ν` on `ℝ` is a **real Lévy measure** (without atom restriction) when
`min (y ^ 2) 1` is `ν`-integrable, matching `∫_ℝ min {y^2, 1} ν(dy) < ∞`. -/
def IsLevyMeasureReal (ν : Measure ℝ) : Prop :=
  Integrable (fun y : ℝ ↦ min (y ^ 2) 1) ν

/-- Definitional expansion of `IsLevyMeasureReal`. -/
theorem isLevyMeasureReal_def (ν : Measure ℝ) :
    IsLevyMeasureReal ν = Integrable (fun y : ℝ ↦ min (y ^ 2) 1) ν := (rfl)

/-- Logical equivalence characterizing `IsLevyMeasureReal`. -/
@[simp, grind =]
theorem isLevyMeasureReal_iff {ν : Measure ℝ} :
    IsLevyMeasureReal ν ↔ Integrable (fun y : ℝ ↦ min (y ^ 2) 1) ν := Iff.rfl

/-- Any measure `ν` on `ℝ` integrating `y ↦ |y|` is a real Lévy measure (`min (y^2) 1 ≤ |y|`). -/
theorem isLevyMeasureReal_of_integrable_abs {ν : Measure ℝ}
    (hν : Integrable (fun y : ℝ ↦ |y|) ν) : IsLevyMeasureReal ν := by
  refine hν.mono'
    (((continuous_pow 2).min continuous_const).measurable.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (le_min (sq_nonneg y) zero_le_one)]
  rcases le_total |y| 1 with hy1 | hy1
  · exact (min_le_left _ _).trans (by nlinarith [abs_nonneg y, sq_abs y])
  · exact (min_le_right _ _).trans hy1

/-- Product intensity measure `ds ⊗ ν(dy)` on `ℝ^d × ℝ` driving a stationary infinitely
divisible random measure with Lebesgue spatial control measure and jump Lévy measure `ν`. -/
def levyControlMeasure (d : ℕ) (ν : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν

/-- Definitional expansion of `levyControlMeasure`. -/
theorem levyControlMeasure_def (d : ℕ) (ν : Measure ℝ) :
    levyControlMeasure d ν = (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν := (rfl)

/-- One-dimensional product intensity measure `ds ⊗ ν(dy)` on `ℝ × ℝ`. -/
def levyControlMeasureReal (ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod ν

/-- Definitional expansion of `levyControlMeasureReal`. -/
theorem levyControlMeasureReal_def (ν : Measure ℝ) :
    levyControlMeasureReal ν = (volume : Measure ℝ).prod ν := (rfl)

/-- `levyControlMeasure d ν` is `σ`-finite whenever `ν` is `σ`-finite. -/
instance instSigmaFiniteLevyControlMeasure (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν] :
    SigmaFinite (levyControlMeasure d ν) := by
  rw [levyControlMeasure_def]
  infer_instance

/-- `levyControlMeasureReal ν` is `σ`-finite whenever `ν` is `σ`-finite. -/
instance instSigmaFiniteLevyControlMeasureReal (ν : Measure ℝ) [SigmaFinite ν] :
    SigmaFinite (levyControlMeasureReal ν) := by
  rw [levyControlMeasureReal_def]
  infer_instance

/-! ### Rajput–Rosiński kernel integrability conditions (i)–(iii) -/

/-- **Rajput–Rosiński condition (i)** in dimension `d` for kernel `f : ℝ^d → ℝ` and Lévy
measure `ν` on `ℝ`, guarded at `f s = 0`. -/
def rajputRosinskiCondI (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable (fun s : EuclideanSpace ℝ (Fin d) ↦
    if f s = 0 then 0 else
      |f s| * |(∫ x in {x : ℝ | 1 ≤ |x| ∧ |x| ≤ |f s|⁻¹}, x ∂ν) -
        (∫ x in {x : ℝ | |f s|⁻¹ ≤ |x| ∧ |x| ≤ 1}, x ∂ν)|) volume

/-- Definitional expansion of `rajputRosinskiCondI`. -/
theorem rajputRosinskiCondI_def (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    rajputRosinskiCondI d ν f =
      Integrable (fun s : EuclideanSpace ℝ (Fin d) ↦
        if f s = 0 then 0 else
          |f s| * |(∫ x in {x : ℝ | 1 ≤ |x| ∧ |x| ≤ |f s|⁻¹}, x ∂ν) -
            (∫ x in {x : ℝ | |f s|⁻¹ ≤ |x| ∧ |x| ≤ 1}, x ∂ν)|) volume := (rfl)

/-- **Rajput–Rosiński condition (ii)** in dimension `d`:
`∫_{ℝ^d} ν({x : 1 ≤ |f(s)| |x|}) ds < ∞` (avoiding `0⁻¹` and `toReal ⊤` degeneration). -/
def rajputRosinskiCondII (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∫⁻ s : EuclideanSpace ℝ (Fin d), ν {x : ℝ | 1 ≤ |f s| * |x|}) < ⊤

/-- Definitional expansion of `rajputRosinskiCondII`. -/
theorem rajputRosinskiCondII_def (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    rajputRosinskiCondII d ν f =
      ((∫⁻ s : EuclideanSpace ℝ (Fin d), ν {x : ℝ | 1 ≤ |f s| * |x|}) < ⊤) := (rfl)

/-- **Rajput–Rosiński condition (iii)** in dimension `d`:
`∫_{ℝ^d} |f(s)|^2 ∫_{|x| |f(s)| < 1} x^2 ν(dx) ds < ∞`. -/
def rajputRosinskiCondIII (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∫⁻ s : EuclideanSpace ℝ (Fin d),
    if f s = 0 then 0 else
      ENNReal.ofReal (|f s| ^ 2) *
        ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν) < ⊤

/-- Definitional expansion of `rajputRosinskiCondIII`. -/
theorem rajputRosinskiCondIII_def (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    rajputRosinskiCondIII d ν f =
      ((∫⁻ s : EuclideanSpace ℝ (Fin d),
        if f s = 0 then 0 else
          ENNReal.ofReal (|f s| ^ 2) *
            ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν) < ⊤) := (rfl)

/-- One-dimensional **Rajput–Rosiński condition (i)** on `ℝ`. -/
def rajputRosinskiCondIReal (ν : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable (fun s : ℝ ↦
    if f s = 0 then 0 else
      |f s| * |(∫ x in {x : ℝ | 1 ≤ |x| ∧ |x| ≤ |f s|⁻¹}, x ∂ν) -
        (∫ x in {x : ℝ | |f s|⁻¹ ≤ |x| ∧ |x| ≤ 1}, x ∂ν)|) volume

/-- Definitional expansion of `rajputRosinskiCondIReal`. -/
theorem rajputRosinskiCondIReal_def (ν : Measure ℝ) (f : ℝ → ℝ) :
    rajputRosinskiCondIReal ν f =
      Integrable (fun s : ℝ ↦
        if f s = 0 then 0 else
          |f s| * |(∫ x in {x : ℝ | 1 ≤ |x| ∧ |x| ≤ |f s|⁻¹}, x ∂ν) -
            (∫ x in {x : ℝ | |f s|⁻¹ ≤ |x| ∧ |x| ≤ 1}, x ∂ν)|) volume := (rfl)

/-- One-dimensional **Rajput–Rosiński condition (ii)** on `ℝ`. -/
def rajputRosinskiCondIIReal (ν : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  (∫⁻ s : ℝ, ν {x : ℝ | 1 ≤ |f s| * |x|}) < ⊤

/-- Definitional expansion of `rajputRosinskiCondIIReal`. -/
theorem rajputRosinskiCondIIReal_def (ν : Measure ℝ) (f : ℝ → ℝ) :
    rajputRosinskiCondIIReal ν f =
      ((∫⁻ s : ℝ, ν {x : ℝ | 1 ≤ |f s| * |x|}) < ⊤) := (rfl)

/-- One-dimensional **Rajput–Rosiński condition (iii)** on `ℝ`. -/
def rajputRosinskiCondIIIReal (ν : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  (∫⁻ s : ℝ,
    if f s = 0 then 0 else
      ENNReal.ofReal (|f s| ^ 2) *
        ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν) < ⊤

/-- Definitional expansion of `rajputRosinskiCondIIIReal`. -/
theorem rajputRosinskiCondIIIReal_def (ν : Measure ℝ) (f : ℝ → ℝ) :
    rajputRosinskiCondIIIReal ν f =
      ((∫⁻ s : ℝ,
        if f s = 0 then 0 else
          ENNReal.ofReal (|f s| ^ 2) *
            ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν) < ⊤) := (rfl)

/-! ### Infinitely divisible moving average random fields and shot-noise drifts -/

/-- Space-jump integrand `(s, y) ↦ y * f (t - s)` on `ℝ^d × ℝ`. -/
def shiftKernel {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  p.2 * f (t - p.1)

/-- Pointwise evaluation of `shiftKernel`. -/
@[simp, grind =]
theorem shiftKernel_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    shiftKernel f t p = p.2 * f (t - p.1) := (rfl)

/-- One-dimensional space-jump integrand `(s, y) ↦ y * f (t - s)` on `ℝ × ℝ`. -/
def shiftKernelReal (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * f (t - p.1)

/-- Pointwise evaluation of `shiftKernelReal`. -/
@[simp, grind =]
theorem shiftKernelReal_apply (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    shiftKernelReal f t p = p.2 * f (t - p.1) := (rfl)

/-- Rosiński isomorphism truncation-shift drift
`b = ∫_{ℝ^{d+1}} y f(s) (χ(y f(s)) - χ(y)) ds ν(dy)` where `χ(u) = 1_{|u| ≤ 1}`. -/
def rosinskiShiftDrift (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
    p.2 * f p.1 *
      (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f p.1)) -
        ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(levyControlMeasure d ν)

/-- Definitional expansion of `rosinskiShiftDrift`. -/
theorem rosinskiShiftDrift_def (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    rosinskiShiftDrift d ν f =
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        p.2 * f p.1 *
          (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f p.1)) -
            ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(levyControlMeasure d ν) := (rfl)

/-- One-dimensional Rosiński truncation-shift drift `b` on `ℝ × ℝ`. -/
def rosinskiShiftDriftReal (ν : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    p.2 * f p.1 *
      (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f p.1)) -
        ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(levyControlMeasureReal ν)

/-- Definitional expansion of `rosinskiShiftDriftReal`. -/
theorem rosinskiShiftDriftReal_def (ν : Measure ℝ) (f : ℝ → ℝ) :
    rosinskiShiftDriftReal ν f =
      ∫ p : ℝ × ℝ,
        p.2 * f p.1 *
          (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f p.1)) -
            ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(levyControlMeasureReal ν) := (rfl)

/-- Shot-noise centering constant `a = (∫_{ℝ^d} f(s) ds) (∫_{-1}^1 y ν(dy))` when
`f ∈ L^1(ℝ^d)` and `∫_ℝ |y| ν(dy) < ∞`. -/
def shotNoiseDrift (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ s : EuclideanSpace ℝ (Fin d), f s) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν

/-- Definitional expansion of `shotNoiseDrift`. -/
theorem shotNoiseDrift_def (d : ℕ) (ν : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    shotNoiseDrift d ν f =
      (∫ s : EuclideanSpace ℝ (Fin d), f s) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν := (rfl)

/-- One-dimensional shot-noise centering constant `a = (∫_ℝ f(s) ds) (∫_{-1}^1 y ν(dy))`. -/
def shotNoiseDriftReal (ν : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ s : ℝ, f s) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν

/-- Definitional expansion of `shotNoiseDriftReal`. -/
theorem shotNoiseDriftReal_def (ν : Measure ℝ) (f : ℝ → ℝ) :
    shotNoiseDriftReal ν f =
      (∫ s : ℝ, f s) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν := (rfl)

/-- Canonical realization of the stationary infinitely divisible moving average random field
`X(t) = ∫_{ℝ^d} f(t - x) Λ(dx)` on `(Measure (ℝ^d × ℝ), (ds ⊗ ν).poissonLaw)` via Rosiński's
Poisson stochastic integral representation. -/
def idMovingAverage (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d))
    (θ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  poissonIntegral (levyControlMeasure d ν) (shiftKernel f t) θ + rosinskiShiftDrift d ν f

/-- Pointwise evaluation of `idMovingAverage`. -/
@[simp, grind =]
theorem idMovingAverage_apply (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d))
    (θ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    idMovingAverage d ν f t θ =
      poissonIntegral (levyControlMeasure d ν) (shiftKernel f t) θ +
        rosinskiShiftDrift d ν f := (rfl)

/-- Canonical realization of the one-dimensional stationary infinitely divisible moving average
process `X(t) = ∫_ℝ f(t - x) Λ(dx)` on `(Measure (ℝ × ℝ), (ds ⊗ ν).poissonLaw)`. -/
def idMovingAverageReal (ν : Measure ℝ) [SigmaFinite ν]
    (f : ℝ → ℝ) (t : ℝ) (θ : Measure (ℝ × ℝ)) : ℝ :=
  poissonIntegral (levyControlMeasureReal ν) (shiftKernelReal f t) θ +
    rosinskiShiftDriftReal ν f

/-- Pointwise evaluation of `idMovingAverageReal`. -/
@[simp, grind =]
theorem idMovingAverageReal_apply (ν : Measure ℝ) [SigmaFinite ν]
    (f : ℝ → ℝ) (t : ℝ) (θ : Measure (ℝ × ℝ)) :
    idMovingAverageReal ν f t θ =
      poissonIntegral (levyControlMeasureReal ν) (shiftKernelReal f t) θ +
        rosinskiShiftDriftReal ν f := (rfl)

/-! ### Sample path / box integrals and multi-corner limit fields -/

/-- One-dimensional sample path integral `S_{T, l}(ω) = ∫_l^{T + l} X(t, ω) dt`. -/
def samplePathIntegralReal {Ω : Type*} (X : ℝ → Ω → ℝ) (T l : ℝ) (ω : Ω) : ℝ :=
  ∫ t in l..(T + l), X t ω

/-- Pointwise evaluation of `samplePathIntegralReal`. -/
@[simp, grind =]
theorem samplePathIntegralReal_apply {Ω : Type*} (X : ℝ → Ω → ℝ) (T l : ℝ) (ω : Ω) :
    samplePathIntegralReal X T l ω = ∫ t in l..(T + l), X t ω := (rfl)

/-- Shifted hypercube `[0, T]^d + l = {t ∈ ℝ^d : ∀ j, l_j ≤ t_j ∧ t_j ≤ l_j + T}`. -/
def shiftedBox (d : ℕ) (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ j : Fin d, l j ≤ t j ∧ t j ≤ l j + T}

/-- Definitional expansion of `shiftedBox`. -/
theorem shiftedBox_def (d : ℕ) (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) :
    shiftedBox d T l = {t | ∀ j : Fin d, l j ≤ t j ∧ t j ≤ l j + T} := (rfl)

/-- Membership characterization for `shiftedBox`. -/
@[simp, grind =]
theorem mem_shiftedBox_iff {d : ℕ} {T : ℝ} {l t : EuclideanSpace ℝ (Fin d)} :
    t ∈ shiftedBox d T l ↔ ∀ j : Fin d, l j ≤ t j ∧ t j ≤ l j + T := Iff.rfl

/-- Multi-dimensional sample box integral `S_{T, l}(ω) = ∫_{[0, T]^d + l} X(t, ω) dt`. -/
def sampleBoxIntegral {d : ℕ} {Ω : Type*}
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  ∫ t in shiftedBox d T l, X t ω

/-- Pointwise evaluation of `sampleBoxIntegral`. -/
@[simp, grind =]
theorem sampleBoxIntegral_apply {d : ℕ} {Ω : Type*}
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleBoxIntegral X T l ω = ∫ t in shiftedBox d T l, X t ω := (rfl)

/-- Canonical probability space of two independent copies of the Poisson random measure
`(ds ⊗ ν).poissonLaw` on `ℝ × ℝ`, carrying the two-endpoint limit field of `S_{T, l}`. -/
def twoEndpointLimitMeasure (ν : Measure ℝ) [SigmaFinite ν] :
    Measure (Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :=
  (levyControlMeasureReal ν).poissonLaw.prod (levyControlMeasureReal ν).poissonLaw

/-- Definitional expansion of `twoEndpointLimitMeasure`. -/
theorem twoEndpointLimitMeasure_def (ν : Measure ℝ) [SigmaFinite ν] :
    twoEndpointLimitMeasure ν =
      (levyControlMeasureReal ν).poissonLaw.prod (levyControlMeasureReal ν).poissonLaw := (rfl)

/-- Two-endpoint limiting infinitely divisible moving average field
`Y_l(θ₁, θ₂) = ∫_ℝ g(l - s) Λ₁(ds) - ∫_ℝ g(l - s) Λ₂(ds)` on `twoEndpointLimitMeasure ν`,
representing the true weak limit of FDDs of `S_{T, l}` as `T → +∞` in dimension `d = 1`. -/
def cornerLimitFieldReal (ν : Measure ℝ) [SigmaFinite ν]
    (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (l : ℝ)
    (θ : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  idMovingAverageReal ν (TauCeti.W1p.wholeLineEval g) l θ.1 -
    idMovingAverageReal ν (TauCeti.W1p.wholeLineEval g) l θ.2

/-- Pointwise evaluation of `cornerLimitFieldReal`. -/
@[grind =]
theorem cornerLimitFieldReal_apply (ν : Measure ℝ) [SigmaFinite ν]
    (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (l : ℝ)
    (θ : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    cornerLimitFieldReal ν g l θ =
      idMovingAverageReal ν (TauCeti.W1p.wholeLineEval g) l θ.1 -
        idMovingAverageReal ν (TauCeti.W1p.wholeLineEval g) l θ.2 := (rfl)

/-- Canonical product probability space of `2^d` independent copies of `(ds ⊗ ν).poissonLaw`
indexed by subsets `I : Finset (Fin d)` of hypercube corners of `[0, T]^d`. -/
def cornerLimitMeasure (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν] :
    Measure (Finset (Fin d) → Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :=
  Measure.pi fun _ : Finset (Fin d) ↦ (levyControlMeasure d ν).poissonLaw

/-- Definitional expansion of `cornerLimitMeasure`. -/
theorem cornerLimitMeasure_def (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν] :
    cornerLimitMeasure d ν =
      Measure.pi fun _ : Finset (Fin d) ↦ (levyControlMeasure d ν).poissonLaw := (rfl)

/-- Corner-specific product kernel `K_I(x) = (-1)^{d - |I|} ∏_{j=1}^d g_j(x_j)`
associated to a subset `I : Finset (Fin d)` of upper-endpoint coordinates of `[0, T]^d`. -/
def cornerProductKernel {d : ℕ} (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    (I : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (-1 : ℝ) ^ (d - I.card) * ∏ j : Fin d, TauCeti.W1p.wholeLineEval (g j) (x j)

/-- Pointwise evaluation of `cornerProductKernel`. -/
@[simp, grind =]
theorem cornerProductKernel_apply {d : ℕ} (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    (I : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    cornerProductKernel g I x =
      (-1 : ℝ) ^ (d - I.card) * ∏ j : Fin d, TauCeti.W1p.wholeLineEval (g j) (x j) := (rfl)

/-- `2^d`-corner limiting infinitely divisible random field on `cornerLimitMeasure d ν`,
summing independent moving averages over all `2^d` hypercube corners `I : Finset (Fin d)`. -/
def cornerLimitField (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν]
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (l : EuclideanSpace ℝ (Fin d))
    (θ : Finset (Fin d) → Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  ∑ I : Finset (Fin d), idMovingAverage d ν (cornerProductKernel g I) l (θ I)

/-- Pointwise evaluation of `cornerLimitField`. -/
@[grind =]
theorem cornerLimitField_apply (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν]
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (l : EuclideanSpace ℝ (Fin d))
    (θ : Finset (Fin d) → Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    cornerLimitField d ν g l θ =
      ∑ I : Finset (Fin d), idMovingAverage d ν (cornerProductKernel g I) l (θ I) := (rfl)

/-! ### Antipersistence and hyperuniformity -/

/-- A kernel `f : ℝ^d → ℝ` is **antipersistent** if it is Lebesgue integrable on `ℝ^d` with
vanishing total integral `∫_{ℝ^d} f(x) dx = 0`. -/
def IsAntipersistentKernel {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable f volume ∧ ∫ x : EuclideanSpace ℝ (Fin d), f x = 0

/-- Logical characterization of `IsAntipersistentKernel`. -/
@[simp, grind =]
theorem isAntipersistentKernel_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAntipersistentKernel f ↔
      Integrable f volume ∧ ∫ x : EuclideanSpace ℝ (Fin d), f x = 0 := Iff.rfl

/-- A covariance function `C : ℝ^d → ℝ` is **hyperuniform** (zero spectral density at the
origin) if `C ∈ L^1(ℝ^d)` and `∫_{ℝ^d} C(t) dt = 0`. -/
def IsHyperuniformCovariance {d : ℕ} (C : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable C volume ∧ ∫ t : EuclideanSpace ℝ (Fin d), C t = 0

/-- Logical characterization of `IsHyperuniformCovariance`. -/
@[simp, grind =]
theorem isHyperuniformCovariance_iff {d : ℕ} {C : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsHyperuniformCovariance C ↔
      Integrable C volume ∧ ∫ t : EuclideanSpace ℝ (Fin d), C t = 0 := Iff.rfl

end Papers.arxiv_2407_06806
