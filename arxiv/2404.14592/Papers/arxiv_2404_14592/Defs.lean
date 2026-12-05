module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison M. Carson, Jeffrey W. Banks,
   William D. Henshaw, Donald W. Schwendeman, "High-order Accurate Implicit-Explicit
   Time-Stepping Schemes for Wave Equations on Overset Grids", arXiv:2404.14592,
   https://arxiv.org/abs/2404.14592. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.WaveDispersion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Fourier Operators for High-Order Implicit-Explicit Wave Schemes

This module formalizes the foundational time-stepping, spatial finite-difference, periodic Fourier
spectral, and upwind dissipation definitions and operator identities for `arXiv:2404.14592v1`,
proved under standard Lean axioms:

1. **Three-level modified equation (ME) time-stepping, accuracy constraints, time-reversibility,
   and Taylor truncation asymptotics**: `timeSecondDiff`, `timeCentralDiff`, `SatisfiesME2Accuracy`,
   `SatisfiesME4Accuracy`, `threeLevelAvg`, time-reversal symmetry, and $O(\Delta t^4)$ Taylor
   truncation expansions.
2. **Cartesian divided and undivided difference operators and compact wave / upwind operators**:
   `fwdSpaceDiff`, `bwdSpaceDiff`, `centralSpaceDiff`, `undivFwdDiff`, `undivBwdDiff`,
   `compactWaveOp`, `upwindDissOp`, and periodic restrictions on `[0, 2π]^{nd}`.
3. **Multidimensional periodic Fourier modes, orthogonality, and exact operator diagonalization**:
   `fourierMode`, `modeFactor`, `waveSymbolNeg`, `upwindSymbol`, `cflCoord`, character action on
   `evenCenteredDiff`, eigenvalue bounds, and Fourier completeness on `PeriodicGrid nd N`.
4. **Discrete scheme trajectory predicates and von Neumann wave stability**:
   `ime2SpatialRHS`, `ime4SpatialRHS`, `imeSpatialRHS`, `SatisfiesIME2`, `SatisfiesIME4`,
   `SatisfiesMEPredictor`, `ime4Alpha4Bound`, `SatisfiesIMEUW`, `upwindCorrectorStep`,
   `upwindAmplificationOp`, `SatisfiesIMEUWPC`, `upwindStageFactor`, and `IsPeriodicWaveStable`.

## Main declarations

* `Papers.arxiv_2404_14592.timeSecondDiff`, `Papers.arxiv_2404_14592.timeCentralDiff`,
  `Papers.arxiv_2404_14592.SatisfiesME2Accuracy`,
  `Papers.arxiv_2404_14592.SatisfiesME4Accuracy`, `Papers.arxiv_2404_14592.threeLevelAvg`.
* `Papers.arxiv_2404_14592.compactWaveOp`, `Papers.arxiv_2404_14592.upwindDissOp`,
  `Papers.arxiv_2404_14592.PeriodicGrid`, `Papers.arxiv_2404_14592.periodicWaveOp`,
  `Papers.arxiv_2404_14592.periodicUpwindOp`.
* `Papers.arxiv_2404_14592.fourierMode`, `Papers.arxiv_2404_14592.modeFactor`,
  `Papers.arxiv_2404_14592.waveSymbolNeg`, `Papers.arxiv_2404_14592.upwindSymbol`,
  `Papers.arxiv_2404_14592.cflCoord`, `Papers.arxiv_2404_14592.periodicWaveOp_fourierMode`,
  `Papers.arxiv_2404_14592.periodicUpwindOp_fourierMode`.
* `Papers.arxiv_2404_14592.SatisfiesIME2`, `Papers.arxiv_2404_14592.SatisfiesIME4`,
  `Papers.arxiv_2404_14592.SatisfiesMEPredictor`, `Papers.arxiv_2404_14592.ime4Alpha4Bound`,
  `Papers.arxiv_2404_14592.SatisfiesIMEUW`, `Papers.arxiv_2404_14592.SatisfiesIMEUWPC`,
  `Papers.arxiv_2404_14592.IsPeriodicWaveStable`.

## Source correspondence

`modifiedEquationSchemes.tex` (`arXiv:2404.14592v1`):
* `\label{eq:DptDmtu}`, `\label{eq:taylorExpansion}`: `timeSecondDiff`,
  `centralSecondDiff_taylor_isBigO`.
* `\label{eq:ME2}`, `\label{eq:ME4accuracy}`:
  `threeLevelAvg`, `SatisfiesME2Accuracy`, `SatisfiesME4Accuracy`,
  `satisfiesME2Accuracy_param_iff`, `satisfiesME4Accuracy_param_iff`,
  `threeLevelAvg_me2_taylor_isBigO`, `centralSecondDiff_me4_taylor_isBigO`.
* `\label{eq:ddopts}`, `\label{eq:LcDiscretization}`: `fwdSpaceDiff`, `bwdSpaceDiff`,
  `centralSpaceDiff`, `compactWaveOp`, `periodicWaveOp`.
* `\label{eq:ME2discrete}`, `\label{eq:ME4discrete}`: `ime2SpatialRHS`, `ime4SpatialRHS`,
  `SatisfiesIME2`, `SatisfiesIME4`, `SatisfiesMEPredictor`, `ime4Alpha4Bound`.
* `\label{def:stability}`: `IsPeriodicWaveStable`.
* `\label{eq:Qdef}`, `\label{eq:IME-UW-PC-MUSTA}`: `upwindDissOp`,
  `periodicUpwindOp`, `SatisfiesIMEUW`, `upwindCorrectorStep`, `upwindAmplificationOp`,
  `SatisfiesIMEUWPC`, `upwindStageFactor`, `cflCoord`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14592

open Asymptotics Topology

/-! ### 1. Three-Level ME Accuracy, Time-Reversibility & Truncation Error -/

section TimeStepping

/-- Centered second time-difference `(U (n + 2) - 2 U (n + 1) + U n) / dt^2` on `ℕ`-trajectories. -/
noncomputable def timeSecondDiff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (U : ℕ → V) (n : ℕ) : V :=
  (dt ^ 2)⁻¹ • (U (n + 2) - (2 : ℝ) • U (n + 1) + U n)
theorem timeSecondDiff_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (U : ℕ → V) (n : ℕ) :
    timeSecondDiff dt U n = (dt ^ 2)⁻¹ • (U (n + 2) - (2 : ℝ) • U (n + 1) + U n) := by rfl
@[simp] theorem timeSecondDiff_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (dt : ℝ) (n : ℕ) :
    timeSecondDiff dt (0 : ℕ → V) n = 0 := by simp [timeSecondDiff_def]
@[simp] theorem timeSecondDiff_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (U₁ U₂ : ℕ → V) (n : ℕ) :
    timeSecondDiff dt (U₁ + U₂) n = timeSecondDiff dt U₁ n + timeSecondDiff dt U₂ n := by
  simp only [timeSecondDiff_def, Pi.add_apply, smul_add, smul_sub]; abel
@[simp] theorem timeSecondDiff_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt c : ℝ) (U : ℕ → V) (n : ℕ) :
    timeSecondDiff dt (c • U) n = c • timeSecondDiff dt U n := by
  simp only [timeSecondDiff_def, Pi.smul_apply]
  rw [smul_comm (2 : ℝ) c, ← smul_sub, ← smul_add, smul_comm (dt ^ 2)⁻¹ c]
theorem timeSecondDiff_pi_apply {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (U : ℕ → ι → V) (n : ℕ) (i : ι) :
    timeSecondDiff dt U n i = (dt ^ 2)⁻¹ • (U (n + 2) i - (2 : ℝ) • U (n + 1) i + U n i) := by rfl

/-- Restricting `NumericalAnalysis.centralSecondDiff` from `ℤ → V` at index `n + 1` recovers
`timeSecondDiff` at index `n`. -/
theorem timeSecondDiff_eq_centralSecondDiff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (W : ℤ → V) (n : ℕ) :
    timeSecondDiff dt (fun k : ℕ ↦ W k) n = NumericalAnalysis.centralSecondDiff dt W (n + 1) := by
  rw [timeSecondDiff_def, NumericalAnalysis.centralSecondDiff_def,
    show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 1 + 1 by omega,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, show (n : ℤ) + 1 - 1 = (n : ℤ) by omega]

/-- Centered first time-difference `(U (n + 2) - U n) / (2 dt)` on `ℕ`-trajectories. -/
noncomputable def timeCentralDiff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (U : ℕ → V) (n : ℕ) : V :=
  (2 * dt)⁻¹ • (U (n + 2) - U n)
theorem timeCentralDiff_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (U : ℕ → V) (n : ℕ) :
    timeCentralDiff dt U n = (2 * dt)⁻¹ • (U (n + 2) - U n) := by rfl
@[simp] theorem timeCentralDiff_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (dt : ℝ) (n : ℕ) :
    timeCentralDiff dt (0 : ℕ → V) n = 0 := by simp [timeCentralDiff_def]
@[simp] theorem timeCentralDiff_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (U₁ U₂ : ℕ → V) (n : ℕ) :
    timeCentralDiff dt (U₁ + U₂) n = timeCentralDiff dt U₁ n + timeCentralDiff dt U₂ n := by
  simp only [timeCentralDiff_def, Pi.add_apply, smul_add, smul_sub]; abel
@[simp] theorem timeCentralDiff_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt c : ℝ) (U : ℕ → V) (n : ℕ) :
    timeCentralDiff dt (c • U) n = c • timeCentralDiff dt U n := by
  simp only [timeCentralDiff_def, Pi.smul_apply, ← smul_sub, smul_comm (2 * dt)⁻¹ c]
theorem timeCentralDiff_pi_apply {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (U : ℕ → ι → V) (n : ℕ) (i : ι) :
    timeCentralDiff dt U n i = (2 * dt)⁻¹ • (U (n + 2) i - U n i) := by rfl

/-- Restricting `NumericalAnalysis.centralFirstDiff` from `ℤ → V` at index `n + 1` recovers
`timeCentralDiff` at index `n`. -/
theorem timeCentralDiff_eq_centralFirstDiff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (W : ℤ → V) (n : ℕ) :
    timeCentralDiff dt (fun k : ℕ ↦ W k) n = NumericalAnalysis.centralFirstDiff dt W (n + 1) := by
  rw [timeCentralDiff_def, NumericalAnalysis.centralFirstDiff_def,
    show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 1 + 1 by omega, show (n : ℤ) + 1 - 1 = (n : ℤ) by omega]

/-- Affine-in-time spatially constant sequences lie in the kernel of `timeSecondDiff`. -/
@[simp] theorem timeSecondDiff_affine_const_cast {ι : Type*} (dt : ℝ) (c₀ c₁ : ℂ) (n : ℕ) :
    timeSecondDiff dt (fun m (_ : ι) ↦ c₀ + c₁ * ((m : ℂ) * (dt : ℂ))) n = 0 := by
  ext i; rw [timeSecondDiff_pi_apply, Pi.zero_apply, Complex.real_smul, Complex.real_smul]
  push_cast; ring
theorem timeSecondDiff_affine_const {ι : Type*} (dt : ℝ) (c₀ c₁ : ℂ) (n : ℕ) :
    timeSecondDiff dt (fun m (_ : ι) ↦ c₀ + c₁ * ((m : ℝ) * dt)) n = 0 := by simp

/-- Second-order temporal accuracy constraints on the three-level weights `(α₂, β₂, γ₂)`. -/
def SatisfiesME2Accuracy (α₂ β₂ γ₂ : ℝ) : Prop := α₂ + β₂ + γ₂ = 1 ∧ α₂ - γ₂ = 0
theorem satisfiesME2Accuracy_def (α₂ β₂ γ₂ : ℝ) :
    SatisfiesME2Accuracy α₂ β₂ γ₂ = (α₂ + β₂ + γ₂ = 1 ∧ α₂ - γ₂ = 0) := by rfl
@[simp, grind =] theorem satisfiesME2Accuracy_iff (α₂ β₂ γ₂ : ℝ) :
    SatisfiesME2Accuracy α₂ β₂ γ₂ ↔ α₂ + β₂ + γ₂ = 1 ∧ α₂ - γ₂ = 0 := by rfl

/-- Single-parameter characterization of second-order accurate three-level ME weights. -/
theorem satisfiesME2Accuracy_param_iff (α₂ β₂ γ₂ : ℝ) :
    SatisfiesME2Accuracy α₂ β₂ γ₂ ↔ γ₂ = α₂ ∧ β₂ = 1 - 2 * α₂ := by
  rw [satisfiesME2Accuracy_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; exact ⟨by ring, by ring⟩⟩

/-- Every parameter `α₂ : ℝ` yields a second-order accurate IME2 triple `(α₂, 1 - 2 α₂, α₂)`. -/
theorem satisfiesME2Accuracy_ime2 (α₂ : ℝ) : SatisfiesME2Accuracy α₂ (1 - 2 * α₂) α₂ :=
  (satisfiesME2Accuracy_param_iff α₂ (1 - 2 * α₂) α₂).mpr ⟨rfl, rfl⟩

/-- Fourth-order temporal accuracy constraints on `(α₂, β₂, γ₂, α₄, β₄, γ₄)`. -/
def SatisfiesME4Accuracy (α₂ β₂ γ₂ α₄ β₄ γ₄ : ℝ) : Prop :=
  α₂ + β₂ + γ₂ = 1 ∧ α₂ - γ₂ = 0 ∧ α₄ - γ₄ = 0 ∧ (1 / 2) * (α₂ + γ₂) - (α₄ + γ₄) - β₄ = 1 / 12
theorem satisfiesME4Accuracy_def (α₂ β₂ γ₂ α₄ β₄ γ₄ : ℝ) :
    SatisfiesME4Accuracy α₂ β₂ γ₂ α₄ β₄ γ₄ = (α₂ + β₂ + γ₂ = 1 ∧ α₂ - γ₂ = 0 ∧ α₄ - γ₄ = 0 ∧
      (1 / 2) * (α₂ + γ₂) - (α₄ + γ₄) - β₄ = 1 / 12) := by rfl
@[simp, grind =] theorem satisfiesME4Accuracy_iff (α₂ β₂ γ₂ α₄ β₄ γ₄ : ℝ) :
    SatisfiesME4Accuracy α₂ β₂ γ₂ α₄ β₄ γ₄ ↔ α₂ + β₂ + γ₂ = 1 ∧ α₂ - γ₂ = 0 ∧ α₄ - γ₄ = 0 ∧
      (1 / 2) * (α₂ + γ₂) - (α₄ + γ₄) - β₄ = 1 / 12 := by rfl

/-- Two-parameter characterization of fourth-order accurate three-level ME weights. -/
theorem satisfiesME4Accuracy_param_iff (α₂ β₂ γ₂ α₄ β₄ γ₄ : ℝ) :
    SatisfiesME4Accuracy α₂ β₂ γ₂ α₄ β₄ γ₄ ↔
      γ₂ = α₂ ∧ β₂ = 1 - 2 * α₂ ∧ γ₄ = α₄ ∧ β₄ = α₂ - 2 * α₄ - 1 / 12 := by
  rw [satisfiesME4Accuracy_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ by rw [h1, h2, h3, h4]; refine ⟨by ring, by ring, by ring, by ring⟩⟩

/-- Every pair `(α₂, α₄)` yields fourth-order accurate IME4 weights. -/
theorem satisfiesME4Accuracy_ime4 (α₂ α₄ : ℝ) :
    SatisfiesME4Accuracy α₂ (1 - 2 * α₂) α₂ α₄ (α₂ - 2 * α₄ - 1 / 12) α₄ :=
  (satisfiesME4Accuracy_param_iff _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Weighted three-time-level average `α • uNext + β • uCurr + γ • uPrev`. -/
noncomputable def threeLevelAvg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α β γ : ℝ) (uNext uCurr uPrev : V) : V :=
  α • uNext + β • uCurr + γ • uPrev
theorem threeLevelAvg_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α β γ : ℝ) (uNext uCurr uPrev : V) :
    threeLevelAvg α β γ uNext uCurr uPrev = α • uNext + β • uCurr + γ • uPrev := by rfl
@[simp] theorem threeLevelAvg_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (α β γ : ℝ) :
    threeLevelAvg α β γ (0 : V) 0 0 = 0 := by simp [threeLevelAvg_def]
theorem threeLevelAvg_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α β γ : ℝ) (u₁ u₂ u₃ v₁ v₂ v₃ : V) :
    threeLevelAvg α β γ (u₁ + v₁) (u₂ + v₂) (u₃ + v₃) =
      threeLevelAvg α β γ u₁ u₂ u₃ + threeLevelAvg α β γ v₁ v₂ v₃ := by
  simp only [threeLevelAvg_def, smul_add]; abel
@[simp] theorem threeLevelAvg_apply_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] (α β γ : ℝ) (z₁ z₂ z₃ : ℂ) (v : V) :
    threeLevelAvg α β γ (z₁ • v) (z₂ • v) (z₃ • v) =
      ((α : ℂ) * z₁ + (β : ℂ) * z₂ + (γ : ℂ) * z₃) • v := by
  rw [threeLevelAvg_def, ← smul_assoc, ← smul_assoc, ← smul_assoc,
    Complex.real_smul, Complex.real_smul, Complex.real_smul, ← add_smul, ← add_smul]
@[simp] theorem threeLevelAvg_const {ι : Type*} (α β γ : ℝ) (z₁ z₂ z₃ : ℂ) :
    threeLevelAvg α β γ (fun _ : ι ↦ z₁) (fun _ ↦ z₂) (fun _ ↦ z₃) =
      fun _ ↦ (α : ℂ) * z₁ + (β : ℂ) * z₂ + (γ : ℂ) * z₃ := by
  ext i; simp [threeLevelAvg_def, Complex.real_smul]

/-- Time-reversal symmetry of `threeLevelAvg` when `α = γ`. -/
theorem threeLevelAvg_swap_eq_of_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {α β γ : ℝ} (h : α = γ) (uNext uCurr uPrev : V) :
    threeLevelAvg α β γ uPrev uCurr uNext = threeLevelAvg α β γ uNext uCurr uPrev := by
  rw [threeLevelAvg_def, threeLevelAvg_def, h]; abel

/-- Time-reversal equivariance of `NumericalAnalysis.centralSecondDiff` under `k ↦ -k`. -/
theorem centralSecondDiff_timeReverse {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    NumericalAnalysis.centralSecondDiff dt (fun k ↦ W (-k)) n =
      NumericalAnalysis.centralSecondDiff dt W (-n) := by
  rw [NumericalAnalysis.centralSecondDiff_def, NumericalAnalysis.centralSecondDiff_def]
  congr 1; rw [show -(n + 1) = -n - 1 by omega, show -(n - 1) = -n + 1 by omega]; abel

/-- Fourth-order Taylor expansion of `NumericalAnalysis.centralSecondDiff` for `C^6` functions:
`D_{+t} D_{-t} u(t) = u''(t) + (dt^2 / 12) u''''(t) + O(dt^4)`. -/
theorem centralSecondDiff_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) (t : ℝ) :
    (fun dt : ℝ ↦ NumericalAnalysis.centralSecondDiff dt (fun k : ℤ ↦ u (t + (k : ℝ) * dt)) 0 -
      (iteratedDeriv 2 u t + (dt ^ 2 / 12) * iteratedDeriv 4 u t))
      =O[𝓝[≠] 0] (fun dt ↦ dt ^ 4) := by
  have hO := NumericalAnalysis.evenCenteredDiff_one_taylor_isBigO hu t
  refine ((Asymptotics.isBigO_refl (fun dt : ℝ ↦ (dt ^ 2)⁻¹) (𝓝[≠] 0)).mul
    (hO.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
    rw [NumericalAnalysis.centralSecondDiff_def, NumericalAnalysis.evenCenteredDiff_one]
    simp only [Int.reduceAdd, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero,
      Int.reduceSub, Int.cast_neg, neg_one_mul, ← sub_eq_add_neg, smul_eq_mul, nsmul_eq_mul]
    field_simp; ring
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0); field_simp

/-- Fourth-order Taylor expansion of `threeLevelAvg` under `SatisfiesME2Accuracy`:
`α₂ u(t + dt) + β₂ u(t) + γ₂ u(t - dt) = u(t) + α₂ dt^2 u''(t) + O(dt^4)`. -/
theorem threeLevelAvg_me2_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    {α₂ β₂ γ₂ : ℝ} (hacc : SatisfiesME2Accuracy α₂ β₂ γ₂) (t : ℝ) :
    (fun dt : ℝ ↦ threeLevelAvg α₂ β₂ γ₂ (u (t + dt)) (u t) (u (t - dt)) -
      (u t + α₂ * dt ^ 2 * iteratedDeriv 2 u t)) =O[𝓝 0] (fun dt ↦ dt ^ 4) := by
  obtain ⟨hγ, hβ⟩ := (satisfiesME2Accuracy_param_iff α₂ β₂ γ₂).mp hacc
  have hu' : ContDiff ℝ (2 * (1 : ℕ) + 2) u := by convert hu using 1; norm_num
  refine ((NumericalAnalysis.evenCenteredDiff_taylor_isBigO (p := 1) (k := 1) hu' le_rfl
    t).const_mul_left α₂).congr_left fun dt ↦ ?_
  rw [Finset.Icc_self, Finset.sum_singleton, NumericalAnalysis.evenCenteredDiffPolyCoeff_self,
    NumericalAnalysis.evenCenteredDiff_one, threeLevelAvg_def, hγ, hβ]
  simp only [smul_eq_mul, nsmul_eq_mul]; ring

/-- Under `SatisfiesME4Accuracy`, `α₂ - (α₄ + β₄ + γ₄) = 1 / 12` cancels the `O(dt^2)` fourth-order
derivative term in `NumericalAnalysis.centralSecondDiff`, leaving an `O(dt^4)` remainder. -/
theorem centralSecondDiff_me4_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    {α₂ β₂ γ₂ α₄ β₄ γ₄ : ℝ} (hacc : SatisfiesME4Accuracy α₂ β₂ γ₂ α₄ β₄ γ₄) (t : ℝ) :
    (fun dt : ℝ ↦ NumericalAnalysis.centralSecondDiff dt (fun k : ℤ ↦ u (t + (k : ℝ) * dt)) 0 -
      (iteratedDeriv 2 u t + α₂ * dt ^ 2 * iteratedDeriv 4 u t -
        dt ^ 2 * (α₄ + β₄ + γ₄) * iteratedDeriv 4 u t)) =O[𝓝[≠] 0] (fun dt ↦ dt ^ 4) := by
  obtain ⟨_, _, hγ₄, hβ₄⟩ := (satisfiesME4Accuracy_param_iff α₂ β₂ γ₂ α₄ β₄ γ₄).mp hacc
  exact (centralSecondDiff_taylor_isBigO hu t).congr_left fun dt ↦ by rw [hγ₄, hβ₄]; ring

end TimeStepping

/-! ### 2. Spatial Discretization & Upwind Dissipation Operators -/

section SpatialOperators

/-- Forward divided spatial difference operator `D_{+x} U(j) = h⁻¹ (U(j + e) - U(j))`. -/
noncomputable def fwdSpaceDiff {M : Type*} [AddCommGroup M] (h : ℝ) (e : M) :
    (M → ℂ) →ₗ[ℂ] (M → ℂ) where
  toFun U j := (h : ℂ)⁻¹ * (U (j + e) - U j)
  map_add' _ _ := by ext j; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
@[simp, grind =] theorem fwdSpaceDiff_apply {M : Type*} [AddCommGroup M]
    (h : ℝ) (e : M) (U : M → ℂ) (j : M) :
    fwdSpaceDiff h e U j = (h : ℂ)⁻¹ * (U (j + e) - U j) := by rfl

/-- Backward divided spatial difference operator `D_{-x} U(j) = h⁻¹ (U(j) - U(j - e))`. -/
noncomputable def bwdSpaceDiff {M : Type*} [AddCommGroup M] (h : ℝ) (e : M) :
    (M → ℂ) →ₗ[ℂ] (M → ℂ) where
  toFun U j := (h : ℂ)⁻¹ * (U j - U (j - e))
  map_add' _ _ := by ext j; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
@[simp, grind =] theorem bwdSpaceDiff_apply {M : Type*} [AddCommGroup M]
    (h : ℝ) (e : M) (U : M → ℂ) (j : M) :
    bwdSpaceDiff h e U j = (h : ℂ)⁻¹ * (U j - U (j - e)) := by rfl

/-- Centered divided spatial difference operator `D_{0x} U(j) = (2 h)⁻¹ (U(j + e) - U(j - e))`. -/
noncomputable def centralSpaceDiff {M : Type*} [AddCommGroup M] (h : ℝ) (e : M) :
    (M → ℂ) →ₗ[ℂ] (M → ℂ) where
  toFun U j := ((2 * h : ℝ) : ℂ)⁻¹ * (U (j + e) - U (j - e))
  map_add' _ _ := by ext j; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
@[simp, grind =] theorem centralSpaceDiff_apply {M : Type*} [AddCommGroup M]
    (h : ℝ) (e : M) (U : M → ℂ) (j : M) :
    centralSpaceDiff h e U j = ((2 * h : ℝ) : ℂ)⁻¹ * (U (j + e) - U (j - e)) := by rfl

/-- Undivided forward spatial difference operator `Δ_{+x} U(j) = U(j + e) - U(j)`. -/
def undivFwdDiff {M : Type*} [AddCommGroup M] (e : M) : (M → ℂ) →ₗ[ℂ] (M → ℂ) where
  toFun U j := U (j + e) - U j
  map_add' _ _ := by ext j; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
@[simp, grind =] theorem undivFwdDiff_apply {M : Type*} [AddCommGroup M]
    (e : M) (U : M → ℂ) (j : M) : undivFwdDiff e U j = U (j + e) - U j := by rfl

/-- Undivided backward spatial difference operator `Δ_{-x} U(j) = U(j) - U(j - e)`. -/
def undivBwdDiff {M : Type*} [AddCommGroup M] (e : M) : (M → ℂ) →ₗ[ℂ] (M → ℂ) where
  toFun U j := U j - U (j - e)
  map_add' _ _ := by ext j; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
@[simp, grind =] theorem undivBwdDiff_apply {M : Type*} [AddCommGroup M]
    (e : M) (U : M → ℂ) (j : M) : undivBwdDiff e U j = U j - U (j - e) := by rfl

/-- Product of forward and backward divided differences equals `h⁻²` times `evenCenteredDiff 1`. -/
theorem fwdSpaceDiff_mul_bwdSpaceDiff_apply {M : Type*} [AddCommGroup M]
    (h : ℝ) (e : M) (U : M → ℂ) (j : M) :
    (fwdSpaceDiff h e * bwdSpaceDiff h e) U j =
      ((h : ℂ) ^ 2)⁻¹ * NumericalAnalysis.evenCenteredDiff 1 e U j := by
  simp only [mul_apply_eq_comp, fwdSpaceDiff_apply, bwdSpaceDiff_apply, add_sub_cancel_right,
    NumericalAnalysis.evenCenteredDiff_one, nsmul_eq_mul, Nat.cast_ofNat, ← inv_pow]; ring

/-- The `m`-th power `(D_{+x} D_{-x})^m` equals `h^(-2m)` times `evenCenteredDiff m`. -/
theorem fwdSpaceDiff_mul_bwdSpaceDiff_pow_apply {M : Type*} [AddCommGroup M]
    (h : ℝ) (e : M) (m : ℕ) (U : M → ℂ) (j : M) :
    ((fwdSpaceDiff h e * bwdSpaceDiff h e) ^ m) U j =
      ((h : ℂ) ^ (2 * m))⁻¹ * NumericalAnalysis.evenCenteredDiff m e U j := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, fwdSpaceDiff_mul_bwdSpaceDiff_apply,
      NumericalAnalysis.evenCenteredDiff_one, ih, ih, ih]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, NumericalAnalysis.evenCenteredDiff_succ,
      Nat.mul_succ, pow_add, mul_inv]; ring

/-- Product of undivided forward and backward differences equals `evenCenteredDiff 1`. -/
theorem undivFwdDiff_mul_undivBwdDiff_apply {M : Type*} [AddCommGroup M]
    (e : M) (U : M → ℂ) (j : M) :
    (undivFwdDiff e * undivBwdDiff e) U j = NumericalAnalysis.evenCenteredDiff 1 e U j := by
  simp only [mul_apply_eq_comp, undivFwdDiff_apply, undivBwdDiff_apply, add_sub_cancel_right,
    NumericalAnalysis.evenCenteredDiff_one, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- The `m`-th power `(-Δ_{+x} Δ_{-x})^m` equals `(-1)^m` times `evenCenteredDiff m`. -/
theorem neg_undivFwdDiff_mul_undivBwdDiff_pow_apply {M : Type*} [AddCommGroup M]
    (e : M) (m : ℕ) (U : M → ℂ) (j : M) :
    ((-(undivFwdDiff e * undivBwdDiff e)) ^ m) U j =
      (-1 : ℂ) ^ m * NumericalAnalysis.evenCenteredDiff m e U j := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, Pi.neg_apply,
      undivFwdDiff_mul_undivBwdDiff_apply, NumericalAnalysis.evenCenteredDiff_one, ih, ih, ih]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, NumericalAnalysis.evenCenteredDiff_succ, pow_succ]
    ring

/-- Compact `p`-th order spatial wave operator `L_{p,h}` on an additive Cartesian grid. -/
noncomputable def compactWaveOp {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (h : Fin nd → ℝ) (e : Fin nd → M) : (M → ℂ) →ₗ[ℂ] (M → ℂ) :=
  ∑ m ∈ Finset.range (p / 2), ((c ^ 2 * NumericalAnalysis.arsinhHalfSqCoeff (m + 1) : ℝ) : ℂ) •
    ∑ d : Fin nd, ((h d : ℂ) ^ (2 * m)) •
      ((fwdSpaceDiff (h d) (e d) * bwdSpaceDiff (h d) (e d)) ^ (m + 1))
theorem compactWaveOp_def {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (h : Fin nd → ℝ) (e : Fin nd → M) :
    compactWaveOp c p h e = ∑ m ∈ Finset.range (p / 2),
      ((c ^ 2 * NumericalAnalysis.arsinhHalfSqCoeff (m + 1) : ℝ) : ℂ) •
        ∑ d : Fin nd, ((h d : ℂ) ^ (2 * m)) •
          ((fwdSpaceDiff (h d) (e d) * bwdSpaceDiff (h d) (e d)) ^ (m + 1)) := by rfl

/-- Pointwise formula for `compactWaveOp c p h e` in terms of `evenCenteredDiff` when `h d ≠ 0`. -/
theorem compactWaveOp_apply {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) {h : Fin nd → ℝ} (hh : ∀ d, h d ≠ 0) (e : Fin nd → M) (U : M → ℂ) (j : M) :
    compactWaveOp c p h e U j = ∑ m ∈ Finset.range (p / 2),
      ((c ^ 2 * NumericalAnalysis.arsinhHalfSqCoeff (m + 1) : ℝ) : ℂ) *
        ∑ d : Fin nd, ((h d : ℂ) ^ 2)⁻¹ * NumericalAnalysis.evenCenteredDiff (m + 1) (e d) U j := by
  rw [compactWaveOp_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, fwdSpaceDiff_mul_bwdSpaceDiff_pow_apply]
  refine Finset.sum_congr rfl fun m _ ↦ congr_arg _ (Finset.sum_congr rfl fun d _ ↦ ?_)
  have hd : (h d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh d)
  rw [Nat.mul_succ, pow_add, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero (2 * m) hd), one_mul]

/-- Explicit pointwise formula for the second-order spatial wave operator `compactWaveOp c 2`. -/
theorem compactWaveOp_two_apply {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (h : Fin nd → ℝ) (e : Fin nd → M) (U : M → ℂ) (j : M) :
    compactWaveOp c 2 h e U j = ((c ^ 2 : ℝ) : ℂ) * ∑ d : Fin nd, ((h d : ℂ) ^ 2)⁻¹ *
      NumericalAnalysis.evenCenteredDiff 1 (e d) U j := by
  rw [compactWaveOp_def, show (2 : ℕ) / 2 = 1 by norm_num, Finset.sum_range_one,
    NumericalAnalysis.arsinhHalfSqCoeff_one, mul_one, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, LinearMap.sum_apply, Finset.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_zero, pow_zero, one_smul, pow_one, fwdSpaceDiff_mul_bwdSpaceDiff_apply]

/-- Explicit pointwise formula for the fourth-order spatial wave operator `compactWaveOp c 4`. -/
theorem compactWaveOp_four_apply {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) {h : Fin nd → ℝ} (hh : ∀ d, h d ≠ 0) (e : Fin nd → M) (U : M → ℂ) (j : M) :
    compactWaveOp c 4 h e U j = ((c ^ 2 : ℝ) : ℂ) * ∑ d : Fin nd, ((h d : ℂ) ^ 2)⁻¹ *
      (NumericalAnalysis.evenCenteredDiff 1 (e d) U j -
        (1 / 12 : ℂ) * NumericalAnalysis.evenCenteredDiff 2 (e d) U j) := by
  rw [compactWaveOp_apply c 4 hh e U j, show (4 : ℕ) / 2 = 2 by norm_num,
    Finset.sum_range_succ, Finset.sum_range_one, NumericalAnalysis.arsinhHalfSqCoeff_one,
    NumericalAnalysis.arsinhHalfSqCoeff_two]
  push_cast; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Constant grid functions are annihilated by `compactWaveOp`. -/
@[simp] theorem compactWaveOp_const {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (h : Fin nd → ℝ) (e : Fin nd → M) (z : ℂ) :
    compactWaveOp c p h e (fun _ ↦ z) = 0 := by
  ext j; rw [compactWaveOp_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, fwdSpaceDiff_mul_bwdSpaceDiff_pow_apply,
    NumericalAnalysis.evenCenteredDiff_const (Nat.succ_pos _), mul_zero, Finset.sum_const_zero]

/-- Cartesian upwind dissipation operator `Q_p = ∑_d (c / h_d) (-Δ_{+x_d} Δ_{-x_d})^(p / 2 + 1)`. -/
noncomputable def upwindDissOp {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (h : Fin nd → ℝ) (e : Fin nd → M) : (M → ℂ) →ₗ[ℂ] (M → ℂ) :=
  ∑ d : Fin nd, ((c / h d : ℝ) : ℂ) • ((-(undivFwdDiff (e d) * undivBwdDiff (e d))) ^ (p / 2 + 1))
theorem upwindDissOp_def {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (h : Fin nd → ℝ) (e : Fin nd → M) :
    upwindDissOp c p h e = ∑ d : Fin nd,
      ((c / h d : ℝ) : ℂ) • ((-(undivFwdDiff (e d) * undivBwdDiff (e d))) ^ (p / 2 + 1)) := by rfl
@[simp, grind =] theorem upwindDissOp_apply {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (h : Fin nd → ℝ) (e : Fin nd → M) (U : M → ℂ) (j : M) :
    upwindDissOp c p h e U j = ∑ d : Fin nd, ((c / h d : ℝ) : ℂ) *
      ((-1 : ℂ) ^ (p / 2 + 1) * NumericalAnalysis.evenCenteredDiff (p / 2 + 1) (e d) U j) := by
  rw [upwindDissOp_def]; simp [neg_undivFwdDiff_mul_undivBwdDiff_pow_apply]

/-- Constant grid functions are annihilated by `upwindDissOp`. -/
@[simp] theorem upwindDissOp_const {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (h : Fin nd → ℝ) (e : Fin nd → M) (z : ℂ) :
    upwindDissOp c p h e (fun _ ↦ z) = 0 := by
  ext j; rw [upwindDissOp_apply, Pi.zero_apply]; refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [NumericalAnalysis.evenCenteredDiff_const (Nat.succ_pos _), mul_zero, mul_zero]

/-- Periodic `nd`-dimensional Cartesian grid `∏_{d} (ℤ / N_d ℤ)` discretizing `[0, 2π]^{nd}`. -/
abbrev PeriodicGrid (nd : ℕ) (N : Fin nd → ℕ) : Type := ∀ d : Fin nd, ZMod (N d)

/-- Periodic grid spacing `h_d = 2π / N_d` along coordinate direction `d`. -/
noncomputable def periodicGridSpacing {nd : ℕ} (N : Fin nd → ℕ) (d : Fin nd) : ℝ :=
  2 * Real.pi / (N d : ℝ)
theorem periodicGridSpacing_def {nd : ℕ} (N : Fin nd → ℕ) (d : Fin nd) :
    periodicGridSpacing N d = 2 * Real.pi / (N d : ℝ) := by rfl

/-- Positivity of `periodicGridSpacing N d` when `N d ≠ 0`. -/
theorem periodicGridSpacing_pos {nd : ℕ} (N : Fin nd → ℕ) (d : Fin nd) [NeZero (N d)] :
    0 < periodicGridSpacing N d := by
  rw [periodicGridSpacing_def]
  have hN : (0 : ℝ) < (N d : ℝ) := Nat.cast_pos.mpr (NeZero.pos (N d))
  positivity
theorem periodicGridSpacing_ne_zero {nd : ℕ} (N : Fin nd → ℕ) (d : Fin nd) [NeZero (N d)] :
    periodicGridSpacing N d ≠ 0 := (periodicGridSpacing_pos N d).ne'

/-- Unit basis vector `e_d` in coordinate direction `d` on `PeriodicGrid nd N`. -/
def periodicUnitVec {nd : ℕ} (N : Fin nd → ℕ) (d : Fin nd) : PeriodicGrid nd N := Pi.single d 1
theorem periodicUnitVec_def {nd : ℕ} (N : Fin nd → ℕ) (d : Fin nd) :
    periodicUnitVec N d = Pi.single d 1 := by rfl
@[simp] theorem periodicUnitVec_apply {nd : ℕ} (N : Fin nd → ℕ) (d d' : Fin nd) :
    periodicUnitVec N d d' = (Pi.single d 1 : PeriodicGrid nd N) d' := by rfl

/-- Compact `p`-th order spatial wave operator on `PeriodicGrid nd N`. -/
noncomputable def periodicWaveOp {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) :
    (PeriodicGrid nd N → ℂ) →ₗ[ℂ] (PeriodicGrid nd N → ℂ) :=
  compactWaveOp c p (periodicGridSpacing N) (periodicUnitVec N)
theorem periodicWaveOp_def {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) :
    periodicWaveOp N c p = compactWaveOp c p (periodicGridSpacing N) (periodicUnitVec N) := by rfl
@[simp] theorem periodicWaveOp_const {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) (z : ℂ) :
    periodicWaveOp N c p (fun _ ↦ z) = 0 :=
  compactWaveOp_const c p (periodicGridSpacing N) (periodicUnitVec N) z

/-- Upwind dissipation operator `Q_p` on `PeriodicGrid nd N`. -/
noncomputable def periodicUpwindOp {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) :
    (PeriodicGrid nd N → ℂ) →ₗ[ℂ] (PeriodicGrid nd N → ℂ) :=
  upwindDissOp c p (periodicGridSpacing N) (periodicUnitVec N)
theorem periodicUpwindOp_def {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) :
    periodicUpwindOp N c p = upwindDissOp c p (periodicGridSpacing N) (periodicUnitVec N) := by rfl
@[simp] theorem periodicUpwindOp_const {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) (z : ℂ) :
    periodicUpwindOp N c p (fun _ ↦ z) = 0 :=
  upwindDissOp_const c p (periodicGridSpacing N) (periodicUnitVec N) z

end SpatialOperators

/-! ### 3. Fourier Modes & Exact Operator Diagonalization on `PeriodicGrid nd N` -/

section FourierDiagonalization

/-- Discrete Fourier mode `j ↦ ∏_d exp(2π i j_d k_d / N_d)` on `PeriodicGrid nd N`
(defaulting any degenerate `N_d = 0` factor to `1`). -/
noncomputable def fourierMode {nd : ℕ} (N : Fin nd → ℕ) (k : PeriodicGrid nd N) :
    PeriodicGrid nd N → ℂ :=
  fun j ↦ ∏ d : Fin nd, if h : N d = 0 then 1 else @ZMod.stdAddChar (N d) ⟨h⟩ (j d * k d)
theorem fourierMode_def {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)] (k : PeriodicGrid nd N) :
    fourierMode N k = fun j ↦ ∏ d : Fin nd, ZMod.stdAddChar (j d * k d) := by
  ext j; refine Finset.prod_congr rfl fun d _ ↦ ?_
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (NeZero.ne (N d))
theorem fourierMode_apply {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k j : PeriodicGrid nd N) :
    fourierMode N k j = ∏ d : Fin nd, ZMod.stdAddChar (j d * k d) :=
  congr_fun (fourierMode_def N k) j

@[simp] theorem fourierMode_zero_left {nd : ℕ} (N : Fin nd → ℕ) (j : PeriodicGrid nd N) :
    fourierMode N 0 j = 1 := by
  change (∏ d : Fin nd, if h : N d = 0 then (1 : ℂ) else @ZMod.stdAddChar (N d) ⟨h⟩ (j d * 0)) = 1
  refine Finset.prod_eq_one fun d _ ↦ ?_
  split_ifs with h; · rfl
  let _ : NeZero (N d) := ⟨h⟩; simp

@[simp] theorem fourierMode_zero_right {nd : ℕ} (N : Fin nd → ℕ) (k : PeriodicGrid nd N) :
    fourierMode N k 0 = 1 := by
  change (∏ d : Fin nd, if h : N d = 0 then (1 : ℂ) else @ZMod.stdAddChar (N d) ⟨h⟩ (0 * k d)) = 1
  refine Finset.prod_eq_one fun d _ ↦ ?_
  split_ifs with h; · rfl
  let _ : NeZero (N d) := ⟨h⟩; simp

theorem fourierMode_symm {nd : ℕ} (N : Fin nd → ℕ) (k j : PeriodicGrid nd N) :
    fourierMode N k j = fourierMode N j k := by
  change (∏ d : Fin nd, if h : N d = 0 then (1 : ℂ) else @ZMod.stdAddChar (N d) ⟨h⟩ (j d * k d)) =
    ∏ d : Fin nd, if h : N d = 0 then (1 : ℂ) else @ZMod.stdAddChar (N d) ⟨h⟩ (k d * j d)
  exact Finset.prod_congr rfl fun d _ ↦ by rw [mul_comm]

theorem fourierMode_add_left {nd : ℕ} (N : Fin nd → ℕ) (k₁ k₂ j : PeriodicGrid nd N) :
    fourierMode N (k₁ + k₂) j = fourierMode N k₁ j * fourierMode N k₂ j := by
  change (∏ d : Fin nd, if h : N d = 0 then (1 : ℂ)
      else @ZMod.stdAddChar (N d) ⟨h⟩ (j d * (k₁ d + k₂ d))) =
    (∏ d : Fin nd, if h : N d = 0 then (1 : ℂ) else @ZMod.stdAddChar (N d) ⟨h⟩ (j d * k₁ d)) *
    (∏ d : Fin nd, if h : N d = 0 then (1 : ℂ) else @ZMod.stdAddChar (N d) ⟨h⟩ (j d * k₂ d))
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun d _ ↦ ?_
  split_ifs with h; · simp
  let _ : NeZero (N d) := ⟨h⟩; rw [mul_add, AddChar.map_add_eq_mul]

theorem fourierMode_add_right {nd : ℕ} (N : Fin nd → ℕ) (k j₁ j₂ : PeriodicGrid nd N) :
    fourierMode N k (j₁ + j₂) = fourierMode N k j₁ * fourierMode N k j₂ := by
  rw [fourierMode_symm, fourierMode_add_left, fourierMode_symm N j₁, fourierMode_symm N j₂]

theorem fourierMode_neg_left {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k j : PeriodicGrid nd N) : fourierMode N (-k) j = star (fourierMode N k j) := by
  rw [fourierMode_apply, fourierMode_apply, star_prod]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  simp only [Pi.neg_apply, mul_neg]
  have h1 := AddChar.norm_apply ZMod.stdAddChar (j d * k d)
  have hmul : ZMod.stdAddChar (-(j d * k d)) * ZMod.stdAddChar (j d * k d) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hstar : star (ZMod.stdAddChar (j d * k d)) * ZMod.stdAddChar (j d * k d) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, one_pow,
      Complex.ofReal_one]
  exact mul_right_cancel₀ (fun h0 ↦ by rw [h0, norm_zero] at h1; norm_num at h1)
    (hmul.trans hstar.symm)

/-- Unit modulus of every Fourier mode entry on `PeriodicGrid nd N`. -/
@[simp] theorem norm_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k j : PeriodicGrid nd N) : ‖fourierMode N k j‖ = 1 := by
  rw [fourierMode_apply, norm_prod]
  exact Finset.prod_eq_one fun d _ ↦ AddChar.norm_apply ZMod.stdAddChar (j d * k d)

/-- Every Fourier mode entry is nonzero when `[∀ d, NeZero (N d)]`. -/
theorem fourierMode_ne_zero {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k j : PeriodicGrid nd N) : fourierMode N k j ≠ 0 := by
  intro h0; have h1 := norm_fourierMode N k j; rw [h0, norm_zero] at h1; norm_num at h1

/-- Scalar multiples of `fourierMode N k` agree if and only if their scalars agree. -/
@[simp] theorem fourierMode_smul_eq_iff {nd : ℕ} (N : Fin nd → ℕ)
    (k : PeriodicGrid nd N) (z₁ z₂ : ℂ) :
    (fun j ↦ z₁ * fourierMode N k j) = (fun j ↦ z₂ * fourierMode N k j) ↔ z₁ = z₂ :=
  ⟨fun h ↦ by simpa using congr_fun h 0, fun h ↦ by rw [h]⟩

/-- Module-scalar multiples `z • fourierMode N k` agree if and only if their scalars agree. -/
@[simp] theorem fourierMode_module_smul_eq_iff {nd : ℕ} (N : Fin nd → ℕ)
    (k : PeriodicGrid nd N) (z₁ z₂ : ℂ) :
    z₁ • fourierMode N k = z₂ • fourierMode N k ↔ z₁ = z₂ :=
  ⟨fun h ↦ by simpa using congr_fun h 0, fun h ↦ by rw [h]⟩

/-- Exponential plane-wave representation `e^{i k · x_j}` of `fourierMode N k j`. -/
theorem fourierMode_eq_exp {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k j : PeriodicGrid nd N) :
    fourierMode N k j = Complex.exp (Complex.I * ∑ d : Fin nd,
      ((k d).val : ℂ) * ((j d).val : ℂ) * (periodicGridSpacing N d : ℂ)) := by
  rw [fourierMode_apply, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  have hcast : j d * k d = ((((j d).val * (k d).val : ℕ) : ℤ) : ZMod (N d)) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe, periodicGridSpacing_def]; congr 1; push_cast; ring

/-- Character sum orthogonality of `fourierMode N k` over `PeriodicGrid nd N`. -/
theorem sum_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)] (k : PeriodicGrid nd N) :
    ∑ j : PeriodicGrid nd N, fourierMode N k j =
      if k = 0 then ∏ d : Fin nd, (N d : ℂ) else 0 := by
  have hprod : ∑ j : PeriodicGrid nd N, fourierMode N k j =
      ∏ d : Fin nd, ∑ x : ZMod (N d), ZMod.stdAddCharHom (k d) x := by
    simp_rw [fourierMode_apply, ← ZMod.stdAddCharHom_apply]
    exact (Fintype.prod_sum fun (d : Fin nd) (x : ZMod (N d)) ↦ ZMod.stdAddCharHom (k d) x).symm
  rw [hprod]; split_ifs with hk
  · subst hk; exact Finset.prod_congr rfl fun d _ ↦ by simp [ZMod.card]
  · obtain ⟨d₀, hd₀⟩ := Function.ne_iff.mp hk
    refine Finset.prod_eq_zero (Finset.mem_univ d₀) (AddChar.sum_eq_zero_iff_ne_zero.mpr fun h0 ↦
      hd₀ (ZMod.stdAddCharHom_injective (h0.trans ZMod.stdAddCharHom_zero.symm)))

/-- Completeness of `fourierMode` on `PeriodicGrid nd N`: a grid function orthogonal to every
Fourier mode vanishes identically. -/
theorem eq_zero_of_forall_sum_mul_star_fourierMode_eq_zero {nd : ℕ} (N : Fin nd → ℕ)
    [∀ d, NeZero (N d)] {f : PeriodicGrid nd N → ℂ}
    (hf : ∀ k : PeriodicGrid nd N, ∑ j : PeriodicGrid nd N, f j * star (fourierMode N k j) = 0) :
    f = 0 := by
  ext j₀
  have hsum : ∑ k : PeriodicGrid nd N,
      (∑ j : PeriodicGrid nd N, f j * star (fourierMode N k j)) * fourierMode N k j₀ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hf k, zero_mul]
  have hcongr : ∀ j k : PeriodicGrid nd N,
      star (fourierMode N k j) * fourierMode N k j₀ = fourierMode N (j₀ - j) k := fun j k ↦ by
    rw [← fourierMode_neg_left N k j, fourierMode_symm N (-k) j, fourierMode_symm N k j₀,
      fourierMode_apply, fourierMode_apply, fourierMode_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    simp only [Pi.neg_apply, Pi.sub_apply, ← AddChar.map_add_eq_mul]
    exact congr_arg ZMod.stdAddChar (by ring)
  have heval : ∑ k : PeriodicGrid nd N,
        (∑ j : PeriodicGrid nd N, f j * star (fourierMode N k j)) * fourierMode N k j₀ =
        (∏ d : Fin nd, (N d : ℂ)) * f j₀ := by
    calc ∑ k : PeriodicGrid nd N,
          (∑ j : PeriodicGrid nd N, f j * star (fourierMode N k j)) * fourierMode N k j₀
      _ = ∑ j : PeriodicGrid nd N, f j *
            ∑ k : PeriodicGrid nd N, (star (fourierMode N k j) * fourierMode N k j₀) := by
          simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ j : PeriodicGrid nd N, f j *
            (if j₀ - j = 0 then ∏ d : Fin nd, (N d : ℂ) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by simp_rw [hcongr j, sum_fourierMode]
      _ = (∏ d : Fin nd, (N d : ℂ)) * f j₀ := by simp [sub_eq_zero, mul_comm]
  rw [heval] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun d _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (N d)))

/-- Directional Laplacian Fourier symbol `4 sin²(π k_d / N_d)` along axis `d`. -/
noncomputable def modeFactor {nd : ℕ} (N : Fin nd → ℕ) (k : PeriodicGrid nd N) (d : Fin nd) : ℝ :=
  Matrix.periodicLaplacianEig (N d) (k d)
theorem modeFactor_def {nd : ℕ} (N : Fin nd → ℕ) (k : PeriodicGrid nd N) (d : Fin nd) :
    modeFactor N k d = Matrix.periodicLaplacianEig (N d) (k d) := by rfl
@[simp] theorem modeFactor_zero {nd : ℕ} (N : Fin nd → ℕ) (d : Fin nd) : modeFactor N 0 d = 0 :=
  Matrix.periodicLaplacianEig_zero (N d)
theorem modeFactor_nonneg {nd : ℕ} (N : Fin nd → ℕ) (k : PeriodicGrid nd N) (d : Fin nd) :
    0 ≤ modeFactor N k d := Matrix.periodicLaplacianEig_nonneg (N d) (k d)
theorem modeFactor_le_four {nd : ℕ} (N : Fin nd → ℕ) (k : PeriodicGrid nd N) (d : Fin nd) :
    modeFactor N k d ≤ 4 := Matrix.periodicLaplacianEig_le_four (N d) (k d)
theorem modeFactor_pos {nd : ℕ} (N : Fin nd → ℕ) {k : PeriodicGrid nd N} {d : Fin nd}
    [NeZero (N d)] (hk : k d ≠ 0) : 0 < modeFactor N k d := Matrix.periodicLaplacianEig_pos hk

private lemma two_sub_stdAddChar_eq_modeFactor {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k : PeriodicGrid nd N) (d : Fin nd) :
    (2 : ℂ) - ZMod.stdAddChar (k d) - ZMod.stdAddChar (-k d) = (modeFactor N k d : ℂ) := by
  have hk : k d = (((k d).val : ℤ) : ZMod (N d)) := by simp
  have hadd : ZMod.stdAddChar (k d) + ZMod.stdAddChar (-k d) =
      (2 * Real.cos (2 * Real.pi * ((k d).val : ℝ) / (N d : ℝ)) : ℂ) := by
    conv_lhs => rw [hk, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    push_cast; rw [Complex.cos]
    rw [show 2 * (Real.pi : ℂ) * ((k d).val : ℂ) / (N d : ℂ) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I * ((k d).val : ℂ) / (N d : ℂ) by ring,
      show -(2 * (Real.pi : ℂ) * ((k d).val : ℂ) / (N d : ℂ)) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I * -((k d).val : ℂ) / (N d : ℂ) by ring]; ring
  rw [modeFactor_def, Matrix.periodicLaplacianEig_eq_two_sub_two_cos, Complex.ofReal_sub,
    Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -hadd

private lemma fourierMode_periodicUnitVec {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k : PeriodicGrid nd N) (d : Fin nd) :
    fourierMode N k (periodicUnitVec N d) = ZMod.stdAddChar (k d) := by
  classical
  rw [fourierMode_apply, Finset.prod_eq_single d
    (fun d' _ hd' ↦ by simp [Pi.single_eq_of_ne hd']) (fun hd ↦ absurd (Finset.mem_univ d) hd)]
  simp

private lemma fourierMode_neg_periodicUnitVec {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (k : PeriodicGrid nd N) (d : Fin nd) :
    fourierMode N k (-periodicUnitVec N d) = ZMod.stdAddChar (-k d) := by
  classical
  rw [fourierMode_apply, Finset.prod_eq_single d
    (fun d' _ hd' ↦ by simp [Pi.single_eq_of_ne hd']) (fun hd ↦ absurd (Finset.mem_univ d) hd)]
  simp

/-- Exact eigenvalue action of `NumericalAnalysis.evenCenteredDiff m` on `fourierMode N k`. -/
theorem evenCenteredDiff_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (m : ℕ) (d : Fin nd) (k j : PeriodicGrid nd N) :
    NumericalAnalysis.evenCenteredDiff m (periodicUnitVec N d) (fourierMode N k) j =
      ((-modeFactor N k d : ℝ) : ℂ) ^ m * fourierMode N k j := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [NumericalAnalysis.evenCenteredDiff_succ, ih, ih, ih,
      sub_eq_add_neg (j : PeriodicGrid nd N), fourierMode_add_right, fourierMode_add_right,
      fourierMode_periodicUnitVec, fourierMode_neg_periodicUnitVec]
    have hstep := two_sub_stdAddChar_eq_modeFactor N k d
    simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_succ, Complex.ofReal_neg]
    linear_combination -((-(modeFactor N k d : ℂ)) ^ m * fourierMode N k j) * hstep

/-- Negated Fourier symbol `-L̂_{p,h}(k) ≥ 0` of `periodicWaveOp N c p` on mode `k`. -/
noncomputable def waveSymbolNeg {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ)
    (k : PeriodicGrid nd N) : ℝ :=
  ∑ m ∈ Finset.range (p / 2), (-1 : ℝ) ^ m * NumericalAnalysis.arsinhHalfSqCoeff (m + 1) * c ^ 2 *
    ∑ d : Fin nd, modeFactor N k d ^ (m + 1) / periodicGridSpacing N d ^ 2
theorem waveSymbolNeg_def {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) (k : PeriodicGrid nd N) :
    waveSymbolNeg N c p k = ∑ m ∈ Finset.range (p / 2),
      (-1 : ℝ) ^ m * NumericalAnalysis.arsinhHalfSqCoeff (m + 1) * c ^ 2 *
        ∑ d : Fin nd, modeFactor N k d ^ (m + 1) / periodicGridSpacing N d ^ 2 := by rfl
@[simp] theorem waveSymbolNeg_zero_mode {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) :
    waveSymbolNeg N c p 0 = 0 := by simp [waveSymbolNeg_def]

/-- Explicit `p = 2` wave symbol `-L̂_{2,h}(k) = c² ∑_d modeFactor_d / h_d²`. -/
theorem waveSymbolNeg_two_eq {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (k : PeriodicGrid nd N) :
    waveSymbolNeg N c 2 k =
      c ^ 2 * ∑ d : Fin nd, modeFactor N k d / periodicGridSpacing N d ^ 2 := by
  rw [waveSymbolNeg_def]; simp [NumericalAnalysis.arsinhHalfSqCoeff_one]

/-- Explicit `p = 4` wave symbol `-L̂_{4,h}(k)`. -/
theorem waveSymbolNeg_four_eq {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (k : PeriodicGrid nd N) :
    waveSymbolNeg N c 4 k = c ^ 2 * ∑ d : Fin nd,
      (modeFactor N k d + (1 / 12) * modeFactor N k d ^ 2) / periodicGridSpacing N d ^ 2 := by
  rw [waveSymbolNeg_def, show (4 : ℕ) / 2 = 2 by norm_num, Finset.sum_range_succ,
    Finset.sum_range_one, NumericalAnalysis.arsinhHalfSqCoeff_one,
    NumericalAnalysis.arsinhHalfSqCoeff_two]
  simp only [pow_zero, one_mul, pow_one, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Exact Fourier diagonalization of `periodicWaveOp`. -/
theorem periodicWaveOp_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) (p : ℕ) (k : PeriodicGrid nd N) :
    periodicWaveOp N c p (fourierMode N k) = (-(waveSymbolNeg N c p k : ℂ)) • fourierMode N k := by
  ext j
  rw [periodicWaveOp_def,
    compactWaveOp_apply c p (fun d ↦ periodicGridSpacing_ne_zero N d) (periodicUnitVec N),
    Pi.smul_apply, smul_eq_mul, waveSymbolNeg_def]
  push_cast; rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [evenCenteredDiff_fourierMode, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hpow : (-(modeFactor N k d : ℂ)) ^ (m + 1) =
      -((-1 : ℂ) ^ m * (modeFactor N k d : ℂ) ^ (m + 1)) := by
    rw [show (-(modeFactor N k d : ℂ)) = (-1 : ℂ) * (modeFactor N k d : ℂ) by ring, mul_pow,
      pow_succ (-1 : ℂ) m]; ring
  rw [Complex.ofReal_neg, hpow, div_eq_mul_inv]; ring

/-- Exact Fourier diagonalization of `(periodicWaveOp N c p)^2`. -/
theorem periodicWaveOp_sq_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) (p : ℕ) (k : PeriodicGrid nd N) :
    (periodicWaveOp N c p ^ 2) (fourierMode N k) =
      ((waveSymbolNeg N c p k ^ 2 : ℝ) : ℂ) • fourierMode N k := by
  rw [sq, mul_apply_eq_comp, periodicWaveOp_fourierMode, map_smul, periodicWaveOp_fourierMode,
    smul_smul, neg_mul_neg, ← sq, Complex.ofReal_pow]

theorem waveSymbolNeg_two_nonneg {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (k : PeriodicGrid nd N) :
    0 ≤ waveSymbolNeg N c 2 k := by
  rw [waveSymbolNeg_two_eq]
  exact mul_nonneg (sq_nonneg c)
    (Finset.sum_nonneg fun d _ ↦ div_nonneg (modeFactor_nonneg N k d) (sq_nonneg _))

theorem waveSymbolNeg_four_nonneg {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (k : PeriodicGrid nd N) :
    0 ≤ waveSymbolNeg N c 4 k := by
  rw [waveSymbolNeg_four_eq]; refine mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun d _ ↦ ?_)
  have hm := modeFactor_nonneg N k d; exact div_nonneg (by positivity) (sq_nonneg _)

/-- Lower comparison `-L̂_{2,h}(k) ≤ -L̂_{4,h}(k)`. -/
theorem waveSymbolNeg_two_le_four {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (k : PeriodicGrid nd N) :
    waveSymbolNeg N c 2 k ≤ waveSymbolNeg N c 4 k := by
  rw [waveSymbolNeg_two_eq, waveSymbolNeg_four_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ ?_) (sq_nonneg c)
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (modeFactor N k d)]) (sq_nonneg _)

/-- Sharp fourth-order / second-order symbol bound `-L̂_{4,h}(k) ≤ (4 / 3) (-L̂_{2,h}(k))`. -/
theorem waveSymbolNeg_four_le_four_thirds {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ)
    (k : PeriodicGrid nd N) : waveSymbolNeg N c 4 k ≤ (4 / 3) * waveSymbolNeg N c 2 k := by
  rw [waveSymbolNeg_two_eq, waveSymbolNeg_four_eq, mul_left_comm (4 / 3 : ℝ) (c ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d _ ↦ ?_; rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (by nlinarith [modeFactor_nonneg N k d, modeFactor_le_four N k d]) (sq_nonneg _)

/-- Nyquist upper bound `-L̂_{2,h}(k) ≤ 4 c² ∑_d 1 / h_d²`. -/
theorem waveSymbolNeg_two_le_four_mul_sum {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ)
    (k : PeriodicGrid nd N) :
    waveSymbolNeg N c 2 k ≤ 4 * (c ^ 2 * ∑ d : Fin nd, 1 / periodicGridSpacing N d ^ 2) := by
  rw [waveSymbolNeg_two_eq, mul_left_comm (4 : ℝ) (c ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d _ ↦ ?_; rw [mul_one_div]
  exact div_le_div_of_nonneg_right (modeFactor_le_four N k d) (sq_nonneg _)

/-- Strict positivity `-L̂_{2,h}(k) > 0` for nonzero wave-numbers `k ≠ 0` and `c > 0`. -/
theorem waveSymbolNeg_two_pos {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c : ℝ} (hc : 0 < c) {k : PeriodicGrid nd N} (hk : k ≠ 0) : 0 < waveSymbolNeg N c 2 k := by
  obtain ⟨d₀, hd₀⟩ := Function.ne_iff.mp hk; rw [waveSymbolNeg_two_eq]
  exact mul_pos (sq_pos_of_pos hc) (Finset.sum_pos'
    (fun d _ ↦ div_nonneg (modeFactor_nonneg N k d) (sq_nonneg _)) ⟨d₀, Finset.mem_univ d₀,
      div_pos (modeFactor_pos N hd₀) (sq_pos_of_pos (periodicGridSpacing_pos N d₀))⟩)

/-- Strict positivity `-L̂_{4,h}(k) > 0` for nonzero wave-numbers `k ≠ 0` and `c > 0`. -/
theorem waveSymbolNeg_four_pos {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c : ℝ} (hc : 0 < c) {k : PeriodicGrid nd N} (hk : k ≠ 0) : 0 < waveSymbolNeg N c 4 k :=
  lt_of_lt_of_le (waveSymbolNeg_two_pos N hc hk) (waveSymbolNeg_two_le_four N c k)

/-- Fourier symbol `Q̂_p(k) = ∑_d (c / h_d) modeFactor_d^(p / 2 + 1)` of `periodicUpwindOp`. -/
noncomputable def upwindSymbol {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ)
    (k : PeriodicGrid nd N) : ℝ :=
  ∑ d : Fin nd, (c / periodicGridSpacing N d) * modeFactor N k d ^ (p / 2 + 1)
theorem upwindSymbol_def {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) (k : PeriodicGrid nd N) :
    upwindSymbol N c p k =
      ∑ d : Fin nd, (c / periodicGridSpacing N d) * modeFactor N k d ^ (p / 2 + 1) := by rfl
@[simp] theorem upwindSymbol_zero_mode {nd : ℕ} (N : Fin nd → ℕ) (c : ℝ) (p : ℕ) :
    upwindSymbol N c p 0 = 0 := by simp [upwindSymbol_def]

theorem upwindSymbol_nonneg {nd : ℕ} (N : Fin nd → ℕ) {c : ℝ} (hc : 0 ≤ c) (p : ℕ)
    (k : PeriodicGrid nd N) : 0 ≤ upwindSymbol N c p k := by
  rw [upwindSymbol_def]; refine Finset.sum_nonneg fun d _ ↦ ?_
  have hh : 0 ≤ periodicGridSpacing N d := by rw [periodicGridSpacing_def]; positivity
  exact mul_nonneg (div_nonneg hc hh) (pow_nonneg (modeFactor_nonneg N k d) _)

theorem upwindSymbol_pos {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c : ℝ} (hc : 0 < c) (p : ℕ) {k : PeriodicGrid nd N} (hk : k ≠ 0) :
    0 < upwindSymbol N c p k := by
  obtain ⟨d₀, hd₀⟩ := Function.ne_iff.mp hk; rw [upwindSymbol_def]
  exact Finset.sum_pos' (fun d _ ↦ mul_nonneg (div_nonneg hc.le (periodicGridSpacing_pos N d).le)
    (pow_nonneg (modeFactor_nonneg N k d) _)) ⟨d₀, Finset.mem_univ d₀,
      mul_pos (div_pos hc (periodicGridSpacing_pos N d₀)) (pow_pos (modeFactor_pos N hd₀) _)⟩

/-- Exact Fourier diagonalization of `periodicUpwindOp`. -/
theorem periodicUpwindOp_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) (p : ℕ) (k : PeriodicGrid nd N) :
    periodicUpwindOp N c p (fourierMode N k) = (upwindSymbol N c p k : ℂ) • fourierMode N k := by
  ext j; rw [periodicUpwindOp_def, upwindDissOp_apply, Pi.smul_apply, smul_eq_mul, upwindSymbol_def]
  push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [evenCenteredDiff_fourierMode, Complex.ofReal_neg, ← mul_assoc ((-1 : ℂ) ^ (p / 2 + 1)),
    ← mul_pow (-1 : ℂ) (-(modeFactor N k d : ℂ)) (p / 2 + 1)]; ring

/-- Directional Courant-Friedrichs-Lewy parameter `λ_{x_d} = c dt / h_d`. -/
noncomputable def cflCoord {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (d : Fin nd) : ℝ :=
  c * dt / periodicGridSpacing N d
theorem cflCoord_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (d : Fin nd) :
    cflCoord N c dt d = c * dt / periodicGridSpacing N d := by rfl
theorem cflCoord_nonneg {nd : ℕ} (N : Fin nd → ℕ) (d : Fin nd) [NeZero (N d)]
    {c dt : ℝ} (hc : 0 ≤ c) (hdt : 0 ≤ dt) : 0 ≤ cflCoord N c dt d :=
  div_nonneg (mul_nonneg hc hdt) (periodicGridSpacing_pos N d).le
theorem cflCoord_pos {nd : ℕ} (N : Fin nd → ℕ) (d : Fin nd) [NeZero (N d)]
    {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt) : 0 < cflCoord N c dt d :=
  div_pos (mul_pos hc hdt) (periodicGridSpacing_pos N d)

/-- Sharp Nyquist bound `(dt / 2) * upwindSymbol N c p k ≤ 2^(p + 1) ∑_d cflCoord N c dt d`
for even spatial orders `p`. -/
theorem half_dt_mul_upwindSymbol_le {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {c dt : ℝ} (hc : 0 ≤ c) (hdt : 0 ≤ dt) {p : ℕ} (hp : Even p) (k : PeriodicGrid nd N) :
    (dt / 2) * upwindSymbol N c p k ≤ 2 ^ (p + 1) * ∑ d : Fin nd, cflCoord N c dt d := by
  obtain ⟨m, rfl⟩ := hp
  rw [upwindSymbol_def, show (m + m) / 2 = m by omega, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hpow := pow_le_pow_left₀ (modeFactor_nonneg N k d) (modeFactor_le_four N k d) (m + 1)
  have h2 : ((4 : ℝ) ^ (m + 1)) / 2 = (2 : ℝ) ^ (m + m + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * (m + 1) = (m + m + 1) + 1 by omega, pow_succ]; ring
  rw [show (dt / 2) * (c / periodicGridSpacing N d * modeFactor N k d ^ (m + 1)) =
      cflCoord N c dt d * (modeFactor N k d ^ (m + 1) / 2) by rw [cflCoord_def]; ring,
    mul_comm ((2 : ℝ) ^ (m + m + 1)), ← h2]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by norm_num))
    (cflCoord_nonneg N d hc hdt)

/-- Mode evaluation of `timeSecondDiff` on `fun n j ↦ uHat n * fourierMode N k j`. -/
theorem timeSecondDiff_fourierMode {nd : ℕ} (N : Fin nd → ℕ) (dt : ℝ)
    (uHat : ℕ → ℂ) (k : PeriodicGrid nd N) (n : ℕ) :
    timeSecondDiff dt (fun m j ↦ uHat m * fourierMode N k j) n =
      (((dt ^ 2 : ℝ) : ℂ)⁻¹ * (uHat (n + 2) - 2 * uHat (n + 1) + uHat n)) • fourierMode N k := by
  ext j; rw [timeSecondDiff_pi_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.real_smul, Complex.ofReal_inv]; push_cast; ring

/-- Mode evaluation of `timeCentralDiff` on `fun n j ↦ uHat n * fourierMode N k j`. -/
theorem timeCentralDiff_fourierMode {nd : ℕ} (N : Fin nd → ℕ) (dt : ℝ)
    (uHat : ℕ → ℂ) (k : PeriodicGrid nd N) (n : ℕ) :
    timeCentralDiff dt (fun m j ↦ uHat m * fourierMode N k j) n =
      (((2 * dt : ℝ) : ℂ)⁻¹ * (uHat (n + 2) - uHat n)) • fourierMode N k := by
  ext j; rw [timeCentralDiff_pi_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv]; ring

/-- Mode evaluation of `threeLevelAvg` on `fourierMode N k`. -/
theorem threeLevelAvg_fourierMode {nd : ℕ} (N : Fin nd → ℕ) (α β γ : ℝ)
    (z₁ z₂ z₃ : ℂ) (k : PeriodicGrid nd N) :
    threeLevelAvg α β γ (fun j ↦ z₁ * fourierMode N k j) (fun j ↦ z₂ * fourierMode N k j)
        (fun j ↦ z₃ * fourierMode N k j) =
      ((α : ℂ) * z₁ + (β : ℂ) * z₂ + (γ : ℂ) * z₃) • fourierMode N k := by
  simpa only [Pi.smul_def, smul_eq_mul] using
    threeLevelAvg_apply_smul α β γ z₁ z₂ z₃ (fourierMode N k)

end FourierDiagonalization

/-! ### 4. Discrete Scheme Trajectory Predicates & Periodic Wave Stability -/

section DiscreteSchemes

/-- Spatial right-hand side `L_{2,h}(α₂ uNext + (1 - 2 α₂) uCurr + α₂ uPrev)` of IME2. -/
noncomputable def ime2SpatialRHS {nd : ℕ} (N : Fin nd → ℕ) (c α₂ : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) : PeriodicGrid nd N → ℂ :=
  periodicWaveOp N c 2 (threeLevelAvg α₂ (1 - 2 * α₂) α₂ uNext uCurr uPrev)
theorem ime2SpatialRHS_def {nd : ℕ} (N : Fin nd → ℕ) (c α₂ : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) : ime2SpatialRHS N c α₂ uNext uCurr uPrev =
      periodicWaveOp N c 2 (threeLevelAvg α₂ (1 - 2 * α₂) α₂ uNext uCurr uPrev) := by rfl
@[simp] theorem ime2SpatialRHS_const {nd : ℕ} (N : Fin nd → ℕ) (c α₂ : ℝ) (z₁ z₂ z₃ : ℂ) :
    ime2SpatialRHS N c α₂ (fun _ ↦ z₁) (fun _ ↦ z₂) (fun _ ↦ z₃) = 0 := by
  rw [ime2SpatialRHS_def, threeLevelAvg_const, periodicWaveOp_const]

/-- Mode evaluation of `ime2SpatialRHS` on `fourierMode N k`. -/
theorem ime2SpatialRHS_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c α₂ : ℝ) (z₁ z₂ z₃ : ℂ) (k : PeriodicGrid nd N) :
    ime2SpatialRHS N c α₂ (fun j ↦ z₁ * fourierMode N k j) (fun j ↦ z₂ * fourierMode N k j)
        (fun j ↦ z₃ * fourierMode N k j) = (-(waveSymbolNeg N c 2 k : ℂ) *
        ((α₂ : ℂ) * z₁ + ((1 - 2 * α₂ : ℝ) : ℂ) * z₂ + (α₂ : ℂ) * z₃)) • fourierMode N k := by
  rw [ime2SpatialRHS_def, threeLevelAvg_fourierMode, map_smul, periodicWaveOp_fourierMode,
    smul_smul, mul_comm]

/-- Spatial right-hand side of the fourth-order implicit modified equation scheme IME4. -/
noncomputable def ime4SpatialRHS {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) : PeriodicGrid nd N → ℂ :=
  periodicWaveOp N c 4 (threeLevelAvg α₂ (1 - 2 * α₂) α₂ uNext uCurr uPrev) - (dt ^ 2) •
    ((periodicWaveOp N c 2 ^ 2) (threeLevelAvg α₄ (α₂ - 2 * α₄ - 1 / 12) α₄ uNext uCurr uPrev))
theorem ime4SpatialRHS_def {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) : ime4SpatialRHS N c dt α₂ α₄ uNext uCurr uPrev =
      periodicWaveOp N c 4 (threeLevelAvg α₂ (1 - 2 * α₂) α₂ uNext uCurr uPrev) - (dt ^ 2) • ((
        periodicWaveOp N c 2 ^ 2)
          (threeLevelAvg α₄ (α₂ - 2 * α₄ - 1 / 12) α₄ uNext uCurr uPrev)) := by rfl
@[simp] theorem ime4SpatialRHS_const {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ) (z₁ z₂ z₃ : ℂ) :
    ime4SpatialRHS N c dt α₂ α₄ (fun _ ↦ z₁) (fun _ ↦ z₂) (fun _ ↦ z₃) = 0 := by
  rw [ime4SpatialRHS_def, threeLevelAvg_const, threeLevelAvg_const, periodicWaveOp_const,
    sq (periodicWaveOp N c 2), mul_apply_eq_comp, periodicWaveOp_const, map_zero, smul_zero,
    sub_zero]

/-- Mode evaluation of `ime4SpatialRHS` on `fourierMode N k`. -/
theorem ime4SpatialRHS_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt α₂ α₄ : ℝ) (z₁ z₂ z₃ : ℂ) (k : PeriodicGrid nd N) :
    ime4SpatialRHS N c dt α₂ α₄ (fun j ↦ z₁ * fourierMode N k j)
        (fun j ↦ z₂ * fourierMode N k j) (fun j ↦ z₃ * fourierMode N k j) =
      (-(waveSymbolNeg N c 4 k : ℂ) *
        ((α₂ : ℂ) * z₁ + ((1 - 2 * α₂ : ℝ) : ℂ) * z₂ + (α₂ : ℂ) * z₃) -
        ((dt ^ 2 * waveSymbolNeg N c 2 k ^ 2 : ℝ) : ℂ) *
          ((α₄ : ℂ) * z₁ + ((α₂ - 2 * α₄ - 1 / 12 : ℝ) : ℂ) * z₂ + (α₄ : ℂ) * z₃)) •
        fourierMode N k := by
  rw [ime4SpatialRHS_def, threeLevelAvg_fourierMode, threeLevelAvg_fourierMode, map_smul,
    map_smul, periodicWaveOp_fourierMode, periodicWaveOp_sq_fourierMode,
    ← smul_assoc (dt ^ 2), Complex.real_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1; push_cast; ring

/-- Unified spatial right-hand side `L_{α p}` selecting `ime2SpatialRHS` for `p = 2` and
`ime4SpatialRHS` otherwise (in particular `p = 4`). -/
noncomputable def imeSpatialRHS {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) : PeriodicGrid nd N → ℂ :=
  if p = 2 then ime2SpatialRHS N c α₂ uNext uCurr uPrev
  else ime4SpatialRHS N c dt α₂ α₄ uNext uCurr uPrev
theorem imeSpatialRHS_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) :
    imeSpatialRHS N c dt p α₂ α₄ uNext uCurr uPrev = if p = 2 then
      ime2SpatialRHS N c α₂ uNext uCurr uPrev
      else ime4SpatialRHS N c dt α₂ α₄ uNext uCurr uPrev := by rfl
@[simp] theorem imeSpatialRHS_two {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) :
    imeSpatialRHS N c dt 2 α₂ α₄ uNext uCurr uPrev = ime2SpatialRHS N c α₂ uNext uCurr uPrev := by
  simp [imeSpatialRHS_def]
@[simp] theorem imeSpatialRHS_four {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (uNext uCurr uPrev : PeriodicGrid nd N → ℂ) :
    imeSpatialRHS N c dt 4 α₂ α₄ uNext uCurr uPrev =
      ime4SpatialRHS N c dt α₂ α₄ uNext uCurr uPrev := by simp [imeSpatialRHS_def]
theorem imeSpatialRHS_const {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ : ℝ)
    (z₁ z₂ z₃ : ℂ) :
    imeSpatialRHS N c dt p α₂ α₄ (fun _ ↦ z₁) (fun _ ↦ z₂) (fun _ ↦ z₃) = 0 := by
  rw [imeSpatialRHS_def]; split_ifs <;> simp

/-- Trajectory predicate for the second-order implicit modified equation scheme IME2. -/
def SatisfiesIME2 {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ : ℝ) (U : ℕ → PeriodicGrid nd N → ℂ) : Prop :=
  ∀ n : ℕ, timeSecondDiff dt U n = ime2SpatialRHS N c α₂ (U (n + 2)) (U (n + 1)) (U n)
theorem satisfiesIME2_def {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ : ℝ) (U : ℕ → PeriodicGrid nd N → ℂ) :
    SatisfiesIME2 N c dt α₂ U =
      (∀ n : ℕ, timeSecondDiff dt U n = ime2SpatialRHS N c α₂ (U (n + 2)) (U (n + 1)) (U n)) := by
  rfl
@[simp, grind =] theorem satisfiesIME2_iff {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : SatisfiesIME2 N c dt α₂ U ↔
      ∀ n : ℕ, timeSecondDiff dt U n = ime2SpatialRHS N c α₂ (U (n + 2)) (U (n + 1)) (U n) := by rfl

/-- Trajectory predicate for the fourth-order implicit modified equation scheme IME4. -/
def SatisfiesIME4 {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : Prop :=
  ∀ n : ℕ, timeSecondDiff dt U n = ime4SpatialRHS N c dt α₂ α₄ (U (n + 2)) (U (n + 1)) (U n)
theorem satisfiesIME4_def {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : SatisfiesIME4 N c dt α₂ α₄ U = (∀ n : ℕ,
      timeSecondDiff dt U n = ime4SpatialRHS N c dt α₂ α₄ (U (n + 2)) (U (n + 1)) (U n)) := by rfl
@[simp, grind =] theorem satisfiesIME4_iff {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : SatisfiesIME4 N c dt α₂ α₄ U ↔ ∀ n : ℕ,
      timeSecondDiff dt U n = ime4SpatialRHS N c dt α₂ α₄ (U (n + 2)) (U (n + 1)) (U n) := by rfl

/-- Unified non-dissipative three-level ME predictor trajectory predicate (`p = 2` or `p = 4`). -/
def SatisfiesMEPredictor {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : Prop :=
  ∀ n : ℕ, timeSecondDiff dt U n = imeSpatialRHS N c dt p α₂ α₄ (U (n + 2)) (U (n + 1)) (U n)
theorem satisfiesMEPredictor_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : SatisfiesMEPredictor N c dt p α₂ α₄ U = (∀ n : ℕ,
      timeSecondDiff dt U n = imeSpatialRHS N c dt p α₂ α₄ (U (n + 2)) (U (n + 1)) (U n)) := by rfl
theorem satisfiesMEPredictor_iff {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : SatisfiesMEPredictor N c dt p α₂ α₄ U ↔ ∀ n : ℕ,
      timeSecondDiff dt U n = imeSpatialRHS N c dt p α₂ α₄ (U (n + 2)) (U (n + 1)) (U n) := by rfl
@[simp] theorem satisfiesMEPredictor_two {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ) :
    SatisfiesMEPredictor N c dt 2 α₂ α₄ = SatisfiesIME2 N c dt α₂ := by
  ext U; simp [satisfiesMEPredictor_def]
@[simp] theorem satisfiesMEPredictor_four {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ) :
    SatisfiesMEPredictor N c dt 4 α₂ α₄ = SatisfiesIME4 N c dt α₂ α₄ := by
  ext U; simp [satisfiesMEPredictor_def]
theorem satisfiesMEPredictor_two_iff {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) :
    SatisfiesMEPredictor N c dt 2 α₂ α₄ U ↔ SatisfiesIME2 N c dt α₂ U := by
  rw [satisfiesMEPredictor_two]
theorem satisfiesMEPredictor_four_iff {nd : ℕ} (N : Fin nd → ℕ) (c dt α₂ α₄ : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) :
    SatisfiesMEPredictor N c dt 4 α₂ α₄ U ↔ SatisfiesIME4 N c dt α₂ α₄ U := by
  rw [satisfiesMEPredictor_four]

/-- Lower bound on `α₄` required for unconditional stability of IME4 given `α₂ ≥ 1 / 12`. -/
noncomputable def ime4Alpha4Bound (α₂ : ℝ) : ℝ :=
  if 1 / 4 ≤ α₂ then (1 / 4) * α₂ - 1 / 48 else (1 / 4) * α₂ - 1 / 48 + (8 / 9) * (1 / 4 - α₂) ^ 2
theorem ime4Alpha4Bound_def (α₂ : ℝ) : ime4Alpha4Bound α₂ = if 1 / 4 ≤ α₂ then (1 / 4) * α₂ - 1 / 48
    else (1 / 4) * α₂ - 1 / 48 + (8 / 9) * (1 / 4 - α₂) ^ 2 := by rfl
theorem ime4Alpha4Bound_of_quarter_le {α₂ : ℝ} (h : 1 / 4 ≤ α₂) :
    ime4Alpha4Bound α₂ = (1 / 4) * α₂ - 1 / 48 := by
  rw [ime4Alpha4Bound_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
theorem ime4Alpha4Bound_of_le_quarter {α₂ : ℝ} (h : α₂ ≤ 1 / 4) :
    ime4Alpha4Bound α₂ = (1 / 4) * α₂ - 1 / 48 + (8 / 9) * (1 / 4 - α₂) ^ 2 := by
  rw [ime4Alpha4Bound_def]; split_ifs with h'; · rw [le_antisymm h h']; norm_num
  · rfl
theorem ime4Alpha4Bound_nonneg {α₂ : ℝ} (h : 1 / 12 ≤ α₂) : 0 ≤ ime4Alpha4Bound α₂ := by
  rw [ime4Alpha4Bound_def]; split_ifs <;> nlinarith [sq_nonneg (1 / 4 - α₂)]

/-- Trajectory predicate for the monolithic upwind-dissipative scheme IME-UW. -/
def SatisfiesIMEUW {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ ν : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : Prop :=
  ∀ n : ℕ, timeSecondDiff dt U n = imeSpatialRHS N c dt p α₂ α₄ (U (n + 2)) (U (n + 1)) (U n) -
    ν • periodicUpwindOp N c p (timeCentralDiff dt U n)
theorem satisfiesIMEUW_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ ν : ℝ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : SatisfiesIMEUW N c dt p α₂ α₄ ν U = (∀ n : ℕ,
      timeSecondDiff dt U n = imeSpatialRHS N c dt p α₂ α₄ (U (n + 2)) (U (n + 1)) (U n) -
        ν • periodicUpwindOp N c p (timeCentralDiff dt U n)) := by rfl
@[simp, grind =] theorem satisfiesIMEUW_iff {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) (U : ℕ → PeriodicGrid nd N → ℂ) : SatisfiesIMEUW N c dt p α₂ α₄ ν U ↔ ∀ n : ℕ,
      timeSecondDiff dt U n = imeSpatialRHS N c dt p α₂ α₄ (U (n + 2)) (U (n + 1)) (U n) -
        ν • periodicUpwindOp N c p (timeCentralDiff dt U n) := by rfl

/-- Single explicit upwind correction stage `uStage - ν dt² Q_p ((uStage - uPrev) / (2 dt))`. -/
noncomputable def upwindCorrectorStep {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (ν : ℝ)
    (uPrev uStage : PeriodicGrid nd N → ℂ) : PeriodicGrid nd N → ℂ :=
  uStage - (ν * dt ^ 2) • periodicUpwindOp N c p ((2 * dt)⁻¹ • (uStage - uPrev))
theorem upwindCorrectorStep_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (ν : ℝ)
    (uPrev uStage : PeriodicGrid nd N → ℂ) : upwindCorrectorStep N c dt p ν uPrev uStage =
      uStage - (ν * dt ^ 2) • periodicUpwindOp N c p ((2 * dt)⁻¹ • (uStage - uPrev)) := by rfl
@[simp] theorem upwindCorrectorStep_const {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (ν : ℝ)
    (z₁ z₂ : ℂ) : upwindCorrectorStep N c dt p ν (fun _ ↦ z₁) (fun _ ↦ z₂) = fun _ ↦ z₂ := by
  have hconst : ((2 * dt)⁻¹ • ((fun _ : PeriodicGrid nd N ↦ z₂) - fun _ ↦ z₁)) =
      fun _ ↦ ((2 * dt)⁻¹ : ℝ) • (z₂ - z₁) := rfl
  rw [upwindCorrectorStep_def, hconst, periodicUpwindOp_const, smul_zero, sub_zero]

/-- Single-stage upwind amplification operator `R_p = I - (ν dt / 2) Q_p`. -/
noncomputable def upwindAmplificationOp {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (ν : ℝ) :
    (PeriodicGrid nd N → ℂ) →ₗ[ℂ] (PeriodicGrid nd N → ℂ) :=
  LinearMap.id - ((ν * dt / 2 : ℝ) : ℂ) • periodicUpwindOp N c p
theorem upwindAmplificationOp_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (ν : ℝ) :
    upwindAmplificationOp N c dt p ν =
      LinearMap.id - ((ν * dt / 2 : ℝ) : ℂ) • periodicUpwindOp N c p := by rfl
@[simp] theorem upwindAmplificationOp_apply {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (ν : ℝ)
    (U : PeriodicGrid nd N → ℂ) :
    upwindAmplificationOp N c dt p ν U = U - ((ν * dt / 2 : ℝ) : ℂ) • periodicUpwindOp N c p U := by
  rfl

/-- Trajectory predicate for the `n_u`-stage predictor-corrector upwind scheme IME-UW-PC. -/
def SatisfiesIMEUWPC {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ ν : ℝ) (n_u : ℕ)
    (U : ℕ → PeriodicGrid nd N → ℂ) : Prop :=
  ∀ n : ℕ, ∃ uPred : PeriodicGrid nd N → ℂ,
    (dt ^ 2)⁻¹ • (uPred - (2 : ℝ) • U (n + 1) + U n) =
      imeSpatialRHS N c dt p α₂ α₄ uPred (U (n + 1)) (U n) ∧
    U (n + 2) = (upwindCorrectorStep N c dt p ν (U n))^[n_u] uPred
theorem satisfiesIMEUWPC_def {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ) (α₂ α₄ ν : ℝ) (n_u : ℕ)
    (U : ℕ → PeriodicGrid nd N → ℂ) :
    SatisfiesIMEUWPC N c dt p α₂ α₄ ν n_u U = (∀ n : ℕ, ∃ uPred : PeriodicGrid nd N → ℂ,
      (dt ^ 2)⁻¹ • (uPred - (2 : ℝ) • U (n + 1) + U n) =
        imeSpatialRHS N c dt p α₂ α₄ uPred (U (n + 1)) (U n) ∧
      U (n + 2) = (upwindCorrectorStep N c dt p ν (U n))^[n_u] uPred) := by rfl
@[simp, grind =] theorem satisfiesIMEUWPC_iff {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (α₂ α₄ ν : ℝ) (n_u : ℕ) (U : ℕ → PeriodicGrid nd N → ℂ) :
    SatisfiesIMEUWPC N c dt p α₂ α₄ ν n_u U ↔ ∀ n : ℕ, ∃ uPred : PeriodicGrid nd N → ℂ,
      (dt ^ 2)⁻¹ • (uPred - (2 : ℝ) • U (n + 1) + U n) =
        imeSpatialRHS N c dt p α₂ α₄ uPred (U (n + 1)) (U n) ∧
      U (n + 2) = (upwindCorrectorStep N c dt p ν (U n))^[n_u] uPred := by rfl

/-- Parity stage factor `σ_{n_u}` (`2` when `n_u` is even, `1` when `n_u` is odd). -/
noncomputable def upwindStageFactor (n_u : ℕ) : ℝ := if Even n_u then 2 else 1
theorem upwindStageFactor_def (n_u : ℕ) : upwindStageFactor n_u = if Even n_u then 2 else 1 := by
  rfl
theorem upwindStageFactor_of_even {n_u : ℕ} (h : Even n_u) : upwindStageFactor n_u = 2 := by
  rw [upwindStageFactor_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
theorem upwindStageFactor_of_odd {n_u : ℕ} (h : Odd n_u) : upwindStageFactor n_u = 1 := by
  rw [upwindStageFactor_def, ite_eq_right_iff.mpr fun he ↦ absurd he (Nat.not_even_iff_odd.mpr h)]
theorem upwindStageFactor_pos (n_u : ℕ) : 0 < upwindStageFactor n_u := by
  rw [upwindStageFactor_def]; split_ifs <;> norm_num

/-- Von Neumann wave stability on `PeriodicGrid nd N`:
(1) every Fourier mode `k` admits a trajectory from any initial amplitudes `(u₀, u₁)`;
(2) no Fourier mode with nonzero wave-number `k ≠ 0` grows unboundedly in magnitude in time; and
(3) for zero wave-number `k = 0`, all linear-in-time modes `c₀ + c₁ (n dt)` are admitted. -/
def IsPeriodicWaveStable {nd : ℕ} {N : Fin nd → ℕ} (dt : ℝ)
    (S : (ℕ → PeriodicGrid nd N → ℂ) → Prop) : Prop :=
  (∀ (k : PeriodicGrid nd N) (u₀ u₁ : ℂ), ∃ uHat : ℕ → ℂ,
    uHat 0 = u₀ ∧ uHat 1 = u₁ ∧ S (fun n j ↦ uHat n * fourierMode N k j)) ∧
  (∀ (k : PeriodicGrid nd N), k ≠ 0 → ∀ uHat : ℕ → ℂ,
    S (fun n j ↦ uHat n * fourierMode N k j) → ∃ M : ℝ, ∀ n : ℕ, ‖uHat n‖ ≤ M) ∧
  (∀ c₀ c₁ : ℂ, S (fun n _ ↦ c₀ + c₁ * ((n : ℝ) * dt)))
theorem isPeriodicWaveStable_def {nd : ℕ} {N : Fin nd → ℕ} (dt : ℝ)
    (S : (ℕ → PeriodicGrid nd N → ℂ) → Prop) :
    IsPeriodicWaveStable dt S =
      ((∀ (k : PeriodicGrid nd N) (u₀ u₁ : ℂ), ∃ uHat : ℕ → ℂ,
        uHat 0 = u₀ ∧ uHat 1 = u₁ ∧ S (fun n j ↦ uHat n * fourierMode N k j)) ∧
      (∀ (k : PeriodicGrid nd N), k ≠ 0 → ∀ uHat : ℕ → ℂ,
        S (fun n j ↦ uHat n * fourierMode N k j) → ∃ M : ℝ, ∀ n : ℕ, ‖uHat n‖ ≤ M) ∧
      (∀ c₀ c₁ : ℂ, S (fun n _ ↦ c₀ + c₁ * ((n : ℝ) * dt)))) := by rfl
@[simp, grind =] theorem isPeriodicWaveStable_iff {nd : ℕ} {N : Fin nd → ℕ} (dt : ℝ)
    (S : (ℕ → PeriodicGrid nd N → ℂ) → Prop) :
    IsPeriodicWaveStable dt S ↔
      (∀ (k : PeriodicGrid nd N) (u₀ u₁ : ℂ), ∃ uHat : ℕ → ℂ,
        uHat 0 = u₀ ∧ uHat 1 = u₁ ∧ S (fun n j ↦ uHat n * fourierMode N k j)) ∧
      (∀ (k : PeriodicGrid nd N), k ≠ 0 → ∀ uHat : ℕ → ℂ,
        S (fun n j ↦ uHat n * fourierMode N k j) → ∃ M : ℝ, ∀ n : ℕ, ‖uHat n‖ ≤ M) ∧
      (∀ c₀ c₁ : ℂ, S (fun n _ ↦ c₀ + c₁ * ((n : ℝ) * dt))) := by rfl

end DiscreteSchemes

end Papers.arxiv_2404_14592
