module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.ModifiedShuOsher
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoDerivativeRungeKutta.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Stability Conditions and Two-Derivative Runge–Kutta Carriers

Core strong-stability predicates (`SatisfiesForwardEuler`, `SatisfiesDownwind`,
`SatisfiesSecondDerivative`, `SatisfiesTaylorSeries`, `SatisfiesExplicitNegDeriv`,
`SatisfiesImplicitNegDeriv`, `SatisfiesBackwardEuler`), strictly-lower nilpotent inversion bridges
over `Matrix.IsStrictlyLower` from `ModifiedShuOsher`, and multistage two-derivative Runge–Kutta
(`MDRKMethod`) carriers bridging canonical `TwoDerivativeButcherTableau` and `ButcherTableau` for
`arXiv:2412.15142v1` under standard Lean axioms.

## Main declarations

- Base strong-stability predicates and Remark 2 implications: `SatisfiesForwardEuler`,
  `SatisfiesDownwind`, `SatisfiesSecondDerivative`, `SatisfiesTaylorSeries`,
  `SatisfiesExplicitNegDeriv`, `SatisfiesImplicitNegDeriv`, `SatisfiesBackwardEuler`,
  `SatisfiesExplicitNegDeriv.satisfiesImplicitNegDeriv`,
  `SatisfiesForwardEuler.satisfiesBackwardEuler`.
- Strictly lower-triangular matrix inversion bridges (`ModifiedShuOsher`):
  `isUnit_one_sub_of_isStrictlyLower`, `isUnit_one_add_of_isStrictlyLower`,
  `one_sub_inv_mul_cancel`, `one_add_inv_mul_cancel`,
  `inv_one_add_eq_sum_pow_of_isStrictlyLower`, `isLower_inv_one_add_of_isStrictlyLower`,
  `inv_one_sub_diag_eq_one_of_isStrictlyLower`, `inv_one_add_diag_eq_one_of_isStrictlyLower`,
  `one_sub_inv_one_add_isStrictlyLower`, `inv_one_sub_nonneg_of_isStrictlyLower`.
- Two-derivative Runge–Kutta methods and bridges: `MDRKMethod`, `lastIdx`, `MDRKMethod.c`,
  `MDRKMethod.cdot`, `MDRKMethod.ofButcherTableau`, `MDRKMethod.toTwoDerivativeButcherTableau`,
  `MDRKMethod.ofTwoDerivativeButcherTableau`, `MDRKMethod.IsExplicit`,
  `MDRKMethod.isExplicit_iff_isStrictlyLower`, `MDRKMethod.IsStageSolution`,
  `MDRKMethod.toTwoDerivativeButcherTableau_isStageSolution_iff`, `MDRKMethod.explicitStages`,
  `MDRKMethod.explicitStep`, `MDRKMethod.augS`, `MDRKMethod.augSdot`,
  `MDRKMethod.isUnit_one_add_augS_add_augSdot`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`):
  - `\label{sec:SSP}` (`\eqref{FEcond}`, `\eqref{DWcond}`): `SatisfiesForwardEuler`,
    `SatisfiesDownwind`.
  - `\label{sec:RK-2D}` (`\eqref{MSMD}`, `\eqref{MSMDmatrix}`, `\eqref{SDcond}`, `\eqref{TScond}`,
    `\eqref{iNegative}`, `\eqref{BEcond}`): `MDRKMethod`, `SatisfiesSecondDerivative`,
    `SatisfiesTaylorSeries`, `SatisfiesExplicitNegDeriv`, `SatisfiesImplicitNegDeriv`,
    `SatisfiesBackwardEuler`.

## Formalization Notes

None in this module (B-series and Section 2–5 errata are documented in `OrderConditions.lean` and
downstream section modules).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

/-! ### Part 1: Base Strong-Stability Conditions -/

section StabilityConditions
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Forward Euler strong stability condition: `J (u + dt • F u) ≤ J u` for all
`dt ∈ [0, dtFE]` and `u : E`. -/
def SatisfiesForwardEuler (J : E → ℝ) (F : E → E) (dtFE : ℝ) : Prop :=
  ∀ dt ∈ Set.Icc 0 dtFE, ∀ u : E, J (u + dt • F u) ≤ J u

lemma satisfiesForwardEuler_def (J : E → ℝ) (F : E → E) (dtFE : ℝ) :
    SatisfiesForwardEuler J F dtFE =
      (∀ dt ∈ Set.Icc 0 dtFE, ∀ u : E, J (u + dt • F u) ≤ J u) := by rfl

@[simp, grind =] lemma satisfiesForwardEuler_iff {J : E → ℝ} {F : E → E} {dtFE : ℝ} :
    SatisfiesForwardEuler J F dtFE ↔
      ∀ dt ∈ Set.Icc 0 dtFE, ∀ u : E, J (u + dt • F u) ≤ J u := Iff.rfl

/-- Compatibility between `SatisfiesForwardEuler` and `forwardEulerStep`. -/
theorem satisfiesForwardEuler_iff_forwardEulerStep {J : E → ℝ} {F : E → E} {dtFE : ℝ} :
    SatisfiesForwardEuler J F dtFE ↔
      ∀ dt ∈ Set.Icc 0 dtFE, ∀ u : E, J (forwardEulerStep F dt u) ≤ J u := Iff.rfl

/-- Downwind first-order strong stability condition: `J (u - dt • Ftilde u) ≤ J u` for all
`dt ∈ [0, dtDW]` and `u : E`. -/
def SatisfiesDownwind (J : E → ℝ) (Ftilde : E → E) (dtDW : ℝ) : Prop :=
  ∀ dt ∈ Set.Icc 0 dtDW, ∀ u : E, J (u - dt • Ftilde u) ≤ J u

lemma satisfiesDownwind_def (J : E → ℝ) (Ftilde : E → E) (dtDW : ℝ) :
    SatisfiesDownwind J Ftilde dtDW =
      (∀ dt ∈ Set.Icc 0 dtDW, ∀ u : E, J (u - dt • Ftilde u) ≤ J u) := by rfl

@[simp, grind =] lemma satisfiesDownwind_iff {J : E → ℝ} {Ftilde : E → E} {dtDW : ℝ} :
    SatisfiesDownwind J Ftilde dtDW ↔
      ∀ dt ∈ Set.Icc 0 dtDW, ∀ u : E, J (u - dt • Ftilde u) ≤ J u := Iff.rfl

/-- Explicit second-derivative strong stability condition: `J (u + dt ^ 2 • Fdot u) ≤ J u` for all
`dt ∈ [0, dtSD]` and `u : E`. -/
def SatisfiesSecondDerivative (J : E → ℝ) (Fdot : E → E) (dtSD : ℝ) : Prop :=
  ∀ dt ∈ Set.Icc 0 dtSD, ∀ u : E, J (u + dt ^ 2 • Fdot u) ≤ J u

lemma satisfiesSecondDerivative_def (J : E → ℝ) (Fdot : E → E) (dtSD : ℝ) :
    SatisfiesSecondDerivative J Fdot dtSD =
      (∀ dt ∈ Set.Icc 0 dtSD, ∀ u : E, J (u + dt ^ 2 • Fdot u) ≤ J u) := by rfl

@[simp, grind =] lemma satisfiesSecondDerivative_iff {J : E → ℝ} {Fdot : E → E} {dtSD : ℝ} :
    SatisfiesSecondDerivative J Fdot dtSD ↔
      ∀ dt ∈ Set.Icc 0 dtSD, ∀ u : E, J (u + dt ^ 2 • Fdot u) ≤ J u := Iff.rfl

/-- Second-order Taylor-series strong stability condition:
`J (u + dt • F u + (dt ^ 2 / 2) • Fdot u) ≤ J u` for all `dt ∈ [0, dtTS]` and `u : E`. -/
def SatisfiesTaylorSeries (J : E → ℝ) (F Fdot : E → E) (dtTS : ℝ) : Prop :=
  ∀ dt ∈ Set.Icc 0 dtTS, ∀ u : E, J (u + dt • F u + (dt ^ 2 / 2) • Fdot u) ≤ J u

lemma satisfiesTaylorSeries_def (J : E → ℝ) (F Fdot : E → E) (dtTS : ℝ) :
    SatisfiesTaylorSeries J F Fdot dtTS =
      (∀ dt ∈ Set.Icc 0 dtTS, ∀ u : E, J (u + dt • F u + (dt ^ 2 / 2) • Fdot u) ≤ J u) := by rfl

@[simp, grind =] lemma satisfiesTaylorSeries_iff {J : E → ℝ} {F Fdot : E → E} {dtTS : ℝ} :
    SatisfiesTaylorSeries J F Fdot dtTS ↔
      ∀ dt ∈ Set.Icc 0 dtTS, ∀ u : E, J (u + dt • F u + (dt ^ 2 / 2) • Fdot u) ≤ J u := Iff.rfl

/-- Explicit negative second-derivative strong stability condition:
`J (u - dt ^ 2 • Fdot u) ≤ J u` for all `dt ∈ [0, dtND]` and `u : E`. -/
def SatisfiesExplicitNegDeriv (J : E → ℝ) (Fdot : E → E) (dtND : ℝ) : Prop :=
  ∀ dt ∈ Set.Icc 0 dtND, ∀ u : E, J (u - dt ^ 2 • Fdot u) ≤ J u

lemma satisfiesExplicitNegDeriv_def (J : E → ℝ) (Fdot : E → E) (dtND : ℝ) :
    SatisfiesExplicitNegDeriv J Fdot dtND =
      (∀ dt ∈ Set.Icc 0 dtND, ∀ u : E, J (u - dt ^ 2 • Fdot u) ≤ J u) := by rfl

@[simp, grind =] lemma satisfiesExplicitNegDeriv_iff {J : E → ℝ} {Fdot : E → E} {dtND : ℝ} :
    SatisfiesExplicitNegDeriv J Fdot dtND ↔
      ∀ dt ∈ Set.Icc 0 dtND, ∀ u : E, J (u - dt ^ 2 • Fdot u) ≤ J u := Iff.rfl

end StabilityConditions

section ImplicitStabilityConditions
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Unconditional implicit negative second-derivative strong stability condition: whenever
`dt > 0` and `y = u - dt ^ 2 • Fdot y`, one has `J y ≤ J u`. -/
def SatisfiesImplicitNegDeriv (J : E → ℝ) (Fdot : E → E) : Prop :=
  ∀ dt : ℝ, 0 < dt → ∀ u y : E, y = u - dt ^ 2 • Fdot y → J y ≤ J u

lemma satisfiesImplicitNegDeriv_def (J : E → ℝ) (Fdot : E → E) :
    SatisfiesImplicitNegDeriv J Fdot =
      (∀ dt : ℝ, 0 < dt → ∀ u y : E, y = u - dt ^ 2 • Fdot y → J y ≤ J u) := by rfl

@[simp, grind =] lemma satisfiesImplicitNegDeriv_iff {J : E → ℝ} {Fdot : E → E} :
    SatisfiesImplicitNegDeriv J Fdot ↔
      ∀ dt : ℝ, 0 < dt → ∀ u y : E, y = u - dt ^ 2 • Fdot y → J y ≤ J u := Iff.rfl

/-- Unconditional backward Euler strong stability condition: whenever `dt > 0` and
`y = u + dt • F y`, one has `J y ≤ J u`. -/
def SatisfiesBackwardEuler (J : E → ℝ) (F : E → E) : Prop :=
  ∀ dt : ℝ, 0 < dt → ∀ u y : E, y = u + dt • F y → J y ≤ J u

lemma satisfiesBackwardEuler_def (J : E → ℝ) (F : E → E) :
    SatisfiesBackwardEuler J F =
      (∀ dt : ℝ, 0 < dt → ∀ u y : E, y = u + dt • F y → J y ≤ J u) := by rfl

@[simp, grind =] lemma satisfiesBackwardEuler_iff {J : E → ℝ} {F : E → E} :
    SatisfiesBackwardEuler J F ↔
      ∀ dt : ℝ, 0 < dt → ∀ u y : E, y = u + dt • F y → J y ≤ J u := Iff.rfl

/-- The zero operator satisfies all explicit and implicit strong-stability conditions. -/
theorem zero_satisfies_all_stability (J : E → ℝ) (dt0 : ℝ) :
    SatisfiesForwardEuler J 0 dt0 ∧
      SatisfiesDownwind J 0 dt0 ∧
      SatisfiesSecondDerivative J 0 dt0 ∧
      SatisfiesTaylorSeries J 0 0 dt0 ∧
      SatisfiesExplicitNegDeriv J 0 dt0 ∧
      SatisfiesImplicitNegDeriv J 0 ∧
      SatisfiesBackwardEuler J 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro dt _ u <;> simp

private lemma convex_implicit_step_aux
    {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J) {r : ℝ} (hr : 0 < r) {u y w : E}
    (hcomb : y = (1 / (r + 1)) • u + (r / (r + 1)) • w) (hw : J w ≤ J y) : J y ≤ J u := by
  have hr1 : 0 < r + 1 := by positivity
  have hj := hJ.2 (Set.mem_univ u) (Set.mem_univ w)
    (by positivity : 0 ≤ 1 / (r + 1)) (by positivity : 0 ≤ r / (r + 1))
    (by have := hr1.ne'; field_simp; ring)
  rw [← hcomb] at hj
  simp only [smul_eq_mul] at hj
  have hle : J y ≤ 1 / (r + 1) * J u + r / (r + 1) * J y :=
    hj.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by positivity)))
  have hmul := mul_le_mul_of_nonneg_left hle hr1.le
  have hsimp : (r + 1) * (1 / (r + 1) * J u + r / (r + 1) * J y) = J u + r * J y := by
    have := hr1.ne'; field_simp
  linarith

/-- For any convex functional `J`, the explicit negative derivative condition with `dtND > 0`
implies the unconditional implicit negative derivative condition. -/
theorem SatisfiesExplicitNegDeriv.satisfiesImplicitNegDeriv {J : E → ℝ} {Fdot : E → E} {dtND : ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (hdtND : 0 < dtND)
    (hND : SatisfiesExplicitNegDeriv J Fdot dtND) :
    SatisfiesImplicitNegDeriv J Fdot := by
  intro dt hdt u y hy
  let r : ℝ := (dt / dtND) ^ 2 + 1
  have hr_pos : 0 < r := by positivity
  let s : ℝ := dt / Real.sqrt r
  have hs_le : s ≤ dtND := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hr_pos)]
    have hsq : dt ^ 2 ≤ (dtND * Real.sqrt r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr_pos.le]
      have h1 : (dt / dtND) ^ 2 ≤ r := by simp [r]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg dtND)
      have hne : dtND ≠ 0 := hdtND.ne'
      calc dt ^ 2 = dtND ^ 2 * (dt / dtND) ^ 2 := by field_simp
        _ ≤ dtND ^ 2 * r := h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  have hy' : dt ^ 2 • Fdot y = u - y := by
    have hsub := congrArg (u - ·) hy; rw [sub_sub_cancel] at hsub; exact hsub.symm
  have hs_sq : s ^ 2 = dt ^ 2 / r := by dsimp [s]; rw [div_pow, Real.sq_sqrt hr_pos.le]
  have hscal : r / (r + 1) * s ^ 2 = (1 / (r + 1)) * dt ^ 2 := by
    rw [hs_sq]; have := hr_pos.ne'; field_simp
  have hcomb : y = (1 / (r + 1)) • u + (r / (r + 1)) • (y - s ^ 2 • Fdot y) := by
    rw [smul_sub, smul_smul, hscal, ← smul_smul, hy']
    have hsum : 1 / (r + 1) + r / (r + 1) = 1 := by
      have : r + 1 ≠ 0 := by positivity
      field_simp; ring
    calc y = (1 / (r + 1) + r / (r + 1)) • y := by rw [hsum, one_smul]
      _ = (1 / (r + 1)) • u + ((r / (r + 1)) • y - (1 / (r + 1)) • (u - y)) := by module
  exact convex_implicit_step_aux hJ hr_pos hcomb
    (hND s ⟨div_nonneg hdt.le (Real.sqrt_nonneg r), hs_le⟩ y)

/-- For any convex functional `J`, the forward Euler condition with `dtFE > 0` implies the
unconditional backward Euler condition. -/
theorem SatisfiesForwardEuler.satisfiesBackwardEuler {J : E → ℝ} {F : E → E} {dtFE : ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (hdtFE : 0 < dtFE)
    (hFE : SatisfiesForwardEuler J F dtFE) :
    SatisfiesBackwardEuler J F := by
  intro dt hdt u y hy
  let r : ℝ := dt / dtFE + 1
  have hr_pos : 0 < r := by positivity
  have hs_mem : dt / r ∈ Set.Icc 0 dtFE := by
    refine ⟨div_nonneg hdt.le hr_pos.le, ?_⟩
    rw [div_le_iff₀ hr_pos]
    have h1 : dt / dtFE ≤ r := by simp [r]
    have h2 := mul_le_mul_of_nonneg_left h1 hdtFE.le
    have hne : dtFE ≠ 0 := hdtFE.ne'
    calc dt = dtFE * (dt / dtFE) := by field_simp
      _ ≤ dtFE * r := h2
  have hy' : dt • F y = y - u := by
    have hsub := congrArg (· - u) hy; rw [add_sub_cancel_left] at hsub; exact hsub.symm
  have hscal : r / (r + 1) * (dt / r) = (1 / (r + 1)) * dt := by
    have := hr_pos.ne'; field_simp
  have hcomb : y = (1 / (r + 1)) • u + (r / (r + 1)) • (y + (dt / r) • F y) := by
    rw [smul_add, smul_smul, hscal, ← smul_smul, hy']
    have hsum : 1 / (r + 1) + r / (r + 1) = 1 := by
      have : r + 1 ≠ 0 := by positivity
      field_simp; ring
    calc y = (1 / (r + 1) + r / (r + 1)) • y := by rw [hsum, one_smul]
      _ = (1 / (r + 1)) • u + ((r / (r + 1)) • y + (1 / (r + 1)) • (y - u)) := by module
  exact convex_implicit_step_aux hJ hr_pos hcomb (hFE (dt / r) hs_mem y)

end ImplicitStabilityConditions

section RealSanityChecks

/-- Negative sanity check: on `ℝ` with `abs`, `id` fails `SatisfiesForwardEuler` for every
`dtFE > 0`. -/
theorem not_satisfiesForwardEuler_abs_id {dtFE : ℝ} (hdt : 0 < dtFE) :
    ¬ SatisfiesForwardEuler abs (id : ℝ → ℝ) dtFE := by
  intro h
  have h1 := h dtFE ⟨hdt.le, le_rfl⟩ 1
  simp only [smul_eq_mul, id_eq, mul_one] at h1
  rw [abs_of_pos (by linarith), abs_one] at h1
  linarith

/-- Positive sanity check: on `ℝ` with `abs`, negation `fun x ↦ -x` satisfies
`SatisfiesBackwardEuler` unconditionally. -/
theorem satisfiesBackwardEuler_abs_neg :
    SatisfiesBackwardEuler abs (fun x : ℝ ↦ -x) := by
  intro dt hdt u y hy
  have heq : (1 + dt) * y = u := by simp only [smul_eq_mul] at hy; linarith
  have habs : |1 + dt| * |y| = |u| := by rw [← abs_mul, heq]
  rw [abs_of_pos (by linarith)] at habs
  nlinarith [abs_nonneg y]

end RealSanityChecks

/-! ### Part 2: Two-Derivative Runge–Kutta Carrier (`MDRKMethod`) -/

/-- An `s`-stage two-derivative Runge–Kutta method `(A, Adot, b, bdot)`. -/
@[ext]
structure MDRKMethod (s : ℕ) where
  /-- First-derivative `s × s` stage matrix `A = (a_{ij})`. -/
  A : Matrix (Fin s) (Fin s) ℝ
  /-- Second-derivative `s × s` stage matrix `Adot = (ȧ_{ij})`. -/
  Adot : Matrix (Fin s) (Fin s) ℝ
  /-- First-derivative quadrature weights `b = (b_j)`. -/
  b : Fin s → ℝ
  /-- Second-derivative quadrature weights `bdot = (ḃ_j)`. -/
  bdot : Fin s → ℝ

/-- Helper returning the final index `s - 1` of `Fin s` when `[NeZero s]`. -/
def lastIdx (s : ℕ) [NeZero s] : Fin s :=
  ⟨s - 1, Nat.sub_one_lt (NeZero.ne s)⟩

lemma lastIdx_def (s : ℕ) [NeZero s] :
    lastIdx s = ⟨s - 1, Nat.sub_one_lt (NeZero.ne s)⟩ := by rfl

@[simp, grind =] lemma val_lastIdx (s : ℕ) [NeZero s] :
    (lastIdx s).1 = s - 1 := by rfl

@[simp, grind =] lemma lastIdx_succ (n : ℕ) :
    lastIdx (n + 1) = Fin.last n := by rfl

section StrictLowerHelpers

lemma isStrictlyLower_neg {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsStrictlyLower) :
    (-L).IsStrictlyLower := fun i j hij ↦ by simp [hL i j hij]

/-- A matrix `1 - N` with `N.IsStrictlyLower` is invertible (`IsUnit`), via `ModifiedShuOsher`. -/
theorem isUnit_one_sub_of_isStrictlyLower {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.IsStrictlyLower) : IsUnit (1 - N) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_one_sub_of_isStrictlyLower hN)

/-- A matrix `1 + L` with `L.IsStrictlyLower` is invertible (`IsUnit`), via `ModifiedShuOsher`. -/
theorem isUnit_one_add_of_isStrictlyLower {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsStrictlyLower) : IsUnit (1 + L) := by
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + L = 1 - (-L) by simp [sub_neg_eq_add]]
  exact isUnit_one_sub_of_isStrictlyLower (isStrictlyLower_neg hL)

/-- `(1 - N)⁻¹ * (1 - N) = 1` and `(1 - N) * (1 - N)⁻¹ = 1` when `N.IsStrictlyLower`. -/
theorem one_sub_inv_mul_cancel {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.IsStrictlyLower) :
    (1 - N)⁻¹ * (1 - N) = 1 ∧ (1 - N) * (1 - N)⁻¹ = 1 :=
  ⟨Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_one_sub_of_isStrictlyLower hN),
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_one_sub_of_isStrictlyLower hN)⟩

/-- `(1 + L)⁻¹ * (1 + L) = 1` and `(1 + L) * (1 + L)⁻¹ = 1` when `L.IsStrictlyLower`. -/
theorem one_add_inv_mul_cancel {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsStrictlyLower) :
    (1 + L)⁻¹ * (1 + L) = 1 ∧ (1 + L) * (1 + L)⁻¹ = 1 := by
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + L = 1 - (-L) by simp [sub_neg_eq_add]]
  exact one_sub_inv_mul_cancel (isStrictlyLower_neg hL)

/-- Truncated Neumann series `(1 + L)⁻¹ = ∑ k ∈ Finset.range n, (-L) ^ k` when
`L.IsStrictlyLower`. -/
theorem inv_one_add_eq_sum_pow_of_isStrictlyLower {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsStrictlyLower) :
    (1 + L)⁻¹ = ∑ k ∈ Finset.range n, (-L) ^ k := by
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + L = 1 - (-L) by simp [sub_neg_eq_add]]
  exact Matrix.inv_one_sub_eq_sum_pow_of_isStrictlyLower (isStrictlyLower_neg hL)

/-- Strict upper entries of `(1 + L)⁻¹` vanish when `L.IsStrictlyLower`. -/
theorem isLower_inv_one_add_of_isStrictlyLower {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsStrictlyLower) {i j : Fin n} (hij : i < j) :
    (1 + L)⁻¹ i j = 0 := by
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + L = 1 - (-L) by simp [sub_neg_eq_add]]
  exact Matrix.isLower_inv_one_sub_of_isStrictlyLower (isStrictlyLower_neg hL) hij

/-- Diagonal entries of `(1 - N)⁻¹` equal `1` when `N.IsStrictlyLower`. -/
theorem inv_one_sub_diag_eq_one_of_isStrictlyLower {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.IsStrictlyLower) (i : Fin n) :
    (1 - N)⁻¹ i i = 1 := by
  rw [Matrix.inv_one_sub_eq_sum_pow_of_isStrictlyLower hN, Matrix.sum_apply]
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      exact Matrix.pow_apply_eq_zero_of_isStrictlyLower hN (by omega)
    · intro h0; simp at h0

/-- Diagonal entries of `(1 + L)⁻¹` equal `1` when `L.IsStrictlyLower`. -/
theorem inv_one_add_diag_eq_one_of_isStrictlyLower {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsStrictlyLower) (i : Fin n) :
    (1 + L)⁻¹ i i = 1 := by
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + L = 1 - (-L) by simp [sub_neg_eq_add]]
  exact inv_one_sub_diag_eq_one_of_isStrictlyLower (isStrictlyLower_neg hL) i

/-- Matrix `1 - (1 + L)⁻¹` is strictly lower triangular when `L.IsStrictlyLower`. -/
theorem one_sub_inv_one_add_isStrictlyLower {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsStrictlyLower) : (1 - (1 + L)⁻¹).IsStrictlyLower := by
  intro i j hij
  rw [Matrix.sub_apply]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [Matrix.one_apply_eq, inv_one_add_diag_eq_one_of_isStrictlyLower hL i, sub_self]
  · rw [Matrix.one_apply_ne hlt.ne, isLower_inv_one_add_of_isStrictlyLower hL hlt, sub_self]

/-- Entrywise non-negativity of `(1 - N)⁻¹` when `N.IsStrictlyLower` and `0 ≤ N`. -/
theorem inv_one_sub_nonneg_of_isStrictlyLower {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.IsStrictlyLower) (hnn : ∀ i j : Fin n, 0 ≤ N i j) :
    ∀ i j : Fin n, 0 ≤ (1 - N)⁻¹ i j := by
  have hpow : ∀ k : ℕ, ∀ i j : Fin n, 0 ≤ (N ^ k) i j := by
    intro k; induction k with
    | zero => intro i j; by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      intro i j; rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn i m) (ih m j)
  rw [Matrix.inv_one_sub_eq_sum_pow_of_isStrictlyLower hN]
  intro i j; rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun k _ ↦ hpow k i j

end StrictLowerHelpers

namespace MDRKMethod

section BasicAPI
variable {s : ℕ}

/-- First-derivative stage abscissa vector `c_i = ∑_j a_{ij}`. -/
def c (M : MDRKMethod s) (i : Fin s) : ℝ := ∑ j : Fin s, M.A i j

lemma c_def (M : MDRKMethod s) : M.c = fun i ↦ ∑ j : Fin s, M.A i j := by rfl

@[simp, grind =] lemma c_apply (M : MDRKMethod s) (i : Fin s) :
    M.c i = ∑ j : Fin s, M.A i j := by rfl

/-- Second-derivative stage abscissa vector `ċ_i = ∑_j ȧ_{ij}`. -/
def cdot (M : MDRKMethod s) (i : Fin s) : ℝ := ∑ j : Fin s, M.Adot i j

lemma cdot_def (M : MDRKMethod s) : M.cdot = fun i ↦ ∑ j : Fin s, M.Adot i j := by rfl

@[simp, grind =] lemma cdot_apply (M : MDRKMethod s) (i : Fin s) :
    M.cdot i = ∑ j : Fin s, M.Adot i j := by rfl

/-- Embeds a classical first-derivative `ButcherTableau s` into `MDRKMethod s` with `Adot = 0`
and `bdot = 0`. -/
def ofButcherTableau (T : ButcherTableau s) : MDRKMethod s where
  A := T.matrix
  Adot := 0
  b := T.weights
  bdot := 0

lemma ofButcherTableau_def (T : ButcherTableau s) :
    ofButcherTableau T = ⟨T.matrix, 0, T.weights, 0⟩ := by rfl

@[simp, grind =] lemma ofButcherTableau_A (T : ButcherTableau s) :
    (ofButcherTableau T).A = T.matrix := by rfl

@[simp, grind =] lemma ofButcherTableau_Adot (T : ButcherTableau s) :
    (ofButcherTableau T).Adot = 0 := by rfl

@[simp, grind =] lemma ofButcherTableau_b (T : ButcherTableau s) :
    (ofButcherTableau T).b = T.weights := by rfl

@[simp, grind =] lemma ofButcherTableau_bdot (T : ButcherTableau s) :
    (ofButcherTableau T).bdot = 0 := by rfl

/-- A classical `ButcherTableau` viewed as a two-derivative method has zero `cdot` abscissas. -/
@[grind =] theorem ofButcherTableau_cdot (T : ButcherTableau s) (i : Fin s) :
    (ofButcherTableau T).cdot i = 0 := by simp [cdot]

/-- For a node-consistent `ButcherTableau`, `(ofButcherTableau T).c = T.nodes`. -/
theorem ofButcherTableau_c_eq_nodes {T : ButcherTableau s} (hT : T.IsNodeConsistent) :
    (ofButcherTableau T).c = T.nodes := funext fun i ↦ (hT i).symm

/-- Canonical view of an `MDRKMethod s` as a `NumericalAnalysis.TwoDerivativeButcherTableau s`
with node-consistent `nodes = M.c`. -/
def toTwoDerivativeButcherTableau (M : MDRKMethod s) :
    NumericalAnalysis.TwoDerivativeButcherTableau s where
  matrix1 := M.A
  matrix2 := M.Adot
  weights1 := M.b
  weights2 := M.bdot
  nodes := M.c

lemma toTwoDerivativeButcherTableau_def (M : MDRKMethod s) :
    M.toTwoDerivativeButcherTableau = ⟨M.A, M.Adot, M.b, M.bdot, M.c⟩ := by rfl

@[simp, grind =] lemma toTwoDerivativeButcherTableau_matrix1 (M : MDRKMethod s) :
    M.toTwoDerivativeButcherTableau.matrix1 = M.A := by rfl

@[simp, grind =] lemma toTwoDerivativeButcherTableau_matrix2 (M : MDRKMethod s) :
    M.toTwoDerivativeButcherTableau.matrix2 = M.Adot := by rfl

@[simp, grind =] lemma toTwoDerivativeButcherTableau_weights1 (M : MDRKMethod s) :
    M.toTwoDerivativeButcherTableau.weights1 = M.b := by rfl

@[simp, grind =] lemma toTwoDerivativeButcherTableau_weights2 (M : MDRKMethod s) :
    M.toTwoDerivativeButcherTableau.weights2 = M.bdot := by rfl

@[simp, grind =] lemma toTwoDerivativeButcherTableau_nodes (M : MDRKMethod s) :
    M.toTwoDerivativeButcherTableau.nodes = M.c := by rfl

/-- Construct an `MDRKMethod s` from a canonical `NumericalAnalysis.TwoDerivativeButcherTableau`. -/
def ofTwoDerivativeButcherTableau (T : NumericalAnalysis.TwoDerivativeButcherTableau s) :
    MDRKMethod s where
  A := T.matrix1
  Adot := T.matrix2
  b := T.weights1
  bdot := T.weights2

@[simp, grind =] theorem ofTwoDerivativeButcherTableau_toTwoDerivativeButcherTableau
    (M : MDRKMethod s) :
    ofTwoDerivativeButcherTableau M.toTwoDerivativeButcherTableau = M := by
  ext <;> rfl

theorem toTwoDerivativeButcherTableau_ofTwoDerivativeButcherTableau
    {T : NumericalAnalysis.TwoDerivativeButcherTableau s} (hnc : T.IsNodeConsistent) :
    (ofTwoDerivativeButcherTableau T).toTwoDerivativeButcherTableau = T := by
  ext i j <;> try rfl
  exact (hnc i).symm

/-- `M.toTwoDerivativeButcherTableau` is always node-consistent. -/
theorem toTwoDerivativeButcherTableau_isNodeConsistent (M : MDRKMethod s) :
    M.toTwoDerivativeButcherTableau.IsNodeConsistent := fun _ ↦ rfl

/-- A two-derivative Runge–Kutta method is explicit if both `A` and `Adot` are strictly lower
triangular (`i ≤ j → A i j = 0 ∧ Adot i j = 0`). -/
def IsExplicit (M : MDRKMethod s) : Prop :=
  ∀ i j : Fin s, i ≤ j → M.A i j = 0 ∧ M.Adot i j = 0

lemma isExplicit_def (M : MDRKMethod s) :
    M.IsExplicit = (∀ i j : Fin s, i ≤ j → M.A i j = 0 ∧ M.Adot i j = 0) := by rfl

@[simp, grind =] lemma isExplicit_iff {M : MDRKMethod s} :
    M.IsExplicit ↔ ∀ i j : Fin s, i ≤ j → M.A i j = 0 ∧ M.Adot i j = 0 := Iff.rfl

/-- Characterization of `MDRKMethod.IsExplicit` via `Matrix.IsStrictlyLower`. -/
theorem isExplicit_iff_isStrictlyLower {M : MDRKMethod s} :
    M.IsExplicit ↔ M.A.IsStrictlyLower ∧ M.Adot.IsStrictlyLower := by
  simp only [isExplicit_iff, Matrix.isStrictlyLower_iff]
  exact ⟨fun h ↦ ⟨fun i j hij ↦ (h i j hij).1, fun i j hij ↦ (h i j hij).2⟩,
    fun ⟨h1, h2⟩ i j hij ↦ ⟨h1 i j hij, h2 i j hij⟩⟩

/-- Compatibility between `MDRKMethod.IsExplicit` and `TwoDerivativeButcherTableau.IsExplicit`. -/
@[grind =] theorem toTwoDerivativeButcherTableau_isExplicit_iff {M : MDRKMethod s} :
    M.toTwoDerivativeButcherTableau.IsExplicit ↔ M.IsExplicit := by
  simp [NumericalAnalysis.TwoDerivativeButcherTableau.isExplicit_iff, isExplicit_iff]

/-- Compatibility between `MDRKMethod.IsExplicit` and `ButcherTableau.IsExplicit`. -/
@[grind =] theorem isExplicit_ofButcherTableau_iff {T : ButcherTableau s} :
    (ofButcherTableau T).IsExplicit ↔ T.IsExplicit := by
  simp [isExplicit_iff, ButcherTableau.isExplicit_iff]

end BasicAPI

section StageEquations
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stage and step relation for an `s`-stage two-derivative Runge–Kutta method `M` applied to
operators `F, Fdot : E → E` with time step `dt` from `u0` producing stages `y` and next step
`u1`. -/
def IsStageSolution (M : MDRKMethod s) (F Fdot : E → E) (dt : ℝ) (u0 : E)
    (y : Fin s → E) (u1 : E) : Prop :=
  (∀ i : Fin s,
    y i = u0 + ∑ j : Fin s, (dt * M.A i j) • F (y j) +
      ∑ j : Fin s, (dt ^ 2 * M.Adot i j) • Fdot (y j)) ∧
    u1 = u0 + ∑ j : Fin s, (dt * M.b j) • F (y j) +
      ∑ j : Fin s, (dt ^ 2 * M.bdot j) • Fdot (y j)

lemma isStageSolution_def (M : MDRKMethod s) (F Fdot : E → E) (dt : ℝ) (u0 : E)
    (y : Fin s → E) (u1 : E) :
    M.IsStageSolution F Fdot dt u0 y u1 =
      ((∀ i : Fin s,
        y i = u0 + ∑ j : Fin s, (dt * M.A i j) • F (y j) +
          ∑ j : Fin s, (dt ^ 2 * M.Adot i j) • Fdot (y j)) ∧
        u1 = u0 + ∑ j : Fin s, (dt * M.b j) • F (y j) +
          ∑ j : Fin s, (dt ^ 2 * M.bdot j) • Fdot (y j)) := by rfl

@[simp, grind =] lemma isStageSolution_iff {M : MDRKMethod s} {F Fdot : E → E} {dt : ℝ}
    {u0 : E} {y : Fin s → E} {u1 : E} :
    M.IsStageSolution F Fdot dt u0 y u1 ↔
      (∀ i : Fin s,
        y i = u0 + ∑ j : Fin s, (dt * M.A i j) • F (y j) +
          ∑ j : Fin s, (dt ^ 2 * M.Adot i j) • Fdot (y j)) ∧
        u1 = u0 + ∑ j : Fin s, (dt * M.b j) • F (y j) +
          ∑ j : Fin s, (dt ^ 2 * M.bdot j) • Fdot (y j) := Iff.rfl

/-- Compatibility of `MDRKMethod.IsStageSolution` with autonomous
`TwoDerivativeButcherTableau.IsStageSolution` and `stageOut`. -/
theorem toTwoDerivativeButcherTableau_isStageSolution_iff (M : MDRKMethod s) (F Fdot : E → E)
    (t₀ dt : ℝ) (u0 : E) (y : Fin s → E) (u1 : E) :
    M.IsStageSolution F Fdot dt u0 y u1 ↔
      M.toTwoDerivativeButcherTableau.IsStageSolution (fun _ ↦ F) (fun _ ↦ Fdot) t₀ dt u0 y ∧
        u1 = M.toTwoDerivativeButcherTableau.stageOut (fun _ ↦ F) (fun _ ↦ Fdot) t₀ dt u0 y := by
  rw [isStageSolution_iff,
    NumericalAnalysis.TwoDerivativeButcherTableau.isStageSolution_iff_forall,
    NumericalAnalysis.TwoDerivativeButcherTableau.stageOut_apply]
  simp only [toTwoDerivativeButcherTableau_matrix1, toTwoDerivativeButcherTableau_matrix2,
    toTwoDerivativeButcherTableau_weights1, toTwoDerivativeButcherTableau_weights2,
    Finset.smul_sum, smul_smul]
  exact and_congr (forall_congr' fun _ ↦ eq_comm) Iff.rfl

/-- Compatibility of `ofButcherTableau` stage solutions with `ButcherTableau.IsStageSolution` and
`ButcherTableau.stageOut`. -/
theorem isStageSolution_ofButcherTableau_iff (T : ButcherTableau s) (F Fdot : E → E) (dt : ℝ)
    (u0 : E) (y : Fin s → E) (u1 : E) :
    (ofButcherTableau T).IsStageSolution F Fdot dt u0 y u1 ↔
      T.IsStageSolution F dt u0 y ∧ u1 = T.stageOut F dt u0 y := by
  rw [isStageSolution_iff, ButcherTableau.isStageSolution_iff_forall, ButcherTableau.stageOut_apply]
  simp only [ofButcherTableau_A, ofButcherTableau_Adot, ofButcherTableau_b, ofButcherTableau_bdot,
    Matrix.zero_apply, Pi.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero, add_zero,
    Finset.smul_sum, smul_smul]
  exact and_congr (forall_congr' fun _ ↦ eq_comm) Iff.rfl

private lemma sum_fin_lt_eq_filter {M_type : Type*} [AddCommMonoid M_type]
    (i : Fin s) (f : Fin s → M_type) :
    (∑ j : Fin i.1, f ⟨j.1, lt_trans j.2 i.2⟩) = ∑ j ∈ Finset.univ.filter (· < i), f j := by
  refine Finset.sum_bij (fun j _ ↦ ⟨j.1, lt_trans j.2 i.2⟩) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin s → ℕ) h)
  · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

/-- Forward-substitution stage evaluator for an explicit two-derivative Runge–Kutta method. -/
def explicitStages (M : MDRKMethod s) (F Fdot : E → E) (dt : ℝ) (u0 : E) (i : Fin s) : E :=
  u0 +
    ∑ j : Fin i.1, (dt * M.A i ⟨j.1, lt_trans j.2 i.2⟩) •
      F (explicitStages M F Fdot dt u0 ⟨j.1, lt_trans j.2 i.2⟩) +
    ∑ j : Fin i.1, (dt ^ 2 * M.Adot i ⟨j.1, lt_trans j.2 i.2⟩) •
      Fdot (explicitStages M F Fdot dt u0 ⟨j.1, lt_trans j.2 i.2⟩)
termination_by i.1

/-- Unfolding formula for `explicitStages` using sums over strictly earlier stages `j < i`. -/
theorem explicitStages_apply (M : MDRKMethod s) (F Fdot : E → E) (dt : ℝ) (u0 : E) (i : Fin s) :
    M.explicitStages F Fdot dt u0 i =
      u0 +
        ∑ j ∈ Finset.univ.filter (· < i),
          (dt * M.A i j) • F (M.explicitStages F Fdot dt u0 j) +
        ∑ j ∈ Finset.univ.filter (· < i),
          (dt ^ 2 * M.Adot i j) • Fdot (M.explicitStages F Fdot dt u0 j) := by
  rw [explicitStages,
    sum_fin_lt_eq_filter i (fun j ↦ (dt * M.A i j) • F (M.explicitStages F Fdot dt u0 j)),
    sum_fin_lt_eq_filter i
      (fun j ↦ (dt ^ 2 * M.Adot i j) • Fdot (M.explicitStages F Fdot dt u0 j))]

@[simp, grind =] lemma explicitStages_zero {n : ℕ} (M : MDRKMethod (n + 1)) (F Fdot : E → E)
    (dt : ℝ) (u0 : E) :
    M.explicitStages F Fdot dt u0 0 = u0 := by
  rw [explicitStages_apply]
  simp

/-- One-step explicit readout for a two-derivative Runge–Kutta method `M`. -/
def explicitStep (M : MDRKMethod s) (F Fdot : E → E) (dt : ℝ) (u0 : E) : E :=
  u0 + ∑ j : Fin s, (dt * M.b j) • F (M.explicitStages F Fdot dt u0 j) +
    ∑ j : Fin s, (dt ^ 2 * M.bdot j) • Fdot (M.explicitStages F Fdot dt u0 j)

lemma explicitStep_def (M : MDRKMethod s) (F Fdot : E → E) (dt : ℝ) (u0 : E) :
    M.explicitStep F Fdot dt u0 =
      u0 + ∑ j : Fin s, (dt * M.b j) • F (M.explicitStages F Fdot dt u0 j) +
        ∑ j : Fin s, (dt ^ 2 * M.bdot j) • Fdot (M.explicitStages F Fdot dt u0 j) := by rfl

@[simp, grind =] lemma explicitStep_apply (M : MDRKMethod s) (F Fdot : E → E) (dt : ℝ) (u0 : E) :
    M.explicitStep F Fdot dt u0 =
      u0 + ∑ j : Fin s, (dt * M.b j) • F (M.explicitStages F Fdot dt u0 j) +
        ∑ j : Fin s, (dt ^ 2 * M.bdot j) • Fdot (M.explicitStages F Fdot dt u0 j) := by rfl

private lemma sum_eq_filter_lt_of_zero {M_type : Type*} [AddCommMonoid M_type]
    (i : Fin s) (f : Fin s → M_type) (hf : ∀ j : Fin s, i ≤ j → f j = 0) :
    (∑ j : Fin s, f j) = ∑ j ∈ Finset.univ.filter (· < i), f j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  exact hf j (le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))

/-- When `M` is explicit, `explicitStages` and `explicitStep` solve `M.IsStageSolution`. -/
theorem isStageSolution_explicitStages {M : MDRKMethod s} (hExp : M.IsExplicit)
    (F Fdot : E → E) (dt : ℝ) (u0 : E) :
    M.IsStageSolution F Fdot dt u0 (M.explicitStages F Fdot dt u0)
      (M.explicitStep F Fdot dt u0) := by
  refine ⟨fun i ↦ ?_, rfl⟩
  rw [explicitStages_apply,
    ← sum_eq_filter_lt_of_zero i _ (fun j hj ↦ by rw [(hExp i j hj).1, mul_zero, zero_smul]),
    ← sum_eq_filter_lt_of_zero i _ (fun j hj ↦ by rw [(hExp i j hj).2, mul_zero, zero_smul])]

/-- Uniqueness of stages and step for an explicit two-derivative Runge–Kutta method. -/
theorem eq_explicitStages_of_isStageSolution {M : MDRKMethod s} (hExp : M.IsExplicit)
    {F Fdot : E → E} {dt : ℝ} {u0 : E} {y : Fin s → E} {u1 : E}
    (hy : M.IsStageSolution F Fdot dt u0 y u1) :
    y = M.explicitStages F Fdot dt u0 ∧ u1 = M.explicitStep F Fdot dt u0 := by
  have hy_eq : y = M.explicitStages F Fdot dt u0 := by
    funext i
    obtain ⟨k, hk⟩ := i
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      let i : Fin s := ⟨k, hk⟩
      have hi := hy.1 i
      rw [sum_eq_filter_lt_of_zero i _ (fun j hj ↦ by rw [(hExp i j hj).1, mul_zero, zero_smul]),
        sum_eq_filter_lt_of_zero i _ (fun j hj ↦ by rw [(hExp i j hj).2, mul_zero, zero_smul])]
        at hi
      rw [hi, explicitStages_apply]
      have h1 : (∑ j ∈ Finset.univ.filter (· < i), (dt * M.A i j) • F (y j)) =
          ∑ j ∈ Finset.univ.filter (· < i),
            (dt * M.A i j) • F (M.explicitStages F Fdot dt u0 j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j.1 (Finset.mem_filter.mp hj).2 j.2]
      have h2 : (∑ j ∈ Finset.univ.filter (· < i), (dt ^ 2 * M.Adot i j) • Fdot (y j)) =
          ∑ j ∈ Finset.univ.filter (· < i),
            (dt ^ 2 * M.Adot i j) • Fdot (M.explicitStages F Fdot dt u0 j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j.1 (Finset.mem_filter.mp hj).2 j.2]
      rw [h1, h2]
  refine ⟨hy_eq, ?_⟩
  rw [hy.2, hy_eq, explicitStep_apply]

end StageEquations

section AugmentedMatrices
variable {s : ℕ}

/-- Augmented `(s + 1) × (s + 1)` first-derivative matrix `S = [[A, 0], [b^T, 0]]`. -/
def augS (M : MDRKMethod s) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases 0 (fun j' ↦ Fin.lastCases (M.b j') (fun i' ↦ M.A i' j') i) j

lemma augS_def (M : MDRKMethod s) :
    M.augS = Matrix.of fun i j ↦
      Fin.lastCases 0 (fun j' ↦ Fin.lastCases (M.b j') (fun i' ↦ M.A i' j') i) j := by rfl

@[simp, grind =] lemma augS_castSucc_castSucc (M : MDRKMethod s) (i j : Fin s) :
    M.augS (Fin.castSucc i) (Fin.castSucc j) = M.A i j := by
  simp [augS]

@[simp, grind =] lemma augS_last_castSucc (M : MDRKMethod s) (j : Fin s) :
    M.augS (Fin.last s) (Fin.castSucc j) = M.b j := by
  simp [augS]

@[simp, grind =] lemma augS_last_right (M : MDRKMethod s) (i : Fin (s + 1)) :
    M.augS i (Fin.last s) = 0 := by
  simp [augS]

/-- Augmented `(s + 1) × (s + 1)` second-derivative matrix `Sdot = [[Adot, 0], [bdot^T, 0]]`. -/
def augSdot (M : MDRKMethod s) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases 0 (fun j' ↦ Fin.lastCases (M.bdot j') (fun i' ↦ M.Adot i' j') i) j

lemma augSdot_def (M : MDRKMethod s) :
    M.augSdot = Matrix.of fun i j ↦
      Fin.lastCases 0 (fun j' ↦ Fin.lastCases (M.bdot j') (fun i' ↦ M.Adot i' j') i) j := by rfl

@[simp, grind =] lemma augSdot_castSucc_castSucc (M : MDRKMethod s) (i j : Fin s) :
    M.augSdot (Fin.castSucc i) (Fin.castSucc j) = M.Adot i j := by
  simp [augSdot]

@[simp, grind =] lemma augSdot_last_castSucc (M : MDRKMethod s) (j : Fin s) :
    M.augSdot (Fin.last s) (Fin.castSucc j) = M.bdot j := by
  simp [augSdot]

@[simp, grind =] lemma augSdot_last_right (M : MDRKMethod s) (i : Fin (s + 1)) :
    M.augSdot i (Fin.last s) = 0 := by
  simp [augSdot]

/-- When `M` is explicit, `M.augS` and `M.augSdot` are strictly lower triangular. -/
theorem augS_eq_zero_of_le {M : MDRKMethod s} (hExp : M.IsExplicit) {i j : Fin (s + 1)} :
    i ≤ j → M.augS i j = 0 ∧ M.augSdot i j = 0 := by
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · intro _
    simp
  · refine Fin.lastCases ?_ (fun i' hij ↦ ?_) i
    · intro hij
      exact absurd (Fin.castSucc_lt_last j') (not_lt_of_ge hij)
    · simp only [augS_castSucc_castSucc, augSdot_castSucc_castSucc]
      exact hExp i' j' (Fin.castSucc_le_castSucc_iff.mp hij)

/-- For any explicit `M : MDRKMethod s` and scalars `α, β : ℝ`, `1 + α • M.augS + β • M.augSdot` is
invertible (`IsUnit`). -/
theorem isUnit_one_add_augS_add_augSdot {M : MDRKMethod s} (hExp : M.IsExplicit) (α β : ℝ) :
    IsUnit (1 + α • M.augS + β • M.augSdot) := by
  rw [add_assoc]
  exact isUnit_one_add_of_isStrictlyLower fun i j hij ↦ by
    obtain ⟨h1, h2⟩ := M.augS_eq_zero_of_le hExp hij
    simp [h1, h2]

end AugmentedMatrices

end MDRKMethod

end Papers.arxiv_2412_15142
