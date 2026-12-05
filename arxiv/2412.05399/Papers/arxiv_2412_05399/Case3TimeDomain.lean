module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import Papers.arxiv_2412_05399.Case3AnalyticSolution
public import Papers.arxiv_2412_05399.GoverningEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Time-Domain Analytic Solution for Case 3: Laplace Inversion, PDE/BC/IC, and Erratum

Formalization of the time-domain series solution `\eqref{eqn: final4}` (lines 492–511 of
`main.tex`) for Case 3 (`b = c = 0`, `h₀ = h_L = F = 0`,
`f₁ = 0`, `f₂ ≠ 0`) from Section 5 of Brittany A. Erickson, `arXiv:2412.05399`, under standard
Lean axioms.

## Source correspondence and errata (`main.tex`, lines 492–511)

- `\eqref{eqn: final4}` (L494–510): `case3TimeW1`, `case3TimeW2`, `case3TimeSol`, repairing
  line 498's `+I_{\bar{c}/d}(\xi)` to `-I_{\bar{c}/d}(\xi)` in the leading term of `w₂`.
  The unadjusted line-498 formula `case3TimeW2Line498` still satisfies the PDE along
  characteristics, but violates `CharICHolds` at `x = 1`, violates `CharBCHolds` at `(L, t) =
  (2, 1)` (`R_L = 1`), and disagrees with both `case3TimeW2` and the inverse Laplace transform
  of `case3LaplaceW2` (`disproof_case3_line498_sign`).
-/

public section

namespace Papers.arxiv_2412_05399

open Filter MeasureTheory Set
open PaleyWiener (oneSidedLaplace oneSidedLaplace_def oneSidedLaplace_zero_left)
open scoped Matrix Topology

/-! ### 1. Characteristic Travel Shifts, Support, and Endpoint Coincidences -/

section CharacteristicShifts

section TravelOrder

variable {cBar : ℝ → ℝ} (hc : Continuous cBar) (hp : ∀ y, 0 < cBar y)

include hc hp

theorem travelTimeIntegral_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ travelTimeIntegral cBar x := by
  rw [← travelTimeIntegral_zero cBar]
  exact (strictMono_travelTimeIntegral hc hp).monotone hx

theorem travelTimeIntegral_le_of_le {x y : ℝ} (hxy : x ≤ y) :
    travelTimeIntegral cBar x ≤ travelTimeIntegral cBar y :=
  (strictMono_travelTimeIntegral hc hp).monotone hxy

theorem travelTimeIntegral_lt_of_lt {x y : ℝ} (hxy : x < y) :
    travelTimeIntegral cBar x < travelTimeIntegral cBar y :=
  strictMono_travelTimeIntegral hc hp hxy

theorem case3AlphaN_ge_of_mem_Icc {L x : ℝ} (hx : x ∈ Icc 0 L) (n : ℕ) :
    2 * (n : ℝ) * travelTimeIntegral cBar L ≤ case3AlphaN cBar L n x := by
  rw [case3AlphaN_def]; have := travelTimeIntegral_le_of_le hc hp hx.2; linarith

theorem case3AlphaN_nonneg_of_mem_Icc {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Icc 0 L) (n : ℕ) :
    0 ≤ case3AlphaN cBar L n x := by
  have hIL := travelTimeIntegral_nonneg hc hp hL
  have hge := case3AlphaN_ge_of_mem_Icc hc hp hx n
  have hnn : 0 ≤ 2 * (n : ℝ) * travelTimeIntegral cBar L := by positivity
  linarith

theorem case3AlphaN_pos_of_mem_Icc {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L) (n : ℕ)
    (hpos : x < L ∨ 1 ≤ n) : 0 < case3AlphaN cBar L n x := by
  have hIL := travelTimeIntegral_pos hL hc.continuousOn fun y _ ↦ hp y
  rw [case3AlphaN_def]
  rcases hpos with hxL | hn
  · have := travelTimeIntegral_lt_of_lt hc hp hxL
    have : 0 ≤ 2 * (n : ℝ) * travelTimeIntegral cBar L := by positivity
    linarith
  · have := travelTimeIntegral_le_of_le hc hp hx.2
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

theorem case3BetaN_ge_of_nonneg {L x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (2 * (n : ℝ) + 1) * travelTimeIntegral cBar L ≤ case3BetaN cBar L n x := by
  rw [case3BetaN_def]; have := travelTimeIntegral_nonneg hc hp hx; linarith

theorem case3BetaN_pos_of_nonneg {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (n : ℕ) :
    0 < case3BetaN cBar L n x := by
  have hIL := travelTimeIntegral_pos hL hc.continuousOn fun y _ ↦ hp y
  have hge := case3BetaN_ge_of_nonneg hc hp (L := L) hx n
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

theorem case3_tail_vanish {L : ℝ} (hL : 0 < L) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 L) (t₀ : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1),
      t < case3AlphaN cBar L n x ∧ t < case3BetaN cBar L n x := by
  have hIL := travelTimeIntegral_pos hL hc.continuousOn fun y _ ↦ hp y
  let I := travelTimeIntegral cBar
  let B : ℝ := max (t₀ + 1 + I (L + 1) - I L) (t₀ + 1 - I (-1) - I L)
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (2 * I L))
  have hBN : B < 2 * (N : ℝ) * I L := by
    have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * I L)).mp hN; linarith
  refine ⟨N, fun n hn x hx t ht' ↦ ?_⟩
  have h2n : B < 2 * (n : ℝ) * I L :=
    lt_of_lt_of_le hBN (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num)) hIL.le)
  have hlo := travelTimeIntegral_le_of_le hc hp (by linarith [hx₀.1, hx.1] : -1 ≤ x)
  have hhi := travelTimeIntegral_le_of_le hc hp (by linarith [hx₀.2, hx.2] : x ≤ L + 1)
  have hB1 : t₀ + 1 + I (L + 1) - I L ≤ B := le_max_left _ _
  have hB2 : t₀ + 1 - I (-1) - I L ≤ B := le_max_right _ _
  exact ⟨by rw [case3AlphaN_def]; change t < -I x + (2 * (n : ℝ) + 1) * I L; linarith [ht'.2],
    by rw [case3BetaN_def]; change t < I x + (2 * (n : ℝ) + 1) * I L; linarith [ht'.2]⟩

end TravelOrder

section ShiftDefs

variable (cBar : ℝ → ℝ) (hc : Continuous cBar) (hp : ∀ y, 0 < cBar y)
variable (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
variable (hb : Tendsto (travelTimeIntegral cBar) atBot atBot)

/-- Left-going characteristic travel shift `ξ_n(x, t) = ξ(L, t - α_n(x))` (line 506). -/
noncomputable def case3XiN (L : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  charCoord cBar hc hp ht hb L (t - case3AlphaN cBar L n x)

theorem case3XiN_def (L : ℝ) (n : ℕ) :
    case3XiN cBar hc hp ht hb L n =
      fun x t ↦ charCoord cBar hc hp ht hb L (t - case3AlphaN cBar L n x) := by rfl

@[simp] theorem case3XiN_apply (L : ℝ) (n : ℕ) (x t : ℝ) :
    case3XiN cBar hc hp ht hb L n x t =
      charCoord cBar hc hp ht hb L (t - case3AlphaN cBar L n x) := by rfl

/-- Right-going characteristic travel shift `γ_n(x, t) = ξ(L, t - β_n(x))` (line 507). -/
noncomputable def case3GammaN (L : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  charCoord cBar hc hp ht hb L (t - case3BetaN cBar L n x)

theorem case3GammaN_def (L : ℝ) (n : ℕ) :
    case3GammaN cBar hc hp ht hb L n =
      fun x t ↦ charCoord cBar hc hp ht hb L (t - case3BetaN cBar L n x) := by rfl

@[simp] theorem case3GammaN_apply (L : ℝ) (n : ℕ) (x t : ℝ) :
    case3GammaN cBar hc hp ht hb L n x t =
      charCoord cBar hc hp ht hb L (t - case3BetaN cBar L n x) := by rfl

theorem charCoord_lt_iff (x u : ℝ) : charCoord cBar hc hp ht hb x u < x ↔ 0 < u := by
  let e := charTravelEquiv cBar hc hp ht hb
  rw [charCoord_def, ← e.lt_iff_lt, e.apply_symm_apply, charTravelEquiv_apply, sub_lt_self_iff]

theorem charCoord_pos_iff (x u : ℝ) :
    0 < charCoord cBar hc hp ht hb x u ↔ u < travelTimeIntegral cBar x := by
  let e := charTravelEquiv cBar hc hp ht hb
  rw [charCoord_def, ← e.lt_iff_lt, e.apply_symm_apply, charTravelEquiv_apply,
    travelTimeIntegral_zero, sub_pos]

theorem charCoord_nonpos_iff (x u : ℝ) :
    charCoord cBar hc hp ht hb x u ≤ 0 ↔ travelTimeIntegral cBar x ≤ u := by
  let e := charTravelEquiv cBar hc hp ht hb
  rw [charCoord_def, ← e.le_iff_le, e.apply_symm_apply, charTravelEquiv_apply,
    travelTimeIntegral_zero, sub_nonpos]

theorem charCoord_mem_Ioo_iff (L u : ℝ) :
    charCoord cBar hc hp ht hb L u ∈ Ioo 0 L ↔ u ∈ Ioo 0 (travelTimeIntegral cBar L) := by
  simp only [mem_Ioo, charCoord_pos_iff, charCoord_lt_iff, and_comm]

theorem case3XiN_mem_Ioo_iff (L : ℝ) (n : ℕ) (x t : ℝ) :
    case3XiN cBar hc hp ht hb L n x t ∈ Ioo 0 L ↔
      case3AlphaN cBar L n x < t ∧ 0 < case3XiN cBar hc hp ht hb L n x t := by
  rw [case3XiN_apply, mem_Ioo, charCoord_lt_iff, sub_pos, and_comm]

theorem case3GammaN_mem_Ioo_iff (L : ℝ) (n : ℕ) (x t : ℝ) :
    case3GammaN cBar hc hp ht hb L n x t ∈ Ioo 0 L ↔
      case3BetaN cBar L n x < t ∧ 0 < case3GammaN cBar hc hp ht hb L n x t := by
  rw [case3GammaN_apply, mem_Ioo, charCoord_lt_iff, sub_pos, and_comm]

theorem charCoord_zero_nonpos {t : ℝ} (ht0 : 0 ≤ t) :
    charCoord cBar hc hp ht hb 0 t ≤ 0 := by
  rw [charCoord_nonpos_iff, travelTimeIntegral_zero]; exact ht0

theorem case3XiN_zero_eq_GammaN (L : ℝ) (n : ℕ) (t : ℝ) :
    case3XiN cBar hc hp ht hb L n 0 t = case3GammaN cBar hc hp ht hb L n 0 t := by
  simp [case3AlphaN_def, case3BetaN_def]

theorem case3XiN_zero_right (L t : ℝ) :
    case3XiN cBar hc hp ht hb L 0 L t = charCoord cBar hc hp ht hb L t := by
  simp [case3AlphaN_def]

theorem case3XiN_succ_right (L : ℝ) (n : ℕ) (t : ℝ) :
    case3XiN cBar hc hp ht hb L (n + 1) L t = case3GammaN cBar hc hp ht hb L n L t := by
  simp [case3AlphaN_def, case3BetaN_def]; ring_nf

end ShiftDefs

theorem case3AlphaN_zero_eq_betaN (cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) :
    case3AlphaN cBar L n 0 = case3BetaN cBar L n 0 := by
  simp [case3AlphaN_def, case3BetaN_def]

theorem case3YN_zero_eq_ZN (a d cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) :
    case3YN a d cBar L n 0 = case3ZN a d cBar L n 0 := by
  simp [case3YN_def, case3ZN_def]

theorem case3AlphaN_zero_right (cBar : ℝ → ℝ) (L : ℝ) : case3AlphaN cBar L 0 L = 0 := by
  simp [case3AlphaN_def]

theorem case3YN_zero_right (a d cBar : ℝ → ℝ) (L : ℝ) :
    case3YN a d cBar L 0 L = coeffTravelIntegral cBar d L := by
  simp [case3YN_def]

theorem case3AlphaN_succ_right (cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) :
    case3AlphaN cBar L (n + 1) L = case3BetaN cBar L n L := by
  simp only [case3AlphaN_def, case3BetaN_def, Nat.cast_add, Nat.cast_one]; ring

theorem case3YN_succ_right (a d cBar : ℝ → ℝ) (L : ℝ) (n : ℕ) :
    case3YN a d cBar L (n + 1) L = case3ZN a d cBar L n L := by
  simp only [case3YN_def, case3ZN_def, Nat.cast_add, Nat.cast_one]; ring

end CharacteristicShifts

/-! ### 2. Repaired Time-Domain Series `\eqref{eqn: final4}` -/

section TimeDomainDefs

variable (a d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar) (hp : ∀ y, 0 < cBar y)
variable (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
variable (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) (L R₀ R_L : ℝ)

/-- First component `w₁(x, t)` of the repaired Case 3 time-domain solution `\eqref{eqn: final4}`
(lines 496–497). -/
noncomputable def case3TimeW1 (x t : ℝ) : ℝ :=
  ∑' n : ℕ, R_L * (R₀ * R_L) ^ n *
    Real.exp (case3YN a d cBar L n x -
      coeffTravelIntegral cBar d (case3XiN cBar hc hp ht hb L n x t)) *
    f₂ (case3XiN cBar hc hp ht hb L n x t) *
    heaviside (case3XiN cBar hc hp ht hb L n x t) * heaviside (t - case3AlphaN cBar L n x)

theorem case3TimeW1_def : case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L = fun x t ↦
    ∑' n : ℕ, R_L * (R₀ * R_L) ^ n *
      Real.exp (case3YN a d cBar L n x -
        coeffTravelIntegral cBar d (case3XiN cBar hc hp ht hb L n x t)) *
      f₂ (case3XiN cBar hc hp ht hb L n x t) *
      heaviside (case3XiN cBar hc hp ht hb L n x t) *
      heaviside (t - case3AlphaN cBar L n x) := by rfl

@[simp] theorem case3TimeW1_apply (x t : ℝ) :
    case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L x t =
      ∑' n : ℕ, R_L * (R₀ * R_L) ^ n *
        Real.exp (case3YN a d cBar L n x -
          coeffTravelIntegral cBar d (case3XiN cBar hc hp ht hb L n x t)) *
        f₂ (case3XiN cBar hc hp ht hb L n x t) *
        heaviside (case3XiN cBar hc hp ht hb L n x t) *
        heaviside (t - case3AlphaN cBar L n x) := by rfl

/-- Second component `w₂(x, t)` of the repaired Case 3 time-domain solution `\eqref{eqn: final4}`
(lines 498–499, repairing `+I_{cBar/d}(ξ)` on line 498 to `-I_{cBar/d}(ξ)`). -/
noncomputable def case3TimeW2 (x t : ℝ) : ℝ :=
  Real.exp (coeffTravelIntegral cBar d x -
    coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
    f₂ (charCoord cBar hc hp ht hb x t) * heaviside (charCoord cBar hc hp ht hb x t) +
    ∑' n : ℕ, (R₀ * R_L) ^ (n + 1) *
      Real.exp (case3ZN a d cBar L n x -
        coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n x t)) *
      f₂ (case3GammaN cBar hc hp ht hb L n x t) *
      heaviside (case3GammaN cBar hc hp ht hb L n x t) * heaviside (t - case3BetaN cBar L n x)

theorem case3TimeW2_def : case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L = fun x t ↦
    Real.exp (coeffTravelIntegral cBar d x -
      coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
      f₂ (charCoord cBar hc hp ht hb x t) * heaviside (charCoord cBar hc hp ht hb x t) +
      ∑' n : ℕ, (R₀ * R_L) ^ (n + 1) *
        Real.exp (case3ZN a d cBar L n x -
          coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n x t)) *
        f₂ (case3GammaN cBar hc hp ht hb L n x t) *
        heaviside (case3GammaN cBar hc hp ht hb L n x t) *
        heaviside (t - case3BetaN cBar L n x) := by rfl

@[simp] theorem case3TimeW2_apply (x t : ℝ) :
    case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L x t =
      Real.exp (coeffTravelIntegral cBar d x -
        coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
        f₂ (charCoord cBar hc hp ht hb x t) * heaviside (charCoord cBar hc hp ht hb x t) +
        ∑' n : ℕ, (R₀ * R_L) ^ (n + 1) *
          Real.exp (case3ZN a d cBar L n x -
            coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n x t)) *
          f₂ (case3GammaN cBar hc hp ht hb L n x t) *
          heaviside (case3GammaN cBar hc hp ht hb L n x t) *
          heaviside (t - case3BetaN cBar L n x) := by rfl

/-- Full vector-valued time-domain analytic solution `W(x, t) = [w₁(x, t), w₂(x, t)]ᵀ`. -/
noncomputable def case3TimeSol (x t : ℝ) : Fin 2 → ℝ :=
  ![case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L x t,
    case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L x t]

theorem case3TimeSol_def : case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L = fun x t ↦
    ![case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L x t,
      case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L x t] := by rfl

@[simp] theorem case3TimeSol_apply (x t : ℝ) :
    case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L x t =
      ![case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L x t,
        case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L x t] := by rfl

theorem case3TimeSol_apply_zero (x t : ℝ) :
    case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L x t 0 =
      case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L x t := by rfl

theorem case3TimeSol_apply_one (x t : ℝ) :
    case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L x t 1 =
      case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L x t := by rfl

private lemma case3TimeW1_summable (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 L) (t : ℝ) :
    Summable (fun n : ℕ ↦ R_L * (R₀ * R_L) ^ n *
      Real.exp (case3YN a d cBar L n x -
        coeffTravelIntegral cBar d (case3XiN cBar hc hp ht hb L n x t)) *
      f₂ (case3XiN cBar hc hp ht hb L n x t) *
      heaviside (case3XiN cBar hc hp ht hb L n x t) *
      heaviside (t - case3AlphaN cBar L n x)) := by
  obtain ⟨N, hN⟩ := case3_tail_vanish hc hp hL hx t
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  have hlt := (hN n (by simpa [Finset.mem_range, not_lt] using hn)
    x ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩).1
  simp [heaviside_of_nonpos (sub_nonpos.mpr hlt.le)]

private lemma case3TimeW2_summable (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 L) (t : ℝ) :
    Summable (fun n : ℕ ↦ (R₀ * R_L) ^ (n + 1) *
      Real.exp (case3ZN a d cBar L n x -
        coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n x t)) *
      f₂ (case3GammaN cBar hc hp ht hb L n x t) *
      heaviside (case3GammaN cBar hc hp ht hb L n x t) *
      heaviside (t - case3BetaN cBar L n x)) := by
  obtain ⟨N, hN⟩ := case3_tail_vanish hc hp hL hx t
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  have hlt := (hN n (by simpa [Finset.mem_range, not_lt] using hn)
    x ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩).2
  simp [heaviside_of_nonpos (sub_nonpos.mpr hlt.le)]

end TimeDomainDefs

/-! ### 3. Laplace-Transform Inversion Verification -/

section LaplaceInversion

private lemma case3_profile_bound {d cBar f₂ : ℝ → ℝ} (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) {L : ℝ} (hL : 0 < L) (hd : ContinuousOn d (Icc 0 L))
    (hf₂ : ContinuousOn f₂ (Icc 0 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc 0 L,
      |f₂ y * Real.exp (-coeffTravelIntegral cBar d y)| ≤ M := by
  have hc0 : ∀ y ∈ Icc 0 L, cBar y ≠ 0 := fun y _ ↦ (hp y).ne'
  have hId : ContinuousOn (coeffTravelIntegral cBar d) (Icc 0 L) := fun y hy ↦
    (hasDerivWithinAt_coeffTravelIntegral hL.le hd hc.continuousOn hc0 hy).continuousWithinAt
  obtain ⟨y₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL.le⟩
    (hf₂.mul (Real.continuous_exp.comp_continuousOn hId.neg)).abs
  exact ⟨|f₂ y₀ * Real.exp (-coeffTravelIntegral cBar d y₀)|, abs_nonneg _, fun y hy ↦ hmax hy⟩

private lemma case3_profile_aesm (d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ} (hL : 0 < L)
    (hd : ContinuousOn d (Icc 0 L)) (hf₂ : ContinuousOn f₂ (Icc 0 L)) :
    AEStronglyMeasurable ((Ioo 0 (travelTimeIntegral cBar L)).indicator fun u ↦
      (f₂ (charCoord cBar hc hp ht hb L u) *
        Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L u)) : ℂ))
      volume := by
  let e := charTravelEquiv cBar hc hp ht hb
  have hc0 : ∀ y ∈ Icc 0 L, cBar y ≠ 0 := fun y _ ↦ (hp y).ne'
  have hId : ContinuousOn (coeffTravelIntegral cBar d) (Icc 0 L) := fun y hy ↦
    (hasDerivWithinAt_coeffTravelIntegral hL.le hd hc.continuousOn hc0 hy).continuousWithinAt
  have hξ : Continuous (fun u ↦ charCoord cBar hc hp ht hb L u) := by
    rw [show (fun u ↦ charCoord cBar hc hp ht hb L u) =
        fun u ↦ e.symm (travelTimeIntegral cBar L - u) from
      funext fun u ↦ charCoord_def cBar hc hp ht hb L u]
    exact e.symm.continuous.comp (continuous_const.sub continuous_id)
  have hmaps : MapsTo (fun u ↦ charCoord cBar hc hp ht hb L u)
      (Ioo 0 (travelTimeIntegral cBar L)) (Icc 0 L) := fun u hu ↦
    Ioo_subset_Icc_self ((charCoord_mem_Ioo_iff cBar hc hp ht hb L u).mpr hu)
  have hcont : ContinuousOn (fun u ↦ (f₂ (charCoord cBar hc hp ht hb L u) *
      Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L u)) : ℂ))
      (Ioo 0 (travelTimeIntegral cBar L)) := by
    have hreal : ContinuousOn (fun u ↦ f₂ (charCoord cBar hc hp ht hb L u) *
        Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L u)))
        (Ioo 0 (travelTimeIntegral cBar L)) := by
      simpa only [Function.comp_def, Pi.mul_def, Pi.neg_def] using
        (hf₂.comp hξ.continuousOn hmaps).mul
          (Real.continuous_exp.comp_continuousOn (hId.comp hξ.continuousOn hmaps).neg)
    simpa only [Function.comp_def, Complex.ofReal_mul] using
      Complex.continuous_ofReal.comp_continuousOn hreal
  exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
    (hcont.aestronglyMeasurable measurableSet_Ioo)

private lemma case3_shift_integrable_and_bound {d cBar f₂ : ℝ → ℝ} (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ} (hL : 0 < L)
    (hd : ContinuousOn d (Icc 0 L)) (hf₂ : ContinuousOn f₂ (Icc 0 L))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y ∈ Icc 0 L,
      |f₂ y * Real.exp (-coeffTravelIntegral cBar d y)| ≤ M) (C α : ℝ) (s : ℂ) :
    let ψ : ℝ → ℂ := fun t ↦ Complex.exp (-s * t) *
      (C * f₂ (charCoord cBar hc hp ht hb L (t - α)) *
        Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α))) *
        heaviside (charCoord cBar hc hp ht hb L (t - α)) * heaviside (t - α) : ℂ)
    Integrable ψ (volume.restrict (Ioi 0)) ∧
      ∫ t in Ioi (0 : ℝ), ‖ψ t‖ ≤ travelTimeIntegral cBar L *
        (|C| * M * Real.exp (-s.re * α + |s.re| * travelTimeIntegral cBar L)) := by
  intro ψ
  let IL := travelTimeIntegral cBar L
  let g₀ : ℝ → ℂ := (Ioo 0 IL).indicator fun u ↦
    (f₂ (charCoord cBar hc hp ht hb L u) *
      Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L u)) : ℂ)
  have hshift_aesm : AEStronglyMeasurable (fun t ↦ g₀ (t - α)) volume :=
    (case3_profile_aesm d cBar f₂ hc hp ht hb hL hd hf₂).comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume α).quasiMeasurePreserving
  have hψ_eq : ψ = fun t : ℝ ↦ Complex.exp (-s * t) * ((C : ℂ) * g₀ (t - α)) := by
    funext t; simp only [ψ, g₀]
    by_cases hmem : t - α ∈ Ioo 0 IL
    · have hξ := (charCoord_mem_Ioo_iff cBar hc hp ht hb L (t - α)).mpr hmem
      simp only [Set.indicator_of_mem hmem, heaviside_of_pos hξ.1, heaviside_of_pos hmem.1]
      push_cast; ring
    · have hξ : ¬ (0 < charCoord cBar hc hp ht hb L (t - α) ∧ 0 < t - α) := fun ⟨h1, h2⟩ ↦
        hmem ((charCoord_mem_Ioo_iff cBar hc hp ht hb L (t - α)).mp
          ⟨h1, (charCoord_lt_iff cBar hc hp ht hb L (t - α)).mpr h2⟩)
      rw [Set.indicator_of_notMem hmem, mul_zero, mul_zero]
      rcases not_and_or.mp hξ with h1 | h2
      · simp [heaviside_of_nonpos (not_lt.mp h1)]
      · simp [heaviside_of_nonpos (not_lt.mp h2)]
  have hψ_aesm : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)) := by
    rw [hψ_eq]
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
      (aestronglyMeasurable_const.mul hshift_aesm)).restrict
  let K : ℝ := |C| * M * Real.exp (-s.re * α + |s.re| * IL)
  let bound : ℝ → ℝ := (Ioo α (α + IL)).indicator (fun _ ↦ K)
  have hbound_vol : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (C := K) measure_Ioo_lt_top.ne)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := hbound_vol.restrict
  have hle_bound : ∀ t : ℝ, ‖ψ t‖ ≤ bound t := by
    intro t
    rw [hψ_eq, norm_mul, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re,
      Complex.re_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
    by_cases hmem : t - α ∈ Ioo 0 IL
    · have ht_mem : t ∈ Ioo α (α + IL) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hξ_mem :=
        Ioo_subset_Icc_self ((charCoord_mem_Ioo_iff cBar hc hp ht hb L (t - α)).mpr hmem)
      have hg₀_norm : ‖g₀ (t - α)‖ ≤ M := by
        dsimp only [g₀]
        rw [Set.indicator_of_mem hmem, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hM _ hξ_mem
      have hexp_le : Real.exp (-(s.re * t)) ≤ Real.exp (-s.re * α + |s.re| * IL) := by
        apply Real.exp_le_exp.mpr
        have h1 : -(s.re * (t - α)) ≤ |s.re * (t - α)| := neg_le_abs _
        rw [abs_mul, abs_of_pos hmem.1] at h1
        linarith [h1.trans (mul_le_mul_of_nonneg_left hmem.2.le (abs_nonneg _))]
      have hbd : Real.exp (-(s.re * t)) * (|C| * ‖g₀ (t - α)‖) ≤ K := by
        rw [mul_comm]; dsimp only [K]; gcongr
      exact hbd.trans_eq (Set.indicator_of_mem ht_mem (fun _ ↦ K)).symm
    · have ht_not : t ∉ Ioo α (α + IL) := fun h ↦ hmem ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [g₀, bound, Set.indicator_of_notMem hmem, Set.indicator_of_notMem ht_not]
  have hψ_int : Integrable ψ (volume.restrict (Ioi 0)) :=
    hbound_int.mono' hψ_aesm (Eventually.of_forall hle_bound)
  refine ⟨hψ_int, ?_⟩
  have hK_nn : 0 ≤ K := by positivity
  have hmono1 := integral_mono hψ_int.norm hbound_int hle_bound
  have hmono2 := setIntegral_le_integral (s := Ioi (0 : ℝ)) hbound_vol (Eventually.of_forall fun t ↦
    by by_cases ht' : t ∈ Ioo α (α + IL) <;> simp [bound, ht', hK_nn])
  have hIL_pos := travelTimeIntegral_pos hL hc.continuousOn (fun y _ ↦ hp y)
  have hval : ∫ t, bound t = IL * K := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [hIL_pos])]
    ring
  exact hmono1.trans (hmono2.trans_eq hval)

private lemma case3_ratio_norm_lt_one {a d cBar : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc : Continuous cBar) (hp : ∀ y, 0 < cBar y) (R₀ R_L : ℝ) (s : ℂ)
    (hs : R₀ * R_L = 0 ∨ (Real.log |R₀ * R_L| + coeffTravelIntegral cBar a L +
      coeffTravelIntegral cBar d L) / (2 * travelTimeIntegral cBar L) < s.re) :
    |R₀ * R_L| * Real.exp (coeffTravelIntegral cBar d L + coeffTravelIntegral cBar a L -
      2 * s.re * travelTimeIntegral cBar L) < 1 := by
  have hIL := travelTimeIntegral_pos hL hc.continuousOn fun y _ ↦ hp y
  by_cases hR : R₀ * R_L = 0
  · simp [hR]
  · rcases hs with h0 | hlt
    · exact absurd h0 hR
    · have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * travelTimeIntegral cBar L)).mp hlt
      have hexp : |R₀ * R_L| < Real.exp (-(coeffTravelIntegral cBar d L +
          coeffTravelIntegral cBar a L - 2 * s.re * travelTimeIntegral cBar L)) := by
        rw [← Real.exp_log (abs_pos.mpr hR)]; exact Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg] at hexp
      have hprod := mul_lt_mul_of_pos_right hexp (Real.exp_pos (coeffTravelIntegral cBar d L +
        coeffTravelIntegral cBar a L - 2 * s.re * travelTimeIntegral cBar L))
      rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hprod

private lemma case3_shift_laplace (d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) (L : ℝ) {C α : ℝ} (hα : 0 ≤ α)
    (s : ℂ) :
    oneSidedLaplace (fun t ↦ (C * f₂ (charCoord cBar hc hp ht hb L (t - α)) *
      Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α))) *
      heaviside (charCoord cBar hc hp ht hb L (t - α)) * heaviside (t - α) : ℂ)) s =
      (C : ℂ) * Complex.exp (-s * α) * oneSidedLaplace (fun u ↦
        (f₂ (charCoord cBar hc hp ht hb L u) * heaviside (charCoord cBar hc hp ht hb L u) *
          Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L u)) : ℂ)) s := by
  let g : ℝ → ℂ := fun u ↦ (f₂ (charCoord cBar hc hp ht hb L u) *
    heaviside (charCoord cBar hc hp ht hb L u) *
    Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L u)) : ℂ)
  have hae : (fun t : ℝ ↦ Complex.exp (-s * t) *
      (C * f₂ (charCoord cBar hc hp ht hb L (t - α)) *
        Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α))) *
        heaviside (charCoord cBar hc hp ht hb L (t - α)) * heaviside (t - α) : ℂ)) =ᵐ[
      volume.restrict (Ioi 0)]
      (fun t : ℝ ↦ Complex.exp (-s * t) * ((C : ℂ) * (if t < α then 0 else g (t - α)))) := by
    refine (ae_iff.mpr (by simp : volume.restrict (Ioi 0) {t : ℝ | ¬ t ≠ α} = 0)).mono
      fun t htα ↦ ?_
    rcases lt_or_gt_of_ne htα with hlt | hgt
    · simp [hlt, heaviside_of_nonpos (sub_nonpos.mpr hlt.le)]
    · have hge : ¬ t < α := not_lt.mpr hgt.le
      simp only [hge, ↓reduceIte, heaviside_of_pos (sub_pos.mpr hgt), g]; push_cast; ring
  rw [oneSidedLaplace_def, integral_congr_ae hae, ← oneSidedLaplace_def,
    oneSidedLaplace_const_mul, oneSidedLaplace_shift hα g s, mul_assoc]

private lemma case3_lead_integrable {d cBar f₂ : ℝ → ℝ} (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ} (hL : 0 < L)
    (hd : ContinuousOn d (Icc 0 L)) (hf₂ : ContinuousOn f₂ (Icc 0 L))
    {M : ℝ} (hM : ∀ y ∈ Icc 0 L, |f₂ y * Real.exp (-coeffTravelIntegral cBar d y)| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 L) (s : ℂ) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * t) *
      (Real.exp (coeffTravelIntegral cBar d x -
        coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
        f₂ (charCoord cBar hc hp ht hb x t) *
        heaviside (charCoord cBar hc hp ht hb x t) : ℂ)) (volume.restrict (Ioi 0)) := by
  let e := charTravelEquiv cBar hc hp ht hb
  let Ix := travelTimeIntegral cBar x
  let IL := travelTimeIntegral cBar L
  have hc0 : ∀ y ∈ Icc 0 L, cBar y ≠ 0 := fun y _ ↦ (hp y).ne'
  have hId : ContinuousOn (coeffTravelIntegral cBar d) (Icc 0 L) := fun y hy ↦
    (hasDerivWithinAt_coeffTravelIntegral hL.le hd hc.continuousOn hc0 hy).continuousWithinAt
  have hξ : Continuous (fun t ↦ charCoord cBar hc hp ht hb x t) := by
    rw [show (fun t ↦ charCoord cBar hc hp ht hb x t) = fun t ↦ e.symm (Ix - t) from
      funext fun t ↦ charCoord_def cBar hc hp ht hb x t]
    exact e.symm.continuous.comp (continuous_const.sub continuous_id)
  have hmaps : MapsTo (fun t ↦ charCoord cBar hc hp ht hb x t) (Ioo 0 Ix) (Icc 0 L) :=
    fun t ht' ↦ ⟨((charCoord_pos_iff cBar hc hp ht hb x t).mpr ht'.2).le,
      ((charCoord_lt_iff cBar hc hp ht hb x t).mpr ht'.1).le.trans hx.2⟩
  let g : ℝ → ℂ := (Ioo 0 Ix).indicator fun t ↦
    (Real.exp (coeffTravelIntegral cBar d x -
      coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
      f₂ (charCoord cBar hc hp ht hb x t) : ℂ)
  have hg_cont : ContinuousOn (fun t ↦ (Real.exp (coeffTravelIntegral cBar d x -
      coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
      f₂ (charCoord cBar hc hp ht hb x t) : ℂ)) (Ioo 0 Ix) := by
    have hreal : ContinuousOn (fun t ↦ Real.exp (coeffTravelIntegral cBar d x -
        coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
        f₂ (charCoord cBar hc hp ht hb x t)) (Ioo 0 Ix) := by
      simpa only [Function.comp_def, Pi.mul_def, Pi.sub_def] using
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.sub (hId.comp hξ.continuousOn hmaps))).mul
          (hf₂.comp hξ.continuousOn hmaps)
    simpa only [Function.comp_def, Complex.ofReal_mul] using
      Complex.continuous_ofReal.comp_continuousOn hreal
  have hg_aesm : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (hg_cont.aestronglyMeasurable measurableSet_Ioo)
  have hae : (fun t : ℝ ↦ Complex.exp (-s * t) *
      (Real.exp (coeffTravelIntegral cBar d x -
        coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
        f₂ (charCoord cBar hc hp ht hb x t) *
        heaviside (charCoord cBar hc hp ht hb x t) : ℂ)) =ᵐ[
      volume.restrict (Ioi 0)] fun t : ℝ ↦ Complex.exp (-s * t) * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    simp only [g, mem_Ioi] at ht0 ⊢
    by_cases htx : t < Ix
    · have hmem : t ∈ Ioo 0 Ix := ⟨ht0, htx⟩
      simp [Set.indicator_of_mem hmem,
        heaviside_of_pos ((charCoord_pos_iff cBar hc hp ht hb x t).mpr htx)]
    · simp [Set.indicator_of_notMem (fun h : t ∈ Ioo 0 Ix ↦ htx h.2),
        heaviside_of_nonpos ((charCoord_nonpos_iff cBar hc hp ht hb x t).mpr (not_lt.mp htx))]
  let K : ℝ := Real.exp (coeffTravelIntegral cBar d x) * M * Real.exp (|s.re| * IL)
  let bound : ℝ → ℝ := (Ioo 0 IL).indicator (fun _ ↦ K)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (C := K) measure_Ioo_lt_top.ne)).restrict
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (left_mem_Icc.mpr hL.le))
  have hle : ∀ t : ℝ, ‖Complex.exp (-s * t) * g t‖ ≤ bound t := by
    intro t
    rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_mul_ofReal]
    by_cases ht_mem : t ∈ Ioo 0 Ix
    · have hIL_mem : t ∈ Ioo 0 IL :=
        ⟨ht_mem.1, ht_mem.2.trans_le (travelTimeIntegral_le_of_le hc hp hx.2)⟩
      have hg_norm : ‖g t‖ ≤ Real.exp (coeffTravelIntegral cBar d x) * M := by
        dsimp only [g]
        rw [Set.indicator_of_mem ht_mem, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          show Real.exp (coeffTravelIntegral cBar d x -
            coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
            f₂ (charCoord cBar hc hp ht hb x t) = Real.exp (coeffTravelIntegral cBar d x) *
              (f₂ (charCoord cBar hc hp ht hb x t) * Real.exp (-coeffTravelIntegral cBar d
                (charCoord cBar hc hp ht hb x t))) from by rw [sub_eq_add_neg, Real.exp_add]; ring,
          abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hM _ (hmaps ht_mem)) (Real.exp_pos _).le
      have hexp_le : Real.exp (-(s.re * t)) ≤ Real.exp (|s.re| * IL) := by
        apply Real.exp_le_exp.mpr
        have h1 : -(s.re * t) ≤ |s.re * t| := neg_le_abs _
        rw [abs_mul, abs_of_pos hIL_mem.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hIL_mem.2.le (abs_nonneg _))
      have hbd : Real.exp (-(s.re * t)) * ‖g t‖ ≤ K := by rw [mul_comm]; dsimp only [K]; gcongr
      exact hbd.trans_eq (Set.indicator_of_mem hIL_mem (fun _ ↦ K)).symm
    · simp only [g, Set.indicator_of_notMem ht_mem, norm_zero, mul_zero]
      by_cases hmem : t ∈ Ioo 0 IL <;> simp [bound, hmem, show 0 ≤ K by positivity]
  exact (hbound_int.mono' ((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul hg_aesm).restrict
    (Eventually.of_forall hle)).congr hae.symm

private lemma case3_series_laplace_aux {d cBar f₂ : ℝ → ℝ} (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ} (hL : 0 < L)
    (hd : ContinuousOn d (Icc 0 L)) (hf₂ : ContinuousOn f₂ (Icc 0 L)) (s : ℂ)
    (lead : ℝ → ℝ) (hlead_int : Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * (lead t : ℂ))
      (volume.restrict (Ioi 0)))
    (C α : ℕ → ℝ) (hα : ∀ n, 0 ≤ α n) (C₀ r : ℝ) (hr_nn : 0 ≤ r) (hr_lt : r < 1)
    (hC_bd : ∀ n, |C n| * Real.exp (-s.re * α n) ≤ C₀ * r ^ n)
    (hsum : ∀ t, Summable fun n ↦ C n * f₂ (charCoord cBar hc hp ht hb L (t - α n)) *
      Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α n))) *
      heaviside (charCoord cBar hc hp ht hb L (t - α n)) * heaviside (t - α n)) :
    oneSidedLaplace (fun t ↦ (lead t + ∑' n : ℕ, C n *
      f₂ (charCoord cBar hc hp ht hb L (t - α n)) *
      Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α n))) *
      heaviside (charCoord cBar hc hp ht hb L (t - α n)) * heaviside (t - α n) : ℂ)) s =
      oneSidedLaplace (fun t ↦ (lead t : ℂ)) s + ∑' n : ℕ, (C n : ℂ) *
        Complex.exp (-s * α n) * oneSidedLaplace (fun u ↦
          (f₂ (charCoord cBar hc hp ht hb L u) * heaviside (charCoord cBar hc hp ht hb L u) *
            Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L u)) : ℂ)) s := by
  obtain ⟨M, hM0, hM⟩ := case3_profile_bound hc hp hL hd hf₂
  let u : ℕ → ℝ → ℝ := fun n t ↦ C n * f₂ (charCoord cBar hc hp ht hb L (t - α n)) *
    Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α n))) *
    heaviside (charCoord cBar hc hp ht hb L (t - α n)) * heaviside (t - α n)
  let hfull : ℕ → ℝ → ℝ := fun k t ↦ match k with | 0 => lead t | n + 1 => u n t
  let Ffull : ℕ → ℝ → ℂ := fun k t ↦ Complex.exp (-s * t) * (hfull k t : ℂ)
  have hFfull_int : ∀ k : ℕ, Integrable (Ffull k) (volume.restrict (Ioi 0)) := by
    rintro (_ | n)
    · exact hlead_int
    · simpa only [Ffull, hfull, u, Complex.ofReal_mul] using
        (case3_shift_integrable_and_bound hc hp ht hb hL hd hf₂ hM0 hM (C n) (α n) s).1
  let K₀ : ℝ := travelTimeIntegral cBar L * M * Real.exp (|s.re| * travelTimeIntegral cBar L) * C₀
  have hF_succ_le : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), ‖Ffull (n + 1) t‖ ≤ K₀ * r ^ n := fun n ↦ by
    have hbd := (case3_shift_integrable_and_bound hc hp ht hb hL hd hf₂ hM0 hM (C n) (α n) s).2
    simp only [← Complex.ofReal_mul] at hbd
    refine hbd.trans ?_
    have hIL_nn := (travelTimeIntegral_pos hL hc.continuousOn fun y _ ↦ hp y).le
    rw [Real.exp_add]
    calc _ ≤ (travelTimeIntegral cBar L * M * Real.exp (|s.re| * travelTimeIntegral cBar L)) *
          (C₀ * r ^ n) := by
          have := hC_bd n
          calc travelTimeIntegral cBar L * (|C n| * M * (Real.exp (-s.re * α n) *
                Real.exp (|s.re| * travelTimeIntegral cBar L)))
              = (travelTimeIntegral cBar L * M * Real.exp (|s.re| * travelTimeIntegral cBar L)) *
                  (|C n| * Real.exp (-s.re * α n)) := by ring
            _ ≤ _ := by gcongr
      _ = K₀ * r ^ n := by simp only [K₀]; ring
  have hF_succ_sum : Summable (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖Ffull (n + 1) t‖) :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_succ_le
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left K₀)
  have hFfull_sum :=
    (summable_nat_add_iff 1 (f := fun k ↦ ∫ t in Ioi (0 : ℝ), ‖Ffull k t‖)).mp hF_succ_sum
  have hFfull_int_sum := hFfull_sum.of_norm_bounded fun k ↦ norm_integral_le_integral_norm (Ffull k)
  have htsum_eq : (fun t : ℝ ↦ Complex.exp (-s * t) * (lead t + ∑' n : ℕ, u n t : ℂ)) =
      fun t ↦ ∑' k : ℕ, Ffull k t := by
    funext t
    have hs1 : Summable (fun k : ℕ ↦ hfull k t) := (summable_nat_add_iff 1).mp (hsum t)
    have hs2 : Summable (fun k : ℕ ↦ (hfull k t : ℂ)) := Complex.ofRealCLM.summable hs1
    have hmap : ((∑' k : ℕ, hfull k t : ℝ) : ℂ) = ∑' k : ℕ, (hfull k t : ℂ) :=
      Complex.ofRealCLM.map_tsum hs1
    have hsum_eq : lead t + ∑' n : ℕ, u n t = ∑' k : ℕ, hfull k t := by
      rw [show lead t = hfull 0 t from rfl,
        show (fun n ↦ u n t) = fun n ↦ hfull (n + 1) t from rfl, ← hs1.tsum_eq_zero_add]
    rw [← Complex.ofReal_add, hsum_eq, hmap, ← hs2.tsum_mul_left]
  rw [oneSidedLaplace_def, htsum_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hFfull_int hFfull_sum,
    hFfull_int_sum.tsum_eq_zero_add]
  have h0 : ∫ t in Ioi (0 : ℝ), Ffull 0 t = oneSidedLaplace (fun t ↦ (lead t : ℂ)) s := by
    rw [oneSidedLaplace_def]
  rw [h0]
  refine congrArg (_ + ·) (tsum_congr fun n ↦ ?_)
  have h1 : ∫ t in Ioi (0 : ℝ), Ffull (n + 1) t =
      oneSidedLaplace (fun t ↦ (C n * f₂ (charCoord cBar hc hp ht hb L (t - α n)) *
        Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α n))) *
        heaviside (charCoord cBar hc hp ht hb L (t - α n)) * heaviside (t - α n) : ℂ)) s := by
    rw [oneSidedLaplace_def]; simp only [Ffull, hfull, u, Complex.ofReal_mul]
  rw [h1]
  exact case3_shift_laplace d cBar f₂ hc hp ht hb L (hα n) s

/-- Laplace transform of `case3TimeW1` matches `case3LaplaceW1` in the half-plane
`\eqref{eqn: R}` (line 465). -/
theorem oneSidedLaplace_case3TimeW1 (a d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ} (hL : 0 < L)
    (hd : ContinuousOn d (Icc 0 L)) (hf₂ : ContinuousOn f₂ (Icc 0 L)) (R₀ R_L : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 L) (s : ℂ)
    (hs : R₀ * R_L = 0 ∨ (Real.log |R₀ * R_L| + coeffTravelIntegral cBar a L +
      coeffTravelIntegral cBar d L) / (2 * travelTimeIntegral cBar L) < s.re) :
    oneSidedLaplace (fun t ↦ (case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L x t : ℂ)) s =
      case3LaplaceW1 a d cBar f₂ L R₀ R_L x s := by
  let C : ℕ → ℝ := fun n ↦ R_L * (R₀ * R_L) ^ n * Real.exp (case3YN a d cBar L n x)
  let α : ℕ → ℝ := fun n ↦ case3AlphaN cBar L n x
  let r : ℝ := |R₀ * R_L| * Real.exp (coeffTravelIntegral cBar d L +
    coeffTravelIntegral cBar a L - 2 * s.re * travelTimeIntegral cBar L)
  let C₀ : ℝ := |R_L| * Real.exp (-coeffTravelIntegral cBar a x + coeffTravelIntegral cBar a L +
    coeffTravelIntegral cBar d L - s.re * (-travelTimeIntegral cBar x + travelTimeIntegral cBar L))
  have hC_bd : ∀ n, |C n| * Real.exp (-s.re * α n) ≤ C₀ * r ^ n := fun n ↦ by
    apply le_of_eq
    rw [show |C n| = |R_L| * |R₀ * R_L| ^ n * Real.exp (case3YN a d cBar L n x) by
        simp only [C, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)],
      case3YN_def, show α n = _ from case3AlphaN_def cBar L n x]
    simp only [C₀, r, mul_pow, ← Real.exp_nat_mul]
    rw [mul_assoc (|R_L| * |R₀ * R_L| ^ n), ← Real.exp_add,
      mul_mul_mul_comm |R_L| (Real.exp _), ← Real.exp_add]
    congr 2; ring
  have hsum : ∀ t, Summable fun n ↦ C n * f₂ (charCoord cBar hc hp ht hb L (t - α n)) *
      Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α n))) *
      heaviside (charCoord cBar hc hp ht hb L (t - α n)) * heaviside (t - α n) := fun t ↦
    (case3TimeW1_summable a d cBar f₂ hc hp ht hb L R₀ R_L hL hx t).congr fun n ↦ by
      simp only [C, α, case3XiN_apply, sub_eq_add_neg, Real.exp_add]; ring
  have haux := case3_series_laplace_aux hc hp ht hb hL hd hf₂ s (0 : ℝ → ℝ) (by simp) C α
    (fun n ↦ case3AlphaN_nonneg_of_mem_Icc hc hp hL.le hx n) C₀ r (by positivity)
    (case3_ratio_norm_lt_one hL hc hp R₀ R_L s hs) hC_bd hsum
  have hw1_eq : (fun t ↦ (case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L x t : ℂ)) =
      fun t ↦ ((0 : ℝ → ℝ) t + ∑' n : ℕ, C n * f₂ (charCoord cBar hc hp ht hb L (t - α n)) *
        Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α n))) *
        heaviside (charCoord cBar hc hp ht hb L (t - α n)) * heaviside (t - α n) : ℂ) := by
    funext t; rw [case3TimeW1_apply, Pi.zero_apply, Complex.ofReal_zero, zero_add]
    congr 1; refine tsum_congr fun n ↦ ?_
    simp only [C, α, case3XiN_apply, sub_eq_add_neg, Real.exp_add]; ring
  rw [hw1_eq, haux, show (fun t : ℝ ↦ (((0 : ℝ → ℝ) t : ℝ) : ℂ)) = 0 from funext fun _ ↦ by simp,
    oneSidedLaplace_zero_left, zero_add,
    case3LaplaceW1_eq_tsum a d cBar f₂ hc hp ht hb hL R₀ R_L s hs x]
  refine tsum_congr fun n ↦ ?_
  simp only [C, α, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
  rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  congr 2; congr 1; ring

/-- Laplace transform of `case3TimeW2` matches `case3LaplaceW2` in the half-plane
`\eqref{eqn: R}` (line 465). -/
theorem oneSidedLaplace_case3TimeW2 (a d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ} (hL : 0 < L)
    (hd : ContinuousOn d (Icc 0 L)) (hf₂ : ContinuousOn f₂ (Icc 0 L)) (R₀ R_L : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 L) (s : ℂ)
    (hs : R₀ * R_L = 0 ∨ (Real.log |R₀ * R_L| + coeffTravelIntegral cBar a L +
      coeffTravelIntegral cBar d L) / (2 * travelTimeIntegral cBar L) < s.re) :
    oneSidedLaplace (fun t ↦ (case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L x t : ℂ)) s =
      case3LaplaceW2 a d cBar f₂ L R₀ R_L x s := by
  obtain ⟨M, _, hM⟩ := case3_profile_bound hc hp hL hd hf₂
  let lead : ℝ → ℝ := fun t ↦ Real.exp (coeffTravelIntegral cBar d x -
    coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
    f₂ (charCoord cBar hc hp ht hb x t) * heaviside (charCoord cBar hc hp ht hb x t)
  let C : ℕ → ℝ := fun n ↦ (R₀ * R_L) ^ (n + 1) * Real.exp (case3ZN a d cBar L n x)
  let α : ℕ → ℝ := fun n ↦ case3BetaN cBar L n x
  let r : ℝ := |R₀ * R_L| * Real.exp (coeffTravelIntegral cBar d L +
    coeffTravelIntegral cBar a L - 2 * s.re * travelTimeIntegral cBar L)
  let C₀ : ℝ := |R₀ * R_L| * Real.exp (coeffTravelIntegral cBar d x + coeffTravelIntegral cBar a L +
    coeffTravelIntegral cBar d L - s.re * (travelTimeIntegral cBar x + travelTimeIntegral cBar L))
  have hC_bd : ∀ n, |C n| * Real.exp (-s.re * α n) ≤ C₀ * r ^ n := fun n ↦ by
    apply le_of_eq
    rw [show |C n| = |R₀ * R_L| * |R₀ * R_L| ^ n * Real.exp (case3ZN a d cBar L n x) by
        simp only [C, abs_mul, abs_pow, pow_succ', abs_of_pos (Real.exp_pos _)],
      case3ZN_def, show α n = _ from case3BetaN_def cBar L n x]
    simp only [C₀, r, mul_pow, ← Real.exp_nat_mul]
    rw [mul_assoc (|R₀ * R_L| * |R₀ * R_L| ^ n), ← Real.exp_add,
      mul_mul_mul_comm |R₀ * R_L| (Real.exp _), ← Real.exp_add]
    congr 2; ring
  have hsum : ∀ t, Summable fun n ↦ C n * f₂ (charCoord cBar hc hp ht hb L (t - α n)) *
      Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α n))) *
      heaviside (charCoord cBar hc hp ht hb L (t - α n)) * heaviside (t - α n) := fun t ↦
    (case3TimeW2_summable a d cBar f₂ hc hp ht hb L R₀ R_L hL hx t).congr fun n ↦ by
      simp only [C, α, case3GammaN_apply, sub_eq_add_neg, Real.exp_add]; ring
  have haux := case3_series_laplace_aux hc hp ht hb hL hd hf₂ s lead
    (by simpa only [lead, Complex.ofReal_mul] using
      case3_lead_integrable hc hp ht hb hL hd hf₂ hM hx s)
    C α (fun n ↦ (case3BetaN_pos_of_nonneg hc hp hL hx.1 n).le) C₀ r (by positivity)
    (case3_ratio_norm_lt_one hL hc hp R₀ R_L s hs) hC_bd hsum
  have hw2_eq : (fun t ↦ (case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L x t : ℂ)) =
      fun t ↦ (lead t + ∑' n : ℕ, C n * f₂ (charCoord cBar hc hp ht hb L (t - α n)) *
        Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb L (t - α n))) *
        heaviside (charCoord cBar hc hp ht hb L (t - α n)) * heaviside (t - α n) : ℂ) := by
    funext t; rw [case3TimeW2_apply, Complex.ofReal_add]
    congr 2; refine tsum_congr fun n ↦ ?_
    simp only [C, α, case3GammaN_apply, sub_eq_add_neg, Real.exp_add]; ring
  rw [hw2_eq, haux, case3LaplaceW2_eq_tsum a d cBar f₂ hc hp ht hb hL R₀ R_L s hs x]
  congr 1
  · have hlead_eq : (fun t ↦ (lead t : ℂ)) =
        fun t ↦ Complex.exp (coeffTravelIntegral cBar d x : ℂ) *
        (f₂ (charCoord cBar hc hp ht hb x t) * heaviside (charCoord cBar hc hp ht hb x t) *
          Real.exp (-coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) : ℂ) := by
      funext t
      simp only [lead, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul, ← Complex.ofReal_exp]
      ring
    rw [hlead_eq, oneSidedLaplace_const_mul,
      case3InhomGreen_eq_laplace d cBar f₂ hc hp ht hb hx.1 s]
  · refine tsum_congr fun n ↦ ?_
    simp only [C, α, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
    rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 2; congr 1; ring

end LaplaceInversion

/-! ### 4. Boundary Conditions, Initial Condition, and Classical PDE Satisfaction -/

section BoundaryAndInitialConditions

variable (a d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar) (hp : ∀ y, 0 < cBar y)
variable (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
variable (hb : Tendsto (travelTimeIntegral cBar) atBot atBot)

theorem case3TimeSol_bc_zero {L : ℝ} (hL : 0 < L) (R₀ R_L : ℝ) {t : ℝ} (ht0 : 0 ≤ t) :
    case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L 0 t 1 =
      R₀ * case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L 0 t 0 := by
  rw [case3TimeSol_apply_one, case3TimeSol_apply_zero, case3TimeW2_apply, case3TimeW1_apply]
  have hlead : heaviside (charCoord cBar hc hp ht hb 0 t) = 0 :=
    heaviside_of_nonpos (charCoord_zero_nonpos cBar hc hp ht hb ht0)
  rw [hlead, mul_zero, zero_add]
  have hsum := case3TimeW1_summable a d cBar f₂ hc hp ht hb L R₀ R_L hL
    (left_mem_Icc.mpr hL.le) t
  rw [← hsum.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [case3AlphaN_zero_eq_betaN, case3YN_zero_eq_ZN, case3XiN_zero_eq_GammaN]; ring

theorem case3TimeSol_bc_L_pos {L : ℝ} (hL : 0 < L) (R₀ R_L : ℝ) {t : ℝ} (ht0 : 0 < t) :
    case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L L t 0 =
      R_L * case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L L t 1 := by
  rw [case3TimeSol_apply_zero, case3TimeSol_apply_one, case3TimeW1_apply, case3TimeW2_apply]
  have hsum1 := case3TimeW1_summable a d cBar f₂ hc hp ht hb L R₀ R_L hL
    (right_mem_Icc.mpr hL.le) t
  have hsum2 := case3TimeW2_summable a d cBar f₂ hc hp ht hb L R₀ R_L hL
    (right_mem_Icc.mpr hL.le) t
  rw [hsum1.tsum_eq_zero_add, mul_add, ← hsum2.tsum_mul_left]
  congr 1
  · rw [case3YN_zero_right, case3XiN_zero_right, case3AlphaN_zero_right]
    simp [heaviside_of_pos ht0]
    ring
  · refine tsum_congr fun n ↦ ?_
    rw [case3YN_succ_right, case3XiN_succ_right, case3AlphaN_succ_right]; ring

theorem case3TimeW1_zero {L : ℝ} (hL : 0 ≤ L) (R₀ R_L : ℝ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L x 0 = 0 := by
  rw [case3TimeW1_apply]
  have h0 : ∀ n : ℕ, R_L * (R₀ * R_L) ^ n *
      Real.exp (case3YN a d cBar L n x -
        coeffTravelIntegral cBar d (case3XiN cBar hc hp ht hb L n x 0)) *
      f₂ (case3XiN cBar hc hp ht hb L n x 0) *
      heaviside (case3XiN cBar hc hp ht hb L n x 0) * heaviside (0 - case3AlphaN cBar L n x) = 0 :=
    fun n ↦ by
      rw [zero_sub, heaviside_of_nonpos (neg_nonpos.mpr
        (case3AlphaN_nonneg_of_mem_Icc hc hp hL hx n)), mul_zero]
  simp only [h0, tsum_zero]

theorem case3TimeW2_zero_of_pos {L : ℝ} (hL : 0 < L) (R₀ R_L : ℝ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L x 0 = f₂ x := by
  rw [case3TimeW2_apply]
  have h0 : ∀ n : ℕ, (R₀ * R_L) ^ (n + 1) *
      Real.exp (case3ZN a d cBar L n x -
        coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n x 0)) *
      f₂ (case3GammaN cBar hc hp ht hb L n x 0) *
      heaviside (case3GammaN cBar hc hp ht hb L n x 0) *
        heaviside (0 - case3BetaN cBar L n x) = 0 :=
    fun n ↦ by
      rw [zero_sub, heaviside_of_nonpos (neg_nonpos.mpr
        (case3BetaN_pos_of_nonneg hc hp hL hx.1.le n).le), mul_zero]
  simp only [h0, tsum_zero, add_zero, charCoord_zero_time, sub_self, Real.exp_zero, one_mul,
    heaviside_of_pos hx.1, mul_one]

theorem charBCHolds_case3TimeSol {L : ℝ} (hL : 0 < L) (R₀ R_L : ℝ) (hcorner : R_L * f₂ L = 0) :
    CharBCHolds R₀ R_L 0 0 L (case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L) := by
  rw [charBCHolds_iff]; intro t ht0
  refine ⟨by simpa using case3TimeSol_bc_zero a d cBar f₂ hc hp ht hb hL R₀ R_L ht0, ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [case3TimeSol_apply_zero, case3TimeSol_apply_one,
      case3TimeW1_zero a d cBar f₂ hc hp ht hb hL.le R₀ R_L (right_mem_Icc.mpr hL.le),
      case3TimeW2_zero_of_pos a d cBar f₂ hc hp ht hb hL R₀ R_L ⟨hL, le_rfl⟩]
    simpa using hcorner.symm
  · simpa using case3TimeSol_bc_L_pos a d cBar f₂ hc hp ht hb hL R₀ R_L ht_pos

theorem charICHolds_case3TimeSol {L : ℝ} (hL : 0 < L) (R₀ R_L : ℝ) (hf₂_zero : f₂ 0 = 0) :
    CharICHolds (fun x ↦ ![0, f₂ x]) L (case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L) := by
  rw [charICHolds_iff]; intro x hx; ext i; fin_cases i
  · exact case3TimeW1_zero a d cBar f₂ hc hp ht hb hL.le R₀ R_L hx
  · rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · dsimp; rw [case3TimeSol_apply_one, case3TimeW2_apply]
      have h0 : ∀ n : ℕ, (R₀ * R_L) ^ (n + 1) *
          Real.exp (case3ZN a d cBar L n 0 -
            coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n 0 0)) *
          f₂ (case3GammaN cBar hc hp ht hb L n 0 0) *
          heaviside (case3GammaN cBar hc hp ht hb L n 0 0) *
          heaviside (0 - case3BetaN cBar L n 0) = 0 := fun n ↦ by
        rw [zero_sub, heaviside_of_nonpos (neg_nonpos.mpr
          (case3BetaN_pos_of_nonneg hc hp hL le_rfl n).le), mul_zero]
      simp only [case3GammaN_apply, zero_sub] at h0
      simp [h0, hf₂_zero]
    · exact case3TimeW2_zero_of_pos a d cBar f₂ hc hp ht hb hL R₀ R_L ⟨hx_pos, hx.2⟩

end BoundaryAndInitialConditions

section PDESatisfaction

private lemma case3_heaviside_shift_eq {cBar f₂ : ℝ → ℝ} (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ}
    (hf₂_supp : ∀ y, y ∉ Ioo 0 L → f₂ y = 0) (α : ℝ) :
    f₂ (charCoord cBar hc hp ht hb L α) * heaviside (charCoord cBar hc hp ht hb L α) *
      heaviside α = f₂ (charCoord cBar hc hp ht hb L α) := by
  by_cases hy : charCoord cBar hc hp ht hb L α ∈ Ioo 0 L
  · rw [heaviside_of_pos hy.1, heaviside_of_pos ((charCoord_lt_iff cBar hc hp ht hb L α).mp hy.2),
      mul_one, mul_one]
  · rw [hf₂_supp _ hy, zero_mul, zero_mul]

private lemma hasDerivAt_char_wave {d cBar f₂ f₂' : ℝ → ℝ} (hd : Continuous d)
    (hc : Continuous cBar) (hp : ∀ y, 0 < cBar y) (hf₂ : ∀ y, HasDerivAt f₂ (f₂' y) y)
    {p : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {x t a₀ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hp_deriv : HasDerivAt p (a₀ / cBar x) x)
    (hη_t : HasDerivAt (fun τ ↦ η x τ) (-cBar (η x t)) t)
    (hη_x : HasDerivAt (fun ξ ↦ η ξ t) (σ * cBar (η x t) / cBar x) x) :
    let u : ℝ → ℝ → ℝ := fun ξ τ ↦
      Real.exp (p ξ - coeffTravelIntegral cBar d (η ξ τ)) * f₂ (η ξ τ)
    ∃ ut ux, HasDerivAt (fun τ ↦ u x τ) ut t ∧ HasDerivAt (fun ξ ↦ u ξ t) ux x ∧
      ut + σ * cBar x * ux = σ * a₀ * u x t := by
  intro u
  have hc0 : ∀ y, cBar y ≠ 0 := fun y ↦ (hp y).ne'
  have hId := hasDerivAt_coeffTravelIntegral hd hc hc0 (η x t)
  have hE_t : HasDerivAt (fun τ ↦ Real.exp (p x - coeffTravelIntegral cBar d (η x τ)))
      (d (η x t) * Real.exp (p x - coeffTravelIntegral cBar d (η x t))) t := by
    have hcomp := (hId.comp t hη_t).const_sub (p x)
    have hsimp : -(d (η x t) / cBar (η x t) * -cBar (η x t)) = d (η x t) := by
      field_simp [hc0 (η x t)]
    rw [hsimp] at hcomp
    exact (hcomp.exp).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hu_t := (hE_t.mul ((hf₂ (η x t)).comp t hη_t)).congr_deriv (by
    simp only [Function.comp_apply]; rfl)
  have hE_x : HasDerivAt (fun ξ ↦ Real.exp (p ξ - coeffTravelIntegral cBar d (η ξ t)))
      (((a₀ - σ * d (η x t)) / cBar x) *
        Real.exp (p x - coeffTravelIntegral cBar d (η x t))) x := by
    have hcomp := hp_deriv.sub (hId.comp x hη_x)
    have hsimp : a₀ / cBar x - d (η x t) / cBar (η x t) * (σ * cBar (η x t) / cBar x) =
        (a₀ - σ * d (η x t)) / cBar x := by
      field_simp [hc0 (η x t), hc0 x]
    rw [hsimp] at hcomp
    exact (hcomp.exp).congr_deriv (by simp only [Function.comp_apply, Pi.sub_apply]; ring)
  have hu_x := (hE_x.mul ((hf₂ (η x t)).comp x hη_x)).congr_deriv (by
    simp only [Function.comp_apply]; rfl)
  refine ⟨_, _, hu_t, hu_x, ?_⟩
  simp only [u]
  rcases hσ with rfl | rfl <;> (field_simp [hc0 x]; ring)

private lemma hasDerivAt_case3YN {a d cBar : ℝ → ℝ} (ha : Continuous a) (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun ξ ↦ case3YN a d cBar L n ξ) (-(a x / cBar x)) x := by
  rw [show (fun ξ ↦ case3YN a d cBar L n ξ) =
      fun ξ ↦ -coeffTravelIntegral cBar a ξ + (coeffTravelIntegral cBar a L +
        (n : ℝ) * (coeffTravelIntegral cBar d L + coeffTravelIntegral cBar a L) +
        coeffTravelIntegral cBar d L) from funext fun ξ ↦ by rw [case3YN_def]; ring]
  exact (hasDerivAt_coeffTravelIntegral ha hc (fun y ↦ (hp y).ne') x).neg.add_const _

private lemma hasDerivAt_case3ZN {a d cBar : ℝ → ℝ} (hd : Continuous d) (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun ξ ↦ case3ZN a d cBar L n ξ) (d x / cBar x) x := by
  rw [show (fun ξ ↦ case3ZN a d cBar L n ξ) =
      fun ξ ↦ coeffTravelIntegral cBar d ξ + (coeffTravelIntegral cBar a L +
        (n : ℝ) * (coeffTravelIntegral cBar d L + coeffTravelIntegral cBar a L) +
        coeffTravelIntegral cBar d L) from funext fun ξ ↦ by rw [case3ZN_def]; ring]
  exact (hasDerivAt_coeffTravelIntegral hd hc (fun y ↦ (hp y).ne') x).add_const _

private lemma hasDerivAt_charCoord_shift {cBar : ℝ → ℝ} (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y)
    (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) (L : ℝ) {α : ℝ → ℝ} {α' x t : ℝ}
    (hα : HasDerivAt α α' x) :
    HasDerivAt (fun τ ↦ charCoord cBar hc hp ht hb L (τ - α x))
      (-cBar (charCoord cBar hc hp ht hb L (t - α x))) t ∧
    HasDerivAt (fun ξ ↦ charCoord cBar hc hp ht hb L (t - α ξ))
      (α' * cBar (charCoord cBar hc hp ht hb L (t - α x))) x := by
  have h1 := hasDerivAt_charCoord_time cBar hc hp ht hb L (t - α x)
  constructor
  · exact (h1.comp t ((hasDerivAt_id t).sub_const (α x))).congr_deriv (mul_one _)
  · exact (h1.comp x (hα.const_sub t)).congr_deriv (by ring)

theorem isCharHyperbolicSol_case3TimeSol (a d cBar f₂ f₂' : ℝ → ℝ) (ha : Continuous a)
    (hd : Continuous d) (hc : Continuous cBar) (hp : ∀ y, 0 < cBar y)
    (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) {L : ℝ} (hL : 0 < L)
    (R₀ R_L : ℝ) (hf₂ : ∀ y, HasDerivAt f₂ (f₂' y) y)
    (hf₂_supp : ∀ y, y ∉ Ioo 0 L → f₂ y = 0) :
    IsCharHyperbolicSol cBar (fun x ↦ Matrix.of ![![a x, 0], ![0, d x]]) 0 L
      (case3TimeSol a d cBar f₂ hc hp ht hb L R₀ R_L) := by
  rw [isCharHyperbolicSol_iff]
  intro x hx t _
  have hc0 : ∀ y, cBar y ≠ 0 := fun y ↦ (hp y).ne'
  obtain ⟨N, hN⟩ := case3_tail_vanish hc hp hL hx t
  let u₁ : ℕ → ℝ → ℝ → ℝ := fun n ξ τ ↦ Real.exp (case3YN a d cBar L n ξ -
    coeffTravelIntegral cBar d (case3XiN cBar hc hp ht hb L n ξ τ)) *
    f₂ (case3XiN cBar hc hp ht hb L n ξ τ)
  let c₁ : ℕ → ℝ := fun n ↦ R_L * (R₀ * R_L) ^ n
  let lead : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.exp (coeffTravelIntegral cBar d ξ -
    coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb ξ τ)) *
    f₂ (charCoord cBar hc hp ht hb ξ τ)
  let u₂ : ℕ → ℝ → ℝ → ℝ := fun n ξ τ ↦ Real.exp (case3ZN a d cBar L n ξ -
    coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n ξ τ)) *
    f₂ (case3GammaN cBar hc hp ht hb L n ξ τ)
  let c₂ : ℕ → ℝ := fun n ↦ (R₀ * R_L) ^ (n + 1)
  have hw1_eq : ∀ ξ ∈ Ioo (x - 1) (x + 1), ∀ τ ∈ Ioo (t - 1) (t + 1),
      case3TimeW1 a d cBar f₂ hc hp ht hb L R₀ R_L ξ τ =
        ∑ n ∈ Finset.range N, c₁ n * u₁ n ξ τ := by
    intro ξ hξ τ hτ; rw [case3TimeW1_apply]
    have hterm : ∀ n, R_L * (R₀ * R_L) ^ n * Real.exp (case3YN a d cBar L n ξ -
        coeffTravelIntegral cBar d (case3XiN cBar hc hp ht hb L n ξ τ)) *
        f₂ (case3XiN cBar hc hp ht hb L n ξ τ) *
        heaviside (case3XiN cBar hc hp ht hb L n ξ τ) *
        heaviside (τ - case3AlphaN cBar L n ξ) = c₁ n * u₁ n ξ τ := fun n ↦ by
      have hsh := case3_heaviside_shift_eq hc hp ht hb hf₂_supp (τ - case3AlphaN cBar L n ξ)
      simp only [case3XiN_apply, u₁, c₁] at hsh ⊢
      have hfac : ∀ p q r s : ℝ, p * q * r * s = p * (q * r * s) := fun _ _ _ _ ↦ by ring
      rw [hfac, hsh]; ring
    simp_rw [hterm]
    refine tsum_eq_sum fun n hn ↦ ?_
    have hlt := (hN n (by simpa [Finset.mem_range, not_lt] using hn) ξ hξ τ hτ).1
    have hout : case3XiN cBar hc hp ht hb L n ξ τ ∉ Ioo 0 L := by
      rw [case3XiN_mem_Ioo_iff]; exact fun h ↦ hlt.not_gt h.1
    simp only [u₁, hf₂_supp _ hout, mul_zero]
  have hw2_eq : ∀ ξ ∈ Ioo (x - 1) (x + 1), ∀ τ ∈ Ioo (t - 1) (t + 1),
      case3TimeW2 a d cBar f₂ hc hp ht hb L R₀ R_L ξ τ =
        lead ξ τ + ∑ n ∈ Finset.range N, c₂ n * u₂ n ξ τ := by
    intro ξ hξ τ hτ; rw [case3TimeW2_apply]
    congr 1
    · by_cases hmem : charCoord cBar hc hp ht hb ξ τ ∈ Ioo 0 L
      · simp [lead, heaviside_of_pos hmem.1]
      · simp [lead, hf₂_supp _ hmem]
    · have hterm : ∀ n, (R₀ * R_L) ^ (n + 1) * Real.exp (case3ZN a d cBar L n ξ -
          coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n ξ τ)) *
          f₂ (case3GammaN cBar hc hp ht hb L n ξ τ) *
          heaviside (case3GammaN cBar hc hp ht hb L n ξ τ) *
          heaviside (τ - case3BetaN cBar L n ξ) = c₂ n * u₂ n ξ τ := fun n ↦ by
        have hsh := case3_heaviside_shift_eq hc hp ht hb hf₂_supp (τ - case3BetaN cBar L n ξ)
        simp only [case3GammaN_apply, u₂, c₂] at hsh ⊢
        have hfac : ∀ p q r s : ℝ, p * q * r * s = p * (q * r * s) := fun _ _ _ _ ↦ by ring
        rw [hfac, hsh]; ring
      simp_rw [hterm]
      refine tsum_eq_sum fun n hn ↦ ?_
      have hlt := (hN n (by simpa [Finset.mem_range, not_lt] using hn) ξ hξ τ hτ).2
      have hout : case3GammaN cBar hc hp ht hb L n ξ τ ∉ Ioo 0 L := by
        rw [case3GammaN_mem_Ioo_iff]; exact fun h ↦ hlt.not_gt h.1
      simp only [u₂, hf₂_supp _ hout, mul_zero]
  have hx_mem : x ∈ Ioo (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have ht_mem : t ∈ Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hα_d : ∀ n, HasDerivAt (case3AlphaN cBar L n) (-(1 / cBar x)) x := fun n ↦ by
    rw [show case3AlphaN cBar L n = fun ξ ↦ -travelTimeIntegral cBar ξ +
        (2 * (n : ℝ) + 1) * travelTimeIntegral cBar L from
      funext fun ξ ↦ case3AlphaN_def cBar L n ξ]
    exact (hasDerivAt_travelTimeIntegral hc hc0 x).neg.add_const _
  have hβ_d : ∀ n, HasDerivAt (case3BetaN cBar L n) (1 / cBar x) x := fun n ↦ by
    rw [show case3BetaN cBar L n = fun ξ ↦ travelTimeIntegral cBar ξ +
        (2 * (n : ℝ) + 1) * travelTimeIntegral cBar L from
      funext fun ξ ↦ case3BetaN_def cBar L n ξ]
    exact (hasDerivAt_travelTimeIntegral hc hc0 x).add_const _
  choose vt1 vx1 hvt1 hvx1 hpde1 using fun n ↦
    hasDerivAt_char_wave hd hc hp hf₂
      (η := fun ξ τ ↦ charCoord cBar hc hp ht hb L (τ - case3AlphaN cBar L n ξ))
      (a₀ := -a x) (Or.inr rfl) ((hasDerivAt_case3YN (d := d) ha hc hp L n x).congr_deriv
        (by ring))
      (hasDerivAt_charCoord_shift hc hp ht hb L (hα_d n) (t := t)).1
      ((hasDerivAt_charCoord_shift hc hp ht hb L (hα_d n) (t := t)).2.congr_deriv (by ring))
  obtain ⟨lt, lx, hlt_d, hlx_d, hpde_lead⟩ := hasDerivAt_char_wave hd hc hp hf₂
    (η := charCoord cBar hc hp ht hb) (a₀ := d x) (Or.inl rfl)
    (hasDerivAt_coeffTravelIntegral hd hc hc0 x)
    (hasDerivAt_charCoord_time cBar hc hp ht hb x t)
    ((hasDerivAt_charCoord_space cBar hc hp ht hb x t).congr_deriv (by ring))
  choose vt2 vx2 hvt2 hvx2 hpde2 using fun n ↦
    hasDerivAt_char_wave hd hc hp hf₂
      (η := fun ξ τ ↦ charCoord cBar hc hp ht hb L (τ - case3BetaN cBar L n ξ))
      (a₀ := d x) (Or.inl rfl) (hasDerivAt_case3ZN (a := a) hd hc hp L n x)
      (hasDerivAt_charCoord_shift hc hp ht hb L (hβ_d n) (t := t)).1
      ((hasDerivAt_charCoord_shift hc hp ht hb L (hβ_d n) (t := t)).2.congr_deriv (by ring))
  refine ⟨![∑ n ∈ Finset.range N, c₁ n * vt1 n, lt + ∑ n ∈ Finset.range N, c₂ n * vt2 n],
      ![∑ n ∈ Finset.range N, c₁ n * vx1 n, lx + ∑ n ∈ Finset.range N, c₂ n * vx2 n],
      ?_, ?_, ?_⟩
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simpa only [case3TimeSol_apply_zero, Matrix.cons_val_zero] using
        (HasDerivAt.fun_sum fun n _ ↦ (hvt1 n).const_mul (c₁ n)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun τ hτ ↦ hw1_eq x hx_mem τ hτ)
    · simpa only [case3TimeSol_apply_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        (hlt_d.add (HasDerivAt.fun_sum fun n _ ↦ (hvt2 n).const_mul (c₂ n))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun τ hτ ↦ hw2_eq x hx_mem τ hτ)
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simpa only [case3TimeSol_apply_zero, Matrix.cons_val_zero] using
        (HasDerivAt.fun_sum fun n _ ↦ (hvx1 n).const_mul (c₁ n)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_mem) fun ξ hξ ↦ hw1_eq ξ hξ t ht_mem)
    · simpa only [case3TimeSol_apply_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        (hlx_d.add (HasDerivAt.fun_sum fun n _ ↦ (hvx2 n).const_mul (c₂ n))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_mem) fun ξ hξ ↦ hw2_eq ξ hξ t ht_mem)
  · ext i
    rw [Pi.add_apply, diagSpeedMat_def, Matrix.mulVec_diagonal]
    revert i; rw [Fin.forall_fin_two]; constructor
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.add_apply,
        Pi.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, case3TimeSol_apply_zero,
        hw1_eq x hx_mem t ht_mem]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [u₁, case3XiN_apply]
      linear_combination c₁ n * hpde1 n
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.add_apply,
        Pi.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, zero_add, add_zero, case3TimeSol_apply_one,
        hw2_eq x hx_mem t ht_mem]
      have hsum_eq : ∑ n ∈ Finset.range N, (c₂ n * vt2 n + cBar x * (c₂ n * vx2 n)) =
          ∑ n ∈ Finset.range N, d x * (c₂ n * u₂ n x t) :=
        Finset.sum_congr rfl fun n _ ↦ by
          simp only [u₂, case3GammaN_apply]
          linear_combination c₂ n * hpde2 n
      rw [mul_add (cBar x), mul_add (d x), Finset.mul_sum, Finset.mul_sum, ← hsum_eq,
        Finset.sum_add_distrib]
      linear_combination hpde_lead

/-- Smooth compactly supported bump on `(0, 2)`: `(y * (2 - y)) ^ 2` on `(0, 2)` and `0`
elsewhere. -/
noncomputable def case3SmoothBump (y : ℝ) : ℝ :=
  if y ∈ Ioo 0 2 then (y * (2 - y)) ^ 2 else 0

theorem case3SmoothBump_def :
    case3SmoothBump = fun y ↦ if y ∈ Ioo 0 2 then (y * (2 - y)) ^ 2 else 0 := by rfl

@[simp] theorem case3SmoothBump_apply (y : ℝ) :
    case3SmoothBump y = if y ∈ Ioo 0 2 then (y * (2 - y)) ^ 2 else 0 := by rfl

/-- Derivative of `case3SmoothBump` on `ℝ`. -/
noncomputable def case3SmoothBumpDeriv (y : ℝ) : ℝ :=
  if y ∈ Ioo 0 2 then 2 * (y * (2 - y)) * (2 - 2 * y) else 0

theorem case3SmoothBumpDeriv_def :
    case3SmoothBumpDeriv = fun y ↦
      if y ∈ Ioo 0 2 then 2 * (y * (2 - y)) * (2 - 2 * y) else 0 := by rfl

@[simp] theorem case3SmoothBumpDeriv_apply (y : ℝ) :
    case3SmoothBumpDeriv y = if y ∈ Ioo 0 2 then 2 * (y * (2 - y)) * (2 - 2 * y) else 0 := by rfl

private lemma hasDerivAt_case3SmoothBump (y : ℝ) :
    HasDerivAt case3SmoothBump (case3SmoothBumpDeriv y) y := by
  let p : ℝ → ℝ := fun z ↦ (z * (2 - z)) ^ 2
  have hp_deriv : ∀ z, HasDerivAt p (2 * (z * (2 - z)) * (2 - 2 * z)) z := fun z ↦ by
    have hinner : HasDerivAt (fun w : ℝ ↦ w * (2 - w)) (2 - 2 * z) z :=
      ((hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 2)).congr_deriv (by ring)
    exact (hinner.pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · rw [case3SmoothBumpDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hy0.not_gt]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hy0) fun z hz ↦ by simp [hz.not_gt])
  · rw [case3SmoothBumpDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (lt_irrefl 0)]
    have hleft : HasDerivWithinAt case3SmoothBump 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun z hz ↦ by simp [not_lt.mpr hz]) (by simp)
    have hright : HasDerivWithinAt case3SmoothBump 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt p 0 (Ici 0) 0 := by
        simpa [p] using (hp_deriv 0).hasDerivWithinAt
      refine hd.congr_of_eventuallyEq ?_ (by simp [p])
      filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 2)] with z hz
      rcases eq_or_lt_of_le hz.1 with rfl | hz0 <;> simp [p, hz.2, *]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hleft.union hright
  · rcases lt_trichotomy y 2 with hy2 | rfl | hy2
    · have hy_mem : y ∈ Ioo 0 2 := ⟨hy0, hy2⟩
      rw [case3SmoothBumpDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy_mem h]
      exact (hp_deriv y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy_mem) fun z hz ↦ by simp [p, hz])
    · rw [case3SmoothBumpDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl 2)]
      have hleft : HasDerivWithinAt case3SmoothBump 0 (Iic 2) 2 := by
        have hd : HasDerivWithinAt p 0 (Iic 2) 2 := by
          simpa [p] using (hp_deriv 2).hasDerivWithinAt
        refine hd.congr_of_eventuallyEq ?_ (by simp [p])
        filter_upwards [Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 2)] with z hz
        rcases eq_or_lt_of_le hz.2 with rfl | hz2 <;> simp [p, hz.1, *]
      have hright : HasDerivWithinAt case3SmoothBump 0 (Ici 2) 2 :=
        (hasDerivWithinAt_const (2 : ℝ) (Ici (2 : ℝ)) (0 : ℝ)).congr
          (fun z hz ↦ by simp [not_lt.mpr hz]) (by simp)
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (2 : ℝ))]
      exact hleft.union hright
    · rw [case3SmoothBumpDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy2.not_gt]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy2) fun z hz ↦ by simp [hz.not_gt])

/-- Non-vacuity witness: PDE, BCs, IC, Laplace inversion, and nontriviality all hold jointly on
`a(x) = d(x) = 1 + x`, `cBar(x) = 1`, `L = 2`, `R₀ = R_L = 1`, `s = 3`, `f₂ = case3SmoothBump`. -/
theorem case3TimeSol_nonvacuity_witness :
    let a : ℝ → ℝ := fun x ↦ 1 + x
    let d : ℝ → ℝ := fun x ↦ 1 + x
    let cBar : ℝ → ℝ := fun _ ↦ 1
    let L : ℝ := 2
    let R₀ : ℝ := 1
    let R_L : ℝ := 1
    let hc : Continuous cBar := continuous_const
    let hbd := tendsto_travelTimeIntegral_of_bounded hc (m := 1) (M := 1) one_pos
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let W := case3TimeSol a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 L R₀ R_L
    IsCharHyperbolicSol cBar (fun x ↦ Matrix.of ![![a x, 0], ![0, d x]]) 0 L W ∧
      CharBCHolds R₀ R_L 0 0 L W ∧ CharICHolds (fun x ↦ ![0, case3SmoothBump x]) L W ∧
      oneSidedLaplace (fun t ↦ (W 1 t 0 : ℂ)) 3 =
        case3LaplaceW1 a d cBar case3SmoothBump L R₀ R_L 1 3 ∧
      oneSidedLaplace (fun t ↦ (W 1 t 1 : ℂ)) 3 =
        case3LaplaceW2 a d cBar case3SmoothBump L R₀ R_L 1 3 ∧ W 1 (1 / 2) 1 ≠ 0 := by
  intro a d cBar L R₀ R_L hc hbd W
  have ha : Continuous a := continuous_const.add continuous_id
  have hd : Continuous d := continuous_const.add continuous_id
  have hf₂_supp : ∀ y, y ∉ Ioo 0 L → case3SmoothBump y = 0 :=
    fun y hy ↦ by dsimp only [L] at hy; simp [hy]
  have hf₂_cont : Continuous case3SmoothBump :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_case3SmoothBump y).continuousAt
  have hI_int : coeffTravelIntegral cBar a 2 = 4 := by
    rw [coeffTravelIntegral_def, show (fun y : ℝ ↦ a y / cBar y) = fun y : ℝ ↦ (1 : ℝ) + y from
      funext fun y ↦ by simp [a, cBar]]
    rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 2),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  have hs : R₀ * R_L = 0 ∨ (Real.log |R₀ * R_L| + coeffTravelIntegral cBar a L +
      coeffTravelIntegral cBar d L) / (2 * travelTimeIntegral cBar L) < (3 : ℂ).re := by
    right
    have hIL2 : travelTimeIntegral cBar L = 2 := by simp [cBar, L, travelTimeIntegral_const]
    rw [show d = a from rfl, show L = 2 from rfl, hI_int, hIL2]
    simp only [R₀, R_L, mul_one, abs_one, Real.log_one, zero_add, Complex.re_ofNat]; norm_num
  refine ⟨isCharHyperbolicSol_case3TimeSol a d cBar case3SmoothBump case3SmoothBumpDeriv
      ha hd hc hbd.1 hbd.2.1 hbd.2.2 (by norm_num) R₀ R_L hasDerivAt_case3SmoothBump hf₂_supp,
    charBCHolds_case3TimeSol a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 (by norm_num)
      R₀ R_L (by simp [R_L, L]),
    charICHolds_case3TimeSol a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 (by norm_num)
      R₀ R_L (by simp), ?_, ?_, ?_⟩
  · simpa only [W, case3TimeSol_apply_zero] using oneSidedLaplace_case3TimeW1 a d cBar
      case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 (by norm_num) hd.continuousOn hf₂_cont.continuousOn
      R₀ R_L (by norm_num [L]) 3 hs
  · simpa only [W, case3TimeSol_apply_one] using oneSidedLaplace_case3TimeW2 a d cBar
      case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 (by norm_num) hd.continuousOn hf₂_cont.continuousOn
      R₀ R_L (by norm_num [L]) 3 hs
  · have hcoord : charCoord cBar hc hbd.1 hbd.2.1 hbd.2.2 1 (1 / 2) = 1 / 2 := by
      have hce : cBar = fun _ ↦ (1 : ℝ) := rfl
      have h12 : charCoord cBar hc hbd.1 hbd.2.1 hbd.2.2 1 (1 / 2) =
          charCoord (fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ one_pos)
            (by simpa [hce] using hbd.2.1) (by simpa [hce] using hbd.2.2) 1 (1 / 2) := rfl
      rw [h12, charCoord_const one_pos (by simpa [hce] using hbd.2.1)
        (by simpa [hce] using hbd.2.2) 1 (1 / 2)]
      norm_num
    have h0 : ∀ n : ℕ, (R₀ * R_L) ^ (n + 1) * Real.exp (case3ZN a d cBar L n 1 -
        coeffTravelIntegral cBar d (case3GammaN cBar hc hbd.1 hbd.2.1 hbd.2.2 L n 1 (1 / 2))) *
        case3SmoothBump (case3GammaN cBar hc hbd.1 hbd.2.1 hbd.2.2 L n 1 (1 / 2)) *
        heaviside (case3GammaN cBar hc hbd.1 hbd.2.1 hbd.2.2 L n 1 (1 / 2)) *
        heaviside ((1 / 2 : ℝ) - case3BetaN cBar L n 1) = 0 := fun n ↦ by
      have hge := case3BetaN_ge_of_nonneg hc hbd.1 (L := L) (x := 1) (by norm_num) n
      have hIL2 : travelTimeIntegral cBar L = 2 := by simp [cBar, L, travelTimeIntegral_const]
      rw [hIL2] at hge
      have hzero : heaviside ((1 / 2 : ℝ) - case3BetaN cBar L n 1) = 0 :=
        heaviside_of_nonpos
          (sub_nonpos.mpr (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]))
      rw [hzero, mul_zero]
    rw [show W 1 (1 / 2) 1 = case3TimeW2 a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2
        L R₀ R_L 1 (1 / 2) from rfl, case3TimeW2_apply, hcoord, heaviside_of_pos (by norm_num)]
    simp only [h0, tsum_zero, add_zero, mul_one]
    have hb_pos : case3SmoothBump (1 / 2) ≠ 0 := by
      rw [case3SmoothBump_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 2) h]
      norm_num
    exact mul_ne_zero (Real.exp_pos _).ne' hb_pos

end PDESatisfaction

/-! ### 5. Disproof of the Line-498 Sign Error in `\eqref{eqn: final4}` -/

section Line498Erratum

/-- Unadjusted line-498 formula for `w₂(x, t)` carrying `+I_{cBar/d}(ξ)` instead of
`-I_{cBar/d}(ξ)`. -/
noncomputable def case3TimeW2Line498 (a d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) (L R₀ R_L x t : ℝ) : ℝ :=
  Real.exp (coeffTravelIntegral cBar d x +
    coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
    f₂ (charCoord cBar hc hp ht hb x t) * heaviside (charCoord cBar hc hp ht hb x t) +
    ∑' n : ℕ, (R₀ * R_L) ^ (n + 1) *
      Real.exp (case3ZN a d cBar L n x -
        coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n x t)) *
      f₂ (case3GammaN cBar hc hp ht hb L n x t) *
      heaviside (case3GammaN cBar hc hp ht hb L n x t) * heaviside (t - case3BetaN cBar L n x)

theorem case3TimeW2Line498_def (a d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) (L R₀ R_L : ℝ) :
    case3TimeW2Line498 a d cBar f₂ hc hp ht hb L R₀ R_L = fun x t ↦
      Real.exp (coeffTravelIntegral cBar d x +
        coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
        f₂ (charCoord cBar hc hp ht hb x t) * heaviside (charCoord cBar hc hp ht hb x t) +
        ∑' n : ℕ, (R₀ * R_L) ^ (n + 1) *
          Real.exp (case3ZN a d cBar L n x -
            coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n x t)) *
          f₂ (case3GammaN cBar hc hp ht hb L n x t) *
          heaviside (case3GammaN cBar hc hp ht hb L n x t) *
          heaviside (t - case3BetaN cBar L n x) := by rfl

@[simp] theorem case3TimeW2Line498_apply (a d cBar f₂ : ℝ → ℝ) (hc : Continuous cBar)
    (hp : ∀ y, 0 < cBar y) (ht : Tendsto (travelTimeIntegral cBar) atTop atTop)
    (hb : Tendsto (travelTimeIntegral cBar) atBot atBot) (L R₀ R_L x t : ℝ) :
    case3TimeW2Line498 a d cBar f₂ hc hp ht hb L R₀ R_L x t =
      Real.exp (coeffTravelIntegral cBar d x +
        coeffTravelIntegral cBar d (charCoord cBar hc hp ht hb x t)) *
        f₂ (charCoord cBar hc hp ht hb x t) * heaviside (charCoord cBar hc hp ht hb x t) +
        ∑' n : ℕ, (R₀ * R_L) ^ (n + 1) *
          Real.exp (case3ZN a d cBar L n x -
            coeffTravelIntegral cBar d (case3GammaN cBar hc hp ht hb L n x t)) *
          f₂ (case3GammaN cBar hc hp ht hb L n x t) *
          heaviside (case3GammaN cBar hc hp ht hb L n x t) *
          heaviside (t - case3BetaN cBar L n x) := by rfl

private lemma re_laplace_zero_Ioo_one (f g : ℝ → ℝ)
    (hsupp : ∀ t ∈ Ioi (0 : ℝ), t ∉ Ioo 0 1 → f t = 0)
    (hagree : ∀ t ∈ Ioo (0 : ℝ) 1, f t = g t) :
    (oneSidedLaplace (fun t ↦ (f t : ℂ)) 0).re = ∫ τ in (0 : ℝ)..1, g τ := by
  rw [oneSidedLaplace_def]
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re, ← integral_indicator measurableSet_Ioi,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht0 : 0 < t <;> by_cases ht1 : t < 1
  · simp [Set.indicator_of_mem, ht0, ht1, hagree t ⟨ht0, ht1⟩]
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, ht0, ht1,
      hsupp t ht0 (fun h ↦ ht1 h.2)]
  · simp [Set.indicator_of_notMem, ht0]
  · simp [Set.indicator_of_notMem, ht0]

/-- Disproof of the unadjusted line-498 formula `case3TimeW2Line498` on a genuine smooth
compactly-supported solution (`cBar = 1`, `a = 0`, `d = 1`, `L = 2`, `f₂ = case3SmoothBump`):
1. It violates `CharICHolds` at `x = 1`;
2. It disagrees pointwise with `case3TimeW2` at `(1, 1 / 2)`;
3. Its Laplace transform at `(1, 0)` disagrees with `case3LaplaceW2`;
4. With `R₀ = 0, R_L = 1`, it violates `CharBCHolds` at `(2, 1)`. -/
theorem disproof_case3_line498_sign :
    let a : ℝ → ℝ := fun _ ↦ 0
    let d : ℝ → ℝ := fun _ ↦ 1
    let cBar : ℝ → ℝ := fun _ ↦ 1
    let L : ℝ := 2
    let hc : Continuous cBar := continuous_const
    let hbd := tendsto_travelTimeIntegral_of_bounded hc (m := 1) (M := 1) one_pos
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let w2Wrong := case3TimeW2Line498 a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 L 0 0
    let w2True := case3TimeW2 a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 L 0 0
    let WWrong := fun x t ↦
      ![case3TimeW1 a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 L 0 0 x t, w2Wrong x t]
    let WWrongBC := fun x t ↦
      ![case3TimeW1 a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 L 0 1 x t,
        case3TimeW2Line498 a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 L 0 1 x t]
    ¬ CharICHolds (fun x ↦ ![0, case3SmoothBump x]) L WWrong ∧
      w2Wrong 1 (1 / 2) ≠ w2True 1 (1 / 2) ∧
      oneSidedLaplace (fun t ↦ (w2Wrong 1 t : ℂ)) 0 ≠
        case3LaplaceW2 a d cBar case3SmoothBump L 0 0 1 0 ∧
      ¬ CharBCHolds 0 1 0 0 L WWrongBC := by
  intro a d cBar L hc hbd w2Wrong w2True WWrong WWrongBC
  have hconst : ∀ x t, charCoord cBar hc hbd.1 hbd.2.1 hbd.2.2 x t = x - t := fun x t ↦ by
    simpa [cBar] using charCoord_const one_pos hbd.2.1 hbd.2.2 x t
  have hI_d : ∀ y, coeffTravelIntegral cBar d y = y := fun y ↦ by
    simp [cBar, d, coeffTravelIntegral_const]
  have hf1 : case3SmoothBump 1 = 1 := by
    rw [case3SmoothBump_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 : ℝ) ∈ Ioo 0 2) h]
    norm_num
  have hf_half : case3SmoothBump (1 / 2) = 9 / 16 := by
    rw [case3SmoothBump_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 2) h]
    norm_num
  have hzero_tsum : ∀ (R_L x t : ℝ),
      ∑' n : ℕ, ((0 : ℝ) * R_L) ^ (n + 1) * Real.exp (case3ZN a d cBar L n x -
        coeffTravelIntegral cBar d (case3GammaN cBar hc hbd.1 hbd.2.1 hbd.2.2 L n x t)) *
        case3SmoothBump (case3GammaN cBar hc hbd.1 hbd.2.1 hbd.2.2 L n x t) *
        heaviside (case3GammaN cBar hc hbd.1 hbd.2.1 hbd.2.2 L n x t) *
        heaviside (t - case3BetaN cBar L n x) = 0 := fun _ _ _ ↦ by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hic; rw [charICHolds_iff] at hic
    have h1 := congrArg (fun v : Fin 2 → ℝ ↦ v 1) (hic 1 (by norm_num [L]))
    simp only [WWrong, w2Wrong, case3TimeW2Line498_apply, hconst, hI_d, mul_zero,
      zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero, heaviside_of_pos one_pos, mul_one, add_zero, hf1] at h1
    simp at h1
  · simp only [w2Wrong, w2True, case3TimeW2Line498_apply, case3TimeW2_apply, hconst, hI_d,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      heaviside_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_one, mul_zero,
      zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero, add_zero, hf_half]
    intro heq
    exact absurd (Real.exp_injective (mul_right_cancel₀ (by norm_num : (9 / 16 : ℝ) ≠ 0) heq))
      (by norm_num)
  · have hf_cont : Continuous case3SmoothBump :=
      continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_case3SmoothBump y).continuousAt
    have hlap_true := oneSidedLaplace_case3TimeW2 a d cBar case3SmoothBump hc hbd.1 hbd.2.1
      hbd.2.2 (L := L) (by norm_num [L]) continuousOn_const
      hf_cont.continuousOn 0 0 (x := 1) (by norm_num [L]) 0 (Or.inl (by norm_num))
    rw [← hlap_true]
    intro heq
    have hre := congrArg Complex.re heq
    have hre1 : (oneSidedLaplace (fun t ↦ (w2Wrong 1 t : ℂ)) 0).re =
        ∫ τ in (0 : ℝ)..1, Real.exp (2 - τ) * case3SmoothBump (1 - τ) :=
      re_laplace_zero_Ioo_one (w2Wrong 1) _ (fun t ht0 hnot ↦ by
        simp only [w2Wrong, case3TimeW2Line498_apply, hconst, hI_d, mul_zero,
          zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero, add_zero,
          heaviside_of_nonpos (show 1 - t ≤ 0 by
            by_contra h; exact hnot ⟨ht0, by linarith⟩), mul_zero])
        (fun τ hτ ↦ by
          simp only [w2Wrong, case3TimeW2Line498_apply, hconst, hI_d, mul_zero,
            zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero, add_zero,
            heaviside_of_pos (sub_pos.mpr hτ.2), mul_one]
          ring_nf)
    have hre2 : (oneSidedLaplace (fun t ↦
        (case3TimeW2 a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 L 0 0 1 t : ℂ)) 0).re =
        ∫ τ in (0 : ℝ)..1, Real.exp τ * case3SmoothBump (1 - τ) :=
      re_laplace_zero_Ioo_one _ _ (fun t ht0 hnot ↦ by
        simp only [case3TimeW2_apply, hconst, hI_d, mul_zero,
          zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero, add_zero,
          heaviside_of_nonpos (show 1 - t ≤ 0 by
            by_contra h; exact hnot ⟨ht0, by linarith⟩), mul_zero])
        (fun τ hτ ↦ by
          simp only [case3TimeW2_apply, hconst, hI_d, mul_zero,
            zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero, add_zero,
            heaviside_of_pos (sub_pos.mpr hτ.2), mul_one]
          ring_nf)
    rw [hre1, hre2] at hre
    have hint1 : IntervalIntegrable
        (fun τ ↦ Real.exp (2 - τ) * case3SmoothBump (1 - τ)) volume 0 1 :=
      ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
        (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun τ ↦ Real.exp τ * case3SmoothBump (1 - τ)) volume 0 1 :=
      (Real.continuous_exp.mul
        (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 1
    have hdiff_pos : 0 < ∫ τ in (0 : ℝ)..1,
        (Real.exp (2 - τ) * case3SmoothBump (1 - τ) - Real.exp τ * case3SmoothBump (1 - τ)) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint1.sub hint2) (fun τ hτ ↦ ?_)
        (by norm_num)
      have hbump : 0 < case3SmoothBump (1 - τ) := by
        rw [case3SmoothBump_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ h]
        exact sq_pos_of_pos (mul_pos (by linarith [hτ.2]) (by linarith [hτ.1]))
      have hexp : Real.exp τ < Real.exp (2 - τ) := Real.exp_lt_exp.mpr (by linarith [hτ.2])
      nlinarith
    rw [intervalIntegral.integral_sub hint1 hint2, hre, sub_self] at hdiff_pos
    exact lt_irrefl 0 hdiff_pos
  · intro hbc; rw [charBCHolds_iff] at hbc
    have hbcL := (hbc 1 (by norm_num : (1 : ℝ) ∈ Ici 0)).2
    simp only [WWrongBC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.zero_apply, add_zero, one_mul] at hbcL
    have hw1_val : case3TimeW1 a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 L 0 1 2 1 =
        Real.exp 1 := by
      rw [case3TimeW1_apply]
      have hsum := case3TimeW1_summable a d cBar case3SmoothBump hc hbd.1
        hbd.2.1 hbd.2.2 L 0 1 (by norm_num : (0 : ℝ) < L) (right_mem_Icc.mpr (by norm_num [L])) 1
      rw [hsum.tsum_eq_zero_add]
      have hrest : ∑' n : ℕ, 1 * ((0 : ℝ) * 1) ^ (n + 1) *
          Real.exp (case3YN a d cBar L (n + 1) 2 - coeffTravelIntegral cBar d
            (case3XiN cBar hc hbd.1 hbd.2.1 hbd.2.2 L (n + 1) 2 1)) *
          case3SmoothBump (case3XiN cBar hc hbd.1 hbd.2.1 hbd.2.2 L (n + 1) 2 1) *
          heaviside (case3XiN cBar hc hbd.1 hbd.2.1 hbd.2.2 L (n + 1) 2 1) *
          heaviside (1 - case3AlphaN cBar L (n + 1) 2) = 0 := by simp
      rw [hrest, add_zero, case3YN_zero_right, case3XiN_zero_right, case3AlphaN_zero_right]
      simp only [L, hconst, hI_d, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num,
        heaviside_of_pos one_pos, hf1, one_mul, pow_zero, mul_one]
    have hw2_val : case3TimeW2Line498 a d cBar case3SmoothBump hc hbd.1 hbd.2.1 hbd.2.2 L 0 1 2 1 =
        Real.exp 3 := by
      rw [case3TimeW2Line498_apply, hzero_tsum, add_zero, hconst, hI_d, hI_d,
        show (2 : ℝ) - 1 = 1 by norm_num]
      simp only [heaviside_of_pos one_pos, mul_one, hf1]
      norm_num
    rw [hw1_val, hw2_val] at hbcL
    exact absurd (Real.exp_injective hbcL) (by norm_num)

end Line498Erratum

end Papers.arxiv_2412_05399
