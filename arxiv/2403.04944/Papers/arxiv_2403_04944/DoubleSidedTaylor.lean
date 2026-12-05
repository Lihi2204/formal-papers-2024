module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maja Petrovic, Branko Malesevic, "The area
   of H\"ugelsch\"affer curves via Taylor series", arXiv:2403.04944,
   https://arxiv.org/abs/2403.04944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maja Petrović and Branko Malešević,
"The area of Hügelschäffer curves via Taylor series", arXiv:2403.04944 (v1),
https://arxiv.org/abs/2403.04944. Original paper copyright (c) 2024 Maja Petrović and Branko
Malešević (figures: (c) First Author), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_04944/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Double-Sided Taylor Approximations and Monotonicity Bounds

This module formalizes Section 3 of Maja Petrović and Branko Malešević,
*"The area of Hügelschäffer curves via Taylor series"*, `arXiv:2403.04944v1`, developing one-sided
derivative limits, first and second Taylor approximations at the endpoints of an open interval
`(α, β)`, the Wu–Debnath double-sided Taylor inequalities under monotonicity of the `n`-th
derivative, and specialized Taylor approximation formulas and monotonicity chains for functions
represented by even power series around `0`.

## Main declarations

* `DoubleSidedTaylor.rightDerivLim`, `DoubleSidedTaylor.leftDerivLim`: right-hand and left-hand
  limits of the `i`-th iterated derivative at `α` and `β`.
* `DoubleSidedTaylor.rightTaylorPoly`, `DoubleSidedTaylor.rightTaylorRem`: first Taylor
  approximation and remainder in a right neighborhood of `α`.
* `DoubleSidedTaylor.leftTaylorPoly`, `DoubleSidedTaylor.leftTaylorRem`: first Taylor
  approximation and remainder in a left neighborhood of `β`.
* `DoubleSidedTaylor.secondRightTaylorPoly`, `DoubleSidedTaylor.secondLeftTaylorPoly`: second
  Taylor approximations interpolating the opposite endpoint limit.
* `DoubleSidedTaylor.secondLeftTaylorPoly_lt_and_lt_leftTaylorPoly_of_strictMonoOn`,
  `DoubleSidedTaylor.rightTaylorPoly_lt_and_lt_secondRightTaylorPoly_of_strictMonoOn`,
  `DoubleSidedTaylor.leftTaylorPoly_lt_and_lt_secondLeftTaylorPoly_of_strictAntiOn`,
  `DoubleSidedTaylor.secondRightTaylorPoly_lt_and_lt_rightTaylorPoly_of_strictAntiOn`: strict
  double-sided Taylor bounds (along with weak counterparts under `MonotoneOn` / `AntitoneOn`).
* `DoubleSidedTaylor.contDiffOn_of_hasSum_even`,
  `DoubleSidedTaylor.rightTaylorPoly_zero_of_hasSum_even`,
  `DoubleSidedTaylor.secondRightTaylorPoly_zero_of_hasSum_even`: specialization of the first and
  second Taylor approximations and double-sided monotonicity chains to even power series.

## Source correspondence

Formalizes Section 3 (lines 669–743) of `arXiv:2403.04944v1`
(`PrePrint_arXiv-The_area_of_Hugelschaffer_curves_via_Taylor_series.TeX`):
* Section 3, Definitions 3.1–3.3, Equations (34)–(39): `rightDerivLim`, `leftDerivLim`,
  `rightTaylorPoly`, `rightTaylorRem`, `leftTaylorPoly`, `leftTaylorRem`,
  `secondRightTaylorPoly`, `secondLeftTaylorPoly`.
* Section 3, `\label{Theorem WD}`, Equations (40)–(41):
  `secondLeftTaylorPoly_lt_and_lt_leftTaylorPoly_of_strictMonoOn`,
  `rightTaylorPoly_lt_and_lt_secondRightTaylorPoly_of_strictMonoOn`,
  `leftTaylorPoly_lt_and_lt_secondLeftTaylorPoly_of_strictAntiOn`,
  `secondRightTaylorPoly_lt_and_lt_rightTaylorPoly_of_strictAntiOn`, and weak counterparts.
* Section 3 even power-series specialization supporting Sections 3.1, 3.2, and 4:
  `contDiffOn_of_hasSum_even`, `rightTaylorPoly_zero_of_hasSum_even`,
  `secondRightTaylorPoly_zero_of_hasSum_even`, and monotonicity chain theorems.
-/

@[expose] public section

namespace Papers.arxiv_2403_04944.DoubleSidedTaylor

open Filter
open scoped Topology Nat ENNReal NNReal

/-! ### One-sided derivative limits and first/second Taylor approximations -/

/-- The right-hand limit `f^{(i)}(α_+)` of the `i`-th iterated derivative of `f` at `α`. -/
noncomputable def rightDerivLim (f : ℝ → ℝ) (α : ℝ) (i : ℕ) : ℝ :=
  limUnder (𝓝[>] α) (iteratedDeriv i f)

theorem rightDerivLim_def (f : ℝ → ℝ) (α : ℝ) (i : ℕ) :
    rightDerivLim f α i = limUnder (𝓝[>] α) (iteratedDeriv i f) := rfl

/-- Evaluation of `rightDerivLim` when the right-hand limit of `iteratedDeriv i f` at `α` exists. -/
theorem rightDerivLim_eq_of_tendsto {f : ℝ → ℝ} {α : ℝ} {i : ℕ} {L : ℝ}
    (h : Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L)) : rightDerivLim f α i = L :=
  h.limUnder_eq

/-- The left-hand limit `f^{(i)}(β_-)` of the `i`-th iterated derivative of `f` at `β`. -/
noncomputable def leftDerivLim (f : ℝ → ℝ) (β : ℝ) (i : ℕ) : ℝ :=
  limUnder (𝓝[<] β) (iteratedDeriv i f)

theorem leftDerivLim_def (f : ℝ → ℝ) (β : ℝ) (i : ℕ) :
    leftDerivLim f β i = limUnder (𝓝[<] β) (iteratedDeriv i f) := rfl

/-- Evaluation of `leftDerivLim` when the left-hand limit of `iteratedDeriv i f` at `β` exists. -/
theorem leftDerivLim_eq_of_tendsto {f : ℝ → ℝ} {β : ℝ} {i : ℕ} {L : ℝ}
    (h : Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L)) : leftDerivLim f β i = L :=
  h.limUnder_eq

/-- The first Taylor approximation of degree `n` of `f` in a right neighborhood of `α`, formed
from the right-hand derivative limits `rightDerivLim f α i`. -/
noncomputable def rightTaylorPoly (f : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), rightDerivLim f α i / (i ! : ℝ) * (x - α) ^ i

theorem rightTaylorPoly_def (f : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) :
    rightTaylorPoly f α n x =
      ∑ i ∈ Finset.range (n + 1), rightDerivLim f α i / (i ! : ℝ) * (x - α) ^ i := rfl

@[simp, grind =]
theorem rightTaylorPoly_zero (f : ℝ → ℝ) (α x : ℝ) :
    rightTaylorPoly f α 0 x = rightDerivLim f α 0 := by simp [rightTaylorPoly]

/-- Recurrence splitting off the top-degree term of `rightTaylorPoly`. -/
theorem rightTaylorPoly_succ (f : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) :
    rightTaylorPoly f α (n + 1) x =
      rightTaylorPoly f α n x +
        rightDerivLim f α (n + 1) / ((n + 1)! : ℝ) * (x - α) ^ (n + 1) :=
  Finset.sum_range_succ _ (n + 1)

@[simp, grind =]
theorem rightTaylorPoly_self (f : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    rightTaylorPoly f α n α = rightDerivLim f α 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [rightTaylorPoly_succ, ih]

/-- Continuity of `rightTaylorPoly f α n` as a polynomial function of `x`. -/
@[fun_prop]
theorem continuous_rightTaylorPoly (f : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    Continuous (rightTaylorPoly f α n) := by unfold rightTaylorPoly; fun_prop

/-- The remainder of the first Taylor approximation in a right neighborhood of `α`, equal to
`f x - rightTaylorPoly f α (n - 1) x` for `n ≥ 1` and `f x` for `n = 0`. -/
noncomputable def rightTaylorRem (f : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then f x else f x - rightTaylorPoly f α (n - 1) x

theorem rightTaylorRem_def (f : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) :
    rightTaylorRem f α n x = if n = 0 then f x else f x - rightTaylorPoly f α (n - 1) x := rfl

@[simp, grind =]
theorem rightTaylorRem_zero (f : ℝ → ℝ) (α x : ℝ) : rightTaylorRem f α 0 x = f x := rfl

@[simp, grind =]
theorem rightTaylorRem_succ (f : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) :
    rightTaylorRem f α (n + 1) x = f x - rightTaylorPoly f α n x := rfl

/-- Evaluation of `rightTaylorRem` for positive index `1 ≤ n`. -/
theorem rightTaylorRem_of_pos {f : ℝ → ℝ} {α : ℝ} {n : ℕ} {x : ℝ} (hn : 1 ≤ n) :
    rightTaylorRem f α n x = f x - rightTaylorPoly f α (n - 1) x := by
  simp [rightTaylorRem, Nat.ne_of_gt hn]

/-- The first Taylor approximation of degree `n` of `f` in a left neighborhood of `β`, formed
from the left-hand derivative limits `leftDerivLim f β i`. -/
noncomputable def leftTaylorPoly (f : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), leftDerivLim f β i / (i ! : ℝ) * (x - β) ^ i

theorem leftTaylorPoly_def (f : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : ℝ) :
    leftTaylorPoly f β n x =
      ∑ i ∈ Finset.range (n + 1), leftDerivLim f β i / (i ! : ℝ) * (x - β) ^ i := rfl

@[simp, grind =]
theorem leftTaylorPoly_zero (f : ℝ → ℝ) (β x : ℝ) :
    leftTaylorPoly f β 0 x = leftDerivLim f β 0 := by simp [leftTaylorPoly]

/-- Recurrence splitting off the top-degree term of `leftTaylorPoly`. -/
theorem leftTaylorPoly_succ (f : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : ℝ) :
    leftTaylorPoly f β (n + 1) x =
      leftTaylorPoly f β n x +
        leftDerivLim f β (n + 1) / ((n + 1)! : ℝ) * (x - β) ^ (n + 1) :=
  Finset.sum_range_succ _ (n + 1)

@[simp, grind =]
theorem leftTaylorPoly_self (f : ℝ → ℝ) (β : ℝ) (n : ℕ) :
    leftTaylorPoly f β n β = leftDerivLim f β 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [leftTaylorPoly_succ, ih]

/-- Continuity of `leftTaylorPoly f β n` as a polynomial function of `x`. -/
@[fun_prop]
theorem continuous_leftTaylorPoly (f : ℝ → ℝ) (β : ℝ) (n : ℕ) :
    Continuous (leftTaylorPoly f β n) := by unfold leftTaylorPoly; fun_prop

/-- The remainder of the first Taylor approximation in a left neighborhood of `β`, equal to
`f x - leftTaylorPoly f β (n - 1) x` for `n ≥ 1` and `f x` for `n = 0`. -/
noncomputable def leftTaylorRem (f : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then f x else f x - leftTaylorPoly f β (n - 1) x

theorem leftTaylorRem_def (f : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : ℝ) :
    leftTaylorRem f β n x = if n = 0 then f x else f x - leftTaylorPoly f β (n - 1) x := rfl

@[simp, grind =]
theorem leftTaylorRem_zero (f : ℝ → ℝ) (β x : ℝ) : leftTaylorRem f β 0 x = f x := rfl

@[simp, grind =]
theorem leftTaylorRem_succ (f : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : ℝ) :
    leftTaylorRem f β (n + 1) x = f x - leftTaylorPoly f β n x := rfl

/-- Evaluation of `leftTaylorRem` for positive index `1 ≤ n`. -/
theorem leftTaylorRem_of_pos {f : ℝ → ℝ} {β : ℝ} {n : ℕ} {x : ℝ} (hn : 1 ≤ n) :
    leftTaylorRem f β n x = f x - leftTaylorPoly f β (n - 1) x := by
  simp [leftTaylorRem, Nat.ne_of_gt hn]

/-- The second Taylor approximation of degree `n` of `f` in a right neighborhood of `α`
relative to the left-hand limit of `f` at `β`. -/
noncomputable def secondRightTaylorPoly (f : ℝ → ℝ) (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => leftDerivLim f β 0
  | m + 1 =>
    rightTaylorPoly f α m x +
      ((x - α) / (β - α)) ^ (m + 1) * (leftDerivLim f β 0 - rightTaylorPoly f α m β)

theorem secondRightTaylorPoly_def (f : ℝ → ℝ) (α β : ℝ) (n : ℕ) (x : ℝ) :
    secondRightTaylorPoly f α β n x =
      match n with
      | 0 => leftDerivLim f β 0
      | m + 1 =>
        rightTaylorPoly f α m x +
          ((x - α) / (β - α)) ^ (m + 1) * (leftDerivLim f β 0 - rightTaylorPoly f α m β) := rfl

@[simp, grind =]
theorem secondRightTaylorPoly_zero (f : ℝ → ℝ) (α β x : ℝ) :
    secondRightTaylorPoly f α β 0 x = leftDerivLim f β 0 := rfl

/-- Explicit formula for `secondRightTaylorPoly` at positive degree `m + 1`. -/
theorem secondRightTaylorPoly_succ (f : ℝ → ℝ) (α β : ℝ) (m : ℕ) (x : ℝ) :
    secondRightTaylorPoly f α β (m + 1) x =
      rightTaylorPoly f α m x +
        ((x - α) / (β - α)) ^ (m + 1) * (leftDerivLim f β 0 - rightTaylorPoly f α m β) := rfl

/-- Continuity of `secondRightTaylorPoly f α β n` as a polynomial function of `x`. -/
@[fun_prop]
theorem continuous_secondRightTaylorPoly (f : ℝ → ℝ) (α β : ℝ) (n : ℕ) :
    Continuous (secondRightTaylorPoly f α β n) := by
  cases n with
  | zero => exact continuous_const
  | succ m => unfold secondRightTaylorPoly; fun_prop

/-- When `f` has a finite left-hand limit at `β` and `1 ≤ n`, the remainder `rightTaylorRem f α n`
tends to `leftDerivLim f β 0 - rightTaylorPoly f α (n - 1) β` as `x → β` from the left. -/
theorem tendsto_rightTaylorRem_nhdsLT {f : ℝ → ℝ} {α β L : ℝ} {n : ℕ}
    (hL : Tendsto f (𝓝[<] β) (𝓝 L)) (hn : 1 ≤ n) :
    Tendsto (rightTaylorRem f α n) (𝓝[<] β)
      (𝓝 (leftDerivLim f β 0 - rightTaylorPoly f α (n - 1) β)) := by
  have h0 : leftDerivLim f β 0 = L := leftDerivLim_eq_of_tendsto (by rwa [iteratedDeriv_zero])
  rw [show rightTaylorRem f α n = fun x ↦ f x - rightTaylorPoly f α (n - 1) x from
    funext fun _ ↦ rightTaylorRem_of_pos hn, h0]
  exact hL.sub (continuous_rightTaylorPoly f α (n - 1)).continuousWithinAt

/-- Left-hand limit identity `R_n^{f, α_+}(β_-) = f(β_-) - T_{n - 1}^{f, α_+}(β)` for `1 ≤ n`. -/
theorem limUnder_rightTaylorRem_nhdsLT {f : ℝ → ℝ} {α β L : ℝ} {n : ℕ}
    (hL : Tendsto f (𝓝[<] β) (𝓝 L)) (hn : 1 ≤ n) :
    limUnder (𝓝[<] β) (rightTaylorRem f α n) =
      leftDerivLim f β 0 - rightTaylorPoly f α (n - 1) β :=
  (tendsto_rightTaylorRem_nhdsLT hL hn).limUnder_eq

/-- Representation of `secondRightTaylorPoly` for `1 ≤ n` directly in terms of the left-hand limit
of `rightTaylorRem f α n` at `β`. -/
theorem secondRightTaylorPoly_of_pos {f : ℝ → ℝ} {α β L : ℝ} {n : ℕ}
    (hL : Tendsto f (𝓝[<] β) (𝓝 L)) (hn : 1 ≤ n) (x : ℝ) :
    secondRightTaylorPoly f α β n x =
      rightTaylorPoly f α (n - 1) x +
        (x - α) ^ n / (β - α) ^ n * limUnder (𝓝[<] β) (rightTaylorRem f α n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [secondRightTaylorPoly_succ, limUnder_rightTaylorRem_nhdsLT (α := α) hL hn, div_pow,
    Nat.add_sub_cancel]

/-- The second Taylor approximation of degree `n` of `f` in a left neighborhood of `β`
relative to the right-hand limit of `f` at `α`. -/
noncomputable def secondLeftTaylorPoly (f : ℝ → ℝ) (β α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => rightDerivLim f α 0
  | m + 1 =>
    leftTaylorPoly f β m x +
      ((x - β) / (α - β)) ^ (m + 1) * (rightDerivLim f α 0 - leftTaylorPoly f β m α)

theorem secondLeftTaylorPoly_def (f : ℝ → ℝ) (β α : ℝ) (n : ℕ) (x : ℝ) :
    secondLeftTaylorPoly f β α n x =
      match n with
      | 0 => rightDerivLim f α 0
      | m + 1 =>
        leftTaylorPoly f β m x +
          ((x - β) / (α - β)) ^ (m + 1) * (rightDerivLim f α 0 - leftTaylorPoly f β m α) := rfl

@[simp, grind =]
theorem secondLeftTaylorPoly_zero (f : ℝ → ℝ) (β α x : ℝ) :
    secondLeftTaylorPoly f β α 0 x = rightDerivLim f α 0 := rfl

/-- Explicit formula for `secondLeftTaylorPoly` at positive degree `m + 1`. -/
theorem secondLeftTaylorPoly_succ (f : ℝ → ℝ) (β α : ℝ) (m : ℕ) (x : ℝ) :
    secondLeftTaylorPoly f β α (m + 1) x =
      leftTaylorPoly f β m x +
        ((x - β) / (α - β)) ^ (m + 1) * (rightDerivLim f α 0 - leftTaylorPoly f β m α) := rfl

/-- Continuity of `secondLeftTaylorPoly f β α n` as a polynomial function of `x`. -/
@[fun_prop]
theorem continuous_secondLeftTaylorPoly (f : ℝ → ℝ) (β α : ℝ) (n : ℕ) :
    Continuous (secondLeftTaylorPoly f β α n) := by
  cases n with
  | zero => exact continuous_const
  | succ m => unfold secondLeftTaylorPoly; fun_prop

/-- When `f` has a finite right-hand limit at `α` and `1 ≤ n`, the remainder `leftTaylorRem f β n`
tends to `rightDerivLim f α 0 - leftTaylorPoly f β (n - 1) α` as `x → α` from the right. -/
theorem tendsto_leftTaylorRem_nhdsGT {f : ℝ → ℝ} {β α L : ℝ} {n : ℕ}
    (hL : Tendsto f (𝓝[>] α) (𝓝 L)) (hn : 1 ≤ n) :
    Tendsto (leftTaylorRem f β n) (𝓝[>] α)
      (𝓝 (rightDerivLim f α 0 - leftTaylorPoly f β (n - 1) α)) := by
  have h0 : rightDerivLim f α 0 = L := rightDerivLim_eq_of_tendsto (by rwa [iteratedDeriv_zero])
  rw [show leftTaylorRem f β n = fun x ↦ f x - leftTaylorPoly f β (n - 1) x from
    funext fun _ ↦ leftTaylorRem_of_pos hn, h0]
  exact hL.sub (continuous_leftTaylorPoly f β (n - 1)).continuousWithinAt

/-- Right-hand limit identity `R_n^{f, β_-}(α_+) = f(α_+) - T_{n - 1}^{f, β_-}(α)` for `1 ≤ n`. -/
theorem limUnder_leftTaylorRem_nhdsGT {f : ℝ → ℝ} {β α L : ℝ} {n : ℕ}
    (hL : Tendsto f (𝓝[>] α) (𝓝 L)) (hn : 1 ≤ n) :
    limUnder (𝓝[>] α) (leftTaylorRem f β n) =
      rightDerivLim f α 0 - leftTaylorPoly f β (n - 1) α :=
  (tendsto_leftTaylorRem_nhdsGT hL hn).limUnder_eq

/-- Representation of `secondLeftTaylorPoly` for `1 ≤ n` directly in terms of the right-hand limit
of `leftTaylorRem f β n` at `α`. -/
theorem secondLeftTaylorPoly_of_pos {f : ℝ → ℝ} {β α L : ℝ} {n : ℕ}
    (hL : Tendsto f (𝓝[>] α) (𝓝 L)) (hn : 1 ≤ n) (x : ℝ) :
    secondLeftTaylorPoly f β α n x =
      leftTaylorPoly f β (n - 1) x +
        (x - β) ^ n / (α - β) ^ n * limUnder (𝓝[>] α) (leftTaylorRem f β n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [secondLeftTaylorPoly_succ, limUnder_leftTaylorRem_nhdsGT (β := β) hL hn, div_pow,
    Nat.add_sub_cancel]

/-! ### L'Hôpital monotonicity rule and Wu–Debnath double-sided Taylor bounds -/

private lemma pos_of_hasDerivAt_nhdsGT {α β : ℝ} {v v' : ℝ → ℝ}
    (hv : ∀ t ∈ Set.Ioo α β, HasDerivAt v (v' t) t) (hvα : Tendsto v (𝓝[>] α) (𝓝 0))
    (hv'_pos : ∀ t ∈ Set.Ioo α β, 0 < v' t) {x : ℝ} (hx : x ∈ Set.Ioo α β) : 0 < v x := by
  obtain ⟨c, hc, hcv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope' v v' hx.1 id (fun _ ↦ 1)
    (fun t ht ↦ hv t ⟨ht.1, ht.2.trans hx.2⟩) (fun t _ ↦ hasDerivAt_id t) hvα
    continuous_id.continuousWithinAt (hv x hx).continuousAt.continuousWithinAt
    continuous_id.continuousWithinAt
  dsimp only [id_eq] at hcv
  linarith [mul_pos (sub_pos.mpr hx.1) (hv'_pos c ⟨hc.1, hc.2.trans hx.2⟩)]

private lemma sub_pos_of_hasDerivAt {α β : ℝ} {v v' : ℝ → ℝ}
    (hv : ∀ t ∈ Set.Ioo α β, HasDerivAt v (v' t) t) (hv'_pos : ∀ t ∈ Set.Ioo α β, 0 < v' t)
    {x y : ℝ} (hx : x ∈ Set.Ioo α β) (hy : y ∈ Set.Ioo α β) (hxy : x < y) : 0 < v y - v x := by
  obtain ⟨c, hc, hcv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope' v v' hxy id (fun _ ↦ 1)
    (fun t ht ↦ hv t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩) (fun t _ ↦ hasDerivAt_id t)
    (hv x hx).continuousAt.continuousWithinAt continuous_id.continuousWithinAt
    (hv y hy).continuousAt.continuousWithinAt continuous_id.continuousWithinAt
  dsimp only [id_eq] at hcv
  linarith [mul_pos (sub_pos.mpr hxy) (hv'_pos c ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩)]

private lemma exists_ratio_eq_nhdsGT {α β : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Ioo α β, HasDerivAt u (u' t) t)
    (hv : ∀ t ∈ Set.Ioo α β, HasDerivAt v (v' t) t)
    (huα : Tendsto u (𝓝[>] α) (𝓝 0)) (hvα : Tendsto v (𝓝[>] α) (𝓝 0))
    (hv'_pos : ∀ t ∈ Set.Ioo α β, 0 < v' t) {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    ∃ c ∈ Set.Ioo α x, u x / v x = u' c / v' c := by
  have hvx_pos : 0 < v x := pos_of_hasDerivAt_nhdsGT hv hvα hv'_pos hx
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope' u u' hx.1 v v'
    (fun t ht ↦ hu t ⟨ht.1, ht.2.trans hx.2⟩) (fun t ht ↦ hv t ⟨ht.1, ht.2.trans hx.2⟩) huα hvα
    (hu x hx).continuousAt.continuousWithinAt (hv x hx).continuousAt.continuousWithinAt
  refine ⟨c, hc, ?_⟩
  rw [div_eq_div_iff hvx_pos.ne' (hv'_pos c ⟨hc.1, hc.2.trans hx.2⟩).ne']; linarith

private lemma exists_slope_ratio_eq_deriv {α β : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Ioo α β, HasDerivAt u (u' t) t)
    (hv : ∀ t ∈ Set.Ioo α β, HasDerivAt v (v' t) t) (hv'_pos : ∀ t ∈ Set.Ioo α β, 0 < v' t)
    {x y : ℝ} (hx : x ∈ Set.Ioo α β) (hy : y ∈ Set.Ioo α β) (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y, (u y - u x) / (v y - v x) = u' c / v' c := by
  have hvsub_pos : 0 < v y - v x := sub_pos_of_hasDerivAt hv hv'_pos hx hy hxy
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope' u u' hxy v v'
    (fun t ht ↦ hu t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
    (fun t ht ↦ hv t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
    (hu x hx).continuousAt.continuousWithinAt (hv x hx).continuousAt.continuousWithinAt
    (hu y hy).continuousAt.continuousWithinAt (hv y hy).continuousAt.continuousWithinAt
  refine ⟨c, hc, ?_⟩
  rw [div_eq_div_iff hvsub_pos.ne' (hv'_pos c ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩).ne']; linarith

private lemma strictMonoOn_div_of_deriv {α β : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Ioo α β, HasDerivAt u (u' t) t)
    (hv : ∀ t ∈ Set.Ioo α β, HasDerivAt v (v' t) t)
    (huα : Tendsto u (𝓝[>] α) (𝓝 0)) (hvα : Tendsto v (𝓝[>] α) (𝓝 0))
    (hv'_pos : ∀ t ∈ Set.Ioo α β, 0 < v' t)
    (hmono : StrictMonoOn (fun t ↦ u' t / v' t) (Set.Ioo α β)) :
    StrictMonoOn (fun t ↦ u t / v t) (Set.Ioo α β) := by
  intro x hx y hy hxy
  have hvx_pos : 0 < v x := pos_of_hasDerivAt_nhdsGT hv hvα hv'_pos hx
  have hvy_pos : 0 < v y := pos_of_hasDerivAt_nhdsGT hv hvα hv'_pos hy
  have hvsub_pos : 0 < v y - v x := sub_pos_of_hasDerivAt hv hv'_pos hx hy hxy
  obtain ⟨c₁, hc₁, hratio₁⟩ := exists_ratio_eq_nhdsGT hu hv huα hvα hv'_pos hx
  obtain ⟨c₂, hc₂, hslope⟩ := exists_slope_ratio_eq_deriv hu hv hv'_pos hx hy hxy
  have hlt : u x / v x < (u y - u x) / (v y - v x) := by
    rw [hratio₁, hslope]
    exact hmono ⟨hc₁.1, hc₁.2.trans hx.2⟩ ⟨hx.1.trans hc₂.1, hc₂.2.trans hy.2⟩ (hc₁.2.trans hc₂.1)
  rw [div_lt_div_iff₀ hvx_pos hvsub_pos] at hlt
  rw [div_lt_div_iff₀ hvx_pos hvy_pos]; linarith

private lemma monotoneOn_div_of_deriv {α β : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Ioo α β, HasDerivAt u (u' t) t)
    (hv : ∀ t ∈ Set.Ioo α β, HasDerivAt v (v' t) t)
    (huα : Tendsto u (𝓝[>] α) (𝓝 0)) (hvα : Tendsto v (𝓝[>] α) (𝓝 0))
    (hv'_pos : ∀ t ∈ Set.Ioo α β, 0 < v' t)
    (hmono : MonotoneOn (fun t ↦ u' t / v' t) (Set.Ioo α β)) :
    MonotoneOn (fun t ↦ u t / v t) (Set.Ioo α β) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · exact le_rfl
  have hvx_pos : 0 < v x := pos_of_hasDerivAt_nhdsGT hv hvα hv'_pos hx
  have hvy_pos : 0 < v y := pos_of_hasDerivAt_nhdsGT hv hvα hv'_pos hy
  have hvsub_pos : 0 < v y - v x := sub_pos_of_hasDerivAt hv hv'_pos hx hy hxy'
  obtain ⟨c₁, hc₁, hratio₁⟩ := exists_ratio_eq_nhdsGT hu hv huα hvα hv'_pos hx
  obtain ⟨c₂, hc₂, hslope⟩ := exists_slope_ratio_eq_deriv hu hv hv'_pos hx hy hxy'
  have hle : u x / v x ≤ (u y - u x) / (v y - v x) := by
    rw [hratio₁, hslope]
    exact hmono ⟨hc₁.1, hc₁.2.trans hx.2⟩ ⟨hx.1.trans hc₂.1, hc₂.2.trans hy.2⟩
      (hc₁.2.trans hc₂.1).le
  rw [div_le_div_iff₀ hvx_pos hvsub_pos] at hle
  rw [div_le_div_iff₀ hvx_pos hvy_pos]; linarith

private noncomputable def shiftedRem (f : ℝ → ℝ) (α : ℝ) (k d : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv k f t -
    ∑ j ∈ Finset.range d, rightDerivLim f α (k + j) / (j ! : ℝ) * (t - α) ^ j

private noncomputable def taylorDenom (α : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  (t - α) ^ d / (d ! : ℝ)

private lemma hasDerivAt_taylorDenom_succ (α : ℝ) (d : ℕ) (t : ℝ) :
    HasDerivAt (taylorDenom α (d + 1)) (taylorDenom α d t) t := by
  have hd : (((d + 1)! : ℝ)) = (d + 1 : ℝ) * (d ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hd_ne : (d + 1 : ℝ) ≠ 0 := by positivity
  have hsub : HasDerivAt (fun s : ℝ ↦ s - α) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const α
  refine ((hsub.fun_pow (d + 1)).div_const (((d + 1)! : ℝ))).congr_deriv ?_
  unfold taylorDenom
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hd, mul_one, mul_div_mul_left _ _ hd_ne]

private lemma taylorDenom_pos {α : ℝ} (d : ℕ) {t : ℝ} (ht : α < t) : 0 < taylorDenom α d t := by
  unfold taylorDenom
  have hsub : 0 < t - α := sub_pos.mpr ht
  positivity

private lemma tendsto_taylorDenom_succ_nhdsGT (α : ℝ) (d : ℕ) :
    Tendsto (taylorDenom α (d + 1)) (𝓝[>] α) (𝓝 0) := by
  have hcont : Continuous (taylorDenom α (d + 1)) := by unfold taylorDenom; fun_prop
  have h : Tendsto (taylorDenom α (d + 1)) (𝓝[>] α) (𝓝 (taylorDenom α (d + 1) α)) :=
    hcont.continuousWithinAt
  simpa [taylorDenom] using h

private lemma hasDerivAt_shiftedRem_succ {f : ℝ → ℝ} {α β : ℝ} {n k d : ℕ}
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hk : k < n) {t : ℝ} (ht : t ∈ Set.Ioo α β) :
    HasDerivAt (shiftedRem f α k (d + 1)) (shiftedRem f α (k + 1) d t) t := by
  have hf_deriv : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
    rw [iteratedDeriv_succ]
    exact ((hdiff k hk t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
  have hfun : shiftedRem f α k (d + 1) =
      fun s ↦ iteratedDeriv k f s -
        ((∑ j ∈ Finset.range d, rightDerivLim f α (k + 1 + j) * taylorDenom α (j + 1) s) +
          rightDerivLim f α k) := by
    ext s; unfold shiftedRem taylorDenom; rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
      sub_right_inj, add_left_inj]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show k + (j + 1) = k + 1 + j by omega]; ring
  have h1 : HasDerivAt
      (fun s ↦ ∑ j ∈ Finset.range d, rightDerivLim f α (k + 1 + j) * taylorDenom α (j + 1) s)
      (∑ j ∈ Finset.range d, rightDerivLim f α (k + 1 + j) * taylorDenom α j t) t :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_taylorDenom_succ α j t).const_mul (rightDerivLim f α (k + 1 + j))
  rw [hfun]
  refine (hf_deriv.sub (h1.add_const (rightDerivLim f α k))).congr_deriv ?_
  unfold shiftedRem taylorDenom
  exact congrArg (iteratedDeriv (k + 1) f t - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma tendsto_shiftedRem_succ_nhdsGT {f : ℝ → ℝ} {α : ℝ} {n k d : ℕ}
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L)) (hk : k ≤ n) :
    Tendsto (shiftedRem f α k (d + 1)) (𝓝[>] α) (𝓝 0) := by
  obtain ⟨L, hL⟩ := hα k hk
  let poly : ℝ → ℝ :=
    fun s ↦ ∑ j ∈ Finset.range (d + 1), rightDerivLim f α (k + j) / (j ! : ℝ) * (s - α) ^ j
  have hpoly_cont : Continuous poly := by unfold poly; fun_prop
  have hpoly_val : poly α = L := by
    unfold poly; rw [Finset.sum_range_succ']; simp [rightDerivLim_eq_of_tendsto hL]
  have hpoly_lim : Tendsto poly (𝓝[>] α) (𝓝 L) := hpoly_val ▸ hpoly_cont.continuousWithinAt
  have hsub := hL.sub hpoly_lim
  rw [sub_self] at hsub
  exact hsub.congr fun _ ↦ rfl

private lemma strictMonoOn_shiftedRem_div {f : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hmono : StrictMonoOn (iteratedDeriv n f) (Set.Ioo α β)) :
    ∀ d (k : ℕ), k + d = n →
      StrictMonoOn (fun t ↦ shiftedRem f α k d t / taylorDenom α d t) (Set.Ioo α β)
  | 0, k, hkd => by subst hkd; simpa [shiftedRem, taylorDenom] using hmono
  | d + 1, k, hkd => by
    have hk_lt : k < n := by omega
    exact strictMonoOn_div_of_deriv (fun _ ht ↦ hasDerivAt_shiftedRem_succ hdiff hk_lt ht)
      (fun t _ ↦ hasDerivAt_taylorDenom_succ α d t) (tendsto_shiftedRem_succ_nhdsGT hα hk_lt.le)
      (tendsto_taylorDenom_succ_nhdsGT α d) (fun _ ht ↦ taylorDenom_pos d ht.1)
      (strictMonoOn_shiftedRem_div hdiff hα hmono d (k + 1) (by omega))

private lemma monotoneOn_shiftedRem_div {f : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hmono : MonotoneOn (iteratedDeriv n f) (Set.Ioo α β)) :
    ∀ d (k : ℕ), k + d = n →
      MonotoneOn (fun t ↦ shiftedRem f α k d t / taylorDenom α d t) (Set.Ioo α β)
  | 0, k, hkd => by subst hkd; simpa [shiftedRem, taylorDenom] using hmono
  | d + 1, k, hkd => by
    have hk_lt : k < n := by omega
    exact monotoneOn_div_of_deriv (fun _ ht ↦ hasDerivAt_shiftedRem_succ hdiff hk_lt ht)
      (fun t _ ↦ hasDerivAt_taylorDenom_succ α d t) (tendsto_shiftedRem_succ_nhdsGT hα hk_lt.le)
      (tendsto_taylorDenom_succ_nhdsGT α d) (fun _ ht ↦ taylorDenom_pos d ht.1)
      (monotoneOn_shiftedRem_div hdiff hα hmono d (k + 1) (by omega))

private lemma exists_iteratedDeriv_eq_shiftedRem_div {f : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L)) :
    ∀ m (k : ℕ), k + (m + 1) = n → ∀ {x : ℝ}, x ∈ Set.Ioo α β →
      ∃ c ∈ Set.Ioo α x, shiftedRem f α k (m + 1) x / taylorDenom α (m + 1) x = iteratedDeriv n f c
  | 0, k, hkd, x, hx => by
    have hk_lt : k < n := by omega
    obtain ⟨c, hc, hratio⟩ := exists_ratio_eq_nhdsGT
      (fun _ ht ↦ hasDerivAt_shiftedRem_succ hdiff hk_lt ht)
      (fun _ _ ↦ hasDerivAt_taylorDenom_succ α 0 _) (tendsto_shiftedRem_succ_nhdsGT hα hk_lt.le)
      (tendsto_taylorDenom_succ_nhdsGT α 0) (fun _ ht ↦ taylorDenom_pos 0 ht.1) hx
    exact ⟨c, hc, by rw [hratio, show k + 1 = n by omega]; simp [shiftedRem, taylorDenom]⟩
  | m + 1, k, hkd, x, hx => by
    have hk_lt : k < n := by omega
    obtain ⟨c', hc', hratio⟩ := exists_ratio_eq_nhdsGT
      (fun _ ht ↦ hasDerivAt_shiftedRem_succ hdiff hk_lt ht)
      (fun _ _ ↦ hasDerivAt_taylorDenom_succ α (m + 1) _)
      (tendsto_shiftedRem_succ_nhdsGT hα hk_lt.le)
      (tendsto_taylorDenom_succ_nhdsGT α (m + 1)) (fun _ ht ↦ taylorDenom_pos (m + 1) ht.1) hx
    obtain ⟨c, hc, hiter⟩ := exists_iteratedDeriv_eq_shiftedRem_div hdiff hα m (k + 1) (by omega)
      ⟨hc'.1, hc'.2.trans hx.2⟩
    exact ⟨c, ⟨hc.1, hc.2.trans hc'.2⟩, hratio.trans hiter⟩

private lemma nhdsGT_le_of_monotoneOn {g : ℝ → ℝ} {α β L : ℝ}
    (hg : Tendsto g (𝓝[>] α) (𝓝 L)) (hmono : MonotoneOn g (Set.Ioo α β))
    {x : ℝ} (hx : x ∈ Set.Ioo α β) : L ≤ g x := by
  refine le_of_tendsto hg ?_
  filter_upwards [Ioo_mem_nhdsGT hx.1] with t ht using hmono ⟨ht.1, ht.2.trans hx.2⟩ hx ht.2.le

private lemma nhdsGT_lt_of_strictMonoOn {g : ℝ → ℝ} {α β L : ℝ}
    (hg : Tendsto g (𝓝[>] α) (𝓝 L)) (hmono : StrictMonoOn g (Set.Ioo α β))
    {x : ℝ} (hx : x ∈ Set.Ioo α β) : L < g x := by
  have hy : (α + x) / 2 ∈ Set.Ioo α β := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  exact (nhdsGT_le_of_monotoneOn hg hmono.monotoneOn hy).trans_lt (hmono hy hx (by linarith [hx.1]))

private lemma le_nhdsLT_of_monotoneOn {g : ℝ → ℝ} {α β L : ℝ}
    (hg : Tendsto g (𝓝[<] β) (𝓝 L)) (hmono : MonotoneOn g (Set.Ioo α β))
    {x : ℝ} (hx : x ∈ Set.Ioo α β) : g x ≤ L := by
  refine ge_of_tendsto hg ?_
  filter_upwards [Ioo_mem_nhdsLT hx.2] with t ht using hmono hx ⟨hx.1.trans ht.1, ht.2⟩ ht.1.le

private lemma lt_nhdsLT_of_strictMonoOn {g : ℝ → ℝ} {α β L : ℝ}
    (hg : Tendsto g (𝓝[<] β) (𝓝 L)) (hmono : StrictMonoOn g (Set.Ioo α β))
    {x : ℝ} (hx : x ∈ Set.Ioo α β) : g x < L := by
  have hz : (x + β) / 2 ∈ Set.Ioo α β := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  exact (hmono hx hz (by linarith [hx.2])).trans_le (le_nhdsLT_of_monotoneOn hg hmono.monotoneOn hz)

private lemma tendsto_shiftedRem_div_nhdsLT {f : ℝ → ℝ} {α β Lβ : ℝ} (hαβ : α < β)
    (hLβ : Tendsto (iteratedDeriv 0 f) (𝓝[<] β) (𝓝 Lβ)) (m : ℕ) :
    Tendsto (fun t ↦ shiftedRem f α 0 (m + 1) t / taylorDenom α (m + 1) t) (𝓝[<] β)
      (𝓝 ((leftDerivLim f β 0 - rightTaylorPoly f α m β) / taylorDenom α (m + 1) β)) := by
  have hLβ0 : Tendsto f (𝓝[<] β) (𝓝 Lβ) := by simpa using hLβ
  have hnum_lim : Tendsto (shiftedRem f α 0 (m + 1)) (𝓝[<] β)
      (𝓝 (leftDerivLim f β 0 - rightTaylorPoly f α m β)) :=
    (tendsto_rightTaylorRem_nhdsLT (α := α) hLβ0 (Nat.succ_pos m)).congr fun _ ↦ by
      simp [shiftedRem, rightTaylorPoly]
  have hden_cont : Continuous (taylorDenom α (m + 1)) := by unfold taylorDenom; fun_prop
  exact hnum_lim.div hden_cont.continuousWithinAt (taylorDenom_pos (m + 1) hαβ).ne'

private lemma shiftedRem_ratio_mul_denom (f : ℝ → ℝ) {α β : ℝ} (hαβ : α < β) (m : ℕ) (x : ℝ) :
    (leftDerivLim f β 0 - rightTaylorPoly f α m β) / taylorDenom α (m + 1) β *
        taylorDenom α (m + 1) x =
      ((x - α) / (β - α)) ^ (m + 1) * (leftDerivLim f β 0 - rightTaylorPoly f α m β) := by
  unfold taylorDenom
  have hfac_ne : (((m + 1)! : ℝ)) ≠ 0 := by positivity
  have hβα_ne : (β - α) ^ (m + 1) ≠ 0 := pow_ne_zero _ (sub_pos.mpr hαβ).ne'
  rw [div_pow]; field_simp

/-- Strict double-sided Taylor bounds at the right neighborhood of `α`: when `f` has derivatives
up to order `n - 1` on `(α, β)` with finite one-sided derivative limits up to order `n` at `α` and
`β`, and `iteratedDeriv n f` is strictly increasing on `(α, β)`, `f x` lies strictly between
`rightTaylorPoly f α n x` and `secondRightTaylorPoly f α β n x` for every `x ∈ (α, β)`. -/
theorem rightTaylorPoly_lt_and_lt_secondRightTaylorPoly_of_strictMonoOn
    {f : ℝ → ℝ} {α β : ℝ} {n : ℕ} (hαβ : α < β)
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L))
    (hmono : StrictMonoOn (iteratedDeriv n f) (Set.Ioo α β)) {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    rightTaylorPoly f α n x < f x ∧ f x < secondRightTaylorPoly f α β n x := by
  obtain ⟨Lβ, hLβ⟩ := hβ 0 (Nat.zero_le n)
  cases n with
  | zero =>
    obtain ⟨Lα, hLα⟩ := hα 0 le_rfl
    rw [rightTaylorPoly_zero, secondRightTaylorPoly_zero, rightDerivLim_eq_of_tendsto hLα,
      leftDerivLim_eq_of_tendsto hLβ]
    simp only [iteratedDeriv_zero] at hLα hLβ hmono
    exact ⟨nhdsGT_lt_of_strictMonoOn hLα hmono hx, lt_nhdsLT_of_strictMonoOn hLβ hmono hx⟩
  | succ m =>
    obtain ⟨Lαn, hLαn⟩ := hα (m + 1) le_rfl
    have hrem_x : shiftedRem f α 0 (m + 1) x = f x - rightTaylorPoly f α m x := by
      simp [shiftedRem, rightTaylorPoly]
    constructor
    · obtain ⟨c, hc, hratio⟩ := exists_iteratedDeriv_eq_shiftedRem_div hdiff hα m 0
        (Nat.zero_add _) hx
      have hLn_lt : Lαn < shiftedRem f α 0 (m + 1) x / taylorDenom α (m + 1) x := by
        rw [hratio]; exact nhdsGT_lt_of_strictMonoOn hLαn hmono ⟨hc.1, hc.2.trans hx.2⟩
      rw [lt_div_iff₀ (taylorDenom_pos (m + 1) hx.1), hrem_x] at hLn_lt
      rw [rightTaylorPoly_succ, rightDerivLim_eq_of_tendsto hLαn]
      unfold taylorDenom at hLn_lt
      linarith [show Lαn * ((x - α) ^ (m + 1) / ((m + 1)! : ℝ)) =
        Lαn / ((m + 1)! : ℝ) * (x - α) ^ (m + 1) by ring]
    · have hQx_lt := lt_nhdsLT_of_strictMonoOn (tendsto_shiftedRem_div_nhdsLT hαβ hLβ m)
        (strictMonoOn_shiftedRem_div hdiff hα hmono (m + 1) 0 (Nat.zero_add _)) hx
      rw [div_lt_iff₀ (taylorDenom_pos (m + 1) hx.1), hrem_x,
        shiftedRem_ratio_mul_denom f hαβ m x] at hQx_lt
      rw [secondRightTaylorPoly_succ]; linarith

/-- Weak double-sided Taylor bounds at the right neighborhood of `α`: when `iteratedDeriv n f` is
monotone nondecreasing on `(α, β)`, `f x` lies between `rightTaylorPoly f α n x` and
`secondRightTaylorPoly f α β n x` for every `x ∈ (α, β)`. -/
theorem rightTaylorPoly_le_and_le_secondRightTaylorPoly_of_monotoneOn
    {f : ℝ → ℝ} {α β : ℝ} {n : ℕ} (hαβ : α < β)
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L))
    (hmono : MonotoneOn (iteratedDeriv n f) (Set.Ioo α β)) {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    rightTaylorPoly f α n x ≤ f x ∧ f x ≤ secondRightTaylorPoly f α β n x := by
  obtain ⟨Lβ, hLβ⟩ := hβ 0 (Nat.zero_le n)
  cases n with
  | zero =>
    obtain ⟨Lα, hLα⟩ := hα 0 le_rfl
    rw [rightTaylorPoly_zero, secondRightTaylorPoly_zero, rightDerivLim_eq_of_tendsto hLα,
      leftDerivLim_eq_of_tendsto hLβ]
    simp only [iteratedDeriv_zero] at hLα hLβ hmono
    exact ⟨nhdsGT_le_of_monotoneOn hLα hmono hx, le_nhdsLT_of_monotoneOn hLβ hmono hx⟩
  | succ m =>
    obtain ⟨Lαn, hLαn⟩ := hα (m + 1) le_rfl
    have hrem_x : shiftedRem f α 0 (m + 1) x = f x - rightTaylorPoly f α m x := by
      simp [shiftedRem, rightTaylorPoly]
    constructor
    · obtain ⟨c, hc, hratio⟩ := exists_iteratedDeriv_eq_shiftedRem_div hdiff hα m 0
        (Nat.zero_add _) hx
      have hLn_le : Lαn ≤ shiftedRem f α 0 (m + 1) x / taylorDenom α (m + 1) x := by
        rw [hratio]; exact nhdsGT_le_of_monotoneOn hLαn hmono ⟨hc.1, hc.2.trans hx.2⟩
      rw [le_div_iff₀ (taylorDenom_pos (m + 1) hx.1), hrem_x] at hLn_le
      rw [rightTaylorPoly_succ, rightDerivLim_eq_of_tendsto hLαn]
      unfold taylorDenom at hLn_le
      linarith [show Lαn * ((x - α) ^ (m + 1) / ((m + 1)! : ℝ)) =
        Lαn / ((m + 1)! : ℝ) * (x - α) ^ (m + 1) by ring]
    · have hQx_le := le_nhdsLT_of_monotoneOn (tendsto_shiftedRem_div_nhdsLT hαβ hLβ m)
        (monotoneOn_shiftedRem_div hdiff hα hmono (m + 1) 0 (Nat.zero_add _)) hx
      rw [div_le_iff₀ (taylorDenom_pos (m + 1) hx.1), hrem_x,
        shiftedRem_ratio_mul_denom f hαβ m x] at hQx_le
      rw [secondRightTaylorPoly_succ]; linarith

private lemma iteratedDeriv_fun_neg (f : ℝ → ℝ) :
    ∀ (i : ℕ), iteratedDeriv i (fun t ↦ -f t) = fun t ↦ -iteratedDeriv i f t
  | 0 => rfl
  | i + 1 => by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_fun_neg f i]
    change deriv (-iteratedDeriv i f) t = -iteratedDeriv (i + 1) f t
    rw [deriv.neg, ← iteratedDeriv_succ]

private lemma differentiableOn_fun_neg {f : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β)) :
    ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i (fun t ↦ -f t)) (Set.Ioo α β) := by
  intro i hi; rw [iteratedDeriv_fun_neg]; exact (hdiff i hi).neg

private lemma limits_fun_neg_nhdsGT {f : ℝ → ℝ} {α : ℝ} {n : ℕ}
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L)) :
    ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i (fun t ↦ -f t)) (𝓝[>] α) (𝓝 L) := by
  intro i hi; obtain ⟨L, hL⟩ := hα i hi; rw [iteratedDeriv_fun_neg]; exact ⟨-L, hL.neg⟩

private lemma limits_fun_neg_nhdsLT {f : ℝ → ℝ} {β : ℝ} {n : ℕ}
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L)) :
    ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i (fun t ↦ -f t)) (𝓝[<] β) (𝓝 L) := by
  intro i hi; obtain ⟨L, hL⟩ := hβ i hi; rw [iteratedDeriv_fun_neg]; exact ⟨-L, hL.neg⟩

private lemma rightTaylorPoly_neg {f : ℝ → ℝ} {α : ℝ} {n : ℕ}
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L)) (x : ℝ) :
    rightTaylorPoly (fun t ↦ -f t) α n x = -rightTaylorPoly f α n x := by
  simp only [rightTaylorPoly, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨L, hL⟩ := hα i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hneg : Tendsto (iteratedDeriv i (fun t ↦ -f t)) (𝓝[>] α) (𝓝 (-L)) := by
    rw [iteratedDeriv_fun_neg]; exact hL.neg
  rw [rightDerivLim_eq_of_tendsto hL, rightDerivLim_eq_of_tendsto hneg]; ring

private lemma secondRightTaylorPoly_neg {f : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L)) (x : ℝ) :
    secondRightTaylorPoly (fun t ↦ -f t) α β n x = -secondRightTaylorPoly f α β n x := by
  obtain ⟨Lβ, hLβ⟩ := hβ 0 (Nat.zero_le n)
  have hneg : Tendsto (iteratedDeriv 0 (fun t ↦ -f t)) (𝓝[<] β) (𝓝 (-Lβ)) := by
    rw [iteratedDeriv_fun_neg]; exact hLβ.neg
  have h1 := leftDerivLim_eq_of_tendsto hLβ
  have h2 := leftDerivLim_eq_of_tendsto hneg
  cases n with
  | zero => simp [h1, h2]
  | succ m =>
    have hα' : ∀ i ≤ m, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L) :=
      fun i hi ↦ hα i (hi.trans (Nat.le_succ m))
    simp only [secondRightTaylorPoly_succ, rightTaylorPoly_neg hα', h1, h2]; ring

/-- Strict double-sided Taylor bounds at the right neighborhood of `α` when `iteratedDeriv n f` is
strictly decreasing on `(α, β)`: `f x` lies strictly between `secondRightTaylorPoly f α β n x` and
`rightTaylorPoly f α n x` for every `x ∈ (α, β)`. -/
theorem secondRightTaylorPoly_lt_and_lt_rightTaylorPoly_of_strictAntiOn
    {f : ℝ → ℝ} {α β : ℝ} {n : ℕ} (hαβ : α < β)
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L))
    (hanti : StrictAntiOn (iteratedDeriv n f) (Set.Ioo α β)) {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    secondRightTaylorPoly f α β n x < f x ∧ f x < rightTaylorPoly f α n x := by
  have hmono' : StrictMonoOn (iteratedDeriv n (fun t ↦ -f t)) (Set.Ioo α β) := by
    rw [iteratedDeriv_fun_neg]; exact hanti.neg
  have hres := rightTaylorPoly_lt_and_lt_secondRightTaylorPoly_of_strictMonoOn hαβ
    (differentiableOn_fun_neg hdiff) (limits_fun_neg_nhdsGT hα) (limits_fun_neg_nhdsLT hβ)
    hmono' hx
  rw [rightTaylorPoly_neg hα, secondRightTaylorPoly_neg hα hβ] at hres
  exact ⟨by linarith [hres.2], by linarith [hres.1]⟩

/-- Weak double-sided Taylor bounds at the right neighborhood of `α` when `iteratedDeriv n f` is
monotone nonincreasing on `(α, β)`. -/
theorem secondRightTaylorPoly_le_and_le_rightTaylorPoly_of_antitoneOn
    {f : ℝ → ℝ} {α β : ℝ} {n : ℕ} (hαβ : α < β)
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L))
    (hanti : AntitoneOn (iteratedDeriv n f) (Set.Ioo α β)) {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    secondRightTaylorPoly f α β n x ≤ f x ∧ f x ≤ rightTaylorPoly f α n x := by
  have hmono' : MonotoneOn (iteratedDeriv n (fun t ↦ -f t)) (Set.Ioo α β) := by
    rw [iteratedDeriv_fun_neg]; exact hanti.neg
  have hres := rightTaylorPoly_le_and_le_secondRightTaylorPoly_of_monotoneOn hαβ
    (differentiableOn_fun_neg hdiff) (limits_fun_neg_nhdsGT hα) (limits_fun_neg_nhdsLT hβ)
    hmono' hx
  rw [rightTaylorPoly_neg hα, secondRightTaylorPoly_neg hα hβ] at hres
  exact ⟨by linarith [hres.2], by linarith [hres.1]⟩

/-! ### Endpoint reflection for left-neighborhood Taylor approximations -/

private lemma deriv_comp_const_sub (h : ℝ → ℝ) (c t : ℝ) :
    deriv (fun s ↦ h (c - s)) t = -deriv h (c - t) := by
  by_cases hd : DifferentiableAt ℝ h (c - t)
  · have hc : HasDerivAt (fun s : ℝ ↦ c - s) (-1) t := by
      simpa using (hasDerivAt_const t c).fun_sub (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun s ↦ h (c - s)) (deriv h (c - t) * (-1)) t := hd.hasDerivAt.comp t hc
    rw [h1.deriv]; ring
  · have hnd : ¬DifferentiableAt ℝ (fun s ↦ h (c - s)) t := fun hd' ↦ hd <| by
      have hc : DifferentiableAt ℝ (fun u : ℝ ↦ c - u) (c - t) :=
        (differentiableAt_const c).fun_sub differentiableAt_id
      have hd'' : DifferentiableAt ℝ (fun s ↦ h (c - s)) (c - (c - t)) := by
        simpa [show c - (c - t) = t by ring] using hd'
      exact (hd''.comp (c - t) hc).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp; ring_nf)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, neg_zero]

private lemma iteratedDeriv_comp_const_sub (f : ℝ → ℝ) (c : ℝ) :
    ∀ (i : ℕ) (t : ℝ),
      iteratedDeriv i (fun s ↦ f (c - s)) t = (-1 : ℝ) ^ i * iteratedDeriv i f (c - t)
  | 0, _ => by simp
  | i + 1, t => by
    rw [iteratedDeriv_succ, funext (iteratedDeriv_comp_const_sub f c i), deriv_const_mul_field,
      deriv_comp_const_sub, ← iteratedDeriv_succ, pow_succ]
    ring

private lemma tendsto_const_sub_nhdsGT_nhdsLT (α β : ℝ) :
    Tendsto (fun t ↦ α + β - t) (𝓝[>] α) (𝓝[<] β) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ α + β - t) := by fun_prop
    have h : Tendsto (fun t ↦ α + β - t) (𝓝[>] α) (𝓝 (α + β - α)) := hcont.continuousWithinAt
    rwa [show α + β - α = β by ring] at h
  · filter_upwards [self_mem_nhdsWithin] with t (ht : α < t)
    change α + β - t < β; linarith

private lemma tendsto_const_sub_nhdsLT_nhdsGT (α β : ℝ) :
    Tendsto (fun t ↦ α + β - t) (𝓝[<] β) (𝓝[>] α) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ α + β - t) := by fun_prop
    have h : Tendsto (fun t ↦ α + β - t) (𝓝[<] β) (𝓝 (α + β - β)) := hcont.continuousWithinAt
    rwa [show α + β - β = α by ring] at h
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < β)
    change α < α + β - t; linarith

private lemma rightTaylorPoly_reflect {f : ℝ → ℝ} (α : ℝ) {β : ℝ} {m : ℕ}
    (hβ : ∀ i ≤ m, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L)) (x : ℝ) :
    rightTaylorPoly (fun t ↦ f (α + β - t)) α m (α + β - x) = leftTaylorPoly f β m x := by
  simp only [rightTaylorPoly, leftTaylorPoly]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨L, hL⟩ := hβ i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have h2 : rightDerivLim (fun t ↦ f (α + β - t)) α i = (-1 : ℝ) ^ i * L :=
    rightDerivLim_eq_of_tendsto <|
      ((hL.comp (tendsto_const_sub_nhdsGT_nhdsLT α β)).const_mul ((-1 : ℝ) ^ i)).congr
        fun t ↦ (iteratedDeriv_comp_const_sub f (α + β) i t).symm
  rw [leftDerivLim_eq_of_tendsto hL, h2, show α + β - x - α = (-1 : ℝ) * (x - β) by ring, mul_pow]
  have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
  calc
    (-1 : ℝ) ^ i * L / (i ! : ℝ) * ((-1 : ℝ) ^ i * (x - β) ^ i)
      = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * (L / (i ! : ℝ) * (x - β) ^ i) := by ring
    _ = L / (i ! : ℝ) * (x - β) ^ i := by rw [hsign, one_mul]

private lemma secondRightTaylorPoly_reflect {f : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L)) (x : ℝ) :
    secondRightTaylorPoly (fun t ↦ f (α + β - t)) α β n (α + β - x) =
      secondLeftTaylorPoly f β α n x := by
  obtain ⟨Lα, hLα⟩ := hα 0 (Nat.zero_le n)
  have h1 := rightDerivLim_eq_of_tendsto hLα
  have h2 : leftDerivLim (fun t ↦ f (α + β - t)) β 0 = Lα := by
    apply leftDerivLim_eq_of_tendsto
    have hLα0 : Tendsto f (𝓝[>] α) (𝓝 Lα) := by rwa [iteratedDeriv_zero] at hLα
    exact (hLα0.comp (tendsto_const_sub_nhdsLT_nhdsGT α β)).congr fun _ ↦ rfl
  cases n with
  | zero => simp [h1, h2]
  | succ m =>
    have hβ' : ∀ i ≤ m, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L) :=
      fun i hi ↦ hβ i (hi.trans (Nat.le_succ m))
    have hβval : rightTaylorPoly (fun t ↦ f (α + β - t)) α m β = leftTaylorPoly f β m α := by
      simpa [show α + β - α = β by ring] using rightTaylorPoly_reflect α hβ' α
    rw [secondRightTaylorPoly_succ, secondLeftTaylorPoly_succ, rightTaylorPoly_reflect α hβ',
      h1, h2, hβval, show α + β - x - α = -(x - β) by ring, show β - α = -(α - β) by ring,
      neg_div_neg_eq]

private lemma differentiableOn_reflect {f : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β)) :
    ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i (fun t ↦ f (α + β - t))) (Set.Ioo α β) := by
  intro i hi
  rw [funext (iteratedDeriv_comp_const_sub f (α + β) i)]
  have hrefl_diff : DifferentiableOn ℝ (fun t : ℝ ↦ α + β - t) (Set.Ioo α β) := by fun_prop
  exact ((hdiff i hi).comp hrefl_diff
    (fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)).const_mul ((-1 : ℝ) ^ i)

private lemma limits_reflect_nhdsGT {f : ℝ → ℝ} (α : ℝ) {β : ℝ} {n : ℕ}
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L)) :
    ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i (fun t ↦ f (α + β - t))) (𝓝[>] α) (𝓝 L) := by
  intro i hi; obtain ⟨L, hL⟩ := hβ i hi
  exact ⟨(-1 : ℝ) ^ i * L, ((hL.comp (tendsto_const_sub_nhdsGT_nhdsLT α β)).const_mul
    ((-1 : ℝ) ^ i)).congr fun t ↦ (iteratedDeriv_comp_const_sub f (α + β) i t).symm⟩

private lemma limits_reflect_nhdsLT {f : ℝ → ℝ} {α : ℝ} (β : ℝ) {n : ℕ}
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L)) :
    ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i (fun t ↦ f (α + β - t))) (𝓝[<] β) (𝓝 L) := by
  intro i hi; obtain ⟨L, hL⟩ := hα i hi
  exact ⟨(-1 : ℝ) ^ i * L, ((hL.comp (tendsto_const_sub_nhdsLT_nhdsGT α β)).const_mul
    ((-1 : ℝ) ^ i)).congr fun t ↦ (iteratedDeriv_comp_const_sub f (α + β) i t).symm⟩

/-- Strict double-sided Taylor bounds in a left neighborhood of `β`: when `f` has derivatives up
to order `n - 1` on `(α, β)` with finite one-sided derivative limits up to order `n` at `α` and
`β`, and `t ↦ (-1) ^ n * iteratedDeriv n f t` is strictly increasing on `(α, β)`, `f x` lies
strictly between `secondLeftTaylorPoly f β α n x` and `leftTaylorPoly f β n x` for every
`x ∈ (α, β)`. -/
theorem secondLeftTaylorPoly_lt_and_lt_leftTaylorPoly_of_strictMonoOn
    {f : ℝ → ℝ} {α β : ℝ} {n : ℕ} (hαβ : α < β)
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L))
    (hmono : StrictMonoOn (fun t ↦ (-1 : ℝ) ^ n * iteratedDeriv n f t) (Set.Ioo α β))
    {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    secondLeftTaylorPoly f β α n x < f x ∧ f x < leftTaylorPoly f β n x := by
  have hanti_g : StrictAntiOn (iteratedDeriv n (fun t ↦ f (α + β - t))) (Set.Ioo α β) :=
    fun s hs t ht hst ↦ by
      rw [iteratedDeriv_comp_const_sub, iteratedDeriv_comp_const_sub]
      exact hmono ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  have hres := secondRightTaylorPoly_lt_and_lt_rightTaylorPoly_of_strictAntiOn hαβ
    (differentiableOn_reflect hdiff) (limits_reflect_nhdsGT α hβ) (limits_reflect_nhdsLT β hα)
    hanti_g (x := α + β - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rwa [secondRightTaylorPoly_reflect hα hβ, rightTaylorPoly_reflect α hβ,
    show α + β - (α + β - x) = x by ring] at hres

/-- Weak double-sided Taylor bounds in a left neighborhood of `β` when
`t ↦ (-1) ^ n * iteratedDeriv n f t` is monotone nondecreasing on `(α, β)`. -/
theorem secondLeftTaylorPoly_le_and_le_leftTaylorPoly_of_monotoneOn
    {f : ℝ → ℝ} {α β : ℝ} {n : ℕ} (hαβ : α < β)
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L))
    (hmono : MonotoneOn (fun t ↦ (-1 : ℝ) ^ n * iteratedDeriv n f t) (Set.Ioo α β))
    {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    secondLeftTaylorPoly f β α n x ≤ f x ∧ f x ≤ leftTaylorPoly f β n x := by
  have hanti_g : AntitoneOn (iteratedDeriv n (fun t ↦ f (α + β - t))) (Set.Ioo α β) :=
    fun s hs t ht hst ↦ by
      rw [iteratedDeriv_comp_const_sub, iteratedDeriv_comp_const_sub]
      exact hmono ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  have hres := secondRightTaylorPoly_le_and_le_rightTaylorPoly_of_antitoneOn hαβ
    (differentiableOn_reflect hdiff) (limits_reflect_nhdsGT α hβ) (limits_reflect_nhdsLT β hα)
    hanti_g (x := α + β - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rwa [secondRightTaylorPoly_reflect hα hβ, rightTaylorPoly_reflect α hβ,
    show α + β - (α + β - x) = x by ring] at hres

/-- Strict double-sided Taylor bounds in a left neighborhood of `β` when
`t ↦ (-1) ^ n * iteratedDeriv n f t` is strictly decreasing on `(α, β)`: `f x` lies strictly
between `leftTaylorPoly f β n x` and `secondLeftTaylorPoly f β α n x` for every `x ∈ (α, β)`. -/
theorem leftTaylorPoly_lt_and_lt_secondLeftTaylorPoly_of_strictAntiOn
    {f : ℝ → ℝ} {α β : ℝ} {n : ℕ} (hαβ : α < β)
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L))
    (hanti : StrictAntiOn (fun t ↦ (-1 : ℝ) ^ n * iteratedDeriv n f t) (Set.Ioo α β))
    {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    leftTaylorPoly f β n x < f x ∧ f x < secondLeftTaylorPoly f β α n x := by
  have hmono_g : StrictMonoOn (iteratedDeriv n (fun t ↦ f (α + β - t))) (Set.Ioo α β) :=
    fun s hs t ht hst ↦ by
      rw [iteratedDeriv_comp_const_sub, iteratedDeriv_comp_const_sub]
      exact hanti ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  have hres := rightTaylorPoly_lt_and_lt_secondRightTaylorPoly_of_strictMonoOn hαβ
    (differentiableOn_reflect hdiff) (limits_reflect_nhdsGT α hβ) (limits_reflect_nhdsLT β hα)
    hmono_g (x := α + β - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rwa [secondRightTaylorPoly_reflect hα hβ, rightTaylorPoly_reflect α hβ,
    show α + β - (α + β - x) = x by ring] at hres

/-- Weak double-sided Taylor bounds in a left neighborhood of `β` when
`t ↦ (-1) ^ n * iteratedDeriv n f t` is monotone nonincreasing on `(α, β)`. -/
theorem leftTaylorPoly_le_and_le_secondLeftTaylorPoly_of_antitoneOn
    {f : ℝ → ℝ} {α β : ℝ} {n : ℕ} (hαβ : α < β)
    (hdiff : ∀ i < n, DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo α β))
    (hα : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[>] α) (𝓝 L))
    (hβ : ∀ i ≤ n, ∃ L : ℝ, Tendsto (iteratedDeriv i f) (𝓝[<] β) (𝓝 L))
    (hanti : AntitoneOn (fun t ↦ (-1 : ℝ) ^ n * iteratedDeriv n f t) (Set.Ioo α β))
    {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    leftTaylorPoly f β n x ≤ f x ∧ f x ≤ secondLeftTaylorPoly f β α n x := by
  have hmono_g : MonotoneOn (iteratedDeriv n (fun t ↦ f (α + β - t))) (Set.Ioo α β) :=
    fun s hs t ht hst ↦ by
      rw [iteratedDeriv_comp_const_sub, iteratedDeriv_comp_const_sub]
      exact hanti ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  have hres := rightTaylorPoly_le_and_le_secondRightTaylorPoly_of_monotoneOn hαβ
    (differentiableOn_reflect hdiff) (limits_reflect_nhdsGT α hβ) (limits_reflect_nhdsLT β hα)
    hmono_g (x := α + β - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rwa [secondRightTaylorPoly_reflect hα hβ, rightTaylorPoly_reflect α hβ,
    show α + β - (α + β - x) = x by ring] at hres

/-! ### Even power-series bridge and monotonicity chains -/

private noncomputable def evenPowerSeries (c : ℕ → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun m ↦ if Even m then c (m / 2) else 0)

private lemma hasFPowerSeriesOnBall_even {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ Set.Ioo (-r) r, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x)) :
    HasFPowerSeriesOnBall f (evenPowerSeries c) 0 (ENNReal.ofReal r) where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    by_cases hs0 : s = 0
    · simp [hs0]
    have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
    have hsr : (s : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp (by simpa using hs)
    have hlim : Tendsto (fun i ↦ ‖c i * (s : ℝ) ^ (2 * i)‖) atTop (𝓝 0) := by
      simpa using (hf (s : ℝ) ⟨by linarith, hsr⟩).summable.tendsto_atTop_zero.norm
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine (evenPowerSeries c).le_radius_of_eventually_le 1 ?_
    rw [eventually_atTop]
    refine ⟨2 * N, fun m hm ↦ ?_⟩
    rw [evenPowerSeries, FormalMultilinearSeries.ofScalars_norm]
    by_cases he : Even m
    · obtain ⟨k, rfl⟩ := he
      have hterm := hN k (by omega)
      rw [Real.dist_eq, sub_zero, abs_norm] at hterm
      simp only [show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte, show (k + k) / 2 = k by omega]
      calc
        ‖c k‖ * (s : ℝ) ^ (k + k) = ‖c k * (s : ℝ) ^ (2 * k)‖ := by
          rw [show k + k = 2 * k by omega, norm_mul, norm_pow, Real.norm_of_nonneg hs_pos.le]
        _ ≤ 1 := hterm.le
    · simp [he]
  r_pos := ENNReal.ofReal_pos.mpr hr
  hasSum := by
    intro y hy
    have hy_abs : |y| < r := by
      simpa [Metric.eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_lt_ofReal_iff hr] using hy
    rw [zero_add, show (fun m : ℕ ↦ evenPowerSeries c m fun _ ↦ y) =
      fun m : ℕ ↦ if Even m then c (m / 2) * y ^ m else 0 from funext fun m ↦ by
        rw [evenPowerSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        split_ifs <;> ring]
    have hinj : Function.Injective (fun i : ℕ ↦ 2 * i) := mul_right_injective₀ (by norm_num)
    rw [← hinj.hasSum_iff]
    · exact (hf y (abs_lt.mp hy_abs)).congr_fun fun i ↦ by
        simp [show Even (2 * i) from ⟨i, by ring⟩, show 2 * i / 2 = i by omega]
    · intro m hm
      have hnot : ¬Even m := by rintro ⟨k, rfl⟩; exact hm ⟨k, by ring⟩
      simp [hnot]

private lemma eball_zero_eq_Ioo {r : ℝ} (hr : 0 < r) :
    Metric.eball (0 : ℝ) (ENNReal.ofReal r) = Set.Ioo (-r) r := by
  ext x
  simp [Metric.eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_lt_ofReal_iff hr, abs_lt]

private lemma contDiffOn_of_hasSum_even_ball {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ Set.Ioo (-r) r, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x)) :
    ContDiffOn ℝ ⊤ f (Set.Ioo (-r) r) := by
  rw [← eball_zero_eq_Ioo hr]
  exact (hasFPowerSeriesOnBall_even hr hf).analyticOnNhd.contDiffOn_of_completeSpace

private lemma tendsto_iteratedDeriv_zero_of_hasSum_even_ball {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ x ∈ Set.Ioo (-r) r, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (i : ℕ) : Tendsto (iteratedDeriv i f) (𝓝[>] 0) (𝓝 (iteratedDeriv i f 0)) := by
  have hcw : ContinuousOn (iteratedDerivWithin i f (Set.Ioo (-r) r)) (Set.Ioo (-r) r) :=
    (contDiffOn_of_hasSum_even_ball hr hf).continuousOn_iteratedDerivWithin le_top
      isOpen_Ioo.uniqueDiffOn
  have hcont := hcw.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm
  exact (hcont.continuousAt (Ioo_mem_nhds (by linarith) hr)).continuousWithinAt

private lemma rightTaylorPoly_zero_of_hasSum_even_ball {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ x ∈ Set.Ioo (-r) r, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (n : ℕ) (x : ℝ) :
    rightTaylorPoly f 0 n x = ∑ i ∈ Finset.range (n / 2 + 1), c i * x ^ (2 * i) := by
  have hp := (hasFPowerSeriesOnBall_even hr hf).hasFPowerSeriesAt
  have hseries_eq := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  rw [evenPowerSeries, FormalMultilinearSeries.ofScalars_series_eq_iff] at hseries_eq
  have hcoeff : ∀ m : ℕ,
      rightDerivLim f 0 m / (m ! : ℝ) = if Even m then c (m / 2) else 0 := fun m ↦ by
    rw [rightDerivLim_eq_of_tendsto (tendsto_iteratedDeriv_zero_of_hasSum_even_ball hr hf m)]
    exact (congrFun hseries_eq m).symm
  induction n with
  | zero =>
    have h0 := hcoeff 0
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, Even.zero, ↓reduceIte,
      Nat.zero_div] at h0
    simp [h0]
  | succ n ih =>
    rw [rightTaylorPoly_succ, ih, hcoeff (n + 1), sub_zero]
    by_cases he : Even (n + 1)
    · obtain ⟨k, hk⟩ := he
      simp only [show Even (n + 1) from ⟨k, hk⟩, ↓reduceIte]
      rw [show n / 2 + 1 = k by omega, show (n + 1) / 2 + 1 = k + 1 by omega,
        Finset.sum_range_succ, show (n + 1) / 2 = k by omega, show n + 1 = 2 * k by omega]
    · have hdiv : (n + 1) / 2 = n / 2 := by
        rcases Nat.even_or_odd (n + 1) with h | ⟨k, hk⟩
        · exact absurd h he
        · omega
      simp [he, hdiv]

/-- Smoothness (`C^ω`) on `(-1, 1)` of a function represented by a convergent even power series on
`(-1, 1)`. -/
theorem contDiffOn_of_hasSum_even {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x)) :
    ContDiffOn ℝ ⊤ f (Set.Ioo (-1) 1) :=
  contDiffOn_of_hasSum_even_ball zero_lt_one hf

/-- Right-hand continuity of all iterated derivatives at `0` for a function represented by a
convergent even power series on `(-1, 1)`. -/
theorem tendsto_iteratedDeriv_nhdsGT_zero_of_hasSum_even {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x)) (n : ℕ) :
    ∀ i ≤ n, Tendsto (iteratedDeriv i f) (𝓝[>] 0) (𝓝 (iteratedDeriv i f 0)) :=
  fun i _ ↦ tendsto_iteratedDeriv_zero_of_hasSum_even_ball zero_lt_one hf i

/-- Differentiability on `(-1, 1)` of every iterated derivative of a function represented by a
convergent even power series on `(-1, 1)`. -/
theorem differentiableOn_iteratedDeriv_of_hasSum_even {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x)) (i : ℕ) :
    DifferentiableOn ℝ (iteratedDeriv i f) (Set.Ioo (-1) 1) := by
  have hdw : DifferentiableOn ℝ (iteratedDerivWithin i f (Set.Ioo (-1) 1)) (Set.Ioo (-1) 1) :=
    (contDiffOn_of_hasSum_even hf).differentiableOn_iteratedDerivWithin
      (WithTop.coe_lt_top (i : ℕ∞)) isOpen_Ioo.uniqueDiffOn
  exact hdw.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm

/-- Explicit truncation formula for the first right Taylor polynomial at `0` of a function given by
an even power series on `(-1, 1)`. -/
theorem rightTaylorPoly_zero_of_hasSum_even {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (n : ℕ) (x : ℝ) :
    rightTaylorPoly f 0 n x = ∑ i ∈ Finset.range (n / 2 + 1), c i * x ^ (2 * i) :=
  rightTaylorPoly_zero_of_hasSum_even_ball zero_lt_one hf n x

/-- Evaluation of `secondRightTaylorPoly f 0 β` when `f` tends to `f β` from the left at `β`:
at degree `0` it equals `f β`, and at degree `m + 1` it equals
`rightTaylorPoly f 0 m x + (x / β) ^ (m + 1) * (f β - rightTaylorPoly f 0 m β)`. -/
theorem secondRightTaylorPoly_zero_of_hasSum_even {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hf : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hβ : Tendsto f (𝓝[<] β) (𝓝 (f β))) (x : ℝ) :
    secondRightTaylorPoly f 0 β 0 x = f β ∧
      ∀ m : ℕ,
        secondRightTaylorPoly f 0 β (m + 1) x =
          rightTaylorPoly f 0 m x +
            (x / β) ^ (m + 1) * (f β - rightTaylorPoly f 0 m β) ∧
        secondRightTaylorPoly f 0 β (m + 1) x =
          (∑ i ∈ Finset.range (m / 2 + 1), c i * x ^ (2 * i)) +
            (x / β) ^ (m + 1) *
              (f β - ∑ i ∈ Finset.range (m / 2 + 1), c i * β ^ (2 * i)) := by
  have hlim : leftDerivLim f β 0 = f β :=
    leftDerivLim_eq_of_tendsto (by rwa [iteratedDeriv_zero])
  refine ⟨by simp [hlim], fun m ↦ ?_⟩
  have h1 : secondRightTaylorPoly f 0 β (m + 1) x =
      rightTaylorPoly f 0 m x + (x / β) ^ (m + 1) * (f β - rightTaylorPoly f 0 m β) := by
    simp [secondRightTaylorPoly_succ, hlim]
  exact ⟨h1, by
    rw [h1, rightTaylorPoly_zero_of_hasSum_even hf m x,
      rightTaylorPoly_zero_of_hasSum_even hf m β]⟩

/-! ### Double-sided monotonicity chains for even power series on `[-β, β]` -/

/-- Explicit truncation formula for `rightTaylorPoly f 0 n x` when the even power series converges
on `[-β, β]` with `0 < β`. -/
theorem rightTaylorPoly_zero_of_hasSum_even_Icc {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (n : ℕ) (x : ℝ) :
    rightTaylorPoly f 0 n x = ∑ i ∈ Finset.range (n / 2 + 1), c i * x ^ (2 * i) :=
  rightTaylorPoly_zero_of_hasSum_even_ball hβ
    (fun t ht ↦ hf t (Set.Ioo_subset_Icc_self ht)) n x

/-- Pairwise equality `rightTaylorPoly f 0 (2 * i) x = rightTaylorPoly f 0 (2 * i + 1) x` of even
and odd degree right Taylor polynomials at `0` for an even power series. -/
theorem rightTaylorPoly_zero_two_mul_eq_succ_of_hasSum_even {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (i : ℕ) (x : ℝ) :
    rightTaylorPoly f 0 (2 * i) x = rightTaylorPoly f 0 (2 * i + 1) x := by
  rw [rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf,
    rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf,
    show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]

/-- Continuity on `[-β, β]` of an even power series with nonnegative coefficients from index `1`
onward. -/
theorem continuousOn_of_hasSum_even_nonneg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) : ContinuousOn f (Set.Icc (-β) β) := by
  have hsum_β : Summable (fun i : ℕ ↦ |c i| * β ^ (2 * i)) := by
    have hs := (hf β ⟨by linarith, le_rfl⟩).summable
    rw [← summable_nat_add_iff 1] at hs ⊢
    exact hs.congr fun j ↦ by rw [abs_of_nonneg (hc (j + 1) (by omega))]
  have hcont_tsum : ContinuousOn (fun x ↦ ∑' i : ℕ, c i * x ^ (2 * i)) (Set.Icc (-β) β) :=
    continuousOn_tsum (fun _ ↦ by fun_prop) hsum_β fun i x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) (2 * i))
        (abs_nonneg _)
  exact hcont_tsum.congr fun x hx ↦ (hf x hx).tsum_eq.symm

private lemma leftDerivLim_zero_of_hasSum_even_nonneg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) : leftDerivLim f β 0 = f β := by
  have hwithin := continuousOn_of_hasSum_even_nonneg hβ hf hc β ⟨by linarith, le_rfl⟩
  have hsub : Set.Icc (-β) β ∈ 𝓝[<] β :=
    mem_of_superset (Ioo_mem_nhdsLT (by linarith)) Set.Ioo_subset_Icc_self
  have hlim : Tendsto f (𝓝[<] β) (𝓝 (f β)) :=
    hwithin.tendsto.mono_left (nhdsWithin_le_iff.mpr hsub)
  exact leftDerivLim_eq_of_tendsto (by rwa [iteratedDeriv_zero])

/-- Evaluation `secondRightTaylorPoly f 0 β 0 x = f β` for an even power series on `[-β, β]` with
nonnegative coefficients for `i ≥ 1`. -/
theorem secondRightTaylorPoly_zero_zero_of_hasSum_even_nonneg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) (x : ℝ) : secondRightTaylorPoly f 0 β 0 x = f β := by
  simp [leftDerivLim_zero_of_hasSum_even_nonneg hβ hf hc]

/-- Evaluation of `secondRightTaylorPoly f 0 β (m + 1) x` for an even power series on `[-β, β]`
with nonnegative coefficients for `i ≥ 1`. -/
theorem secondRightTaylorPoly_zero_succ_of_hasSum_even_nonneg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) (m : ℕ) (x : ℝ) :
    secondRightTaylorPoly f 0 β (m + 1) x =
      rightTaylorPoly f 0 m x + (x / β) ^ (m + 1) * (f β - rightTaylorPoly f 0 m β) := by
  simp [secondRightTaylorPoly_succ, leftDerivLim_zero_of_hasSum_even_nonneg hβ hf hc]

private lemma secondRightTaylorPoly_two_mul_eq_nonneg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) (m : ℕ) (x : ℝ) :
    secondRightTaylorPoly f 0 β (2 * m) x =
      rightTaylorPoly f 0 (2 * m) x +
        (x / β) ^ (2 * m) * (f β - rightTaylorPoly f 0 (2 * m) β) := by
  cases m with
  | zero =>
    rw [Nat.mul_zero, secondRightTaylorPoly_zero_zero_of_hasSum_even_nonneg hβ hf hc,
      rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf 0 x,
      rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf 0 β]; simp
  | succ k =>
    set p := 2 * (k + 1)
    have hstep : ∀ y : ℝ, rightTaylorPoly f 0 p y =
        rightTaylorPoly f 0 (2 * k + 1) y + c (k + 1) * y ^ p := fun y ↦ by
      rw [rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf,
        rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf,
        show p / 2 + 1 = (k + 1) + 1 by omega, show (2 * k + 1) / 2 + 1 = k + 1 by omega,
        Finset.sum_range_succ]
    have hp : p = (2 * k + 1) + 1 := by omega
    rw [hp, secondRightTaylorPoly_zero_succ_of_hasSum_even_nonneg hβ hf hc (2 * k + 1) x,
      ← hp, hstep x, hstep β]
    have hpow : (x / β) ^ p * β ^ p = x ^ p := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hβ.ne')]
    calc
      rightTaylorPoly f 0 (2 * k + 1) x +
          (x / β) ^ p * (f β - rightTaylorPoly f 0 (2 * k + 1) β)
        = rightTaylorPoly f 0 (2 * k + 1) x + c (k + 1) * ((x / β) ^ p * β ^ p) +
            (x / β) ^ p * (f β - (rightTaylorPoly f 0 (2 * k + 1) β + c (k + 1) * β ^ p)) := by
          ring
      _ = rightTaylorPoly f 0 (2 * k + 1) x + c (k + 1) * x ^ p +
            (x / β) ^ p * (f β - (rightTaylorPoly f 0 (2 * k + 1) β + c (k + 1) * β ^ p)) := by
          rw [hpow]

/-- Monotonicity in degree `n` of `rightTaylorPoly f 0 n x` when `c i ≥ 0` for all `i ≥ 1`. -/
theorem monotone_rightTaylorPoly_zero_of_hasSum_even_nonneg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) (x : ℝ) : Monotone (fun n ↦ rightTaylorPoly f 0 n x) := by
  intro m n hmn; dsimp only
  rw [rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf,
    rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
  simp only [Finset.mem_range, not_lt] at hi
  rw [pow_mul]; exact mul_nonneg (hc i (by omega)) (pow_nonneg (sq_nonneg x) i)

/-- Lower bound `rightTaylorPoly f 0 n x ≤ f x` on `[-β, β]` when `c i ≥ 0` for all `i ≥ 1`. -/
theorem rightTaylorPoly_zero_le_of_hasSum_even_nonneg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-β) β) :
    rightTaylorPoly f 0 n x ≤ f x := by
  rw [rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf]
  have htail := (hasSum_nat_add_iff' (f := fun i ↦ c i * x ^ (2 * i)) (n / 2 + 1)).mpr (hf x hx)
  have hnonneg : 0 ≤ f x - ∑ i ∈ Finset.range (n / 2 + 1), c i * x ^ (2 * i) :=
    htail.nonneg fun j ↦ by
      rw [pow_mul]; exact mul_nonneg (hc _ (by omega)) (pow_nonneg (sq_nonneg x) _)
  linarith

/-- Antitonicity in `m` of the even-degree second Taylor approximations
`secondRightTaylorPoly f 0 β (2 * m) x` for every `x ∈ [-β, β]` when `c i ≥ 0` (`i ≥ 1`). -/
theorem antitone_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonneg
    {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) {x : ℝ} (hx : x ∈ Set.Icc (-β) β) :
    Antitone (fun m ↦ secondRightTaylorPoly f 0 β (2 * m) x) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hrem_nonneg : 0 ≤ f β - rightTaylorPoly f 0 (2 * m) β :=
    sub_nonneg.mpr (rightTaylorPoly_zero_le_of_hasSum_even_nonneg hβ hf hc (2 * m)
      ⟨by linarith, le_rfl⟩)
  have h2 : secondRightTaylorPoly f 0 β (2 * (m + 1)) x =
      rightTaylorPoly f 0 (2 * m) x +
        (x / β) ^ (2 * m + 2) * (f β - rightTaylorPoly f 0 (2 * m) β) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      secondRightTaylorPoly_zero_succ_of_hasSum_even_nonneg hβ hf hc (2 * m + 1) x,
      ← rightTaylorPoly_zero_two_mul_eq_succ_of_hasSum_even hβ hf m x,
      ← rightTaylorPoly_zero_two_mul_eq_succ_of_hasSum_even hβ hf m β]
  rw [secondRightTaylorPoly_two_mul_eq_nonneg hβ hf hc m x, h2]
  have hsq_le : (x / β) ^ 2 ≤ 1 := by
    have habs : |x / β| ≤ 1 := by rw [abs_div, abs_of_pos hβ, div_le_one hβ]; exact abs_le.mpr hx
    nlinarith [sq_abs (x / β), abs_nonneg (x / β)]
  have hnonneg : 0 ≤ (x / β) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg (x / β)) m
  have hpow_le : (x / β) ^ (2 * m + 2) ≤ (x / β) ^ (2 * m) := by
    rw [pow_add]; exact mul_le_of_le_one_right hnonneg hsq_le
  linarith [mul_le_mul_of_nonneg_right hpow_le hrem_nonneg]

/-- Upper bound `f x ≤ secondRightTaylorPoly f 0 β (2 * m) x` for all `x ∈ [-β, β]` and `m : ℕ`
when `c i ≥ 0` (`i ≥ 1`). -/
theorem le_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonneg
    {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-β) β) :
    f x ≤ secondRightTaylorPoly f 0 β (2 * m) x := by
  rw [secondRightTaylorPoly_two_mul_eq_nonneg hβ hf hc m x]
  have htail_x := (hasSum_nat_add_iff' (f := fun i ↦ c i * x ^ (2 * i)) (m + 1)).mpr (hf x hx)
  have htail_β := ((hasSum_nat_add_iff' (f := fun i ↦ c i * β ^ (2 * i)) (m + 1)).mpr
    (hf β ⟨by linarith, le_rfl⟩)).mul_left ((x / β) ^ (2 * m))
  rw [rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf (2 * m) x,
    rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf (2 * m) β, show 2 * m / 2 + 1 = m + 1 by omega]
  have hnonneg : 0 ≤ (x / β) ^ (2 * m) * (f β - ∑ i ∈ Finset.range (m + 1), c i * β ^ (2 * i)) -
      (f x - ∑ i ∈ Finset.range (m + 1), c i * x ^ (2 * i)) := by
    refine (htail_β.sub htail_x).nonneg fun j ↦ sub_nonneg.mpr ?_
    have hx2m_nonneg : 0 ≤ x ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m
    have hx_le_β : x ^ (2 * (j + 1)) ≤ β ^ (2 * (j + 1)) := by
      have hsq : x ^ 2 ≤ β ^ 2 := by nlinarith [abs_le.mpr hx, sq_abs x, abs_nonneg x]
      rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg x) hsq (j + 1)
    have hβ_split : (x / β) ^ (2 * m) * (c (j + (m + 1)) * β ^ (2 * (j + (m + 1)))) =
        c (j + (m + 1)) * x ^ (2 * m) * β ^ (2 * (j + 1)) := by
      rw [show 2 * (j + (m + 1)) = 2 * m + 2 * (j + 1) by omega, pow_add, div_pow]
      have hβ2m_ne : β ^ (2 * m) ≠ 0 := pow_ne_zero _ hβ.ne'
      field_simp
    rw [hβ_split, show 2 * (j + (m + 1)) = 2 * m + 2 * (j + 1) by omega, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx_le_β (mul_nonneg (hc _ (by omega)) hx2m_nonneg)
  linarith

/-- Antitonicity in all degrees `j : ℕ` of `secondRightTaylorPoly f 0 β j x` on `[0, β]` when
`c i ≥ 0` (`i ≥ 1`). -/
theorem antitone_secondRightTaylorPoly_zero_of_hasSum_even_nonneg
    {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) {x : ℝ} (hx : x ∈ Set.Icc 0 β) :
    Antitone (fun j ↦ secondRightTaylorPoly f 0 β j x) := by
  have hβ_mem : β ∈ Set.Icc (-β) β := ⟨by linarith, le_rfl⟩
  have hdiv_nonneg : 0 ≤ x / β := div_nonneg hx.1 hβ.le
  have hdiv_le : x / β ≤ 1 := (div_le_one hβ).mpr hx.2
  refine antitone_nat_of_succ_le fun j ↦ ?_
  change secondRightTaylorPoly f 0 β (j + 1) x ≤ secondRightTaylorPoly f 0 β j x
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, secondRightTaylorPoly_two_mul_eq_nonneg hβ hf hc k x,
      secondRightTaylorPoly_zero_succ_of_hasSum_even_nonneg hβ hf hc (2 * k) x]
    have hrem_nonneg : 0 ≤ f β - rightTaylorPoly f 0 (2 * k) β :=
      sub_nonneg.mpr (rightTaylorPoly_zero_le_of_hasSum_even_nonneg hβ hf hc (2 * k) hβ_mem)
    have hpow_le : (x / β) ^ (2 * k + 1) ≤ (x / β) ^ (2 * k) := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hdiv_nonneg _) hdiv_le
    linarith [mul_le_mul_of_nonneg_right hpow_le hrem_nonneg]
  · rw [secondRightTaylorPoly_zero_succ_of_hasSum_even_nonneg hβ hf hc (2 * k) x,
      secondRightTaylorPoly_zero_succ_of_hasSum_even_nonneg hβ hf hc (2 * k + 1) x,
      ← rightTaylorPoly_zero_two_mul_eq_succ_of_hasSum_even hβ hf k x,
      ← rightTaylorPoly_zero_two_mul_eq_succ_of_hasSum_even hβ hf k β]
    have hrem_nonneg : 0 ≤ f β - rightTaylorPoly f 0 (2 * k) β :=
      sub_nonneg.mpr (rightTaylorPoly_zero_le_of_hasSum_even_nonneg hβ hf hc (2 * k) hβ_mem)
    have hpow_le : (x / β) ^ (2 * k + 1 + 1) ≤ (x / β) ^ (2 * k + 1) := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hdiv_nonneg _) hdiv_le
    linarith [mul_le_mul_of_nonneg_right hpow_le hrem_nonneg]

/-- Upper bound `f x ≤ secondRightTaylorPoly f 0 β j x` for all `x ∈ [0, β]` and all `j : ℕ` when
`c i ≥ 0` (`i ≥ 1`). -/
theorem le_secondRightTaylorPoly_zero_of_hasSum_even_nonneg
    {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, 0 ≤ c i) (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 β) :
    f x ≤ secondRightTaylorPoly f 0 β j x :=
  (le_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonneg hβ hf hc j
    ⟨by linarith [hx.1], hx.2⟩).trans
    (antitone_secondRightTaylorPoly_zero_of_hasSum_even_nonneg hβ hf hc hx (by omega))

/-! ### Dual monotonicity chains for nonpositive even power-series coefficients (`c i ≤ 0`) -/

private lemma hasSum_even_neg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x)) :
    ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ (-c i) * x ^ (2 * i)) (-f x) :=
  fun x hx ↦ by simpa [neg_mul] using (hf x hx).neg

private lemma rightTaylorPoly_even_neg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (n : ℕ) (x : ℝ) : rightTaylorPoly (fun t ↦ -f t) 0 n x = -rightTaylorPoly f 0 n x := by
  rw [rightTaylorPoly_zero_of_hasSum_even_Icc hβ (hasSum_even_neg hf),
    rightTaylorPoly_zero_of_hasSum_even_Icc hβ hf, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuity on `[-β, β]` of an even power series with nonpositive coefficients from index `1`
onward. -/
theorem continuousOn_of_hasSum_even_nonpos {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) : ContinuousOn f (Set.Icc (-β) β) := by
  have hc' := continuousOn_of_hasSum_even_nonneg hβ (hasSum_even_neg hf)
    fun i hi ↦ neg_nonneg.mpr (hc i hi)
  exact hc'.neg.congr fun x _ ↦ (neg_neg (f x)).symm

private lemma secondRightTaylorPoly_even_neg {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) (j : ℕ) (x : ℝ) :
    secondRightTaylorPoly (fun t ↦ -f t) 0 β j x = -secondRightTaylorPoly f 0 β j x := by
  have hc' : ∀ i ≥ 1, 0 ≤ -c i := fun i hi ↦ neg_nonneg.mpr (hc i hi)
  have hL1 := leftDerivLim_zero_of_hasSum_even_nonneg hβ (hasSum_even_neg hf) hc'
  have hwithin := continuousOn_of_hasSum_even_nonpos hβ hf hc β ⟨by linarith, le_rfl⟩
  have hsub : Set.Icc (-β) β ∈ 𝓝[<] β :=
    mem_of_superset (Ioo_mem_nhdsLT (by linarith)) Set.Ioo_subset_Icc_self
  have hlim : Tendsto f (𝓝[<] β) (𝓝 (f β)) :=
    hwithin.tendsto.mono_left (nhdsWithin_le_iff.mpr hsub)
  have hL2 : leftDerivLim f β 0 = f β :=
    leftDerivLim_eq_of_tendsto (by rwa [iteratedDeriv_zero])
  cases j with
  | zero => simp [hL1, hL2]
  | succ m => simp only [secondRightTaylorPoly_succ, rightTaylorPoly_even_neg hβ hf, hL1, hL2]; ring

/-- Evaluation `secondRightTaylorPoly f 0 β 0 x = f β` for an even power series on `[-β, β]` with
nonpositive coefficients for `i ≥ 1`. -/
theorem secondRightTaylorPoly_zero_zero_of_hasSum_even_nonpos {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) (x : ℝ) : secondRightTaylorPoly f 0 β 0 x = f β := by
  have h := secondRightTaylorPoly_zero_zero_of_hasSum_even_nonneg hβ (hasSum_even_neg hf)
    (fun i hi ↦ neg_nonneg.mpr (hc i hi)) x
  rw [secondRightTaylorPoly_even_neg hβ hf hc 0 x] at h; linarith

/-- Evaluation of `secondRightTaylorPoly f 0 β (m + 1) x` for an even power series on `[-β, β]`
with nonpositive coefficients for `i ≥ 1`. -/
theorem secondRightTaylorPoly_zero_succ_of_hasSum_even_nonpos {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) (m : ℕ) (x : ℝ) :
    secondRightTaylorPoly f 0 β (m + 1) x =
      rightTaylorPoly f 0 m x + (x / β) ^ (m + 1) * (f β - rightTaylorPoly f 0 m β) := by
  have h := secondRightTaylorPoly_zero_succ_of_hasSum_even_nonneg hβ (hasSum_even_neg hf)
    (fun i hi ↦ neg_nonneg.mpr (hc i hi)) m x
  rw [secondRightTaylorPoly_even_neg hβ hf hc (m + 1) x, rightTaylorPoly_even_neg hβ hf m x,
    rightTaylorPoly_even_neg hβ hf m β] at h
  linarith

/-- Antitonicity in degree `n` of `rightTaylorPoly f 0 n x` when `c i ≤ 0` for all `i ≥ 1`. -/
theorem antitone_rightTaylorPoly_zero_of_hasSum_even_nonpos {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) (x : ℝ) : Antitone (fun n ↦ rightTaylorPoly f 0 n x) := by
  intro m n hmn; dsimp only
  have h := monotone_rightTaylorPoly_zero_of_hasSum_even_nonneg hβ (hasSum_even_neg hf)
    (fun i hi ↦ neg_nonneg.mpr (hc i hi)) x hmn
  dsimp only at h
  rw [rightTaylorPoly_even_neg hβ hf m x, rightTaylorPoly_even_neg hβ hf n x] at h; linarith

/-- Upper bound `f x ≤ rightTaylorPoly f 0 n x` on `[-β, β]` when `c i ≤ 0` for all `i ≥ 1`. -/
theorem le_rightTaylorPoly_zero_of_hasSum_even_nonpos {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-β) β) :
    f x ≤ rightTaylorPoly f 0 n x := by
  have h := rightTaylorPoly_zero_le_of_hasSum_even_nonneg hβ (hasSum_even_neg hf)
    (fun i hi ↦ neg_nonneg.mpr (hc i hi)) n hx
  rw [rightTaylorPoly_even_neg hβ hf n x] at h; linarith

/-- Monotonicity in all degrees `j : ℕ` of `secondRightTaylorPoly f 0 β j x` on `[0, β]` when
`c i ≤ 0` (`i ≥ 1`). -/
theorem monotone_secondRightTaylorPoly_zero_of_hasSum_even_nonpos
    {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) {x : ℝ} (hx : x ∈ Set.Icc 0 β) :
    Monotone (fun j ↦ secondRightTaylorPoly f 0 β j x) := by
  intro i j hij; dsimp only
  have h := antitone_secondRightTaylorPoly_zero_of_hasSum_even_nonneg hβ (hasSum_even_neg hf)
    (fun k hk ↦ neg_nonneg.mpr (hc k hk)) hx hij
  dsimp only at h
  rw [secondRightTaylorPoly_even_neg hβ hf hc i x,
    secondRightTaylorPoly_even_neg hβ hf hc j x] at h
  linarith

/-- Lower bound `secondRightTaylorPoly f 0 β j x ≤ f x` for all `x ∈ [0, β]` and all `j : ℕ` when
`c i ≤ 0` (`i ≥ 1`). -/
theorem secondRightTaylorPoly_zero_le_of_hasSum_even_nonpos
    {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 β) :
    secondRightTaylorPoly f 0 β j x ≤ f x := by
  have h := le_secondRightTaylorPoly_zero_of_hasSum_even_nonneg hβ (hasSum_even_neg hf)
    (fun k hk ↦ neg_nonneg.mpr (hc k hk)) j hx
  rw [secondRightTaylorPoly_even_neg hβ hf hc j x] at h; linarith

/-- Monotonicity in `m` of the even-degree second Taylor approximations
`secondRightTaylorPoly f 0 β (2 * m) x` for every `x ∈ [-β, β]` when `c i ≤ 0` (`i ≥ 1`). -/
theorem monotone_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonpos
    {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) {x : ℝ} (hx : x ∈ Set.Icc (-β) β) :
    Monotone (fun m ↦ secondRightTaylorPoly f 0 β (2 * m) x) := by
  intro i j hij; dsimp only
  have h := antitone_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonneg hβ
    (hasSum_even_neg hf) (fun k hk ↦ neg_nonneg.mpr (hc k hk)) hx hij
  dsimp only at h
  rw [secondRightTaylorPoly_even_neg hβ hf hc (2 * i) x,
    secondRightTaylorPoly_even_neg hβ hf hc (2 * j) x] at h
  linarith

/-- Lower bound `secondRightTaylorPoly f 0 β (2 * m) x ≤ f x` for all `x ∈ [-β, β]` and `m : ℕ`
when `c i ≤ 0` (`i ≥ 1`). -/
theorem secondRightTaylorPoly_zero_two_mul_le_of_hasSum_even_nonpos
    {f : ℝ → ℝ} {c : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ c i * x ^ (2 * i)) (f x))
    (hc : ∀ i ≥ 1, c i ≤ 0) (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-β) β) :
    secondRightTaylorPoly f 0 β (2 * m) x ≤ f x := by
  have h := le_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonneg hβ (hasSum_even_neg hf)
    (fun k hk ↦ neg_nonneg.mpr (hc k hk)) m hx
  rw [secondRightTaylorPoly_even_neg hβ hf hc (2 * m) x] at h; linarith

end Papers.arxiv_2403_04944.DoubleSidedTaylor

end
