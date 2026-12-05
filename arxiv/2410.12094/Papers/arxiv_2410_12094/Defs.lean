module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Foundational Carriers for Laurent Multiple Orthogonality on the Unit Circle

Foundational definitions and algebraic-analytic APIs for Laurent multiple orthogonality on the
complex unit circle `Circle` with respect to systems of Borel measures `μ : Fin r → Measure Circle`:
multi-index weights, polynomial `Φ`-orthogonality and `Φ`-normality, `[t₀, t₀ + 2π)` and
`(t₀, t₀ + 2π]` branches of the complex argument and square root, half-integer powers `z^{m/2}`,
the conjugate-reciprocal reversal operator `f^\sharp`, half-integer monomial spans, Type II
functions `φ_n` and `φ_n^\sharp`, Type I function vectors `ξ_n` and `ξ_n^\sharp`, and the
associated moment blocks `T^{(j)}_{n_j, |n|}`, moment matrices `M_n`, and extended moment blocks
`\tilde{T}^{(j)}_{n_j, |n|}`.

## Main declarations

* Multi-index weight: `multiIndexNorm`, `multiIndexNorm_zero`, `multiIndexNorm_eq_zero_iff`,
  `le_multiIndexNorm`, `blockIndexEquiv`.
* Polynomial Type II `Φ`-orthogonality: `IsTypeIICapPhi`, `IsCapPhiNormal`, `isCapPhiNormal_zero`.
* Argument branches, square-root branch, and half-integer powers: `branchArg`, `branchArgIoc`,
  `branchSqrt`, `halfPow`, `halfPowIoc`, `branchSqrt_sq`, `norm_branchSqrt`,
  `norm_branchSqrt_circle`, `branchSqrt_circleExp`, `measurable_branchArg`,
  `measurable_branchSqrt`, `halfPow_two_mul`, `halfPow_add`, `integrable_halfPow_circle`.
* Conjugate-reciprocal reversal: `sharp`, `sharp_sharp`, `sharp_circle`, `sharp_zpow`,
  `sharp_branchSqrt`, `sharp_halfPow`.
* Half-integer spans and Laurent multiple orthogonality: `halfSpanEval`, `monicPhiAnsatz`,
  `monicPhiSharpAnsatz`, `IsMonicPhi`, `IsPhiNormal`, `isPhiNormal_zero`, `IsMonicPhiSharp`,
  `IsTypeIVector`, `IsTypeISharpVector`.
* Moment blocks and matrices: `momentBlock`, `momentBlock_apply_odd_form`, `momentMatrix`,
  `extMomentBlock`.

## Source correspondence

`main.tex` (Sections 1–2):
* `\label{def:normal A}`:
  `IsTypeIICapPhi`, `IsCapPhiNormal`, `isCapPhiNormal_zero`.
* `\label{def:normal B}`:
  `monicPhiAnsatz`, `IsMonicPhi`, `IsPhiNormal`, `isPhiNormal_zero`.
* `\label{eq:sqrt}` and `\label{rem:badAngelesco}`: `branchArg`, `branchArgIoc`, `branchSqrt`,
  `halfPow`, `halfPowIoc`.
* `\label{eq:moment matrix mod}`, `\label{eq:H1 tilde}`:
  `momentBlock`, `momentBlock_apply_odd_form`, `momentMatrix`, `extMomentBlock`.
* `\label{eq:monic type II mod sharp}`, `\label{eq:type II def mod sharp}`: `sharp`,
  `monicPhiSharpAnsatz`, `IsMonicPhiSharp`, `isMonicPhiSharp_sharp_iff`.
* `\label{prop:typeI}`: `IsTypeIVector`, `IsTypeISharpVector`,
  `isTypeISharpVector_sharp_iff`.

## Formalization Notes

In `\label{prop:typeI}`, the normalization equations `\label{eq:type I def SWAPPED}` and
`\label{eq:type I star def SWAPPED}` require `∑_j ∫ ξ_{n, j}(z) z^{±|n|/2} dμ_j(z) = 1`, whereas
at `n = 0` each span `\mathrm{span}\{z^{-n_j/2}, …, z^{n_j/2 - 1}\}` is empty (`ξ_{0, j} = 0`),
giving `0 = 1`; `IsTypeIVector` and `IsTypeISharpVector` record the literal equations so that
`¬ ∃ ξ, IsTypeIVector t₀ μ 0 ξ` holds (`not_isTypeIVector_zero`) and the characterization holds
for `n ≠ 0`.
-/

@[expose] public section
noncomputable section

open Complex Finset MeasureTheory Polynomial
open scoped ComplexConjugate Matrix Real

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Multi-Index Weight and Block Indexing -/

/-- Total weight `|n| = ∑ j, n j` of a multi-index `n : Fin r → ℕ`. -/
def multiIndexNorm {r : ℕ} (n : Fin r → ℕ) : ℕ := ∑ j, n j

theorem multiIndexNorm_def {r : ℕ} (n : Fin r → ℕ) : multiIndexNorm n = ∑ j, n j := rfl

@[simp, grind =]
theorem multiIndexNorm_zero {r : ℕ} : multiIndexNorm (0 : Fin r → ℕ) = 0 := by
  simp [multiIndexNorm]

@[simp, grind =]
theorem multiIndexNorm_eq_zero_iff {r : ℕ} {n : Fin r → ℕ} :
    multiIndexNorm n = 0 ↔ n = 0 := by simp [multiIndexNorm, funext_iff]

/-- The weight `|n|` is strictly positive if and only if `n ≠ 0`. -/
theorem multiIndexNorm_pos_iff {r : ℕ} {n : Fin r → ℕ} : 0 < multiIndexNorm n ↔ n ≠ 0 :=
  Nat.pos_iff_ne_zero.trans multiIndexNorm_eq_zero_iff.not

/-- Every component `n j` is bounded above by `multiIndexNorm n`. -/
theorem le_multiIndexNorm {r : ℕ} (n : Fin r → ℕ) (j : Fin r) : n j ≤ multiIndexNorm n :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Homogeneity of `multiIndexNorm` under `ℕ`-scalar multiplication. -/
theorem multiIndexNorm_smul {r : ℕ} (c : ℕ) (n : Fin r → ℕ) :
    multiIndexNorm (c • n) = c * multiIndexNorm n := by simp [multiIndexNorm, Finset.mul_sum]

/-- Canonical order-preserving equivalence `(Σ j : Fin r, Fin (n j)) ≃ Fin (multiIndexNorm n)`
identifying block-row pairs `(j, s)` with global row indices in `Fin |n|`. -/
def blockIndexEquiv {r : ℕ} (n : Fin r → ℕ) :
    (Σ j : Fin r, Fin (n j)) ≃ Fin (multiIndexNorm n) := finSigmaFinEquiv

theorem blockIndexEquiv_def {r : ℕ} (n : Fin r → ℕ) : blockIndexEquiv n = finSigmaFinEquiv := rfl

@[simp, grind =]
theorem coe_blockIndexEquiv_apply {r : ℕ} (n : Fin r → ℕ) (p : Σ j : Fin r, Fin (n j)) :
    ((blockIndexEquiv n p : Fin (multiIndexNorm n)) : ℕ) =
      ∑ i : Fin p.1, n (Fin.castLE p.1.2.le i) + p.2 := finSigmaFinEquiv_apply p

/-! ### Section 2: Polynomial Type II `Φ`-Orthogonality and `Φ`-Normality -/

/-- A polynomial `P : ℂ[X]` is a monic Type II `Φ`-multiple orthogonal polynomial for a measure
system `μ : Fin r → Measure Circle` and multi-index `n : Fin r → ℕ` if `P` is monic of degree `|n|`
and orthogonal to `z^k` (`0 ≤ k < n_j`) in `L²(μ_j)` via `∫ P(z) z^{-k} dμ_j(z) = 0`. -/
def IsTypeIICapPhi {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (P : ℂ[X]) : Prop :=
  P.Monic ∧ P.natDegree = multiIndexNorm n ∧
    ∀ (j : Fin r) (k : ℕ), k < n j →
      ∫ z : Circle, P.eval (z : ℂ) * (z : ℂ) ^ (-(k : ℤ)) ∂(μ j) = 0

theorem isTypeIICapPhi_def {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (P : ℂ[X]) :
    IsTypeIICapPhi μ n P ↔
      P.Monic ∧ P.natDegree = multiIndexNorm n ∧
        ∀ (j : Fin r) (k : ℕ), k < n j →
          ∫ z : Circle, P.eval (z : ℂ) * (z : ℂ) ^ (-(k : ℤ)) ∂(μ j) = 0 := Iff.rfl

@[simp, grind =]
theorem isTypeIICapPhi_zero_iff {r : ℕ} (μ : Fin r → Measure Circle) (P : ℂ[X]) :
    IsTypeIICapPhi μ 0 P ↔ P = 1 := by
  refine ⟨fun ⟨hmon, hdeg, _⟩ ↦ ?_, ?_⟩
  · rw [multiIndexNorm_zero] at hdeg
    exact Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
  · rintro rfl
    exact ⟨Polynomial.monic_one, by simp, fun _ k hk ↦ (Nat.not_lt_zero k hk).elim⟩

/-- A multi-index `n : Fin r → ℕ` is `Φ`-normal with respect to `μ : Fin r → Measure Circle` if
there exists a unique monic Type II `Φ`-multiple orthogonal polynomial `P : ℂ[X]`. -/
def IsCapPhiNormal {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) : Prop :=
  ∃! P : ℂ[X], IsTypeIICapPhi μ n P

theorem isCapPhiNormal_def {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    IsCapPhiNormal μ n ↔ ∃! P : ℂ[X], IsTypeIICapPhi μ n P := Iff.rfl

/-- The zero multi-index `0` is `Φ`-normal for every system of measures on `Circle`, with unique
monic polynomial `1`. -/
theorem isCapPhiNormal_zero {r : ℕ} (μ : Fin r → Measure Circle) :
    IsCapPhiNormal μ (0 : Fin r → ℕ) :=
  ⟨1, (isTypeIICapPhi_zero_iff μ 1).2 rfl, fun P hP ↦ (isTypeIICapPhi_zero_iff μ P).1 hP⟩

/-! ### Section 3: Argument Branches, Square-Root Branch, and Half-Integer Powers -/

/-- Complex argument reduced modulo `2π` into the half-open interval `[t₀, t₀ + 2π)`. -/
def branchArg (t₀ : ℝ) (z : ℂ) : ℝ := toIcoMod Real.two_pi_pos t₀ (Complex.arg z)

theorem branchArg_def (t₀ : ℝ) (z : ℂ) :
    branchArg t₀ z = toIcoMod Real.two_pi_pos t₀ (Complex.arg z) := rfl

/-- Complex argument reduced modulo `2π` into the upper-closed interval `(t₀, t₀ + 2π]`. -/
def branchArgIoc (t₀ : ℝ) (z : ℂ) : ℝ := toIocMod Real.two_pi_pos t₀ (Complex.arg z)

theorem branchArgIoc_def (t₀ : ℝ) (z : ℂ) :
    branchArgIoc t₀ z = toIocMod Real.two_pi_pos t₀ (Complex.arg z) := rfl

/-- The `[t₀, t₀ + 2π)` branch argument lies in `Set.Ico t₀ (t₀ + 2 * π)`. -/
theorem branchArg_mem_Ico (t₀ : ℝ) (z : ℂ) : branchArg t₀ z ∈ Set.Ico t₀ (t₀ + 2 * π) :=
  toIcoMod_mem_Ico Real.two_pi_pos t₀ (Complex.arg z)

/-- Lower bound `t₀ ≤ branchArg t₀ z`. -/
theorem left_le_branchArg (t₀ : ℝ) (z : ℂ) : t₀ ≤ branchArg t₀ z := (branchArg_mem_Ico t₀ z).1

/-- Strict upper bound `branchArg t₀ z < t₀ + 2 * π`. -/
theorem branchArg_lt_right (t₀ : ℝ) (z : ℂ) : branchArg t₀ z < t₀ + 2 * π :=
  (branchArg_mem_Ico t₀ z).2

/-- The `(t₀, t₀ + 2π]` branch argument lies in `Set.Ioc t₀ (t₀ + 2 * π)`. -/
theorem branchArgIoc_mem_Ioc (t₀ : ℝ) (z : ℂ) : branchArgIoc t₀ z ∈ Set.Ioc t₀ (t₀ + 2 * π) :=
  toIocMod_mem_Ioc Real.two_pi_pos t₀ (Complex.arg z)

/-- Strict lower bound `t₀ < branchArgIoc t₀ z`. -/
theorem left_lt_branchArgIoc (t₀ : ℝ) (z : ℂ) : t₀ < branchArgIoc t₀ z :=
  (branchArgIoc_mem_Ioc t₀ z).1

/-- Upper bound `branchArgIoc t₀ z ≤ t₀ + 2 * π`. -/
theorem branchArgIoc_le_right (t₀ : ℝ) (z : ℂ) : branchArgIoc t₀ z ≤ t₀ + 2 * π :=
  (branchArgIoc_mem_Ioc t₀ z).2

/-- Positive real scaling leaves `branchArg` invariant. -/
theorem branchArg_real_mul (t₀ : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    branchArg t₀ (r * z) = branchArg t₀ z := by simp [branchArg, Complex.arg_real_mul z hr]

/-- Positive real scaling leaves `branchArgIoc` invariant. -/
theorem branchArgIoc_real_mul (t₀ : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    branchArgIoc t₀ (r * z) = branchArgIoc t₀ z := by simp [branchArgIoc, Complex.arg_real_mul z hr]

/-- Evaluation of `branchArg t₀` at `Circle.exp θ` reduces `θ` modulo `2π` into `[t₀, t₀ + 2π)`. -/
theorem branchArg_circleExp_eq_toIcoMod (t₀ θ : ℝ) :
    branchArg t₀ (Circle.exp θ : ℂ) = toIcoMod Real.two_pi_pos t₀ θ := by
  rw [branchArg, Circle.coe_exp, Complex.arg_exp_mul_I, toIcoMod_toIocMod]

/-- On `[t₀, t₀ + 2π)`, `branchArg t₀` is a left inverse to `Circle.exp`. -/
theorem branchArg_circleExp {t₀ θ : ℝ} (hθ : θ ∈ Set.Ico t₀ (t₀ + 2 * π)) :
    branchArg t₀ (Circle.exp θ : ℂ) = θ := by
  rw [branchArg_circleExp_eq_toIcoMod, (toIcoMod_eq_self Real.two_pi_pos).2 hθ]

/-- Evaluation of `branchArgIoc t₀` at `Circle.exp θ` reduces `θ` modulo `2π` into
`(t₀, t₀ + 2π]`. -/
theorem branchArgIoc_circleExp_eq_toIocMod (t₀ θ : ℝ) :
    branchArgIoc t₀ (Circle.exp θ : ℂ) = toIocMod Real.two_pi_pos t₀ θ := by
  rw [branchArgIoc, Circle.coe_exp, Complex.arg_exp_mul_I, toIocMod_toIocMod]

/-- On `(t₀, t₀ + 2π]`, `branchArgIoc t₀` is a left inverse to `Circle.exp`. -/
theorem branchArgIoc_circleExp {t₀ θ : ℝ} (hθ : θ ∈ Set.Ioc t₀ (t₀ + 2 * π)) :
    branchArgIoc t₀ (Circle.exp θ : ℂ) = θ := by
  rw [branchArgIoc_circleExp_eq_toIocMod, (toIocMod_eq_self Real.two_pi_pos).2 hθ]

@[simp, grind =]
theorem circleExp_branchArg (t₀ : ℝ) (z : Circle) :
    Circle.exp (branchArg t₀ (z : ℂ)) = z :=
  (Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos t₀ (Complex.arg z), by
    rw [branchArg, toIcoMod, zsmul_eq_mul, Int.cast_neg]; ring⟩).trans (Circle.exp_arg z)

@[simp, grind =]
theorem circleExp_branchArgIoc (t₀ : ℝ) (z : Circle) :
    Circle.exp (branchArgIoc t₀ (z : ℂ)) = z :=
  (Circle.exp_eq_exp.2 ⟨-toIocDiv Real.two_pi_pos t₀ (Complex.arg z), by
    rw [branchArgIoc, toIocMod, zsmul_eq_mul, Int.cast_neg]; ring⟩).trans (Circle.exp_arg z)

/-- Polar decomposition `‖z‖ * exp(branchArg t₀ z * I) = z`. -/
theorem exp_branchArg_mul_I (t₀ : ℝ) (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((branchArg t₀ z : ℂ) * Complex.I) = z := by
  have hexp : Complex.exp ((branchArg t₀ z : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    rw [branchArg, toIcoMod, zsmul_eq_mul]; push_cast
    exact Complex.exp_eq_exp_iff_exists_int.2
      ⟨-toIcoDiv Real.two_pi_pos t₀ (Complex.arg z), by push_cast; ring⟩
  rw [hexp, Complex.norm_mul_exp_arg_mul_I]

/-- Polar decomposition `‖z‖ * exp(branchArgIoc t₀ z * I) = z`. -/
theorem exp_branchArgIoc_mul_I (t₀ : ℝ) (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((branchArgIoc t₀ z : ℂ) * Complex.I) = z := by
  have hexp : Complex.exp ((branchArgIoc t₀ z : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    rw [branchArgIoc, toIocMod, zsmul_eq_mul]; push_cast
    exact Complex.exp_eq_exp_iff_exists_int.2
      ⟨-toIocDiv Real.two_pi_pos t₀ (Complex.arg z), by push_cast; ring⟩
  rw [hexp, Complex.norm_mul_exp_arg_mul_I]

/-- Away from the branch point `Circle.exp t₀`, `branchArg` and `branchArgIoc` agree on `Circle`. -/
theorem branchArg_eq_branchArgIoc_of_ne (t₀ : ℝ) {z : Circle} (hz : z ≠ Circle.exp t₀) :
    branchArg t₀ (z : ℂ) = branchArgIoc t₀ (z : ℂ) := by
  rw [← circleExp_branchArg t₀ z, branchArg_circleExp_eq_toIcoMod,
    branchArgIoc_circleExp_eq_toIocMod]
  have hnot : ¬ t₀ ≡ branchArg t₀ (z : ℂ) [PMOD (2 * π)] := by
    rw [← Circle.exp_inj, circleExp_branchArg]; exact hz.symm
  exact (AddCommGroup.not_modEq_iff_toIcoMod_eq_toIocMod Real.two_pi_pos).1 hnot

/-- Measurability of the `[t₀, t₀ + 2π)` branch argument `branchArg t₀`. -/
theorem measurable_branchArg (t₀ : ℝ) : Measurable (branchArg t₀) := by
  refine Measurable.comp ?_ Complex.measurable_arg
  rw [funext (toIcoMod_eq_add_fract_mul Real.two_pi_pos t₀)]
  exact measurable_const.add
    ((measurable_fract.comp ((measurable_id.sub measurable_const).div_const (2 * π))).mul_const _)

/-- Measurability of the `(t₀, t₀ + 2π]` branch argument `branchArgIoc t₀`. -/
theorem measurable_branchArgIoc (t₀ : ℝ) : Measurable (branchArgIoc t₀) := by
  refine Measurable.comp ?_ Complex.measurable_arg
  rw [funext (toIocMod_eq_sub_fract_mul Real.two_pi_pos t₀)]
  exact measurable_const.sub
    ((measurable_fract.comp ((measurable_const.sub measurable_id).div_const (2 * π))).mul_const _)

/-- Fixed branch of the complex square root `z^{1/2} = |z|^{1/2} exp(i arg_{[t₀, t₀ + 2π)} z / 2)`
associated with a branch cut angle `t₀ : ℝ`. -/
def branchSqrt (t₀ : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt ‖z‖ : ℂ) * Complex.exp (Complex.I * (branchArg t₀ z : ℂ) / 2)

theorem branchSqrt_def (t₀ : ℝ) (z : ℂ) :
    branchSqrt t₀ z =
      (Real.sqrt ‖z‖ : ℂ) * Complex.exp (Complex.I * (branchArg t₀ z : ℂ) / 2) := rfl

@[simp, grind =]
theorem branchSqrt_zero (t₀ : ℝ) : branchSqrt t₀ 0 = 0 := by simp [branchSqrt]

@[simp, grind =]
theorem norm_branchSqrt (t₀ : ℝ) (z : ℂ) : ‖branchSqrt t₀ z‖ = Real.sqrt ‖z‖ := by
  rw [branchSqrt, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp : Complex.I * (branchArg t₀ z : ℂ) / 2 =
      ((branchArg t₀ z / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Unit norm of `branchSqrt t₀` on `Circle`. -/
theorem norm_branchSqrt_circle (t₀ : ℝ) (z : Circle) : ‖branchSqrt t₀ (z : ℂ)‖ = 1 := by simp

@[simp, grind =]
theorem branchSqrt_eq_zero_iff {t₀ : ℝ} {z : ℂ} : branchSqrt t₀ z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_branchSqrt, Real.sqrt_eq_zero (norm_nonneg z), norm_eq_zero]

/-- `branchSqrt t₀ z` is nonzero whenever `z ≠ 0`. -/
theorem branchSqrt_ne_zero {t₀ : ℝ} {z : ℂ} (hz : z ≠ 0) : branchSqrt t₀ z ≠ 0 :=
  branchSqrt_eq_zero_iff.not.2 hz

/-- `branchSqrt t₀` never vanishes on `Circle`. -/
theorem branchSqrt_circle_ne_zero (t₀ : ℝ) (z : Circle) : branchSqrt t₀ (z : ℂ) ≠ 0 :=
  branchSqrt_ne_zero (Circle.coe_ne_zero z)

/-- Squaring `branchSqrt t₀ z` recovers `z` for every `t₀ : ℝ` and `z : ℂ`. -/
@[simp, grind =]
theorem branchSqrt_sq (t₀ : ℝ) (z : ℂ) : branchSqrt t₀ z ^ 2 = z := by
  rw [branchSqrt, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z),
    ← Complex.exp_nat_mul]
  have hexp : (2 : ℕ) * (Complex.I * (branchArg t₀ z : ℂ) / 2) =
      (branchArg t₀ z : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, exp_branchArg_mul_I]

/-- Explicit value of `branchSqrt t₀` at `Circle.exp θ` for arbitrary `θ : ℝ`. -/
theorem branchSqrt_circleExp_eq_toIcoMod (t₀ θ : ℝ) :
    branchSqrt t₀ (Circle.exp θ : ℂ) =
      Complex.exp (Complex.I * ((toIcoMod Real.two_pi_pos t₀ θ : ℝ) : ℂ) / 2) := by
  rw [branchSqrt, Circle.norm_coe, Real.sqrt_one, Complex.ofReal_one, one_mul,
    branchArg_circleExp_eq_toIcoMod]

/-- On `θ ∈ [t₀, t₀ + 2π)`, `branchSqrt t₀ (Circle.exp θ)` equals `exp(i θ / 2)`. -/
theorem branchSqrt_circleExp {t₀ θ : ℝ} (hθ : θ ∈ Set.Ico t₀ (t₀ + 2 * π)) :
    branchSqrt t₀ (Circle.exp θ : ℂ) = Complex.exp (Complex.I * (θ : ℂ) / 2) := by
  rw [branchSqrt_circleExp_eq_toIcoMod, (toIcoMod_eq_self Real.two_pi_pos).2 hθ]

/-- Measurability of the square-root branch `branchSqrt t₀ : ℂ → ℂ`. -/
theorem measurable_branchSqrt (t₀ : ℝ) : Measurable (branchSqrt t₀) :=
  (Complex.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).mul
    (Complex.continuous_exp.measurable.comp
      (((measurable_const.mul
        (Complex.measurable_ofReal.comp (measurable_branchArg t₀))).div_const (2 : ℂ))))

/-- Half-integer power `z^{m/2} := (branchSqrt t₀ z) ^ m` (`m : ℤ`) with respect to the
`[t₀, t₀ + 2π)` square-root branch. -/
def halfPow (t₀ : ℝ) (z : ℂ) (m : ℤ) : ℂ := branchSqrt t₀ z ^ m

theorem halfPow_def (t₀ : ℝ) (z : ℂ) (m : ℤ) : halfPow t₀ z m = branchSqrt t₀ z ^ m := rfl

@[simp, grind =]
theorem halfPow_zero (t₀ : ℝ) (z : ℂ) : halfPow t₀ z 0 = 1 := zpow_zero _

@[simp, grind =]
theorem halfPow_one (t₀ : ℝ) (z : ℂ) : halfPow t₀ z 1 = branchSqrt t₀ z := zpow_one _

@[simp, grind =]
theorem halfPow_zero_left (t₀ : ℝ) {m : ℤ} (hm : m ≠ 0) : halfPow t₀ 0 m = 0 := by
  simp [halfPow, zero_zpow m hm]

/-- Even half-integer powers `halfPow t₀ z (2 * k)` coincide with integer powers `z ^ k`,
independently of the branch cut `t₀`. -/
@[simp, grind =]
theorem halfPow_two_mul (t₀ : ℝ) (z : ℂ) (k : ℤ) : halfPow t₀ z (2 * k) = z ^ k := by
  rw [halfPow, zpow_mul, zpow_two, ← sq, branchSqrt_sq]

/-- Natural-number half-integer power `halfPow t₀ z (m : ℤ) = branchSqrt t₀ z ^ m`. -/
theorem halfPow_natCast (t₀ : ℝ) (z : ℂ) (m : ℕ) : halfPow t₀ z (m : ℤ) = branchSqrt t₀ z ^ m :=
  zpow_natCast _ m

/-- Even natural-number half-integer powers coincide with `z ^ k`. -/
theorem halfPow_two_mul_natCast (t₀ : ℝ) (z : ℂ) (k : ℕ) : halfPow t₀ z (2 * (k : ℤ)) = z ^ k := by
  rw [halfPow_two_mul, zpow_natCast]

/-- Addition law `halfPow t₀ z (a + b) = halfPow t₀ z a * halfPow t₀ z b` for `z ≠ 0`. -/
theorem halfPow_add {t₀ : ℝ} {z : ℂ} (hz : z ≠ 0) (a b : ℤ) :
    halfPow t₀ z (a + b) = halfPow t₀ z a * halfPow t₀ z b :=
  zpow_add₀ (branchSqrt_ne_zero hz) a b

/-- Addition law for `halfPow` on `Circle`. -/
theorem halfPow_add_circle (t₀ : ℝ) (z : Circle) (a b : ℤ) :
    halfPow t₀ (z : ℂ) (a + b) = halfPow t₀ (z : ℂ) a * halfPow t₀ (z : ℂ) b :=
  halfPow_add (Circle.coe_ne_zero z) a b

@[simp, grind =]
theorem halfPow_neg (t₀ : ℝ) (z : ℂ) (m : ℤ) : halfPow t₀ z (-m) = (halfPow t₀ z m)⁻¹ :=
  zpow_neg _ m

/-- Subtraction law `halfPow t₀ z (a - b) = halfPow t₀ z a / halfPow t₀ z b` for `z ≠ 0`. -/
theorem halfPow_sub {t₀ : ℝ} {z : ℂ} (hz : z ≠ 0) (a b : ℤ) :
    halfPow t₀ z (a - b) = halfPow t₀ z a / halfPow t₀ z b :=
  zpow_sub₀ (branchSqrt_ne_zero hz) a b

@[simp, grind =]
theorem norm_halfPow (t₀ : ℝ) (z : ℂ) (m : ℤ) : ‖halfPow t₀ z m‖ = Real.sqrt ‖z‖ ^ m := by
  rw [halfPow, norm_zpow, norm_branchSqrt]

/-- Unit norm of `halfPow t₀ · m` on `Circle`. -/
theorem norm_halfPow_circle (t₀ : ℝ) (z : Circle) (m : ℤ) : ‖halfPow t₀ (z : ℂ) m‖ = 1 := by simp

/-- `halfPow t₀ z m` is nonzero whenever `z ≠ 0`. -/
theorem halfPow_ne_zero {t₀ : ℝ} {z : ℂ} (hz : z ≠ 0) (m : ℤ) : halfPow t₀ z m ≠ 0 :=
  zpow_ne_zero m (branchSqrt_ne_zero hz)

/-- On `Circle`, complex conjugation negates the half-integer exponent of `halfPow`. -/
theorem conj_halfPow_circle (t₀ : ℝ) (z : Circle) (m : ℤ) :
    starRingEnd ℂ (halfPow t₀ (z : ℂ) m) = halfPow t₀ (z : ℂ) (-m) := by
  have h1 : ‖halfPow t₀ (z : ℂ) m‖ = 1 := norm_halfPow_circle t₀ z m
  rw [halfPow_neg]; symm; apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj', h1]; norm_num

/-- Explicit value of `halfPow t₀` at `Circle.exp θ` for arbitrary `θ : ℝ`. -/
theorem halfPow_circleExp_eq_toIcoMod (t₀ θ : ℝ) (m : ℤ) :
    halfPow t₀ (Circle.exp θ : ℂ) m =
      Complex.exp ((m : ℂ) * (Complex.I * ((toIcoMod Real.two_pi_pos t₀ θ : ℝ) : ℂ) / 2)) := by
  rw [halfPow, branchSqrt_circleExp_eq_toIcoMod, ← Complex.exp_int_mul]

/-- On `θ ∈ [t₀, t₀ + 2π)`, `halfPow t₀ (Circle.exp θ) m` equals `exp(m * (i θ / 2))`. -/
theorem halfPow_circleExp {t₀ θ : ℝ} (hθ : θ ∈ Set.Ico t₀ (t₀ + 2 * π)) (m : ℤ) :
    halfPow t₀ (Circle.exp θ : ℂ) m = Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ) / 2)) := by
  rw [halfPow_circleExp_eq_toIcoMod, (toIcoMod_eq_self Real.two_pi_pos).2 hθ]

/-- Measurability of `z ↦ halfPow t₀ z m`. -/
theorem measurable_halfPow (t₀ : ℝ) (m : ℤ) : Measurable (fun z : ℂ ↦ halfPow t₀ z m) :=
  (measurable_branchSqrt t₀).pow_const m

private lemma continuous_circle_coe : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val

/-- Every half-integer power `z ↦ halfPow t₀ (z : ℂ) m` is integrable with respect to any finite
Borel measure on `Circle`. -/
theorem integrable_halfPow_circle (t₀ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℤ) :
    Integrable (fun z : Circle ↦ halfPow t₀ (z : ℂ) m) μ :=
  Integrable.of_bound
    (((measurable_halfPow t₀ m).comp continuous_circle_coe.measurable).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun z ↦ (norm_halfPow_circle t₀ z m).le)

/-- Half-integer power `z^{m/2}` defined using the upper-closed argument branch `(t₀, t₀ + 2π]`. -/
def halfPowIoc (t₀ : ℝ) (z : ℂ) (m : ℤ) : ℂ :=
  ((Real.sqrt ‖z‖ : ℂ) * Complex.exp (Complex.I * (branchArgIoc t₀ z : ℂ) / 2)) ^ m

theorem halfPowIoc_def (t₀ : ℝ) (z : ℂ) (m : ℤ) :
    halfPowIoc t₀ z m =
      ((Real.sqrt ‖z‖ : ℂ) * Complex.exp (Complex.I * (branchArgIoc t₀ z : ℂ) / 2)) ^ m := rfl

@[simp, grind =]
theorem halfPowIoc_zero (t₀ : ℝ) (z : ℂ) : halfPowIoc t₀ z 0 = 1 := zpow_zero _

@[simp, grind =]
theorem halfPowIoc_two_mul (t₀ : ℝ) (z : ℂ) (k : ℤ) : halfPowIoc t₀ z (2 * k) = z ^ k := by
  have hsq :
      ((Real.sqrt ‖z‖ : ℂ) * Complex.exp (Complex.I * (branchArgIoc t₀ z : ℂ) / 2)) ^ 2 = z := by
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z), ← Complex.exp_nat_mul]
    have hexp : (2 : ℕ) * (Complex.I * (branchArgIoc t₀ z : ℂ) / 2) =
        (branchArgIoc t₀ z : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, exp_branchArgIoc_mul_I]
  rw [halfPowIoc, zpow_mul, zpow_two, ← sq, hsq]

/-- On `θ ∈ (t₀, t₀ + 2π]`, `halfPowIoc t₀ (Circle.exp θ) m` equals `exp(m * (i θ / 2))`. -/
theorem halfPowIoc_circleExp {t₀ θ : ℝ} (hθ : θ ∈ Set.Ioc t₀ (t₀ + 2 * π)) (m : ℤ) :
    halfPowIoc t₀ (Circle.exp θ : ℂ) m = Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ) / 2)) := by
  rw [halfPowIoc, Circle.norm_coe, Real.sqrt_one, Complex.ofReal_one, one_mul,
    branchArgIoc_circleExp hθ, ← Complex.exp_int_mul]

@[simp, grind =]
theorem norm_halfPowIoc_circle (t₀ : ℝ) (z : Circle) (m : ℤ) :
    ‖halfPowIoc t₀ (z : ℂ) m‖ = 1 := by
  rw [halfPowIoc, norm_zpow, norm_mul, Circle.norm_coe, Real.sqrt_one, Complex.ofReal_one,
    norm_one, one_mul]
  have hexp : Complex.I * (branchArgIoc t₀ (z : ℂ) : ℂ) / 2 =
      ((branchArgIoc t₀ (z : ℂ) / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, one_zpow]

/-- Away from `Circle.exp t₀`, `halfPowIoc` agrees with `halfPow` on `Circle`. -/
theorem halfPowIoc_eq_halfPow_of_ne (t₀ : ℝ) {z : Circle} (hz : z ≠ Circle.exp t₀) (m : ℤ) :
    halfPowIoc t₀ (z : ℂ) m = halfPow t₀ (z : ℂ) m := by
  rw [halfPowIoc, halfPow, branchSqrt, branchArg_eq_branchArgIoc_of_ne t₀ hz]

/-- Measurability of `z ↦ halfPowIoc t₀ z m`. -/
theorem measurable_halfPowIoc (t₀ : ℝ) (m : ℤ) : Measurable (fun z : ℂ ↦ halfPowIoc t₀ z m) :=
  ((Complex.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).mul
    (Complex.continuous_exp.measurable.comp
      (((measurable_const.mul
        (Complex.measurable_ofReal.comp (measurable_branchArgIoc t₀))).div_const
          (2 : ℂ))))).pow_const m

/-- Every `halfPowIoc` monomial is integrable with respect to any finite Borel measure on
`Circle`. -/
theorem integrable_halfPowIoc_circle (t₀ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℤ) :
    Integrable (fun z : Circle ↦ halfPowIoc t₀ (z : ℂ) m) μ :=
  Integrable.of_bound
    (((measurable_halfPowIoc t₀ m).comp continuous_circle_coe.measurable).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun z ↦ (norm_halfPowIoc_circle t₀ z m).le)

/-! ### Section 4: Conjugate-Reciprocal Reversal Operator `f^\sharp` -/

/-- Conjugate-reciprocal reversal `f^\sharp(z) = conj(f(1 / conj(z)))` on complex functions. -/
def sharp (f : ℂ → ℂ) (z : ℂ) : ℂ := starRingEnd ℂ (f (starRingEnd ℂ z)⁻¹)

theorem sharp_def (f : ℂ → ℂ) : sharp f = fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z)⁻¹) := rfl

@[simp, grind =]
theorem sharp_apply (f : ℂ → ℂ) (z : ℂ) : sharp f z = starRingEnd ℂ (f (starRingEnd ℂ z)⁻¹) := rfl

@[simp, grind =]
theorem sharp_sharp (f : ℂ → ℂ) : sharp (sharp f) = f := by funext z; simp [sharp]

/-- The reversal operator `sharp` is an involution on `ℂ → ℂ`. -/
theorem sharp_involutive : Function.Involutive sharp := sharp_sharp

/-- On the unit circle `|z| = 1`, `1 / conj(z) = z`, so `sharp f z = conj(f(z))`. -/
theorem sharp_circle (f : ℂ → ℂ) (z : Circle) :
    sharp f (z : ℂ) = starRingEnd ℂ (f (z : ℂ)) := by
  have hinv : (starRingEnd ℂ (z : ℂ))⁻¹ = (z : ℂ) := by
    apply inv_eq_of_mul_eq_one_right; rw [mul_comm, Complex.mul_conj', Circle.norm_coe]; norm_num
  rw [sharp_apply, hinv]

@[simp, grind =]
theorem sharp_zero : sharp (0 : ℂ → ℂ) = 0 := by funext z; simp [sharp]

@[simp, grind =]
theorem sharp_one : sharp (1 : ℂ → ℂ) = 1 := by funext z; simp [sharp]

/-- Additivity of `sharp`. -/
theorem sharp_add (f g : ℂ → ℂ) : sharp (f + g) = sharp f + sharp g := by funext z; simp [sharp]

/-- Subtraction preservation of `sharp`. -/
theorem sharp_sub (f g : ℂ → ℂ) : sharp (f - g) = sharp f - sharp g := by funext z; simp [sharp]

/-- Negation preservation of `sharp`. -/
theorem sharp_neg (f : ℂ → ℂ) : sharp (-f) = -sharp f := by funext z; simp [sharp]

/-- Multiplicativity of `sharp`. -/
theorem sharp_mul (f g : ℂ → ℂ) : sharp (f * g) = sharp f * sharp g := by funext z; simp [sharp]

/-- Conjugate-linearity of `sharp` under scalar multiplication. -/
theorem sharp_const_mul (c : ℂ) (f : ℂ → ℂ) :
    sharp (fun z ↦ c * f z) = fun z ↦ starRingEnd ℂ c * sharp f z := by funext z; simp [sharp]

/-- `sharp` commutes with finite sums. -/
theorem sharp_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ) :
    sharp (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, sharp (f i) z := by simp [sharp]

/-- Reversal of an integer monomial `w ↦ w ^ k` negates the exponent. -/
theorem sharp_zpow (k : ℤ) (z : ℂ) : sharp (fun w ↦ w ^ k) z = z ^ (-k) := by
  simp [sharp, ← map_inv₀, ← map_zpow₀, zpow_neg]

private lemma inv_conj_eq_norm_sq_inv_mul (z : ℂ) :
    (starRingEnd ℂ z)⁻¹ = (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hnorm : (‖z‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
    apply inv_eq_of_mul_eq_one_right
    calc
      starRingEnd ℂ z * ((((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * z)
          = (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (z * starRingEnd ℂ z) := by ring
      _ = (‖z‖ ^ 2 : ℂ)⁻¹ * (‖z‖ ^ 2 : ℂ) := by rw [Complex.mul_conj']; push_cast; rfl
      _ = 1 := inv_mul_cancel₀ hnorm

/-- `(conj z)⁻¹` lies on the same ray from the origin as `z`, so `branchArg t₀` is preserved. -/
theorem branchArg_inv_conj (t₀ : ℝ) (z : ℂ) :
    branchArg t₀ (starRingEnd ℂ z)⁻¹ = branchArg t₀ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [inv_conj_eq_norm_sq_inv_mul,
      branchArg_real_mul t₀ z (inv_pos.2 (pow_pos (norm_pos_iff.2 hz) 2))]

/-- Reversal of the `[t₀, t₀ + 2π)` square-root branch equals its pointwise reciprocal everywhere
on `ℂ` (including `0` via `0⁻¹ = 0`), unconditionally in `t₀ : ℝ`. -/
theorem sharp_branchSqrt (t₀ : ℝ) (z : ℂ) :
    sharp (branchSqrt t₀) z = (branchSqrt t₀ z)⁻¹ := by
  rw [sharp_apply, branchSqrt, branchSqrt, branchArg_inv_conj, norm_inv, Complex.norm_conj,
    Real.sqrt_inv, Complex.ofReal_inv, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
    mul_inv]
  congr 1; rw [← Complex.exp_neg]; congr 1
  have hexp : Complex.I * (branchArg t₀ z : ℂ) / 2 =
      ((branchArg t₀ z / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Reversal of any half-integer power `w ↦ halfPow t₀ w m` negates the exponent everywhere on `ℂ`,
unconditionally in `t₀ : ℝ` and `m : ℤ`. -/
theorem sharp_halfPow (t₀ : ℝ) (m : ℤ) (z : ℂ) :
    sharp (fun w ↦ halfPow t₀ w m) z = halfPow t₀ z (-m) := by
  have h : sharp (fun w ↦ halfPow t₀ w m) z = (sharp (branchSqrt t₀) z) ^ m := by
    simp [sharp, halfPow, ← map_zpow₀]
  rw [h, sharp_branchSqrt, inv_zpow, ← zpow_neg, halfPow]

/-! ### Section 5: Half-Integer Monomial Spans and Linear Independence -/

/-- Evaluation `∑ s : Fin d, c s * halfPow t₀ z (start + 2 * s)` of a linear combination of `d`
consecutive integer-spaced half-powers starting at `z^{start / 2}`. -/
def halfSpanEval (t₀ : ℝ) (start : ℤ) {d : ℕ} (c : Fin d → ℂ) (z : ℂ) : ℂ :=
  ∑ s : Fin d, c s * halfPow t₀ z (start + 2 * (s : ℤ))

theorem halfSpanEval_def (t₀ : ℝ) (start : ℤ) {d : ℕ} (c : Fin d → ℂ) (z : ℂ) :
    halfSpanEval t₀ start c z = ∑ s : Fin d, c s * halfPow t₀ z (start + 2 * (s : ℤ)) := rfl

@[simp, grind =]
theorem halfSpanEval_zero_len (t₀ : ℝ) (start : ℤ) (c : Fin 0 → ℂ) (z : ℂ) :
    halfSpanEval t₀ start c z = 0 := by simp [halfSpanEval]

@[simp, grind =]
theorem halfSpanEval_zero_coeff (t₀ : ℝ) (start : ℤ) {d : ℕ} (z : ℂ) :
    halfSpanEval t₀ start (0 : Fin d → ℂ) z = 0 := by simp [halfSpanEval]

/-- Additivity of `halfSpanEval` in the coefficient vector. -/
theorem halfSpanEval_add (t₀ : ℝ) (start : ℤ) {d : ℕ} (c₁ c₂ : Fin d → ℂ) (z : ℂ) :
    halfSpanEval t₀ start (c₁ + c₂) z =
      halfSpanEval t₀ start c₁ z + halfSpanEval t₀ start c₂ z := by
  simp [halfSpanEval, add_mul, Finset.sum_add_distrib]

/-- Subtraction preservation of `halfSpanEval` in the coefficient vector. -/
theorem halfSpanEval_sub (t₀ : ℝ) (start : ℤ) {d : ℕ} (c₁ c₂ : Fin d → ℂ) (z : ℂ) :
    halfSpanEval t₀ start (c₁ - c₂) z =
      halfSpanEval t₀ start c₁ z - halfSpanEval t₀ start c₂ z := by
  simp [halfSpanEval, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `halfSpanEval` in the coefficient vector. -/
theorem halfSpanEval_smul (t₀ : ℝ) (start : ℤ) {d : ℕ} (a : ℂ) (c : Fin d → ℂ) (z : ℂ) :
    halfSpanEval t₀ start (a • c) z = a * halfSpanEval t₀ start c z := by
  simp [halfSpanEval, mul_assoc, Finset.mul_sum]

/-- Factoring `z^{start / 2}` out of `halfSpanEval` yields polynomial evaluation on `ℂ \ {0}`. -/
theorem halfSpanEval_eq_halfPow_mul_polyEval (t₀ : ℝ) (start : ℤ) {d : ℕ} (c : Fin d → ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    halfSpanEval t₀ start c z =
      halfPow t₀ z start *
        (∑ s : Fin d, Polynomial.C (c s) * Polynomial.X ^ (s : ℕ)).eval z := by
  rw [halfSpanEval, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [halfPow_add hz, halfPow_two_mul_natCast, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]; ring

/-- Every `halfSpanEval` function is integrable on `Circle` with respect to any finite measure. -/
theorem integrable_halfSpanEval_circle (t₀ : ℝ) (start : ℤ) {d : ℕ} (c : Fin d → ℂ)
    (μ : Measure Circle) [IsFiniteMeasure μ] :
    Integrable (fun z : Circle ↦ halfSpanEval t₀ start c (z : ℂ)) μ :=
  integrable_finsetSum _ fun s _ ↦ (integrable_halfPow_circle t₀ μ _).const_mul (c s)

/-- Reversing `halfSpanEval t₀ start c` gives a `halfSpanEval` starting at
`-start - 2 * (d - 1)` with conjugate-reversed coefficients. -/
theorem sharp_halfSpanEval (t₀ : ℝ) (start : ℤ) {d : ℕ} (c : Fin d → ℂ) (z : ℂ) :
    sharp (halfSpanEval t₀ start c) z =
      halfSpanEval t₀ (-start - 2 * ((d : ℤ) - 1))
        (fun s : Fin d ↦ starRingEnd ℂ (c (Fin.rev s))) z := by
  change sharp (fun w ↦ ∑ s : Fin d, c s * halfPow t₀ w (start + 2 * (s : ℤ))) z = _
  rw [sharp_sum]; simp_rw [sharp_const_mul, sharp_halfPow]
  rw [← Equiv.sum_comp Fin.revPerm, halfSpanEval_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrev : (s.rev : ℕ) = d - ((s : ℕ) + 1) := Fin.val_rev s
  congr 2
  change -(start + 2 * ((s.rev : ℕ) : ℤ)) = -start - 2 * ((d : ℤ) - 1) + 2 * ((s : ℕ) : ℤ)
  rw [hrev, Nat.cast_sub s.isLt]; push_cast; ring

/-- Linear independence of `halfPow t₀ · (start + 2 * s)` (`s : Fin d`) on any infinite subset of
`ℂ \ {0}`. -/
theorem halfSpanEval_eq_zero_of_infinite {t₀ : ℝ} {start : ℤ} {d : ℕ} {c : Fin d → ℂ}
    {S : Set ℂ} (hS : S.Infinite) (hS0 : (0 : ℂ) ∉ S)
    (hvanish : ∀ z ∈ S, halfSpanEval t₀ start c z = 0) : c = 0 := by
  let P : ℂ[X] := ∑ s : Fin d, Polynomial.C (c s) * Polynomial.X ^ (s : ℕ)
  have hP0 : P = 0 := by
    by_contra hPne
    refine hS (P.roots.toFinset.finite_toSet.subset fun z hzS ↦ ?_)
    have hz0 : z ≠ 0 := fun h ↦ hS0 (h ▸ hzS)
    have heval := hvanish z hzS
    rw [halfSpanEval_eq_halfPow_mul_polyEval t₀ start c hz0, mul_eq_zero] at heval
    exact Multiset.mem_toFinset.2
      ((Polynomial.mem_roots hPne).2 (heval.resolve_left (halfPow_ne_zero hz0 start)))
  funext s
  have hcoeff := congrArg (fun q : ℂ[X] ↦ q.coeff (s : ℕ)) hP0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
  have hsum : (∑ x : Fin d, (Polynomial.C (c x) * Polynomial.X ^ (x : ℕ)).coeff (s : ℕ)) = c s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro x _ hxs
      have hval : (x : ℕ) ≠ (s : ℕ) := fun h ↦ hxs (Fin.ext h)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval.symm]
    · exact fun hs ↦ (hs (Finset.mem_univ s)).elim
  exact hsum.symm.trans hcoeff

private lemma infinite_range_circle_coe : (Set.range ((↑) : Circle → ℂ)).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ (Circle.exp (1 / ((n : ℝ) + 1)) : ℂ)) := by
    intro a b hab
    have hmem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hinjIcc : Set.InjOn Circle.exp (Set.Icc (0 : ℝ) 1) :=
      Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three])
    have heq := hinjIcc (hmem a) (hmem b) (Subtype.ext hab)
    have hinv : (((a : ℝ) + 1)⁻¹ : ℝ) = (((b : ℝ) + 1)⁻¹ : ℝ) := by simpa only [one_div] using heq
    exact Nat.cast_injective (add_right_cancel (inv_inj.1 hinv))
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨n, rfl⟩; exact ⟨Circle.exp (1 / ((n : ℝ) + 1)), rfl⟩)

@[simp]
theorem halfSpanEval_eq_zero_on_circle_iff (t₀ : ℝ) (start : ℤ) {d : ℕ} (c : Fin d → ℂ) :
    (∀ z : Circle, halfSpanEval t₀ start c (z : ℂ) = 0) ↔ c = 0 := by
  refine ⟨fun h ↦ halfSpanEval_eq_zero_of_infinite (t₀ := t₀) (start := start)
    infinite_range_circle_coe ?_ ?_, fun hc z ↦ by simp [hc]⟩
  · rintro ⟨z, hz⟩; exact Circle.coe_ne_zero z hz
  · rintro _ ⟨z, rfl⟩; exact h z

/-- Injectivity of `c ↦ halfSpanEval t₀ start c`. -/
theorem halfSpanEval_injective (t₀ : ℝ) (start : ℤ) (d : ℕ) :
    Function.Injective (halfSpanEval t₀ start (d := d)) := fun c₁ c₂ h ↦
  sub_eq_zero.1 ((halfSpanEval_eq_zero_on_circle_iff t₀ start (c₁ - c₂)).1 fun z ↦ by
    rw [halfSpanEval_sub, congrFun h (z : ℂ), sub_self])

/-! ### Section 6: Type II `φ` / `φ^\sharp` and Type I `ξ` / `ξ^\sharp` Orthogonality -/

/-- Monic Type II Laurent half-power ansatz `z^{N/2} + ∑ s : Fin N, c s * z^{(-N + 2 * s)/2}`. -/
def monicPhiAnsatz (t₀ : ℝ) (N : ℕ) (c : Fin N → ℂ) (z : ℂ) : ℂ :=
  halfPow t₀ z (N : ℤ) + halfSpanEval t₀ (-(N : ℤ)) c z

theorem monicPhiAnsatz_def (t₀ : ℝ) (N : ℕ) (c : Fin N → ℂ) (z : ℂ) :
    monicPhiAnsatz t₀ N c z = halfPow t₀ z (N : ℤ) + halfSpanEval t₀ (-(N : ℤ)) c z := rfl

@[simp, grind =]
theorem monicPhiAnsatz_zero (t₀ : ℝ) (c : Fin 0 → ℂ) :
    monicPhiAnsatz t₀ 0 c = fun _ ↦ 1 := by funext z; simp [monicPhiAnsatz]

/-- Two `monicPhiAnsatz` functions agree on `Circle` if and only if their coefficients agree. -/
theorem monicPhiAnsatz_eq_on_circle_iff (t₀ : ℝ) (N : ℕ) (c₁ c₂ : Fin N → ℂ) :
    (∀ z : Circle, monicPhiAnsatz t₀ N c₁ (z : ℂ) = monicPhiAnsatz t₀ N c₂ (z : ℂ)) ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ sub_eq_zero.1 ((halfSpanEval_eq_zero_on_circle_iff t₀ (-(N : ℤ)) (c₁ - c₂)).1
    fun z ↦ ?_), fun h _ ↦ by rw [h]⟩
  have hz := h z; simp only [monicPhiAnsatz, add_right_inj] at hz
  rw [halfSpanEval_sub, hz, sub_self]

/-- Injectivity of `monicPhiAnsatz t₀ N` in the coefficient vector `c : Fin N → ℂ`. -/
theorem monicPhiAnsatz_injective (t₀ : ℝ) (N : ℕ) :
    Function.Injective (monicPhiAnsatz t₀ N) := fun c₁ c₂ h ↦
  (monicPhiAnsatz_eq_on_circle_iff t₀ N c₁ c₂).1 fun z ↦ congrFun h (z : ℂ)

/-- Reversed Type II Laurent half-power ansatz
`z^{-N/2} + ∑ s : Fin N, c s * z^{(-N + 2 + 2 * s)/2}` with unit trailing `z^{-N/2}` coefficient. -/
def monicPhiSharpAnsatz (t₀ : ℝ) (N : ℕ) (c : Fin N → ℂ) (z : ℂ) : ℂ :=
  halfPow t₀ z (-(N : ℤ)) + halfSpanEval t₀ (-(N : ℤ) + 2) c z

theorem monicPhiSharpAnsatz_def (t₀ : ℝ) (N : ℕ) (c : Fin N → ℂ) (z : ℂ) :
    monicPhiSharpAnsatz t₀ N c z =
      halfPow t₀ z (-(N : ℤ)) + halfSpanEval t₀ (-(N : ℤ) + 2) c z := rfl

@[simp, grind =]
theorem monicPhiSharpAnsatz_zero (t₀ : ℝ) (c : Fin 0 → ℂ) :
    monicPhiSharpAnsatz t₀ 0 c = fun _ ↦ 1 := by funext z; simp [monicPhiSharpAnsatz]

/-- Injectivity of `monicPhiSharpAnsatz t₀ N` in the coefficient vector `c : Fin N → ℂ`. -/
theorem monicPhiSharpAnsatz_injective (t₀ : ℝ) (N : ℕ) :
    Function.Injective (monicPhiSharpAnsatz t₀ N) := fun c₁ c₂ h ↦
  sub_eq_zero.1 ((halfSpanEval_eq_zero_on_circle_iff t₀ (-(N : ℤ) + 2) (c₁ - c₂)).1 fun z ↦ by
    have hz := congrFun h (z : ℂ); simp only [monicPhiSharpAnsatz, add_right_inj] at hz
    rw [halfSpanEval_sub, hz, sub_self])

/-- Reversal `sharp` maps `monicPhiAnsatz t₀ N c` bijectively to `monicPhiSharpAnsatz t₀ N` with
conjugate-reversed coefficients `s ↦ conj (c (Fin.rev s))`. -/
@[simp, grind =]
theorem sharp_monicPhiAnsatz (t₀ : ℝ) (N : ℕ) (c : Fin N → ℂ) :
    sharp (monicPhiAnsatz t₀ N c) =
      monicPhiSharpAnsatz t₀ N (fun s ↦ starRingEnd ℂ (c (Fin.rev s))) := by
  funext z
  have hstart : -(-(N : ℤ)) - 2 * ((N : ℤ) - 1) = -(N : ℤ) + 2 := by ring
  have hadd : monicPhiAnsatz t₀ N c =
      (fun w ↦ halfPow t₀ w (N : ℤ)) + halfSpanEval t₀ (-(N : ℤ)) c := rfl
  rw [hadd, sharp_add]
  change sharp (fun w ↦ halfPow t₀ w (N : ℤ)) z + sharp (halfSpanEval t₀ (-(N : ℤ)) c) z = _
  rw [sharp_halfPow, sharp_halfSpanEval, hstart, monicPhiSharpAnsatz]

@[simp, grind =]
theorem sharp_monicPhiSharpAnsatz (t₀ : ℝ) (N : ℕ) (c : Fin N → ℂ) :
    sharp (monicPhiSharpAnsatz t₀ N c) =
      monicPhiAnsatz t₀ N (fun s ↦ starRingEnd ℂ (c (Fin.rev s))) := by
  apply sharp_involutive.injective; rw [sharp_sharp, sharp_monicPhiAnsatz]; congr 1; funext s; simp

/-- A function `φ : ℂ → ℂ` is a monic Type II Laurent multiple orthogonal function (`φ_n`) for
branch cut `t₀`, measure system `μ : Fin r → Measure Circle`, and multi-index `n : Fin r → ℕ` if
`φ` has the monic half-power expansion `monicPhiAnsatz t₀ |n| c` and satisfies
`∫ φ(z) z^{-k} dμ_j(z) = 0` for `k = (-n_j + 2 * s)/2` (`s : Fin (n j)`), i.e., `-k = (n_j - 2s)/2`.
-/
def IsMonicPhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (φ : ℂ → ℂ) : Prop :=
  (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
    ∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0

theorem isMonicPhi_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (φ : ℂ → ℂ) :
    IsMonicPhi t₀ μ n φ ↔
      (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
        ∀ (j : Fin r) (s : Fin (n j)),
          ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isMonicPhi_zero_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (φ : ℂ → ℂ) :
    IsMonicPhi t₀ μ 0 φ ↔ φ = fun _ ↦ 1 := by
  refine ⟨fun ⟨⟨c, hc⟩, _⟩ ↦ ?_, ?_⟩
  · rw [hc]; funext z; rw [monicPhiAnsatz_def]
    have hpow : halfPow t₀ z (multiIndexNorm (0 : Fin r → ℕ) : ℤ) = 1 := by
      rw [multiIndexNorm_zero, Int.ofNat_zero, halfPow_zero]
    have hsum : halfSpanEval t₀ (-(multiIndexNorm (0 : Fin r → ℕ) : ℤ)) c z = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Fin.elim0 (Fin.cast multiIndexNorm_zero s)
    rw [hpow, hsum, add_zero]
  · rintro rfl
    refine ⟨⟨0, ?_⟩, fun _ s ↦ Fin.elim0 s⟩
    funext z; rw [monicPhiAnsatz_def, halfSpanEval_zero_coeff, add_zero, multiIndexNorm_zero,
      Int.ofNat_zero, halfPow_zero]

/-- A multi-index `n : Fin r → ℕ` is `φ`-normal with respect to branch cut `t₀` and measure system
`μ : Fin r → Measure Circle` if there exists a unique monic Type II function `φ : ℂ → ℂ` satisfying
`IsMonicPhi t₀ μ n φ`. -/
def IsPhiNormal (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) : Prop :=
  ∃! φ : ℂ → ℂ, IsMonicPhi t₀ μ n φ

theorem isPhiNormal_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    IsPhiNormal t₀ μ n ↔ ∃! φ : ℂ → ℂ, IsMonicPhi t₀ μ n φ := Iff.rfl

/-- The zero multi-index `0` is `φ`-normal for every system of measures on `Circle` and every
branch cut `t₀ : ℝ`, with unique solution `φ_0 = 1`. -/
theorem isPhiNormal_zero (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) :
    IsPhiNormal t₀ μ (0 : Fin r → ℕ) :=
  ⟨fun _ ↦ 1, (isMonicPhi_zero_iff t₀ μ _).2 rfl, fun φ hφ ↦ (isMonicPhi_zero_iff t₀ μ φ).1 hφ⟩

/-- Reversed Type II Laurent multiple orthogonality (`φ_n^\sharp`): `ψ` has the form
`monicPhiSharpAnsatz t₀ |n| c` and satisfies `∫ ψ(z) z^{-k} dμ_j(z) = 0` for
`k = -n_j/2 + 1, …, n_j/2` (so `-k = (n_j - 2 - 2 * s)/2` for `s : Fin (n j)`). -/
def IsMonicPhiSharp (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (ψ : ℂ → ℂ) : Prop :=
  (∃ c : Fin (multiIndexNorm n) → ℂ, ψ = monicPhiSharpAnsatz t₀ (multiIndexNorm n) c) ∧
    ∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle, ψ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 - 2 * (s : ℤ)) ∂(μ j) = 0

theorem isMonicPhiSharp_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (ψ : ℂ → ℂ) :
    IsMonicPhiSharp t₀ μ n ψ ↔
      (∃ c : Fin (multiIndexNorm n) → ℂ, ψ = monicPhiSharpAnsatz t₀ (multiIndexNorm n) c) ∧
        ∀ (j : Fin r) (s : Fin (n j)),
          ∫ z : Circle, ψ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 - 2 * (s : ℤ)) ∂(μ j) = 0 :=
  Iff.rfl

private lemma fin_rev_half_exp {m : ℕ} (s : Fin m) :
    -((m : ℤ) - 2 - 2 * ((s.rev : Fin m) : ℤ)) = (m : ℤ) - 2 * (s : ℤ) := by
  have hrev : (s.rev : ℕ) = m - ((s : ℕ) + 1) := Fin.val_rev s
  change -((m : ℤ) - 2 - 2 * ((s.rev : ℕ) : ℤ)) = (m : ℤ) - 2 * ((s : ℕ) : ℤ)
  rw [hrev, Nat.cast_sub s.isLt]; push_cast; ring

/-- Reversal `sharp` exchanges `IsMonicPhi` and `IsMonicPhiSharp`. -/
theorem isMonicPhiSharp_sharp_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) :
    IsMonicPhiSharp t₀ μ n (sharp φ) ↔ IsMonicPhi t₀ μ n φ := by
  constructor
  · rintro ⟨⟨c, hc⟩, horth⟩
    refine ⟨⟨fun s ↦ starRingEnd ℂ (c (Fin.rev s)), ?_⟩, fun j s ↦ ?_⟩
    · rw [← sharp_sharp φ, hc, sharp_monicPhiSharpAnsatz]
    · have h0 := congrArg (starRingEnd ℂ) (horth j s.rev)
      rw [map_zero, ← integral_conj] at h0; refine Eq.trans ?_ h0; congr with z
      rw [map_mul, sharp_circle, RingHomCompTriple.comp_apply, RingHom.id_apply,
        conj_halfPow_circle, fin_rev_half_exp]
  · rintro ⟨⟨c, rfl⟩, horth⟩
    refine ⟨⟨fun s ↦ starRingEnd ℂ (c (Fin.rev s)), sharp_monicPhiAnsatz t₀ _ c⟩, fun j s ↦ ?_⟩
    have hs' : -((n j : ℤ) - 2 * ((s.rev : Fin (n j)) : ℤ)) = (n j : ℤ) - 2 - 2 * (s : ℤ) := by
      have h := fin_rev_half_exp s.rev; rw [Fin.rev_rev] at h; linarith
    have h0 := congrArg (starRingEnd ℂ) (horth j s.rev)
    rw [map_zero, ← integral_conj] at h0; refine Eq.trans ?_ h0; congr with z
    rw [sharp_circle, map_mul, conj_halfPow_circle, hs']

/-- Type I Laurent multiple orthogonal function vector `ξ = (ξ_1, …, ξ_r)`:
each `ξ j` lies in `\mathrm{span}\{z^{(-n_j + 2 * s)/2} : s : Fin (n j)\}`,
`∑_j ∫ ξ_j(z) z^{-k} dμ_j(z) = 0` for `k = -|n|/2 + l` (`1 ≤ l` and `l + 1 ≤ |n|`), and
`∑_j ∫ ξ_j(z) z^{|n|/2} dμ_j(z) = 1` (corresponding to `k = -|n|/2`). -/
def IsTypeIVector (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (ξ : Fin r → ℂ → ℂ) : Prop :=
  (∀ j : Fin r, ∃ c : Fin (n j) → ℂ, ξ j = halfSpanEval t₀ (-(n j : ℤ)) c) ∧
    (∀ l : ℕ, 1 ≤ l → l + 1 ≤ multiIndexNorm n →
      ∑ j : Fin r, ∫ z : Circle,
        ξ j (z : ℂ) * halfPow t₀ (z : ℂ) ((multiIndexNorm n : ℤ) - 2 * (l : ℤ)) ∂(μ j) = 0) ∧
    (∑ j : Fin r, ∫ z : Circle,
      ξ j (z : ℂ) * halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) ∂(μ j) = 1)

theorem isTypeIVector_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (ξ : Fin r → ℂ → ℂ) :
    IsTypeIVector t₀ μ n ξ ↔
      (∀ j : Fin r, ∃ c : Fin (n j) → ℂ, ξ j = halfSpanEval t₀ (-(n j : ℤ)) c) ∧
        (∀ l : ℕ, 1 ≤ l → l + 1 ≤ multiIndexNorm n →
          ∑ j : Fin r, ∫ z : Circle,
            ξ j (z : ℂ) * halfPow t₀ (z : ℂ) ((multiIndexNorm n : ℤ) - 2 * (l : ℤ)) ∂(μ j) = 0) ∧
        (∑ j : Fin r, ∫ z : Circle,
          ξ j (z : ℂ) * halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) ∂(μ j) = 1) := Iff.rfl

/-- At `n = 0`, no vector `ξ` satisfies the literal Type I normalization `= 1`, since every
component span `Fin 0 → ℂ` is zero. -/
theorem not_isTypeIVector_zero (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (ξ : Fin r → ℂ → ℂ) : ¬ IsTypeIVector t₀ μ 0 ξ := by
  rintro ⟨hspan, _, hnorm⟩
  have hzero : ∀ j : Fin r, ξ j = 0 := fun j ↦ by
    obtain ⟨c, hc⟩ := hspan j; funext z; rw [hc]; exact halfSpanEval_zero_len t₀ 0 c z
  simp [hzero] at hnorm

/-- Reversed Type I Laurent multiple orthogonal function vector `ξ^\sharp = (ξ^\sharp_1, …,
ξ^\sharp_r)`: each `ξ^\sharp j` lies in `\mathrm{span}\{z^{(-n_j + 2 + 2 * s)/2} : s : Fin (n j)\}`,
`∑_j ∫ ξ^\sharp_j(z) z^{-k} dμ_j(z) = 0` for `k = -|n|/2 + l` (`1 ≤ l` and `l + 1 ≤ |n|`), and
`∑_j ∫ ξ^\sharp_j(z) z^{-|n|/2} dμ_j(z) = 1` (corresponding to `k = |n|/2`). -/
def IsTypeISharpVector (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (ξs : Fin r → ℂ → ℂ) : Prop :=
  (∀ j : Fin r, ∃ c : Fin (n j) → ℂ, ξs j = halfSpanEval t₀ (-(n j : ℤ) + 2) c) ∧
    (∀ l : ℕ, 1 ≤ l → l + 1 ≤ multiIndexNorm n →
      ∑ j : Fin r, ∫ z : Circle,
        ξs j (z : ℂ) * halfPow t₀ (z : ℂ) ((multiIndexNorm n : ℤ) - 2 * (l : ℤ)) ∂(μ j) = 0) ∧
    (∑ j : Fin r, ∫ z : Circle,
      ξs j (z : ℂ) * halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ)) ∂(μ j) = 1)

theorem isTypeISharpVector_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (ξs : Fin r → ℂ → ℂ) :
    IsTypeISharpVector t₀ μ n ξs ↔
      (∀ j : Fin r, ∃ c : Fin (n j) → ℂ, ξs j = halfSpanEval t₀ (-(n j : ℤ) + 2) c) ∧
        (∀ l : ℕ, 1 ≤ l → l + 1 ≤ multiIndexNorm n →
          ∑ j : Fin r, ∫ z : Circle,
            ξs j (z : ℂ) *
              halfPow t₀ (z : ℂ) ((multiIndexNorm n : ℤ) - 2 * (l : ℤ)) ∂(μ j) = 0) ∧
        (∑ j : Fin r, ∫ z : Circle,
          ξs j (z : ℂ) * halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ)) ∂(μ j) = 1) := Iff.rfl

/-- At `n = 0`, no vector `ξ^\sharp` satisfies the literal reversed Type I normalization `= 1`. -/
theorem not_isTypeISharpVector_zero (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (ξs : Fin r → ℂ → ℂ) : ¬ IsTypeISharpVector t₀ μ 0 ξs := by
  rintro ⟨hspan, _, hnorm⟩
  have hzero : ∀ j : Fin r, ξs j = 0 := fun j ↦ by
    obtain ⟨c, hc⟩ := hspan j; funext z; rw [hc]; exact halfSpanEval_zero_len t₀ 2 c z
  simp [hzero] at hnorm

/-- Componentwise reversal `j ↦ sharp (ξ j)` exchanges `IsTypeIVector` and `IsTypeISharpVector`. -/
theorem isTypeISharpVector_sharp_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (ξ : Fin r → ℂ → ℂ) :
    IsTypeISharpVector t₀ μ n (fun j ↦ sharp (ξ j)) ↔ IsTypeIVector t₀ μ n ξ := by
  constructor
  · rintro ⟨hspan, horth, hnorm⟩
    refine ⟨fun j ↦ ?_, fun l hl1 hl2 ↦ ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hspan j; dsimp only at hc
      refine ⟨fun s ↦ starRingEnd ℂ (c (Fin.rev s)), ?_⟩; funext z
      have hstart : -(-(n j : ℤ) + 2) - 2 * ((n j : ℤ) - 1) = -(n j : ℤ) := by ring
      rw [← sharp_sharp (ξ j), hc, sharp_halfSpanEval, hstart]
    · let l' : ℕ := multiIndexNorm n - l
      have hexp : -((multiIndexNorm n : ℤ) - 2 * (l' : ℤ)) =
          (multiIndexNorm n : ℤ) - 2 * (l : ℤ) := by
        change -((multiIndexNorm n : ℤ) - 2 * ((multiIndexNorm n - l : ℕ) : ℤ)) = _
        rw [Nat.cast_sub (by omega)]; ring
      have h0 := congrArg (starRingEnd ℂ) (horth l' (by omega) (by omega))
      rw [map_zero, map_sum] at h0; refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h0
      rw [← integral_conj]; congr with z; dsimp only
      rw [map_mul, sharp_circle, RingHomCompTriple.comp_apply, RingHom.id_apply,
        conj_halfPow_circle, hexp]
    · have h1 := congrArg (starRingEnd ℂ) hnorm
      rw [map_one, map_sum] at h1; refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1
      rw [← integral_conj]; congr with z; dsimp only
      rw [map_mul, sharp_circle, RingHomCompTriple.comp_apply, RingHom.id_apply,
        conj_halfPow_circle, neg_neg]
  · rintro ⟨hspan, horth, hnorm⟩
    refine ⟨fun j ↦ ?_, fun l hl1 hl2 ↦ ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hspan j
      refine ⟨fun s ↦ starRingEnd ℂ (c (Fin.rev s)), ?_⟩; funext z; dsimp only
      have hstart : -(-(n j : ℤ)) - 2 * ((n j : ℤ) - 1) = -(n j : ℤ) + 2 := by ring
      rw [hc, sharp_halfSpanEval, hstart]
    · let l' : ℕ := multiIndexNorm n - l
      have hexp : -((multiIndexNorm n : ℤ) - 2 * (l' : ℤ)) =
          (multiIndexNorm n : ℤ) - 2 * (l : ℤ) := by
        change -((multiIndexNorm n : ℤ) - 2 * ((multiIndexNorm n - l : ℕ) : ℤ)) = _
        rw [Nat.cast_sub (by omega)]; ring
      have h0 := congrArg (starRingEnd ℂ) (horth l' (by omega) (by omega))
      rw [map_zero, map_sum] at h0; refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h0
      rw [← integral_conj]; congr with z; dsimp only
      rw [sharp_circle, map_mul, conj_halfPow_circle, hexp]
    · have h1 := congrArg (starRingEnd ℂ) hnorm
      rw [map_one, map_sum] at h1; refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1
      rw [← integral_conj]; congr with z; dsimp only
      rw [sharp_circle, map_mul, conj_halfPow_circle]

/-! ### Section 7: Moment Blocks, Moment Matrix, and Extended Moment Blocks -/

/-- The `j`-th `n_j × |n|` moment block `T^{(j)}_{n_j, |n|}` with `(s, l)` entry
`∫ z^{(-|n| + 2 * l)/2} z^{(n_j - 2 * s)/2} dμ_j(z)`. -/
def momentBlock (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (j : Fin r) :
    Matrix (Fin (n j)) (Fin (multiIndexNorm n)) ℂ :=
  Matrix.of fun (s : Fin (n j)) (l : Fin (multiIndexNorm n)) ↦
    ∫ z : Circle,
      halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (l : ℤ)) *
        halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j)

theorem momentBlock_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (j : Fin r) :
    momentBlock t₀ μ n j =
      Matrix.of fun (s : Fin (n j)) (l : Fin (multiIndexNorm n)) ↦
        ∫ z : Circle,
          halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (l : ℤ)) *
            halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) := rfl

@[simp, grind =]
theorem momentBlock_apply (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) (s : Fin (n j)) (l : Fin (multiIndexNorm n)) :
    momentBlock t₀ μ n j s l =
      ∫ z : Circle,
        halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (l : ℤ)) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) := rfl

/-- Combined single-power representation of `momentBlock` entries. -/
theorem momentBlock_apply_combined (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) (s : Fin (n j)) (l : Fin (multiIndexNorm n)) :
    momentBlock t₀ μ n j s l =
      ∫ z : Circle,
        halfPow t₀ (z : ℂ)
          (-(multiIndexNorm n : ℤ) + (n j : ℤ) + 2 * ((l : ℤ) - (s : ℤ))) ∂(μ j) := by
  rw [momentBlock_apply]; congr with z; rw [← halfPow_add_circle]; congr 1; ring

/-- Shifted-exponent representation of `momentBlock`: shifting the column exponent by `+1/2` and
the row exponent by `-1/2` leaves every entry of `T^{(j)}_{n_j, |n|}` unchanged. -/
theorem momentBlock_apply_odd_form (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) (s : Fin (n j)) (l : Fin (multiIndexNorm n)) :
    momentBlock t₀ μ n j s l =
      ∫ z : Circle,
        halfPow t₀ (z : ℂ) (-((multiIndexNorm n : ℤ) - 1) + 2 * (l : ℤ)) *
          halfPow t₀ (z : ℂ) (((n j : ℤ) - 1) - 2 * (s : ℤ)) ∂(μ j) := by
  rw [momentBlock_apply]; congr with z; rw [← halfPow_add_circle, ← halfPow_add_circle]
  congr 1; ring

/-- Full `|n| × |n|` moment matrix `M_n` obtained by stacking the `r` blocks `T^{(j)}_{n_j, |n|}`
vertically along `blockIndexEquiv n`. -/
def momentMatrix (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    Matrix (Fin (multiIndexNorm n)) (Fin (multiIndexNorm n)) ℂ :=
  Matrix.of fun row col ↦
    let p := (blockIndexEquiv n).symm row
    momentBlock t₀ μ n p.1 p.2 col

theorem momentMatrix_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    momentMatrix t₀ μ n =
      Matrix.of fun row col ↦
        let p := (blockIndexEquiv n).symm row
        momentBlock t₀ μ n p.1 p.2 col := rfl

@[simp, grind =]
theorem momentMatrix_apply (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (row col : Fin (multiIndexNorm n)) :
    momentMatrix t₀ μ n row col =
      momentBlock t₀ μ n ((blockIndexEquiv n).symm row).1 ((blockIndexEquiv n).symm row).2 col :=
  rfl

/-- Block-indexed entry evaluation for `momentMatrix` along `blockIndexEquiv`. -/
theorem momentMatrix_blockIndexEquiv (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (j : Fin r) (s : Fin (n j)) (col : Fin (multiIndexNorm n)) :
    momentMatrix t₀ μ n (blockIndexEquiv n ⟨j, s⟩) col = momentBlock t₀ μ n j s col := by
  rw [momentMatrix_apply, Equiv.symm_apply_apply]

/-- Extended `n_j × (|n| + 1)` moment block `\tilde{T}^{(j)}_{n_j, |n|}` used in the Heine
determinantal representation of `φ_n` and `φ_n^\sharp`. -/
def extMomentBlock (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (j : Fin r) :
    Matrix (Fin (n j)) (Fin (multiIndexNorm n + 1)) ℂ :=
  Matrix.of fun (s : Fin (n j)) (l : Fin (multiIndexNorm n + 1)) ↦
    ∫ z : Circle,
      halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (l : ℤ)) *
        halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j)

theorem extMomentBlock_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) :
    extMomentBlock t₀ μ n j =
      Matrix.of fun (s : Fin (n j)) (l : Fin (multiIndexNorm n + 1)) ↦
        ∫ z : Circle,
          halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (l : ℤ)) *
            halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) := rfl

@[simp, grind =]
theorem extMomentBlock_apply (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) (s : Fin (n j)) (l : Fin (multiIndexNorm n + 1)) :
    extMomentBlock t₀ μ n j s l =
      ∫ z : Circle,
        halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (l : ℤ)) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) := rfl

@[simp, grind =]
theorem extMomentBlock_castSucc (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) (s : Fin (n j)) (l : Fin (multiIndexNorm n)) :
    extMomentBlock t₀ μ n j s (Fin.castSucc l) = momentBlock t₀ μ n j s l := by
  simp [extMomentBlock, momentBlock]

/-- Final-column evaluation of `extMomentBlock` at `Fin.last |n|`. -/
theorem extMomentBlock_last (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) (s : Fin (n j)) :
    extMomentBlock t₀ μ n j s (Fin.last (multiIndexNorm n)) =
      ∫ z : Circle,
        halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) := by
  simp only [extMomentBlock_apply, Fin.val_last]; congr with z; congr 2; ring

end Papers.arxiv_2410_12094
