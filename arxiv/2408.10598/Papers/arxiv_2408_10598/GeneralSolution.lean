module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Baradaran, L. M. Nieto, S. Zarrinkamar,
   "Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational
   Field", arXiv:2408.10598 (v1), https://arxiv.org/abs/2408.10598v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170033. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_10598.ZhangPolynomial

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.LeftRight

/-!
# General Solution for Arbitrary $n$ and $L^2((0, \infty))$ Normalizability

This module formalizes Section 3.1 of Baradaran, Nieto, and Zarrinkamar (`arXiv:2408.10598v1`,
Ann. Phys. 478, 170033 (2025)): the closed-form energy formula (Eqs. 3.12–3.13), potential
constraints (Eqs. 3.14a–b) with the corrected $\mathcal{P}$ factor, wavefunction ansatz
(Eq. 3.15), explicit Bethe-ansatz root equations (Eq. 3.16), end-to-end connection back to
Eqs. (3.2), (2.10), and (2.5), and boundary decay and $L^2((0, \infty))$ square-integrability
under standard Lean axioms.

## Main declarations

* `auxA`, `auxB`, `generalEnergyRadicand`, `generalEnergyDenom`, `generalEnergy`:
  Eqs. (3.12)–(3.13), with `generalEnergyDenom_pos`, `generalEnergy_abs_le_one`,
  `generalEnergy_abs_lt_one`, `generalEnergy_satisfies_bethe_eq1`, and
  `eq_generalEnergy_of_bethe_eq1`.
* `potentialVExpr`, `potentialWExpr`, `betheRootExplicitEq`: Eqs. (3.14a–b) and (3.16), proved
  equivalent to `IsCorrectedBetheEquations` and `IsBetheRootSystem`.
* `generalWavefunction`, `isQuantumDiracEq_generalWavefunction`,
  `isReducedDiracEq_generalWavefunction`, `isDiracRadialSystem_generalWavefunction`:
  Eq. (3.15) and the end-to-end solution theorems back to Eqs. (3.2), (2.10), and (2.5).
* `tendsto_generalWavefunction_nhdsGT_zero`, `tendsto_generalWavefunction_atTop`,
  `generalWavefunction_memLp_two`: decay at $0^+$ and $\infty$ and $L^2((0, \infty))$ membership.

## Source correspondence

* `main.tex` (`arXiv:2408.10598v1`):
  - Section `\label{sec:genSol}`: Eqs. `\label{nGenEnergy}` (3.12), `\label{AB}` (3.13),
    `\label{vw,nGen}` (3.14), `\label{WavAnsnG}` (3.15), and `\label{BArootsExpli}` (3.16).

## Formalization Notes

* In the unnumbered display defining $\mathcal{P}$ below Eq. (3.14b), the source prints
  `b - a cC` where `b - a C` is intended; `potentialVExpr` uses the corrected factor `b - a * C`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_10598

open Asymptotics Filter MeasureTheory Polynomial Real Set
open scoped Topology

/-! ### 1. Auxiliary Parameters and Closed-Form Energy Formula (Eqs. 3.12–3.13) -/

/-- Auxiliary parameter $\mathcal{A} := \sqrt{\alpha^2 S^2 (b - a C)^2}$ in Eq. (3.13). -/
def auxA (α C S a b : ℝ) : ℝ := Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2)

theorem auxA_def (α C S a b : ℝ) :
    auxA α C S a b = Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) := rfl

@[simp] theorem auxA_apply (α C S a b : ℝ) :
    auxA α C S a b = Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) := rfl

/-- Square of `auxA`. -/
theorem auxA_sq (α C S a b : ℝ) : auxA α C S a b ^ 2 = α ^ 2 * S ^ 2 * (b - a * C) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `auxA` written as an absolute value. -/
theorem auxA_eq_abs (α C S a b : ℝ) : auxA α C S a b = |α * S * (b - a * C)| := by
  rw [auxA_apply, ← Real.sqrt_sq_eq_abs]; congr 1; ring

/-- Positivity of `auxA` under nonvanishing parameters. -/
theorem auxA_pos {α C S a b : ℝ} (hα : α ≠ 0) (hS : S ≠ 0) (hbaC : b - a * C ≠ 0) :
    0 < auxA α C S a b := by
  rw [auxA_apply, Real.sqrt_pos]; positivity

/-- Auxiliary parameter $\mathcal{B} := \alpha (b - a C)(2\alpha u (b - a C) - 3 S)$ in
Eq. (3.13). -/
def auxB (α C S a b u : ℝ) : ℝ := α * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S)

theorem auxB_def (α C S a b u : ℝ) :
    auxB α C S a b u = α * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) := rfl

@[simp] theorem auxB_apply (α C S a b u : ℝ) :
    auxB α C S a b u = α * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) := rfl

/-- Radicand inside the square root of the energy formula (Eq. 3.12). -/
def generalEnergyRadicand (α C S a b u : ℝ) (n : ℕ) : ℝ :=
  4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 * (a ^ 2 - b ^ 2) *
      (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 +
    (-2 * auxA α C S a b * (n : ℝ) - 3 * auxA α C S a b + auxB α C S a b u) ^ 4

theorem generalEnergyRadicand_def (α C S a b u : ℝ) (n : ℕ) :
    generalEnergyRadicand α C S a b u n =
      4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 * (a ^ 2 - b ^ 2) *
          (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 +
        (-2 * auxA α C S a b * (n : ℝ) - 3 * auxA α C S a b + auxB α C S a b u) ^ 4 := rfl

@[simp] theorem generalEnergyRadicand_apply (α C S a b u : ℝ) (n : ℕ) :
    generalEnergyRadicand α C S a b u n =
      4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 * (a ^ 2 - b ^ 2) *
          (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 +
        (-2 * auxA α C S a b * (n : ℝ) - 3 * auxA α C S a b + auxB α C S a b u) ^ 4 := rfl

/-- Denominator of the energy formula (Eq. 3.12). -/
def generalEnergyDenom (α C S a b u : ℝ) (n : ℕ) : ℝ :=
  4 * a ^ 2 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 +
    (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2

theorem generalEnergyDenom_def (α C S a b u : ℝ) (n : ℕ) :
    generalEnergyDenom α C S a b u n = 4 * a ^ 2 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 +
      (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 := rfl

@[simp] theorem generalEnergyDenom_apply (α C S a b u : ℝ) (n : ℕ) :
    generalEnergyDenom α C S a b u n = 4 * a ^ 2 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 +
      (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 := rfl

/-- Closed-form energy $\epsilon_n$ (Eq. 3.12), with `plus : Bool`
selecting the $+$ or $-$ sign branch. -/
def generalEnergy (plus : Bool) (α C S a b u : ℝ) (n : ℕ) : ℝ :=
  (-4 * a * α ^ 2 * auxA α C S a b ^ 2 * b * u ^ 2 +
      (if plus then 1 else -1) * Real.sqrt (generalEnergyRadicand α C S a b u n)) /
    generalEnergyDenom α C S a b u n

theorem generalEnergy_def (plus : Bool) (α C S a b u : ℝ) (n : ℕ) :
    generalEnergy plus α C S a b u n = (-4 * a * α ^ 2 * auxA α C S a b ^ 2 * b * u ^ 2 +
      (if plus then 1 else -1) * Real.sqrt (generalEnergyRadicand α C S a b u n)) /
        generalEnergyDenom α C S a b u n := rfl

@[simp] theorem generalEnergy_true (α C S a b u : ℝ) (n : ℕ) :
    generalEnergy true α C S a b u n = (-4 * a * α ^ 2 * auxA α C S a b ^ 2 * b * u ^ 2 +
      Real.sqrt (generalEnergyRadicand α C S a b u n)) /
        generalEnergyDenom α C S a b u n := by simp [generalEnergy_def]

@[simp] theorem generalEnergy_false (α C S a b u : ℝ) (n : ℕ) :
    generalEnergy false α C S a b u n = (-4 * a * α ^ 2 * auxA α C S a b ^ 2 * b * u ^ 2 -
      Real.sqrt (generalEnergyRadicand α C S a b u n)) /
        generalEnergyDenom α C S a b u n := by simp [generalEnergy_def, sub_eq_add_neg]

/-- Relation between `ansatzSigma` ($\sigma$) and `auxA` ($\mathcal{A}$) when $w \le 0$ and
$S \neq 0$. -/
theorem ansatzSigma_eq_neg_mul_auxA {α C S a b w : ℝ} (hw : w ≤ 0) (hS : S ≠ 0) :
    ansatzSigma α C S a b w = (-w) * auxA α C S a b / S ^ 2 := by
  rw [ansatzSigma_eq_abs, auxA_eq_abs,
    show α * w * (b - a * C) / S = -((-w) * (α * S * (b - a * C)) / S ^ 2) by field_simp [hS],
    abs_neg, abs_div, abs_mul, abs_of_nonneg (neg_nonneg.mpr hw), abs_of_nonneg (sq_nonneg S)]

/-- Exact identity $2(\delta + n) = -(\mathcal{B} - \mathcal{A}(2n + 3)) / \mathcal{A}$
valid for both signs of $\alpha (b - a C) / S$ whenever $w < 0$. -/
theorem two_mul_ansatzDelta_add_nat (α C S a b u w : ℝ) (n : ℕ) (hα : α ≠ 0) (hS : S ≠ 0)
    (hw : w < 0) (hbaC : b - a * C ≠ 0) :
    2 * (ansatzDelta α C S a b u w + (n : ℝ)) =
      -(auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) / auxA α C S a b := by
  have hA := auxA_pos hα hS hbaC
  rw [ansatzDelta_apply, ansatzSigma_eq_neg_mul_auxA hw.le hS,
    show α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) = w * auxB α C S a b u by
      simp only [auxB_apply]; ring]
  field_simp [hw.ne, hS, hA.ne']; ring

/-- Negativity of $\mathcal{B} - \mathcal{A}(2n + 3)$ when $u < 0$, derived from
`ansatzDelta_pos` at $w = -1$. -/
theorem auxB_sub_auxA_mul_lt_zero {α C S a b u : ℝ} (n : ℕ) (hα : α ≠ 0) (hS : S ≠ 0)
    (hu : u < 0) (hbaC : b - a * C ≠ 0) :
    auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3) < 0 := by
  have hδ := ansatzDelta_pos (C := C) (a := a) (b := b) hα hS (by norm_num : (-1 : ℝ) < 0) hu hbaC
  have hpos : 0 < 2 * (ansatzDelta α C S a b u (-1) + (n : ℝ)) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
  rw [two_mul_ansatzDelta_add_nat α C S a b u (-1) n hα hS (by norm_num) hbaC] at hpos
  linarith [(div_pos_iff_of_pos_right (auxA_pos hα hS hbaC)).mp hpos]

/-- Strict positivity of `generalEnergyDenom` for all $u < 0$ and nonvanishing $\alpha, S,
b - a C$ (including the case $a = 0$). -/
theorem generalEnergyDenom_pos {α C S a b u : ℝ} (n : ℕ) (hα : α ≠ 0) (hS : S ≠ 0)
    (hu : u < 0) (hbaC : b - a * C ≠ 0) : 0 < generalEnergyDenom α C S a b u n := by
  have hM := auxB_sub_auxA_mul_lt_zero n hα hS hu hbaC
  rw [generalEnergyDenom_apply]
  have h1 : 0 ≤ 4 * a ^ 2 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 := by positivity
  have h2 : 0 < (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 := sq_pos_of_neg hM
  linarith

private lemma generalEnergy_poly_identity (α C S ε a b u : ℝ) (n : ℕ) :
    (generalEnergyDenom α C S a b u n * ε +
        4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 * a * b) ^ 2 -
      generalEnergyRadicand α C S a b u n = generalEnergyDenom α C S a b u n *
        (4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 * (a * ε + b) ^ 2 -
          (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 * (1 - ε ^ 2)) := by
  dsimp only [generalEnergyDenom, generalEnergyRadicand]; ring

private lemma generalEnergy_quadratic_eq (plus : Bool) {α C S a b u : ℝ} {n : ℕ}
    (hD : generalEnergyDenom α C S a b u n ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α C S a b u n) :
    (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 *
        (1 - generalEnergy plus α C S a b u n ^ 2) =
      4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 *
        (a * generalEnergy plus α C S a b u n + b) ^ 2 := by
  set s : ℝ := if plus then 1 else -1
  have hs : s ^ 2 = 1 := by cases plus <;> simp [s]
  have hε_eq : generalEnergyDenom α C S a b u n * generalEnergy plus α C S a b u n +
      4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 * a * b =
      s * Real.sqrt (generalEnergyRadicand α C S a b u n) := by
    rw [generalEnergy_def, mul_div_cancel₀ _ hD]; ring
  have hsq : (generalEnergyDenom α C S a b u n * generalEnergy plus α C S a b u n +
      4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 * a * b) ^ 2 -
      generalEnergyRadicand α C S a b u n = 0 := by
    rw [hε_eq, mul_pow, hs, one_mul, Real.sq_sqrt hR, sub_self]
  rw [generalEnergy_poly_identity] at hsq
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hD)).symm

/-- Bound-state energy range $\epsilon_n^2 \le 1$ for `generalEnergy`. -/
theorem generalEnergy_sq_le_one (plus : Bool) (α C S a b u : ℝ) (n : ℕ) (hα : α ≠ 0)
    (hS : S ≠ 0) (hu : u < 0) (hbaC : b - a * C ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α C S a b u n) :
    generalEnergy plus α C S a b u n ^ 2 ≤ 1 := by
  have hD := generalEnergyDenom_pos (a := a) (b := b) n hα hS hu hbaC
  have hM := auxB_sub_auxA_mul_lt_zero n hα hS hu hbaC
  have hrhs : 0 ≤ 4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 *
      (a * generalEnergy plus α C S a b u n + b) ^ 2 := by positivity
  rw [← generalEnergy_quadratic_eq plus hD.ne' hR] at hrhs
  linarith [(mul_nonneg_iff_of_pos_left (sq_pos_of_neg hM)).mp hrhs]

/-- Bound-state energy range $|\epsilon_n| \le 1$ for `generalEnergy`. -/
theorem generalEnergy_abs_le_one (plus : Bool) (α C S a b u : ℝ) (n : ℕ) (hα : α ≠ 0)
    (hS : S ≠ 0) (hu : u < 0) (hbaC : b - a * C ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α C S a b u n) :
    |generalEnergy plus α C S a b u n| ≤ 1 := by
  have hsq := generalEnergy_sq_le_one plus α C S a b u n hα hS hu hbaC hR
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Strict bound $|\epsilon_n| < 1$ whenever $u(a \epsilon_n + b) \neq 0$. -/
theorem generalEnergy_abs_lt_one (plus : Bool) (α C S a b u : ℝ) (n : ℕ) (hα : α ≠ 0)
    (hS : S ≠ 0) (hu : u < 0) (hbaC : b - a * C ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α C S a b u n)
    (hne : u * (a * generalEnergy plus α C S a b u n + b) ≠ 0) :
    |generalEnergy plus α C S a b u n| < 1 := by
  have hD := generalEnergyDenom_pos (a := a) (b := b) n hα hS hu hbaC
  have hM := auxB_sub_auxA_mul_lt_zero n hα hS hu hbaC
  have hA := auxA_pos hα hS hbaC
  have hsq : 0 < (u * (a * generalEnergy plus α C S a b u n + b)) ^ 2 := sq_pos_of_ne_zero hne
  have hpos : 0 < 4 * α ^ 2 * auxA α C S a b ^ 2 *
      (u * (a * generalEnergy plus α C S a b u n + b)) ^ 2 := by positivity
  have hrhs : 0 < (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 *
      (1 - generalEnergy plus α C S a b u n ^ 2) := by
    rw [generalEnergy_quadratic_eq plus hD.ne' hR]; linarith
  have h1sub := (mul_pos_iff_of_pos_left (sq_pos_of_neg hM)).mp hrhs
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma two_mul_delta_add_nat_mul_lam_nonpos {α C S ε a b u w : ℝ} {n : ℕ}
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hu : u < 0) (hbaC : b - a * C ≠ 0) :
    0 < 2 * (ansatzDelta α C S a b u w + (n : ℝ)) ∧ ansatzLam α ε ≤ 0 := by
  have hpos : 0 < 2 * (ansatzDelta α C S a b u w + (n : ℝ)) := by
    rw [two_mul_ansatzDelta_add_nat α C S a b u w n hα hS hw hbaC]
    exact div_pos (neg_pos.mpr (auxB_sub_auxA_mul_lt_zero n hα hS hu hbaC)) (auxA_pos hα hS hbaC)
  have hlam : ansatzLam α ε ≤ 0 := by
    rw [ansatzLam_apply]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  exact ⟨hpos, hlam⟩

/-- Forward Bethe-ansatz energy equivalence: when the radicand is nonnegative and
$u(a\epsilon_n + b) \le 0$, `generalEnergy` solves Eq. (3.10a) ($\xi_2 + 2 n \lambda = 0$). -/
theorem generalEnergy_satisfies_bethe_eq1 (plus : Bool) (α C S a b u w : ℝ) (n : ℕ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hu : u < 0) (hbaC : b - a * C ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α C S a b u n)
    (hsign : u * (a * generalEnergy plus α C S a b u n + b) ≤ 0) :
    ansatzXi2 α C S (generalEnergy plus α C S a b u n) a b u w +
      2 * (n : ℝ) * ansatzLam α (generalEnergy plus α C S a b u n) = 0 := by
  set ε := generalEnergy plus α C S a b u n
  set δ := ansatzDelta α C S a b u w
  set lam := ansatzLam α ε
  have hA := auxA_pos hα hS hbaC
  have hD := generalEnergyDenom_pos (a := a) (b := b) n hα hS hu hbaC
  have hε := generalEnergy_sq_le_one plus α C S a b u n hα hS hu hbaC hR
  have hδn := two_mul_ansatzDelta_add_nat α C S a b u w n hα hS hw hbaC
  have hXY_sq : (2 * (δ + (n : ℝ)) * lam) ^ 2 = (2 * u * (a * ε + b)) ^ 2 := by
    have h1 : (2 * (δ + (n : ℝ)) * lam) ^ 2 =
        (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 *
          (1 - generalEnergy plus α C S a b u n ^ 2) / (α ^ 2 * auxA α C S a b ^ 2) := by
      dsimp only [δ, lam]; rw [mul_pow, hδn, ansatzLam_sq hε]; field_simp [hα, hA.ne']
    have h2 : (2 * u * (a * ε + b)) ^ 2 = 4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 *
        (a * generalEnergy plus α C S a b u n + b) ^ 2 / (α ^ 2 * auxA α C S a b ^ 2) := by
      dsimp only [ε]; field_simp [hα, hA.ne']; ring
    rw [h1, h2, generalEnergy_quadratic_eq plus hD.ne' hR]
  rcases two_mul_delta_add_nat_mul_lam_nonpos (ε := ε) hα hS hw hu hbaC with ⟨hpos, hlam⟩
  have hL_nonpos := mul_nonpos_of_nonneg_of_nonpos hpos.le hlam
  have hEQ : 2 * (δ + (n : ℝ)) * lam = 2 * u * (a * ε + b) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hXY_sq with h | h <;> linarith
  have hxi2 : ansatzXi2 α C S ε a b u w = _ := zhangXi2_apply ε a b u δ lam
  rw [hxi2]; linarith

/-- Converse Bethe-ansatz energy theorem: every bound-state energy $\epsilon$ ($\epsilon^2 \le 1$)
solving Eq. (3.10a) ($\xi_2 + 2 n \lambda = 0$) satisfies $u(a\epsilon + b) \le 0$, has
nonnegative radicand, and coincides with one of the two `generalEnergy` branches. -/
theorem eq_generalEnergy_of_bethe_eq1 (α C S ε a b u w : ℝ) (n : ℕ) (hα : α ≠ 0) (hS : S ≠ 0)
    (hw : w < 0) (hu : u < 0) (hbaC : b - a * C ≠ 0) (hε : ε ^ 2 ≤ 1)
    (hbethe : ansatzXi2 α C S ε a b u w + 2 * (n : ℝ) * ansatzLam α ε = 0) :
    u * (a * ε + b) ≤ 0 ∧ 0 ≤ generalEnergyRadicand α C S a b u n ∧
      (ε = generalEnergy true α C S a b u n ∨ ε = generalEnergy false α C S a b u n) := by
  set δ := ansatzDelta α C S a b u w
  set lam := ansatzLam α ε
  have hA := auxA_pos hα hS hbaC
  have hD := generalEnergyDenom_pos (a := a) (b := b) n hα hS hu hbaC
  have hδn := two_mul_ansatzDelta_add_nat α C S a b u w n hα hS hw hbaC
  have hxi2 : ansatzXi2 α C S ε a b u w = _ := zhangXi2_apply ε a b u δ lam
  have hrel : 2 * u * (a * ε + b) = 2 * (δ + (n : ℝ)) * lam := by rw [hxi2] at hbethe; linarith
  rcases two_mul_delta_add_nat_mul_lam_nonpos (ε := ε) hα hS hw hu hbaC with ⟨hpos, hlam⟩
  have hsign : u * (a * ε + b) ≤ 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hlam]
  have hquad : (auxB α C S a b u - auxA α C S a b * (2 * (n : ℝ) + 3)) ^ 2 * (1 - ε ^ 2) =
      4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 * (a * ε + b) ^ 2 := by
    have hsq := congrArg (fun t : ℝ ↦ α ^ 2 * auxA α C S a b ^ 2 * t ^ 2) hrel
    dsimp only [δ, lam] at hsq
    rw [hδn] at hsq
    simp only [mul_pow, ansatzLam_sq hε] at hsq
    field_simp [hα, hA.ne'] at hsq; linarith
  have hcomp : (generalEnergyDenom α C S a b u n * ε +
      4 * α ^ 2 * auxA α C S a b ^ 2 * u ^ 2 * a * b) ^ 2 =
      generalEnergyRadicand α C S a b u n := by
    have hid := generalEnergy_poly_identity α C S ε a b u n
    rw [← hquad, sub_self, mul_zero] at hid; linarith
  have hR_nonneg : 0 ≤ generalEnergyRadicand α C S a b u n := hcomp ▸ sq_nonneg _
  rw [← Real.sq_sqrt hR_nonneg] at hcomp
  refine ⟨hsign, hR_nonneg, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcomp with hpos_br | hneg_br
  · left; rw [generalEnergy_true, eq_div_iff hD.ne']; linarith
  · right; rw [generalEnergy_false, eq_div_iff hD.ne']; linarith

/-! ### 2. Potential Constraints (Eqs. 3.14a–b) and Explicit Bethe Equations (Eq. 3.16) -/

/-- Explicit constraint expression for the potential parameter $v$ in Eq. (3.14a), using the
corrected $\mathcal{P}$ factor $(b - a C)$. -/
def potentialVExpr (α C S ε a b u : ℝ) {n : ℕ} (roots : Fin n → ℝ) : ℝ :=
  (α * (a * C - b) * (2 * α * u * (b - a * C) - S * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3 -
      2 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) * ∑ i : Fin n, roots i)) +
    ((n : ℝ) + 1) * S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) *
      (3 * S - 2 * α * u * (b - a * C))) /
    (2 * α * S * (b - a * C) *
      (b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε))

theorem potentialVExpr_def (α C S ε a b u : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    potentialVExpr α C S ε a b u roots =
      (α * (a * C - b) * (2 * α * u * (b - a * C) - S * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3 -
          2 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) * ∑ i : Fin n, roots i)) +
        ((n : ℝ) + 1) * S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) *
          (3 * S - 2 * α * u * (b - a * C))) / (2 * α * S * (b - a * C) *
        (b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε)) := rfl

@[simp] theorem potentialVExpr_apply (α C S ε a b u : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    potentialVExpr α C S ε a b u roots =
      (α * (a * C - b) * (2 * α * u * (b - a * C) - S * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3 -
          2 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) * ∑ i : Fin n, roots i)) +
        ((n : ℝ) + 1) * S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) *
          (3 * S - 2 * α * u * (b - a * C))) / (2 * α * S * (b - a * C) *
        (b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε)) := rfl

/-- Explicit constraint expression for the potential parameter $w$ in Eq. (3.14b). -/
def potentialWExpr (α C S ε a b u v : ℝ) {n : ℕ} (roots : Fin n → ℝ) : ℝ :=
  (S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) * (α * v * (b - a * C) +
      S * (2 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) * (∑ i : Fin n, roots i ^ 2) -
        (2 * (n : ℝ) + 1) * ∑ i : Fin n, roots i)) +
    α * (b - a * C) * (α * (b - a * C) * ((2 * (n : ℝ) + 1) * v +
      2 * u * ∑ i : Fin n, roots i) - 3 * S * ∑ i : Fin n, roots i)) /
    (2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) * (b - a * C) ^ 2 -
      2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2))

theorem potentialWExpr_def (α C S ε a b u v : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    potentialWExpr α C S ε a b u v roots = (S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) *
        (α * v * (b - a * C) + S * (2 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) *
          (∑ i : Fin n, roots i ^ 2) - (2 * (n : ℝ) + 1) * ∑ i : Fin n, roots i)) +
      α * (b - a * C) * (α * (b - a * C) * ((2 * (n : ℝ) + 1) * v + 2 * u * ∑ i : Fin n,
        roots i) - 3 * S * ∑ i : Fin n, roots i)) / (2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) *
      (b - a * C) ^ 2 - 2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2)) := rfl

@[simp] theorem potentialWExpr_apply (α C S ε a b u v : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    potentialWExpr α C S ε a b u v roots = (S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) *
        (α * v * (b - a * C) + S * (2 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) *
          (∑ i : Fin n, roots i ^ 2) - (2 * (n : ℝ) + 1) * ∑ i : Fin n, roots i)) +
      α * (b - a * C) * (α * (b - a * C) * ((2 * (n : ℝ) + 1) * v + 2 * u * ∑ i : Fin n,
        roots i) - 3 * S * ∑ i : Fin n, roots i)) / (2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) *
      (b - a * C) ^ 2 - 2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2)) := rfl

/-- Explicit Bethe-ansatz root equations (Eq. 3.16). -/
def betheRootExplicitEq (α C S ε a b u v w : ℝ) {n : ℕ} (roots : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, 1 / (roots i - roots j)) -
    (roots i * v + w) / roots i ^ 3 * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) +
    α * (b - a * C) * (3 * S - 2 * α * u * (b - a * C)) /
      (2 * roots i * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2)) +
    3 / (2 * roots i) - Real.sqrt ((1 - ε ^ 2) / α ^ 2) = 0

theorem betheRootExplicitEq_def (α C S ε a b u v w : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    betheRootExplicitEq α C S ε a b u v w roots = (∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, 1 / (roots i - roots j)) - (roots i * v + w) / roots i ^ 3 *
        Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) + α * (b - a * C) * (3 * S - 2 * α * u *
          (b - a * C)) / (2 * roots i * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2)) +
        3 / (2 * roots i) - Real.sqrt ((1 - ε ^ 2) / α ^ 2) = 0) := rfl

theorem betheRootExplicitEq_iff {α C S ε a b u v w : ℝ} {n : ℕ} {roots : Fin n → ℝ} :
    betheRootExplicitEq α C S ε a b u v w roots ↔ ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, 1 / (roots i - roots j)) - (roots i * v + w) / roots i ^ 3 *
        Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) + α * (b - a * C) * (3 * S - 2 * α * u *
          (b - a * C)) / (2 * roots i * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2)) +
        3 / (2 * roots i) - Real.sqrt ((1 - ε ^ 2) / α ^ 2) = 0 := Iff.rfl

private lemma auxA_eq_sq_mul_sqrt (α C S a b : ℝ) :
    auxA α C S a b = S ^ 2 * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) := by
  by_cases hS : S = 0
  · subst hS; simp [auxA_apply]
  · rw [auxA_apply, show α ^ 2 * S ^ 2 * (b - a * C) ^ 2 =
        (S ^ 2) ^ 2 * (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) by field_simp [hS],
      Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg S)]

private lemma ansatzDelta_eq_auxK (α C S a b u w : ℝ) (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0)
    (hbaC : b - a * C ≠ 0) :
    ansatzDelta α C S a b u w = 3 / 2 + α * (b - a * C) * (3 * S - 2 * α * u * (b - a * C)) /
      (2 * S ^ 2 * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2)) := by
  have hK : 0 < Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ : ansatzSigma α C S a b w = (-w) * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) := by
    rw [ansatzSigma_eq_neg_mul_auxA hw.le hS, auxA_eq_sq_mul_sqrt]; field_simp [hS]
  rw [ansatzDelta_apply, hσ]; field_simp [hw.ne, hS, hK.ne']; ring

private lemma ansatzBeta_eq_mul_sqrt (α C S a b v w : ℝ) (hw : w < 0) (hS : S ≠ 0) :
    ansatzBeta α C S a b v w = v * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) := by
  rw [ansatzBeta_apply, ansatzSigma_eq_neg_mul_auxA hw.le hS, auxA_eq_sq_mul_sqrt]
  field_simp [hw.ne, hS]

private lemma ansatzGamma_eq_mul_sqrt (α C S a b w : ℝ) (hw : w < 0) (hS : S ≠ 0) :
    ansatzGamma α C S a b w = w * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) / 2 := by
  rw [ansatzGamma_apply, ansatzSigma_eq_neg_mul_auxA hw.le hS, auxA_eq_sq_mul_sqrt]
  field_simp [hS]

/-- Equivalence between the explicit Bethe-ansatz root equations (Eq. 3.16) and
`IsBetheRootSystem` (Eq. 3.11) on nonzero roots. -/
theorem betheRootExplicitEq_iff_isBetheRootSystem (α C S ε a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hbaC : b - a * C ≠ 0)
    (h_nz : ∀ i : Fin n, roots i ≠ 0) :
    betheRootExplicitEq α C S ε a b u v w roots ↔
      IsBetheRootSystem (ansatzDelta α C S a b u w) (ansatzLam α ε)
        (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) roots := by
  set K := Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2)
  set A := auxA α C S a b
  set L := Real.sqrt ((1 - ε ^ 2) / α ^ 2)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hAK : A = S ^ 2 * K := auxA_eq_sq_mul_sqrt α C S a b
  rw [betheRootExplicitEq_iff, isBetheRootSystem_iff]
  refine forall_congr' fun i ↦ ?_
  have hr0 := h_nz i
  rw [ansatzDelta_eq_auxK α C S a b u w hα hS hw hbaC,
    ansatzBeta_eq_mul_sqrt α C S a b v w hw hS, ansatzGamma_eq_mul_sqrt α C S a b w hw hS,
    ansatzLam_apply, show Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) = A from rfl,
    show Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) = K from rfl,
    show Real.sqrt ((1 - ε ^ 2) / α ^ 2) = L from rfl, hAK]
  have hid : (-L * roots i ^ 3 +
      (3 / 2 + α * (b - a * C) * (3 * S - 2 * α * u * (b - a * C)) / (2 * S ^ 2 * K)) *
        roots i ^ 2 - v * K * roots i - 2 * (w * K / 2)) / roots i ^ 3 =
      -((roots i * v + w) / roots i ^ 3 * K) +
        α * (b - a * C) * (3 * S - 2 * α * u * (b - a * C)) / (2 * roots i * (S ^ 2 * K)) +
        3 / (2 * roots i) - L := by field_simp [hr0, hS, hK.ne']; ring
  rw [hid]; constructor <;> intro h <;> linarith

private lemma sqrt_K_mul_sqrt_lam {α C S ε a b : ℝ} (hα : α ≠ 0) (hε : ε ^ 2 ≤ 1) :
    Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) * Real.sqrt ((1 - ε ^ 2) / α ^ 2) =
      Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (sub_nonneg.mpr hε)]
  congr 1; field_simp [hα]

private lemma xi1_eq_linear_v {α C S ε a b u v w : ℝ} {n : ℕ} {roots : Fin n → ℝ}
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hbaC : b - a * C ≠ 0) (hε : ε ^ 2 ≤ 1)
    (hdenom : b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε ≠ 0) :
    ansatzXi1 α C S ε a b u v w / S ^ 2 + 2 * ansatzLam α ε * (∑ i : Fin n, roots i) +
        (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * ansatzDelta α C S a b u w =
      -2 * (b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε) *
        (v - potentialVExpr α C S ε a b u roots) := by
  set K := Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2)
  set L := Real.sqrt ((1 - ε ^ 2) / α ^ 2)
  set D₀ := b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK2 : K ^ 2 = α ^ 2 * (b - a * C) ^ 2 / S ^ 2 := Real.sq_sqrt (by positivity)
  have hK3 : K ^ 3 = K * (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, hK2]
  have hD0_eq : D₀ = b - K * L + a * ε := by
    dsimp only [D₀]; rw [sqrt_K_mul_sqrt_lam (C := C) (a := a) (b := b) (S := S) hα hε]
  have hD0' : b - K * L + a * ε ≠ 0 := hD0_eq ▸ hdenom
  have hden_v : 2 * α * S * (b - a * C) * (b - K * L + a * ε) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα) hS) hbaC) hD0'
  have hxi1 : ansatzXi1 α C S ε a b u v w = _ := zhangXi1_apply α C S ε a b u v _ _ _
  rw [hxi1, ansatzDelta_eq_auxK α C S a b u w hα hS hw hbaC,
    ansatzBeta_eq_mul_sqrt α C S a b v w hw hS, ansatzLam_apply, potentialVExpr_apply,
    show Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) = K from rfl,
    show Real.sqrt ((1 - ε ^ 2) / α ^ 2) = L from rfl]
  change _ = -2 * D₀ * (v - _ / (2 * α * S * (b - a * C) * D₀))
  rw [hD0_eq]; field_simp [hα, hS, hbaC, hK.ne', hD0', hden_v]
  ring_nf; simp only [hK3, hK2]; field_simp [hS]; ring

private lemma denomW_eq_neg_two_auxA_mul {α C S ε a b : ℝ} (hS : S ≠ 0) :
    2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) * (b - a * C) ^ 2 -
        2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) =
      -2 * auxA α C S a b *
        (b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε) := by
  have hsqrt1 : Real.sqrt (α ^ 2 * (1 - ε ^ 2)) = |α| * Real.sqrt (1 - ε ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs]
  have hsqrt2 : auxA α C S a b = |α| * |S| * |b - a * C| := by rw [auxA_eq_abs, abs_mul, abs_mul]
  have hsqrt3 : Real.sqrt ((b - a * C) ^ 2 / S ^ 2) = |b - a * C| / |S| := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  rw [show Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) = auxA α C S a b from rfl,
    hsqrt1, hsqrt2, hsqrt3]
  field_simp [abs_ne_zero.mpr hS]; rw [← sq_abs (b - a * C)]; ring

private lemma xi0_eq_linear_w {α C S ε a b u v w : ℝ} {n : ℕ} {roots : Fin n → ℝ}
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hbaC : b - a * C ≠ 0) (hε : ε ^ 2 ≤ 1)
    (hdenom : b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε ≠ 0) :
    ansatzXi0 α C S ε a b u v w / S ^ 2 + 2 * ansatzLam α ε * (∑ i : Fin n, roots i ^ 2) +
        2 * (ansatzDelta α C S a b u w + (n : ℝ) - 1) * (∑ i : Fin n, roots i) -
        2 * (n : ℝ) * ansatzBeta α C S a b v w =
      -2 * (b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε) *
        (w - potentialWExpr α C S ε a b u v roots) := by
  set K := Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2)
  set L := Real.sqrt ((1 - ε ^ 2) / α ^ 2)
  set D₀ := b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε
  have hA := auxA_pos hα hS hbaC
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK2 : K ^ 2 = α ^ 2 * (b - a * C) ^ 2 / S ^ 2 := Real.sq_sqrt (by positivity)
  have hD0_eq : D₀ = b - K * L + a * ε := by
    dsimp only [D₀]; rw [sqrt_K_mul_sqrt_lam (C := C) (a := a) (b := b) (S := S) hα hε]
  have hD0' : b - K * L + a * ε ≠ 0 := hD0_eq ▸ hdenom
  have hden_w_ne : -2 * (S ^ 2 * K) * (b - K * L + a * ε) ≠ 0 := by
    rw [← hD0_eq, ← auxA_eq_sq_mul_sqrt]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hA.ne') hdenom
  have hxi0 : ansatzXi0 α C S ε a b u v w = _ := zhangXi0_apply α C S ε a b u v w _ _ _ _
  rw [hxi0, ansatzDelta_eq_auxK α C S a b u w hα hS hw hbaC,
    ansatzBeta_eq_mul_sqrt α C S a b v w hw hS, ansatzGamma_eq_mul_sqrt α C S a b w hw hS,
    ansatzLam_apply, potentialWExpr_apply,
    denomW_eq_neg_two_auxA_mul (α := α) (C := C) (ε := ε) (a := a) (b := b) hS,
    auxA_eq_sq_mul_sqrt, show Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) = K from rfl,
    show Real.sqrt ((1 - ε ^ 2) / α ^ 2) = L from rfl]
  change _ = -2 * D₀ * (w - _ / (-2 * (S ^ 2 * K) * D₀))
  rw [hD0_eq]; field_simp [hS, hK.ne', hD0', hden_w_ne]
  ring_nf; simp only [hK2]; field_simp [hS]; ring

/-- Equivalence between the corrected Bethe equations (Eqs. 3.10a–c) and the explicit
potential-parameter constraints (Eqs. 3.14a–b) together with Eq. (3.10a). -/
theorem isCorrectedBetheEquations_iff_vwExpr (α C S ε a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hbaC : b - a * C ≠ 0)
    (hε : ε ^ 2 ≤ 1)
    (hdenom : b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε ≠ 0) :
    IsCorrectedBetheEquations S (ansatzXi0 α C S ε a b u v w) (ansatzXi1 α C S ε a b u v w)
        (ansatzXi2 α C S ε a b u w) (ansatzDelta α C S a b u w) (ansatzLam α ε)
        (ansatzBeta α C S a b v w) roots ↔
      ansatzXi2 α C S ε a b u w + 2 * (n : ℝ) * ansatzLam α ε = 0 ∧
        v = potentialVExpr α C S ε a b u roots ∧ w = potentialWExpr α C S ε a b u v roots := by
  have h1 := xi1_eq_linear_v (u := u) (v := v) (roots := roots) hα hS hw hbaC hε hdenom
  have h0 := xi0_eq_linear_w (u := u) (v := v) (roots := roots) hα hS hw hbaC hε hdenom
  have hfac :
      -2 * (b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε) ≠ 0 :=
    mul_ne_zero (by norm_num) hdenom
  rw [isCorrectedBetheEquations_iff]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [h1, mul_eq_zero, or_iff_right hfac, sub_eq_zero]
  · rw [h0, mul_eq_zero, or_iff_right hfac, sub_eq_zero]

/-! ### 3. General Wavefunction (Eq. 3.15) and End-to-End Solution Theorems -/

/-- General Bethe-ansatz wavefunction $\rho_{1,n}(r) = e^{\Delta(r)} \mathcal{R}_{1,n}(r)$
from Eq. (3.15). -/
def generalWavefunction (α C S ε a b u v w : ℝ) {n : ℕ} (roots : Fin n → ℝ) (r : ℝ) : ℝ :=
  Real.exp (ansatzExponent (ansatzDelta α C S a b u w) (ansatzLam α ε)
    (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r) * (bethePoly roots).eval r

theorem generalWavefunction_def (α C S ε a b u v w : ℝ) {n : ℕ} (roots : Fin n → ℝ) (r : ℝ) :
    generalWavefunction α C S ε a b u v w roots r = Real.exp (ansatzExponent
      (ansatzDelta α C S a b u w) (ansatzLam α ε) (ansatzGamma α C S a b w)
      (ansatzBeta α C S a b v w) r) * (bethePoly roots).eval r := rfl

@[simp] theorem generalWavefunction_apply (α C S ε a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (r : ℝ) :
    generalWavefunction α C S ε a b u v w roots r = Real.exp (ansatzExponent
      (ansatzDelta α C S a b u w) (ansatzLam α ε) (ansatzGamma α C S a b w)
      (ansatzBeta α C S a b v w) r) * (bethePoly roots).eval r := rfl

/-- Explicit expansion of the exponent $\Delta(r)$ in Eq. (3.15) for
$r > 0$ and $w \neq 0$. -/
theorem ansatzExponent_eq_explicit (α C S ε a b u v w r : ℝ) (hr : 0 < r) (hw : w ≠ 0) :
    ansatzExponent (ansatzDelta α C S a b u w) (ansatzLam α ε)
        (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r =
      (3 / 2 + α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) /
          (2 * ansatzSigma α C S a b w * S ^ 2)) * Real.log r -
        ansatzSigma α C S a b w / r ^ 2 * (r * v / w + 1 / 2) -
        Real.sqrt ((1 - ε ^ 2) / α ^ 2) * r := by
  rw [ansatzExponent_apply, ansatzDelta_apply, ansatzLam_apply, ansatzGamma_apply,
    ansatzBeta_apply]
  field_simp [hr.ne', hw]; ring

/-- End-to-end solution theorem for Eq. (3.2) (`IsQuantumDiracEq`) from the explicit
potential constraints (Eqs. 3.14a–b) and explicit Bethe-ansatz root equations (Eq. 3.16)
for any energy $\epsilon$ solving Eq. (3.10a). -/
theorem isQuantumDiracEq_generalWavefunction_of_explicit (α C S ε a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hbaC : b - a * C ≠ 0)
    (hε : ε ^ 2 ≤ 1) (hxi2 : ansatzXi2 α C S ε a b u w + 2 * (n : ℝ) * ansatzLam α ε = 0)
    (hv : v = potentialVExpr α C S ε a b u roots)
    (hw_eq : w = potentialWExpr α C S ε a b u v roots)
    (hdenom : b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε ≠ 0)
    (h_inj : Function.Injective roots) (h_nz : ∀ i : Fin n, roots i ≠ 0)
    (hroots : betheRootExplicitEq α C S ε a b u v w roots) :
    IsQuantumDiracEq α C S ε a b u v w
      (generalWavefunction α C S ε a b u v w roots) (Set.Ioi 0) :=
  (gaugeReduction_iff_isZhangPolynomialEq α C S ε a b u v w
    (fun r ↦ (bethePoly roots).eval r) isOpen_Ioi Subset.rfl hα hS hw.ne hbaC hε).mpr
    (isZhangPolynomialEq_bethePoly_of_bethe S (ansatzXi0 α C S ε a b u v w)
      (ansatzXi1 α C S ε a b u v w) (ansatzXi2 α C S ε a b u w) (ansatzDelta α C S a b u w)
      (ansatzLam α ε) (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) roots h_inj h_nz
      ((isCorrectedBetheEquations_iff_vwExpr α C S ε a b u v w roots
        hα hS hw hbaC hε hdenom).mpr ⟨hxi2, hv, hw_eq⟩)
      ((betheRootExplicitEq_iff_isBetheRootSystem α C S ε a b u v w roots
        hα hS hw hbaC h_nz).mp hroots) (Set.Ioi 0))

/-- End-to-end solution theorem for Eq. (3.2) (`IsQuantumDiracEq`) using the closed-form
energy $\epsilon_n = \mathrm{generalEnergy}$ from Eq. (3.12). -/
theorem isQuantumDiracEq_generalWavefunction (plus : Bool) (α C S a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hu : u < 0)
    (hbaC : b - a * C ≠ 0) (hR : 0 ≤ generalEnergyRadicand α C S a b u n)
    (hsign : u * (a * generalEnergy plus α C S a b u n + b) ≤ 0)
    (hv : v = potentialVExpr α C S (generalEnergy plus α C S a b u n) a b u roots)
    (hw_eq : w = potentialWExpr α C S (generalEnergy plus α C S a b u n) a b u v roots)
    (hdenom : b - Real.sqrt (1 - generalEnergy plus α C S a b u n ^ 2) *
        Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * generalEnergy plus α C S a b u n ≠ 0)
    (h_inj : Function.Injective roots) (h_nz : ∀ i : Fin n, roots i ≠ 0)
    (hroots : betheRootExplicitEq α C S (generalEnergy plus α C S a b u n) a b u v w roots) :
    IsQuantumDiracEq α C S (generalEnergy plus α C S a b u n) a b u v w
      (generalWavefunction α C S (generalEnergy plus α C S a b u n) a b u v w roots)
      (Set.Ioi 0) :=
  isQuantumDiracEq_generalWavefunction_of_explicit α C S (generalEnergy plus α C S a b u n)
    a b u v w roots hα hS hw hbaC
    (generalEnergy_sq_le_one plus α C S a b u n hα hS hu hbaC hR)
    (generalEnergy_satisfies_bethe_eq1 plus α C S a b u w n hα hS hw hu hbaC hR hsign)
    hv hw_eq hdenom h_inj h_nz hroots

/-- End-to-end solution theorem for the reduced second-order Dirac equation (Eq. 2.10,
`IsReducedDiracEq`) on $(0, \infty)$ with $C = \cos(2\eta)$, $S = \sin(2\eta)$, and
`quantumCorrectedPotential u v w`. -/
theorem isReducedDiracEq_generalWavefunction (plus : Bool) (α η a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hS : Real.sin (2 * η) ≠ 0) (hw : w < 0) (hu : u < 0)
    (hbaC : b - a * Real.cos (2 * η) ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n)
    (hsign : u * (a * generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n + b) ≤ 0)
    (hv : v = potentialVExpr α (Real.cos (2 * η)) (Real.sin (2 * η))
      (generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n) a b u roots)
    (hw_eq : w = potentialWExpr α (Real.cos (2 * η)) (Real.sin (2 * η))
      (generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n) a b u v roots)
    (hdenom :
      b - Real.sqrt (1 - generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n ^ 2) *
          Real.sqrt ((b - a * Real.cos (2 * η)) ^ 2 / Real.sin (2 * η) ^ 2) +
        a * generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n ≠ 0)
    (h_inj : Function.Injective roots) (h_nz : ∀ i : Fin n, roots i ≠ 0)
    (hroots : betheRootExplicitEq α (Real.cos (2 * η)) (Real.sin (2 * η))
      (generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n) a b u v w roots) :
    IsReducedDiracEq α η (generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n)
      a b (quantumCorrectedPotential u v w)
      (generalWavefunction α (Real.cos (2 * η)) (Real.sin (2 * η))
        (generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n) a b u v w roots)
      (Set.Ioi 0) :=
  (isQuantumDiracEq_iff_isReducedDiracEq α η
      (generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n) a b u v w _
      (Set.Ioi 0) hS (fun _ hr ↦ hr.ne')).mp
    (isQuantumDiracEq_generalWavefunction plus α (Real.cos (2 * η)) (Real.sin (2 * η))
      a b u v w roots hα hS hw hu hbaC hR hsign hv hw_eq hdenom h_inj h_nz hroots)

/-- End-to-end solution theorem for the original first-order curved-spacetime radial Dirac
system (Eq. 2.5, `IsDiracRadialSystem`) on $(0, \infty)$, reconstructing the unrotated radial
components $(u_{\mathrm{rad}}, v_{\mathrm{rad}})$ from `generalWavefunction` and
`secondComponentFromFirst` via `isDiracRadialSystem_iff_isReducedDiracEq`. -/
theorem isDiracRadialSystem_generalWavefunction (plus : Bool) (α η κ a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hC : Real.cos (2 * η) ≠ 0) (hS : Real.sin (2 * η) ≠ 0)
    (hw : w < 0) (hu : u < 0) (hbaC : b - a * Real.cos (2 * η) ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n)
    (hsign : u * (a * generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n + b) ≤ 0)
    (hCε : Real.cos (2 * η) +
      generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n ≠ 0)
    (hv : v = potentialVExpr α (Real.cos (2 * η)) (Real.sin (2 * η))
      (generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n) a b u roots)
    (hw_eq : w = potentialWExpr α (Real.cos (2 * η)) (Real.sin (2 * η))
      (generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n) a b u v roots)
    (hdenom :
      b - Real.sqrt (1 - generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n ^ 2) *
          Real.sqrt ((b - a * Real.cos (2 * η)) ^ 2 / Real.sin (2 * η) ^ 2) +
        a * generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n ≠ 0)
    (h_inj : Function.Injective roots) (h_nz : ∀ i : Fin n, roots i ≠ 0)
    (hroots : betheRootExplicitEq α (Real.cos (2 * η)) (Real.sin (2 * η))
      (generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n) a b u v w roots) :
    let ε := generalEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u n
    let z := quantumCorrectedPotential u v w
    let V := fun r ↦ a * z r
    let U := fun r ↦ b * z r
    let ρ₁ := generalWavefunction α (Real.cos (2 * η)) (Real.sin (2 * η)) ε a b u v w roots
    let ρ₂ := secondComponentFromFirst α η ε V U ρ₁
    let uRad := fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1
    let vRad := fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2
    IsDiracRadialSystem α κ ε V U (diracVectorPotential α η κ V U) uRad vRad (Set.Ioi 0) := by
  intro ε z V U ρ₁ ρ₂ uRad vRad
  have hcs : Real.cos η ^ 2 + Real.sin η ^ 2 = 1 := Real.cos_sq_add_sin_sq η
  have hrot1 : (fun r ↦ (rotatedSpinorComponents η uRad vRad r).1) = ρ₁ := by
    funext r; simp only [rotatedSpinorComponents_fst, rotatedSpinorComponents_snd, uRad, vRad,
      Real.cos_neg, Real.sin_neg]; linear_combination ρ₁ r * hcs
  have hiff := isDiracRadialSystem_iff_isReducedDiracEq α η κ ε a b z uRad vRad isOpen_Ioi hα hC
    hS hCε fun _ hr ↦ (hasDerivAt_quantumCorrectedPotential u v w hr.ne').differentiableAt
  dsimp only at hiff; rw [hrot1] at hiff
  refine hiff.mpr ⟨isReducedDiracEq_generalWavefunction plus α η a b u v w roots hα hS hw hu
    hbaC hR hsign hv hw_eq hdenom h_inj h_nz hroots, fun r _ ↦ ?_⟩
  simp only [rotatedSpinorComponents_fst, rotatedSpinorComponents_snd, uRad, vRad,
    Real.cos_neg, Real.sin_neg]; linear_combination ρ₂ r * hcs

/-! ### 4. Boundary Decay at $0^+$, $\infty$, and $L^2((0, \infty))$ Normalizability -/

private lemma tendsto_rpow_mul_exp_neg_mul_poly_atTop (δ b : ℝ) (hb : 0 < b) (P : ℝ[X]) :
    Filter.Tendsto (fun r : ℝ ↦ r ^ δ * Real.exp (-b * r) * P.eval r) Filter.atTop (𝓝 0) := by
  have hev : (fun r : ℝ ↦ r ^ δ * Real.exp (-b * r) * P.eval r) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ ∑ i ∈ P.support, P.coeff i * (r ^ (δ + (i : ℝ)) * Real.exp (-b * r)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.rpow_add hr, Real.rpow_natCast]; ring
  have hsum := tendsto_finsetSum P.support fun i _ ↦
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (δ + (i : ℝ)) b hb).const_mul (P.coeff i)
  exact Filter.Tendsto.congr' hev.symm (by simpa using hsum)

private lemma tendsto_exp_inv_quad_atTop (c₁ c₂ : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ Real.exp (c₁ / r ^ 2 + c₂ / r)) Filter.atTop (𝓝 1) := by
  have h0 : Filter.Tendsto (fun r : ℝ ↦ c₁ / r ^ 2 + c₂ / r) Filter.atTop (𝓝 0) := by
    simpa using Filter.Tendsto.add
      ((tendsto_const_nhds (x := c₁)).div_atTop (tendsto_pow_atTop (n := 2) (by norm_num)))
      ((tendsto_const_nhds (x := c₂)).div_atTop Filter.tendsto_id)
  simpa [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0

private lemma tendsto_ansatz_nhdsGT_zero (δ lam γ β : ℝ) (hγ : γ < 0) (P : ℝ[X]) :
    Filter.Tendsto (fun r : ℝ ↦ Real.exp (ansatzExponent δ lam γ β r) * P.eval r)
      (𝓝[>] 0) (𝓝 0) := by
  have hcore_top : Filter.Tendsto (fun y : ℝ ↦ y ^ (-δ) * Real.exp (γ * y ^ 2 + β * y))
      Filter.atTop (𝓝 0) := by
    have hlin : Filter.Tendsto (fun y : ℝ ↦ γ / 2 * y + β) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atBot_add (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith))
        tendsto_const_nhds
    refine squeeze_zero' ?_ ?_
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-δ) (-γ / 2) (by linarith))
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
      exact mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hlin.eventually_le_atBot 0] with
        y hy1 hyβ
      have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
      have hy2 : y ≤ y ^ 2 := le_self_pow₀ hy1 (by norm_num)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith [mul_nonpos_of_nonneg_of_nonpos hy0.le hyβ,
          mul_le_mul_of_nonpos_left hy2 (by linarith : γ / 2 ≤ 0)]))
        (Real.rpow_nonneg hy0.le _)
  have hcore_zero : Filter.Tendsto (fun r : ℝ ↦ r ^ δ * Real.exp (γ / r ^ 2 + β / r))
      (𝓝[>] 0) (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ (hcore_top.comp (tendsto_inv_nhdsGT_zero :
      Filter.Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0) Filter.atTop))
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    dsimp only [Function.comp_def]; rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv,
      show γ * (r⁻¹) ^ 2 + β * r⁻¹ = γ / r ^ 2 + β / r by ring]
  have hrest : Filter.Tendsto (fun r : ℝ ↦ Real.exp (lam * r) * P.eval r)
      (𝓝[>] 0) (𝓝 (Real.exp (lam * 0) * P.eval 0)) := Filter.Tendsto.mono_left
    (((Real.continuous_exp.comp (continuous_const_mul lam)).mul P.continuous).tendsto 0)
    nhdsWithin_le_nhds
  have hprod := hcore_zero.mul hrest; rw [zero_mul] at hprod
  refine Filter.Tendsto.congr' ?_ hprod
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [exp_ansatzExponent_eq hr, Real.exp_add (γ / r ^ 2 + β / r) (lam * r)]; ring

private lemma tendsto_ansatz_atTop (δ lam γ β : ℝ) (hlam : lam < 0) (P : ℝ[X]) :
    Filter.Tendsto (fun r : ℝ ↦ Real.exp (ansatzExponent δ lam γ β r) * P.eval r)
      Filter.atTop (𝓝 0) := by
  have hprod := (tendsto_rpow_mul_exp_neg_mul_poly_atTop δ (-lam) (neg_pos.mpr hlam) P).mul
    (tendsto_exp_inv_quad_atTop γ β)
  rw [zero_mul] at hprod
  refine Filter.Tendsto.congr' ?_ hprod
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  rw [exp_ansatzExponent_eq hr, show γ / r ^ 2 + β / r + lam * r =
    -(-lam) * r + (γ / r ^ 2 + β / r) by ring, Real.exp_add (-(-lam) * r) (γ / r ^ 2 + β / r)]
  ring

private lemma ansatz_memLp_two (δ lam γ β : ℝ) (hγ : γ < 0) (hlam : lam < 0) (P : ℝ[X]) :
    MeasureTheory.MemLp (fun r : ℝ ↦ Real.exp (ansatzExponent δ lam γ β r) * P.eval r) 2
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (ansatzExponent δ lam γ β r) * P.eval r
  have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
    Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx
  have harg : ContinuousOn (ansatzExponent δ lam γ β) (Set.Ioi 0) := by
    rw [show ansatzExponent δ lam γ β = fun r ↦ δ * Real.log r + γ / r ^ 2 + β / r + lam * r
      from funext (ansatzExponent_apply δ lam γ β)]
    exact (((continuousOn_const.mul hlog).add
      (continuousOn_const.div (continuousOn_pow 2) fun _ hx ↦ pow_ne_zero 2 (ne_of_gt hx))).add
      (continuousOn_const.div continuousOn_id fun _ hx ↦ ne_of_gt hx)).add
      (continuous_const_mul lam).continuousOn
  have hcont_Ioi : ContinuousOn ψ (Set.Ioi 0) :=
    (Real.continuous_exp.comp_continuousOn harg).mul P.continuousOn
  rw [MeasureTheory.memLp_two_iff_integrable_sq
    (hcont_Ioi.aestronglyMeasurable measurableSet_Ioi)]
  change IntegrableOn (fun r : ℝ ↦ ψ r ^ 2) (Set.Ioi 0)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · let φ : ℝ → ℝ := fun r ↦ if 0 < r then ψ r else 0
    have hcont_Icc : ContinuousOn φ (Set.Icc 0 1) := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · refine ContinuousWithinAt.mono ?_ Set.Icc_subset_Ici_self
        rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
        refine Filter.Tendsto.congr' ?_ (tendsto_ansatz_nhdsGT_zero δ lam γ β hγ P)
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); dsimp only [φ]; split_ifs; rfl
      · have heq : φ =ᶠ[𝓝 x] ψ :=
          (isOpen_Ioi.eventually_mem hx_pos).mono fun r (hr : 0 < r) ↦ by
            dsimp only [φ]; split_ifs; rfl
        exact ((hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hx_pos)).congr_of_eventuallyEq
          heq).continuousWithinAt
    refine ((hcont_Icc.pow 2).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
    dsimp only [Pi.pow_apply, φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h]
  · have hcont_Ici : ContinuousOn (fun r : ℝ ↦ ψ r ^ 2) (Set.Ici 1) :=
      (hcont_Ioi.pow 2).mono (fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx)
    have hpre_tend : Filter.Tendsto (fun r : ℝ ↦
        (r ^ (2 * δ) * Real.exp (-(-lam) * r) * (P ^ 2).eval r) *
          Real.exp (2 * γ / r ^ 2 + 2 * β / r)) Filter.atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_rpow_mul_exp_neg_mul_poly_atTop (2 * δ) (-lam)
        (neg_pos.mpr hlam) (P ^ 2)).mul (tendsto_exp_inv_quad_atTop (2 * γ) (2 * β))
    have hbigO : (fun r : ℝ ↦ ψ r ^ 2) =O[Filter.atTop] fun r : ℝ ↦ Real.exp (-(-lam) * r) := by
      refine ((hpre_tend.isBigO_one ℝ).mul
        (Asymptotics.isBigO_refl (fun r : ℝ ↦ Real.exp (-(-lam) * r)) Filter.atTop)).congr'
        ?_ (Filter.Eventually.of_forall fun _ ↦ one_mul _)
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      have hexp : Real.exp (-(-lam) * r) * Real.exp (2 * γ / r ^ 2 + 2 * β / r) *
          Real.exp (-(-lam) * r) = Real.exp ((2 : ℕ) * (γ / r ^ 2 + β / r + lam * r)) := by
        rw [← Real.exp_add, ← Real.exp_add]; push_cast; congr 1; ring
      have hrpow : (r ^ δ) ^ 2 = r ^ (2 * δ) := by rw [sq, ← Real.rpow_add hr, ← two_mul]
      dsimp only [ψ]
      rw [exp_ansatzExponent_eq hr, mul_pow, mul_pow, ← Real.exp_nat_mul, hrpow,
        Polynomial.eval_pow, ← hexp]; ring
    exact integrable_of_isBigO_exp_neg (neg_pos.mpr hlam) hcont_Ici hbigO

/-- Decay at $0^+$ for `generalWavefunction` (valid for any $\beta \in \mathbb{R}$, including
$\beta > 0$, because $\gamma < 0$ dominates $\gamma/r^2 + \beta/r$ as $r \to 0^+$). -/
theorem tendsto_generalWavefunction_nhdsGT_zero (α C S ε a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hbaC : b - a * C ≠ 0) :
    Filter.Tendsto (generalWavefunction α C S ε a b u v w roots) (𝓝[>] 0) (𝓝 0) :=
  tendsto_ansatz_nhdsGT_zero (ansatzDelta α C S a b u w) (ansatzLam α ε)
    (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) (ansatzGamma_neg hα hS hw.ne hbaC)
    (bethePoly roots)

/-- Decay at $+\infty$ for `generalWavefunction` when $\alpha \neq 0$ and $|\epsilon| < 1$. -/
theorem tendsto_generalWavefunction_atTop (α C S ε a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hε : |ε| < 1) :
    Filter.Tendsto (generalWavefunction α C S ε a b u v w roots) Filter.atTop (𝓝 0) :=
  tendsto_ansatz_atTop (ansatzDelta α C S a b u w) (ansatzLam α ε)
    (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) (ansatzLam_neg hα hε) (bethePoly roots)

/-- $L^2((0, \infty))$ square-integrability of `generalWavefunction` for bound states
$|\epsilon| < 1$ with $w < 0$ and nonvanishing structural parameters. -/
theorem generalWavefunction_memLp_two (α C S ε a b u v w : ℝ) {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hbaC : b - a * C ≠ 0)
    (hε : |ε| < 1) :
    MeasureTheory.MemLp (generalWavefunction α C S ε a b u v w roots) 2
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
  ansatz_memLp_two (ansatzDelta α C S a b u w) (ansatzLam α ε) (ansatzGamma α C S a b w)
    (ansatzBeta α C S a b v w) (ansatzGamma_neg hα hS hw.ne hbaC) (ansatzLam_neg hα hε)
    (bethePoly roots)

/-- Every bound-state solution produced from `generalEnergy` with $u(a \epsilon_n + b) \neq 0$
lies in $L^2((0, \infty))$. -/
theorem generalWavefunction_generalEnergy_memLp_two (plus : Bool) (α C S a b u v w : ℝ)
    {n : ℕ} (roots : Fin n → ℝ) (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hu : u < 0)
    (hbaC : b - a * C ≠ 0) (hR : 0 ≤ generalEnergyRadicand α C S a b u n)
    (hne : u * (a * generalEnergy plus α C S a b u n + b) ≠ 0) :
    MeasureTheory.MemLp
      (generalWavefunction α C S (generalEnergy plus α C S a b u n) a b u v w roots) 2
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
  generalWavefunction_memLp_two α C S (generalEnergy plus α C S a b u n) a b u v w roots
    hα hS hw hbaC (generalEnergy_abs_lt_one plus α C S a b u n hα hS hu hbaC hR hne)

end Papers.arxiv_2408_10598
