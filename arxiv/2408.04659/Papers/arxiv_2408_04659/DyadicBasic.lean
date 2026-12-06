module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei A Mailybaev, "RG approach to the
   inviscid limit for shell models of turbulence", arXiv:2408.04659,
   https://arxiv.org/abs/2408.04659v2, DOI: https://doi.org/10.1088/1361-6544/adf407. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Ideal and Viscous Dyadic Shell Models, Scaling Symmetries, and the RG Operator

This module formalizes under standard Lean axioms the foundational definitions, symmetries,
regularized flow-map framework, renormalization group (RG) operator, and canonical regularization
theory for the Desnyansky--Novikov dyadic shell model of turbulence from Alexei A. Mailybaev,
*RG approach to the inviscid limit for shell models of turbulence* (`arXiv:2408.04659v2`).

Positive shell indices $n \ge 1$ are represented using `0`-indexed sequences `ℕ → ℝ`, so index
`k : ℕ` corresponds to shell $n = k + 1$ (`a 0` is shell $n = 1$ with wavenumber
$k_1 = \lambda^1$, and `a k` is shell $n = k + 1$ with wavenumber $k_{k+1} = \lambda^{k+1}$).

## Main declarations

* **Scales, wavenumbers, coupling, vector fields, energy, and scaling operators**:
  `wavenumber`, `dyadicWavenumber`, `shellScale`, `dyadicCoupling`, `shellPrev`,
  `dyadicShellField`, `viscousDyadicShellField`, `HasFiniteShellEnergy`, `shellEnergy`,
  `scaleUp`, `scaleDown`, `firstShellVec`, `prependShell`, `timeScaleTraj`,
  `timeScaleBoundary`, `timeShiftBoundary`.
* **Ideal and viscous dyadic initial-boundary value problems and symmetries**:
  `IsIdealDyadicShellAt`, `IsIdealDyadicSolution`, `IsViscousDyadicSolution`,
  `isIdealDyadicShellAt_scaleUp_iff`, `isIdealDyadicShellAt_prependShell_succ_iff`,
  `IsIdealDyadicSolution.scaleUp`, `IsIdealDyadicShellAt.timeScale`,
  `IsIdealDyadicSolution.timeScale`, `IsViscousDyadicSolution.timeScale`,
  `not_isViscousDyadicSolution_timeScale_of_ne_zero`, `k41Seq`, `viscousStationarySeq`.
* **Regularized flow maps, $N$-level regularizations, renormalizability, and RG operator**:
  `ShellFlowMap`, `ShellFlowMap.traj`, `ShellFlowMap.ofRawFlow`, `timeScaleFlowMap`,
  `IsNLevelRegularization`, `IsRGShellOneSol`, `IsRenormalizable`, `rgShellOneSol`,
  `rgOp`, `isNLevelRegularization_rgOp`, `IsTimeScaleInvariant`, `rescaledAuxTraj`,
  `rescaledAuxTraj_eq_of_isTimeScaleInvariant`, `isTimeScaleInvariant_rgOp`.
* **Iterated RG dynamics, canonical regularizations, and concrete flow-map witnesses**:
  `IsRenormalizableUpTo`, `rgIterate`, `IsInfinitelyRenormalizable`, `rgIter`,
  `IsCanonicalRegularization`, `isCanonicalRegularization_iff`,
  `isNLevelRegularization_rgIter`, `isCanonicalRegularization_of_tower`,
  `staticFlowMap`, `rgStaticFlowMap`.

## Source correspondence

* Section 2, Eqs. (2.1)--(2.8):
  wavenumbers, scales, dyadic coupling, ideal and viscous shell equations, finite energy, space
  scaling (`scaleUp`, `scaleDown`), time scaling (`timeScaleTraj`, `timeScaleBoundary`), and
  breaking of fixed-viscosity time-scale invariance by the linear viscous term.
* Section 3, Eqs. (3.1)--(3.7), Definition 1, Proposition 1, and Definition 2:
  `ShellFlowMap`, `IsNLevelRegularization`, `IsRenormalizable`, `rgOp`,
  `isNLevelRegularization_rgOp`, `IsTimeScaleInvariant`, `rescaledAuxTraj`,
  `isTimeScaleInvariant_rgOp`, `IsCanonicalRegularization`, `isCanonicalRegularization_iff`,
  and `isNLevelRegularization_rgIter`.

## Formalization Notes

`ShellFlowMap`, `IsNLevelRegularization`, `IsRenormalizable`, and `IsTimeScaleInvariant` are
defined on finite-energy initial conditions `HasFiniteShellEnergy a` ($\ell^2$) and $C^1$
boundary functions `ContDiffOn ℝ 1 b (Ici 0)`, matching Section 2--3 of the source paper.
-/

public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2408_04659

theorem continuousOn_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun s ↦ c * f s) (Ici 0) :=
  continuousOn_const.mul hf

theorem contDiffOn_one_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ContDiffOn ℝ 1 (fun s ↦ c * f s) (Ici 0) :=
  contDiffOn_const.mul hf

theorem contDiffOn_one_of_hasDerivWithinAt {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (g t) (Ici 0) t)
    (hg : ContinuousOn g (Ici 0)) : ContDiffOn ℝ 1 f (Ici 0) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
    ⟨fun t ht ↦ (hd t ht).differentiableWithinAt,
      hg.congr (fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht))⟩

/-! ## Scales, Wavenumbers, Dyadic Coupling, Energy, and Scaling Operators -/

/-- Wavenumber $k_{k+1} = \lambda^{k+1}$ of the `0`-indexed shell `k` ($n = k + 1$). -/
@[expose] def wavenumber (lam : ℝ) (k : ℕ) : ℝ := lam ^ (k + 1)
theorem wavenumber_def (lam : ℝ) (k : ℕ) : wavenumber lam k = lam ^ (k + 1) := rfl
@[simp, grind =] theorem wavenumber_zero (lam : ℝ) : wavenumber lam 0 = lam := pow_one lam

@[simp, grind =] theorem wavenumber_succ (lam : ℝ) (k : ℕ) :
    wavenumber lam (k + 1) = lam * wavenumber lam k := by simp [wavenumber, pow_succ']
theorem wavenumber_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : 0 < wavenumber lam k :=
  pow_pos hlam (k + 1)
theorem wavenumber_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) : wavenumber lam k ≠ 0 :=
  pow_ne_zero (k + 1) hlam

/-- Dyadic wavenumber $k_{k+1} = 2^{k+1}$ for the standard inter-shell ratio $\lambda = 2$. -/
@[expose] def dyadicWavenumber (k : ℕ) : ℝ := wavenumber 2 k
theorem dyadicWavenumber_def (k : ℕ) : dyadicWavenumber k = wavenumber 2 k := rfl
@[simp, grind =] theorem dyadicWavenumber_eq (k : ℕ) : dyadicWavenumber k = (2 : ℝ) ^ (k + 1) := rfl
theorem dyadicWavenumber_zero : dyadicWavenumber 0 = 2 := wavenumber_zero 2
theorem dyadicWavenumber_succ (k : ℕ) : dyadicWavenumber (k + 1) = 2 * dyadicWavenumber k :=
  wavenumber_succ 2 k
theorem dyadicWavenumber_pos (k : ℕ) : 0 < dyadicWavenumber k := wavenumber_pos two_pos k

/-- Geometric length scale $l_{k+1} = \lambda^{-(k+1)}$ of the `0`-indexed shell `k`. -/
@[expose] noncomputable def shellScale (lam : ℝ) (k : ℕ) : ℝ := lam ^ (-(k + 1 : ℤ))
theorem shellScale_def (lam : ℝ) (k : ℕ) : shellScale lam k = lam ^ (-(k + 1 : ℤ)) := rfl

theorem shellScale_eq_inv_wavenumber (lam : ℝ) (k : ℕ) :
    shellScale lam k = (wavenumber lam k)⁻¹ := by
  have hcast : (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [shellScale, hcast, zpow_neg, zpow_natCast, wavenumber]

theorem wavenumber_mul_shellScale {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    wavenumber lam k * shellScale lam k = 1 := by
  rw [shellScale_eq_inv_wavenumber, mul_inv_cancel₀ (wavenumber_ne_zero hlam k)]

theorem shellScale_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : 0 < shellScale lam k := by
  rw [shellScale_eq_inv_wavenumber]; exact inv_pos.mpr (wavenumber_pos hlam k)

/-- Quadratic Desnyansky--Novikov coupling
$f(u_{\mathrm{prev}}, u_{\mathrm{curr}}, u_{\mathrm{next}}) =
u_{\mathrm{prev}}^2 - \lambda u_{\mathrm{curr}} u_{\mathrm{next}}$. -/
@[expose] def dyadicCoupling (lam uPrev uCurr uNext : ℝ) : ℝ := uPrev ^ 2 - lam * uCurr * uNext
theorem dyadicCoupling_def (lam uPrev uCurr uNext : ℝ) :
    dyadicCoupling lam uPrev uCurr uNext = uPrev ^ 2 - lam * uCurr * uNext := rfl
@[simp, grind =] theorem dyadicCoupling_zero (lam : ℝ) : dyadicCoupling lam 0 0 0 = 0 := by
  simp [dyadicCoupling]

/-- Quadratic homogeneity of the dyadic shell coupling. -/
theorem dyadicCoupling_smul (lam α x y z : ℝ) :
    dyadicCoupling lam (α * x) (α * y) (α * z) = α ^ 2 * dyadicCoupling lam x y z := by
  simp only [dyadicCoupling]; ring

/-- Predecessor shell value $u_{(k+1)-1}$ for `0`-indexed shell `k`, equal to `b₀` at `k = 0`
($n = 1$) and `u m` at `k = m + 1` ($n = m + 2$). -/
@[expose] def shellPrev (b₀ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => b₀
  | k + 1 => u k
theorem shellPrev_def (b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    shellPrev b₀ u k = match k with | 0 => b₀ | m + 1 => u m := rfl
@[simp, grind =] theorem shellPrev_zero (b₀ : ℝ) (u : ℕ → ℝ) : shellPrev b₀ u 0 = b₀ := rfl
@[simp, grind =] theorem shellPrev_succ (b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    shellPrev b₀ u (k + 1) = u k := rfl
@[simp] theorem shellPrev_smul (α b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    shellPrev (α * b₀) (α • u) k = α * shellPrev b₀ u k := by cases k <;> rfl

/-- Ideal dyadic right-hand side $k_{k+1} f(u_k, u_{k+1}, u_{k+2})$ at `0`-indexed shell `k`
with boundary value $u_0 = b_0$. -/
@[expose] def dyadicShellField (lam b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  wavenumber lam k * dyadicCoupling lam (shellPrev b₀ u k) (u k) (u (k + 1))
theorem dyadicShellField_def (lam b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    dyadicShellField lam b₀ u k =
      wavenumber lam k * dyadicCoupling lam (shellPrev b₀ u k) (u k) (u (k + 1)) := rfl
@[simp, grind =] theorem dyadicShellField_zero (lam b₀ : ℝ) (u : ℕ → ℝ) :
    dyadicShellField lam b₀ u 0 = wavenumber lam 0 * dyadicCoupling lam b₀ (u 0) (u 1) := rfl
theorem dyadicShellField_succ (lam b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    dyadicShellField lam b₀ u (k + 1) =
      wavenumber lam (k + 1) * dyadicCoupling lam (u k) (u (k + 1)) (u (k + 2)) := rfl

/-- Quadratic homogeneity of the ideal dyadic vector field under amplitude rescaling. -/
theorem dyadicShellField_smul (lam α b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    dyadicShellField lam (α * b₀) (α • u) k = α ^ 2 * dyadicShellField lam b₀ u k := by
  simp only [dyadicShellField, shellPrev_smul, Pi.smul_apply, smul_eq_mul, dyadicCoupling_smul]
  ring

/-- Viscous dyadic right-hand side $k_{k+1} f_{k+1} - \nu k_{k+1}^2 u_{k+1}$ at `0`-indexed shell
`k` with viscosity `ν` and boundary value `b₀`. -/
@[expose] def viscousDyadicShellField (lam ν b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  dyadicShellField lam b₀ u k - ν * (wavenumber lam k) ^ 2 * u k
theorem viscousDyadicShellField_def (lam ν b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    viscousDyadicShellField lam ν b₀ u k =
      dyadicShellField lam b₀ u k - ν * (wavenumber lam k) ^ 2 * u k := rfl
@[simp, grind =] theorem viscousDyadicShellField_zero_visc (lam b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    viscousDyadicShellField lam 0 b₀ u k = dyadicShellField lam b₀ u k := by
  simp [viscousDyadicShellField]

/-- Under amplitude rescaling by `α`, the viscous dyadic vector field rescales homogeneously of
degree `2` when viscosity is simultaneously rescaled to `α * ν`. -/
theorem viscousDyadicShellField_smul (lam ν α b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    viscousDyadicShellField lam (α * ν) (α * b₀) (α • u) k =
      α ^ 2 * viscousDyadicShellField lam ν b₀ u k := by
  simp only [viscousDyadicShellField, dyadicShellField_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Discrepancy quantifying how the viscous dyadic vector field breaks quadratic homogeneity at
fixed viscosity `ν` when `α ≠ 1`. -/
theorem viscousDyadicShellField_timeScale_diff (lam ν α b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    viscousDyadicShellField lam ν (α * b₀) (α • u) k -
        α ^ 2 * viscousDyadicShellField lam ν b₀ u k =
      α * (α - 1) * ν * (wavenumber lam k) ^ 2 * u k := by
  simp only [viscousDyadicShellField, dyadicShellField_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Square-summability ($\sum_{n \ge 1} a_n^2 < \infty$) of a shell sequence `a : ℕ → ℝ`. -/
@[expose] def HasFiniteShellEnergy (a : ℕ → ℝ) : Prop := Summable (fun k ↦ (a k) ^ 2)
theorem hasFiniteShellEnergy_def (a : ℕ → ℝ) :
    HasFiniteShellEnergy a = Summable (fun k ↦ (a k) ^ 2) := rfl
@[grind =] theorem hasFiniteShellEnergy_iff {a : ℕ → ℝ} :
    HasFiniteShellEnergy a ↔ Summable (fun k ↦ (a k) ^ 2) := Iff.rfl

/-- Total shell kinetic energy $E(a) = \sum_{n \ge 1} a_n^2$. -/
@[expose] noncomputable def shellEnergy (a : ℕ → ℝ) : ℝ := ∑' k, (a k) ^ 2
theorem shellEnergy_def (a : ℕ → ℝ) : shellEnergy a = ∑' k, (a k) ^ 2 := rfl
theorem shellEnergy_nonneg (a : ℕ → ℝ) : 0 ≤ shellEnergy a := tsum_nonneg (fun k ↦ sq_nonneg (a k))
@[simp] theorem shellEnergy_zero : shellEnergy 0 = 0 := by simp [shellEnergy]
theorem sq_le_shellEnergy {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) (k : ℕ) :
    (a k) ^ 2 ≤ shellEnergy a := ha.le_tsum k (fun m _ ↦ sq_nonneg (a m))

/-- Upward spatial scaling operator $S^+ a = (\lambda a_2, \lambda a_3, \ldots)$. -/
@[expose] def scaleUp (lam : ℝ) (a : ℕ → ℝ) : ℕ → ℝ := fun k ↦ lam * a (k + 1)
theorem scaleUp_def (lam : ℝ) (a : ℕ → ℝ) : scaleUp lam a = fun k ↦ lam * a (k + 1) := rfl
@[simp, grind =] theorem scaleUp_apply (lam : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    scaleUp lam a k = lam * a (k + 1) := rfl
theorem scaleUp_smul (lam α : ℝ) (a : ℕ → ℝ) : scaleUp lam (α • a) = α • scaleUp lam a := by
  ext k; simp [scaleUp, mul_left_comm]

/-- Downward spatial scaling operator $S^- a = (0, a_1 / \lambda, a_2 / \lambda, \ldots)$. -/
@[expose] noncomputable def scaleDown (lam : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => a k / lam
theorem scaleDown_def (lam : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    scaleDown lam a k = match k with | 0 => 0 | m + 1 => a m / lam := rfl
@[simp, grind =] theorem scaleDown_zero (lam : ℝ) (a : ℕ → ℝ) : scaleDown lam a 0 = 0 := rfl
@[simp, grind =] theorem scaleDown_succ (lam : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    scaleDown lam a (k + 1) = a k / lam := rfl

/-- Sequence `(u₁, 0, 0, ...)` supported solely at the first shell (`k = 0`). -/
@[expose] def firstShellVec (u₁ : ℝ) : ℕ → ℝ
  | 0 => u₁
  | _ + 1 => 0
theorem firstShellVec_def (u₁ : ℝ) (k : ℕ) :
    firstShellVec u₁ k = match k with | 0 => u₁ | _ + 1 => 0 := rfl
@[simp, grind =] theorem firstShellVec_zero (u₁ : ℝ) : firstShellVec u₁ 0 = u₁ := rfl
@[simp, grind =] theorem firstShellVec_succ (u₁ : ℝ) (k : ℕ) : firstShellVec u₁ (k + 1) = 0 := rfl

/-- Reconstruction operator $(u_1, \tilde{u}_1 / \lambda, \tilde{u}_2 / \lambda, \ldots)$. -/
@[expose] noncomputable def prependShell (u₁ : ℝ) (uTilde : ℕ → ℝ) (lam : ℝ) : ℕ → ℝ
  | 0 => u₁
  | k + 1 => uTilde k / lam
theorem prependShell_def (u₁ : ℝ) (uTilde : ℕ → ℝ) (lam : ℝ) (k : ℕ) :
    prependShell u₁ uTilde lam k = match k with | 0 => u₁ | m + 1 => uTilde m / lam := rfl
@[simp, grind =] theorem prependShell_zero (u₁ : ℝ) (uTilde : ℕ → ℝ) (lam : ℝ) :
    prependShell u₁ uTilde lam 0 = u₁ := rfl
@[simp, grind =] theorem prependShell_succ (u₁ : ℝ) (uTilde : ℕ → ℝ) (lam : ℝ) (k : ℕ) :
    prependShell u₁ uTilde lam (k + 1) = uTilde k / lam := rfl

/-- Decomposition $S^- \tilde{u} + (u_1, 0, 0, \ldots)$ of `prependShell`. -/
theorem prependShell_eq_add_scaleDown (u₁ : ℝ) (uTilde : ℕ → ℝ) (lam : ℝ) :
    prependShell u₁ uTilde lam = scaleDown lam uTilde + firstShellVec u₁ := by
  ext (_ | k) <;> simp

theorem prependShell_smul {lam : ℝ} (α u₁ : ℝ) (uTilde : ℕ → ℝ) :
    prependShell (α * u₁) (α • uTilde) lam = α • prependShell u₁ uTilde lam := by
  ext (_ | k); · rfl
  · simp [mul_div_assoc]

@[simp] theorem scaleUp_scaleDown {lam : ℝ} (hlam : lam ≠ 0) (a : ℕ → ℝ) :
    scaleUp lam (scaleDown lam a) = a := by ext k; simp [scaleUp, mul_div_cancel₀ _ hlam]

@[simp] theorem scaleUp_prependShell {lam : ℝ} (hlam : lam ≠ 0) (u₁ : ℝ) (uTilde : ℕ → ℝ) :
    scaleUp lam (prependShell u₁ uTilde lam) = uTilde := by
  ext k; simp [scaleUp, mul_div_cancel₀ _ hlam]

@[simp] theorem prependShell_scaleUp {lam : ℝ} (hlam : lam ≠ 0) (a : ℕ → ℝ) :
    prependShell (a 0) (scaleUp lam a) lam = a := by
  ext (_ | k); · rfl
  · simp [scaleUp, mul_div_cancel_left₀ _ hlam]

theorem scaleDown_scaleUp_zero (lam : ℝ) (a : ℕ → ℝ) : scaleDown lam (scaleUp lam a) 0 = 0 := rfl

theorem scaleDown_scaleUp_succ {lam : ℝ} (hlam : lam ≠ 0) (a : ℕ → ℝ) (k : ℕ) :
    scaleDown lam (scaleUp lam a) (k + 1) = a (k + 1) := by
  simp [scaleUp, mul_div_cancel_left₀ _ hlam]

/-- Action of $S^- S^+$: vanishes at shell `0` and fixes shells `k + 1` when `lam ≠ 0`. -/
theorem scaleDown_scaleUp {lam : ℝ} (hlam : lam ≠ 0) (a : ℕ → ℝ) :
    scaleDown lam (scaleUp lam a) 0 = 0 ∧
      ∀ k : ℕ, scaleDown lam (scaleUp lam a) (k + 1) = a (k + 1) :=
  ⟨rfl, scaleDown_scaleUp_succ hlam a⟩

/-- Preservation of finite shell kinetic energy under scalar rescaling. -/
theorem HasFiniteShellEnergy.smul {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) (α : ℝ) :
    HasFiniteShellEnergy (α • a) :=
  (ha.mul_left (α ^ 2)).congr (fun k ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Preservation of finite shell kinetic energy under `scaleUp`. -/
theorem HasFiniteShellEnergy.scaleUp {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) (lam : ℝ) :
    HasFiniteShellEnergy (Papers.arxiv_2408_04659.scaleUp lam a) :=
  (((summable_nat_add_iff 1).mpr ha).mul_left (lam ^ 2)).congr (fun k ↦ by
    simp only [scaleUp_apply]; ring)

/-- Preservation of finite shell kinetic energy under `scaleDown`. -/
theorem HasFiniteShellEnergy.scaleDown {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) (lam : ℝ) :
    HasFiniteShellEnergy (Papers.arxiv_2408_04659.scaleDown lam a) := by
  rw [HasFiniteShellEnergy, ← summable_nat_add_iff 1]
  exact (ha.mul_left (lam ^ 2)⁻¹).congr (fun k ↦ by simp only [scaleDown_succ]; ring)

/-- Preservation of finite shell kinetic energy under `prependShell`. -/
theorem HasFiniteShellEnergy.prependShell {uTilde : ℕ → ℝ} (hu : HasFiniteShellEnergy uTilde)
    (u₁ lam : ℝ) : HasFiniteShellEnergy (Papers.arxiv_2408_04659.prependShell u₁ uTilde lam) := by
  rw [HasFiniteShellEnergy, ← summable_nat_add_iff 1]
  exact (hu.mul_left (lam ^ 2)⁻¹).congr (fun k ↦ by simp only [prependShell_succ]; ring)

/-- Spatial-scaling identity relating `dyadicShellField` on `(λ u_1, S^+ u)` at shell `k` to `λ`
times `dyadicShellField` on `(b₀, u)` at shell `k + 1`. -/
theorem dyadicShellField_scaleUp (lam b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    dyadicShellField lam (lam * u 0) (scaleUp lam u) k =
      lam * dyadicShellField lam b₀ u (k + 1) := by
  have hprev : shellPrev (lam * u 0) (scaleUp lam u) k = lam * shellPrev b₀ u (k + 1) := by
    cases k <;> rfl
  simp only [dyadicShellField, hprev, scaleUp_apply, dyadicCoupling_smul, wavenumber_succ]; ring

/-- Time-rescaled shell trajectory $\tilde{u}(t) = \alpha u(\alpha t)$. -/
@[expose] def timeScaleTraj (α : ℝ) (u : ℝ → ℕ → ℝ) : ℝ → ℕ → ℝ := fun t k ↦ α * u (α * t) k
theorem timeScaleTraj_def (α : ℝ) (u : ℝ → ℕ → ℝ) :
    timeScaleTraj α u = fun t k ↦ α * u (α * t) k := rfl
@[simp, grind =] theorem timeScaleTraj_apply (α : ℝ) (u : ℝ → ℕ → ℝ) (t : ℝ) (k : ℕ) :
    timeScaleTraj α u t k = α * u (α * t) k := rfl
@[simp] theorem timeScaleTraj_zero (α : ℝ) (u : ℝ → ℕ → ℝ) : timeScaleTraj α u 0 = α • u 0 := by
  ext k; simp [timeScaleTraj]

/-- Time-rescaled boundary function $\tilde{b}(t) = \alpha b(\alpha t)$. -/
@[expose] def timeScaleBoundary (α : ℝ) (b : ℝ → ℝ) : ℝ → ℝ := fun t ↦ α * b (α * t)
theorem timeScaleBoundary_def (α : ℝ) (b : ℝ → ℝ) :
    timeScaleBoundary α b = fun t ↦ α * b (α * t) := rfl
@[simp, grind =] theorem timeScaleBoundary_apply (α : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    timeScaleBoundary α b t = α * b (α * t) := rfl
@[simp] theorem timeScaleBoundary_one (b : ℝ → ℝ) : timeScaleBoundary 1 b = b := by
  ext t; simp [timeScaleBoundary]
theorem timeScaleBoundary_mul (α β : ℝ) (b : ℝ → ℝ) :
    timeScaleBoundary α (timeScaleBoundary β b) = timeScaleBoundary (α * β) b := by
  ext t; simp only [timeScaleBoundary_apply, mul_assoc, mul_left_comm β α t]
theorem continuousOn_timeScaleBoundary {α : ℝ} (hα : 0 ≤ α) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici 0)) : ContinuousOn (timeScaleBoundary α b) (Ici 0) :=
  continuousOn_const.mul
    (hb.comp (continuousOn_const.mul continuousOn_id) (fun _ hs ↦ mul_nonneg hα hs))
theorem contDiffOn_timeScaleBoundary {α : ℝ} (hα : 0 ≤ α) {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Ici 0)) : ContDiffOn ℝ 1 (timeScaleBoundary α b) (Ici 0) :=
  contDiffOn_const.mul
    (hb.comp (contDiffOn_const.mul contDiffOn_id) (fun _ hs ↦ mul_nonneg hα hs))

/-- Time-shifted boundary function $b'(s) = b(t + s)$. -/
@[expose] def timeShiftBoundary (t : ℝ) (b : ℝ → ℝ) : ℝ → ℝ := fun s ↦ b (t + s)
theorem timeShiftBoundary_def (t : ℝ) (b : ℝ → ℝ) :
    timeShiftBoundary t b = fun s ↦ b (t + s) := rfl
@[simp, grind =] theorem timeShiftBoundary_apply (t : ℝ) (b : ℝ → ℝ) (s : ℝ) :
    timeShiftBoundary t b s = b (t + s) := rfl
@[simp] theorem timeShiftBoundary_zero (b : ℝ → ℝ) : timeShiftBoundary 0 b = b := by
  ext s; simp [timeShiftBoundary]
theorem timeShiftBoundary_add (t₁ t₂ : ℝ) (b : ℝ → ℝ) :
    timeShiftBoundary t₂ (timeShiftBoundary t₁ b) = timeShiftBoundary (t₁ + t₂) b := by
  ext s; simp [timeShiftBoundary, add_assoc]
theorem timeShiftBoundary_timeScaleBoundary {α : ℝ} (hα : α ≠ 0) (t : ℝ) (b : ℝ → ℝ) :
    timeShiftBoundary (t / α) (timeScaleBoundary α b) =
      timeScaleBoundary α (timeShiftBoundary t b) := by
  ext s; simp only [timeShiftBoundary_apply, timeScaleBoundary_apply, mul_add, mul_div_cancel₀ _ hα]
theorem continuousOn_timeShiftBoundary {t : ℝ} (ht : 0 ≤ t) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici 0)) : ContinuousOn (timeShiftBoundary t b) (Ici 0) :=
  hb.comp (continuousOn_const.add continuousOn_id) (fun _ hs ↦ add_nonneg ht hs)
theorem contDiffOn_timeShiftBoundary {t : ℝ} (ht : 0 ≤ t) {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Ici 0)) : ContDiffOn ℝ 1 (timeShiftBoundary t b) (Ici 0) :=
  hb.comp (contDiffOn_const.add contDiffOn_id) (fun _ hs ↦ add_nonneg ht hs)

/-! ## Ideal and Viscous Dyadic IBVPs, Symmetries, and Explicit Benchmark Solutions -/

/-- Predicate that a shell trajectory `u : ℝ → ℕ → ℝ` satisfies the ideal dyadic differential
equation at `0`-indexed shell `k` on `[0, ∞)` with boundary function `b : ℝ → ℝ`. -/
@[expose] def IsIdealDyadicShellAt (lam : ℝ) (b : ℝ → ℝ) (u : ℝ → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ t ∈ Ici 0, HasDerivWithinAt (fun s ↦ u s k) (dyadicShellField lam (b t) (u t) k) (Ici 0) t
theorem isIdealDyadicShellAt_def (lam : ℝ) (b : ℝ → ℝ) (u : ℝ → ℕ → ℝ) (k : ℕ) :
    IsIdealDyadicShellAt lam b u k =
      ∀ t ∈ Ici 0,
        HasDerivWithinAt (fun s ↦ u s k) (dyadicShellField lam (b t) (u t) k) (Ici 0) t := rfl
@[grind =] theorem isIdealDyadicShellAt_iff {lam : ℝ} {b : ℝ → ℝ} {u : ℝ → ℕ → ℝ} {k : ℕ} :
    IsIdealDyadicShellAt lam b u k ↔
      ∀ t ∈ Ici 0,
        HasDerivWithinAt (fun s ↦ u s k) (dyadicShellField lam (b t) (u t) k) (Ici 0) t := Iff.rfl
theorem IsIdealDyadicShellAt.continuousOn_shell {lam : ℝ} {b : ℝ → ℝ} {u : ℝ → ℕ → ℝ} {k : ℕ}
    (h : IsIdealDyadicShellAt lam b u k) : ContinuousOn (fun s ↦ u s k) (Ici 0) :=
  fun t ht ↦ (h t ht).continuousWithinAt

/-- Predicate that `u : ℝ → ℕ → ℝ` solves the ideal dyadic initial-boundary value problem on
`[0, ∞)` with initial sequence `a` and boundary function `b`. -/
@[expose] def IsIdealDyadicSolution (lam : ℝ) (a : ℕ → ℝ) (b : ℝ → ℝ) (u : ℝ → ℕ → ℝ) : Prop :=
  (∀ k, u 0 k = a k) ∧ ∀ k, IsIdealDyadicShellAt lam b u k
theorem isIdealDyadicSolution_def (lam : ℝ) (a : ℕ → ℝ) (b : ℝ → ℝ) (u : ℝ → ℕ → ℝ) :
    IsIdealDyadicSolution lam a b u =
      ((∀ k, u 0 k = a k) ∧ ∀ k, IsIdealDyadicShellAt lam b u k) := rfl
@[grind =] theorem isIdealDyadicSolution_iff {lam : ℝ} {a : ℕ → ℝ} {b : ℝ → ℝ} {u : ℝ → ℕ → ℝ} :
    IsIdealDyadicSolution lam a b u ↔
      (∀ k, u 0 k = a k) ∧ ∀ k, IsIdealDyadicShellAt lam b u k := Iff.rfl

/-- Predicate that `u : ℝ → ℕ → ℝ` solves the viscous dyadic initial-boundary value problem on
`[0, ∞)` with viscosity `ν`, initial sequence `a`, and boundary function `b`. -/
@[expose] def IsViscousDyadicSolution (lam ν : ℝ) (a : ℕ → ℝ) (b : ℝ → ℝ)
    (u : ℝ → ℕ → ℝ) : Prop :=
  (∀ k, u 0 k = a k) ∧
    ∀ k, ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun s ↦ u s k) (viscousDyadicShellField lam ν (b t) (u t) k) (Ici 0) t
theorem isViscousDyadicSolution_def (lam ν : ℝ) (a : ℕ → ℝ) (b : ℝ → ℝ) (u : ℝ → ℕ → ℝ) :
    IsViscousDyadicSolution lam ν a b u =
      ((∀ k, u 0 k = a k) ∧
        ∀ k, ∀ t ∈ Ici 0,
          HasDerivWithinAt (fun s ↦ u s k) (viscousDyadicShellField lam ν (b t) (u t) k)
            (Ici 0) t) := rfl
@[grind =] theorem isViscousDyadicSolution_iff {lam ν : ℝ} {a : ℕ → ℝ} {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} :
    IsViscousDyadicSolution lam ν a b u ↔
      (∀ k, u 0 k = a k) ∧
        ∀ k, ∀ t ∈ Ici 0,
          HasDerivWithinAt (fun s ↦ u s k) (viscousDyadicShellField lam ν (b t) (u t) k)
            (Ici 0) t := Iff.rfl
@[simp] theorem isViscousDyadicSolution_zero_visc_iff {lam : ℝ} {a : ℕ → ℝ} {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} :
    IsViscousDyadicSolution lam 0 a b u ↔ IsIdealDyadicSolution lam a b u := by
  simp [IsViscousDyadicSolution, IsIdealDyadicSolution, IsIdealDyadicShellAt]

/-- Forward spatial-scaling symmetry at a single shell. -/
theorem IsIdealDyadicShellAt.scaleUp {lam : ℝ} {b : ℝ → ℝ} {u : ℝ → ℕ → ℝ} {k : ℕ}
    (h : IsIdealDyadicShellAt lam b u (k + 1)) :
    IsIdealDyadicShellAt lam (fun t ↦ lam * u t 0) (fun t ↦ scaleUp lam (u t)) k := fun t ht ↦ by
  rw [dyadicShellField_scaleUp lam (b t) (u t) k]; exact (h t ht).const_mul lam

/-- Exact shell-by-shell equivalence of the ideal dyadic equation under `scaleUp` when `lam ≠ 0`. -/
theorem isIdealDyadicShellAt_scaleUp_iff {lam : ℝ} (hlam : lam ≠ 0) {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} {k : ℕ} :
    IsIdealDyadicShellAt lam (fun t ↦ lam * u t 0) (fun t ↦ scaleUp lam (u t)) k ↔
      IsIdealDyadicShellAt lam b u (k + 1) := by
  refine ⟨fun h t ht ↦ ?_, IsIdealDyadicShellAt.scaleUp⟩
  have hd := (h t ht).const_mul lam⁻¹
  rw [dyadicShellField_scaleUp lam (b t) (u t) k, inv_mul_cancel_left₀ hlam] at hd
  refine hd.congr (fun s _ ↦ ?_) ?_ <;> simp [scaleUp, inv_mul_cancel_left₀ hlam]

/-- Shell-by-shell equivalence for `prependShell (u₁ t) (uTilde t) lam` at shell `k + 1`. -/
theorem isIdealDyadicShellAt_prependShell_succ_iff {lam : ℝ} (hlam : lam ≠ 0) {b u₁ : ℝ → ℝ}
    {uTilde : ℝ → ℕ → ℝ} {k : ℕ} :
    IsIdealDyadicShellAt lam b (fun t ↦ prependShell (u₁ t) (uTilde t) lam) (k + 1) ↔
      IsIdealDyadicShellAt lam (fun t ↦ lam * u₁ t) uTilde k := by
  rw [← isIdealDyadicShellAt_scaleUp_iff hlam]; simp [scaleUp_prependShell hlam]

/-- Spatial-scaling symmetry of the full ideal dyadic initial-boundary value problem. -/
theorem IsIdealDyadicSolution.scaleUp {lam : ℝ} {a : ℕ → ℝ} {b : ℝ → ℝ} {u : ℝ → ℕ → ℝ}
    (h : IsIdealDyadicSolution lam a b u) :
    IsIdealDyadicSolution lam (Papers.arxiv_2408_04659.scaleUp lam a) (fun t ↦ lam * u t 0)
      (fun t ↦ Papers.arxiv_2408_04659.scaleUp lam (u t)) :=
  ⟨fun k ↦ by simp [Papers.arxiv_2408_04659.scaleUp, h.1 (k + 1)],
    fun k ↦ (h.2 (k + 1)).scaleUp⟩

private lemma hasDerivWithinAt_timeScale {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivWithinAt f d (Ici 0) (α * t)) :
    HasDerivWithinAt (fun s ↦ α * f (α * s)) (α ^ 2 * d) (Ici 0) t := by
  have hmaps : MapsTo (fun s ↦ α * s) (Ici 0) (Ici 0) := fun s hs ↦ mul_nonneg hα.le hs
  have hinner : HasDerivWithinAt (fun s ↦ α * s) α (Ici 0) t := by
    simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul α
  have hcomp : HasDerivWithinAt (fun s ↦ f (α * s)) (α * d) (Ici 0) t := by
    simpa [Function.comp_def, smul_eq_mul] using hf.scomp t hinner hmaps
  convert hcomp.const_mul α using 1; ring

/-- Time-scaling symmetry of the ideal dyadic equation at shell `k` for `α > 0`. -/
theorem IsIdealDyadicShellAt.timeScale {lam α : ℝ} (hα : 0 < α) {b : ℝ → ℝ} {u : ℝ → ℕ → ℝ}
    {k : ℕ} (h : IsIdealDyadicShellAt lam b u k) :
    IsIdealDyadicShellAt lam (timeScaleBoundary α b) (timeScaleTraj α u) k := by
  intro t ht
  change HasDerivWithinAt (fun s ↦ α * u (α * s) k)
    (dyadicShellField lam (α * b (α * t)) (α • u (α * t)) k) (Ici 0) t
  rw [dyadicShellField_smul lam α (b (α * t)) (u (α * t)) k]
  exact hasDerivWithinAt_timeScale hα (h (α * t) (mul_nonneg hα.le ht))

/-- Exact equivalence of `IsIdealDyadicShellAt` under time rescaling by `α > 0`. -/
theorem isIdealDyadicShellAt_timeScale_iff {lam α : ℝ} (hα : 0 < α) {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} {k : ℕ} :
    IsIdealDyadicShellAt lam (timeScaleBoundary α b) (timeScaleTraj α u) k ↔
      IsIdealDyadicShellAt lam b u k := by
  refine ⟨fun h ↦ ?_, IsIdealDyadicShellAt.timeScale hα⟩
  have hinv := h.timeScale (inv_pos.mpr hα)
  have hb : timeScaleBoundary α⁻¹ (timeScaleBoundary α b) = b := by
    rw [timeScaleBoundary_mul, inv_mul_cancel₀ hα.ne', timeScaleBoundary_one]
  have hu : timeScaleTraj α⁻¹ (timeScaleTraj α u) = u := by
    ext t j; simp [timeScaleTraj, inv_mul_cancel_left₀ hα.ne', mul_inv_cancel_left₀ hα.ne']
  rwa [hb, hu] at hinv

/-- Time-scaling symmetry of the full ideal dyadic initial-boundary value problem for `α > 0`. -/
theorem IsIdealDyadicSolution.timeScale {lam α : ℝ} (hα : 0 < α) {a : ℕ → ℝ} {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} (h : IsIdealDyadicSolution lam a b u) :
    IsIdealDyadicSolution lam (α • a) (timeScaleBoundary α b) (timeScaleTraj α u) :=
  ⟨fun k ↦ by simp [timeScaleTraj, h.1 k], fun k ↦ (h.2 k).timeScale hα⟩

/-- Under time rescaling by `α > 0`, a viscous dyadic solution solves the viscous dyadic IBVP with
rescaled viscosity `α * ν`. -/
theorem IsViscousDyadicSolution.timeScale {lam ν α : ℝ} (hα : 0 < α) {a : ℕ → ℝ} {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} (h : IsViscousDyadicSolution lam ν a b u) :
    IsViscousDyadicSolution lam (α * ν) (α • a) (timeScaleBoundary α b) (timeScaleTraj α u) := by
  refine ⟨fun k ↦ by simp [timeScaleTraj, h.1 k], fun k t ht ↦ ?_⟩
  change HasDerivWithinAt (fun s ↦ α * u (α * s) k)
    (viscousDyadicShellField lam (α * ν) (α * b (α * t)) (α • u (α * t)) k) (Ici 0) t
  rw [viscousDyadicShellField_smul lam ν α (b (α * t)) (u (α * t)) k]
  exact hasDerivWithinAt_timeScale hα (h.2 k (α * t) (mul_nonneg hα.le ht))

/-- Breaking of fixed-viscosity time-scale invariance: for `lam ≠ 0`, `ν ≠ 0`, `α > 0` with
`α ≠ 1`, and any viscous dyadic solution `u` with `∃ k, a k ≠ 0`, `timeScaleTraj α u` does **not**
solve the viscous dyadic IBVP with the unrescaled viscosity `ν`. -/
theorem not_isViscousDyadicSolution_timeScale_of_ne_zero {lam ν α : ℝ} (hlam : lam ≠ 0)
    (hν : ν ≠ 0) (hα : 0 < α) (hα₁ : α ≠ 1) {a : ℕ → ℝ} (ha : ∃ k, a k ≠ 0) {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} (hu : IsViscousDyadicSolution lam ν a b u) :
    ¬ IsViscousDyadicSolution lam ν (α • a) (timeScaleBoundary α b) (timeScaleTraj α u) := by
  intro hfixed
  obtain ⟨k, hak⟩ := ha
  have hd₁ := (hu.timeScale hα).2 k 0 self_mem_Ici
  have hd₂ := hfixed.2 k 0 self_mem_Ici
  have heq :
      viscousDyadicShellField lam (α * ν) (timeScaleBoundary α b 0) (timeScaleTraj α u 0) k =
        viscousDyadicShellField lam ν (timeScaleBoundary α b 0) (timeScaleTraj α u 0) k := by
    simpa using (uniqueDiffOn_Ici 0).eq self_mem_Ici hd₁ hd₂
  have hdiff :
      viscousDyadicShellField lam ν (timeScaleBoundary α b 0) (timeScaleTraj α u 0) k -
          viscousDyadicShellField lam (α * ν) (timeScaleBoundary α b 0) (timeScaleTraj α u 0) k =
        (α - 1) * ν * (wavenumber lam k) ^ 2 * (α * a k) := by
    simp only [viscousDyadicShellField, timeScaleTraj_apply, mul_zero, hu.1 k]; ring
  rw [heq, sub_self] at hdiff
  have hne : (α - 1) * ν * (wavenumber lam k) ^ 2 * (α * a k) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hα₁) hν)
        (pow_ne_zero 2 (wavenumber_ne_zero hlam k)))
      (mul_ne_zero hα.ne' hak)
  exact hne hdiff.symm

/-- Stationary Kolmogorov power-law shell sequence $\hat{u}_n^\infty = 2^{-n/3}$. -/
@[expose] noncomputable def k41Seq : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-((k + 1 : ℝ) / 3))

theorem k41Seq_def (k : ℕ) : k41Seq k = (2 : ℝ) ^ (-((k + 1 : ℝ) / 3)) := rfl

/-- Exact vanishing of `dyadicShellField 2 1 k41Seq` at every shell. -/
theorem dyadicShellField_k41Seq (k : ℕ) : dyadicShellField 2 1 k41Seq k = 0 := by
  have h2 : (0 : ℝ) < 2 := two_pos
  cases k with
  | zero =>
    simp only [dyadicShellField_zero, wavenumber_zero, dyadicCoupling, k41Seq, Nat.cast_zero,
      zero_add, Nat.cast_one]
    have hprod : (2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ (-((1 + 1 : ℝ) / 3)) = 1 := by
      calc (2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ (-((1 + 1 : ℝ) / 3))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ (-((1 + 1 : ℝ) / 3)) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 3 + -((1 + 1 : ℝ) / 3)) := by
            rw [← Real.rpow_add h2, ← Real.rpow_add h2]
        _ = (2 : ℝ) ^ (0 : ℝ) := by ring_nf
        _ = 1 := Real.rpow_zero 2
    linarith
  | succ m =>
    simp only [dyadicShellField_succ, dyadicCoupling, k41Seq]
    have hsq : ((2 : ℝ) ^ (-(((m : ℝ) + 1) / 3))) ^ 2 =
        (2 : ℝ) ^ (-2 * ((m : ℝ) + 1) / 3) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul h2.le]; push_cast; ring_nf
    have hprod :
        (2 : ℝ) * (2 : ℝ) ^ (-((((m + 1 : ℕ) : ℝ) + 1) / 3)) *
            (2 : ℝ) ^ (-((((m + 2 : ℕ) : ℝ) + 1) / 3)) =
          (2 : ℝ) ^ (-2 * ((m : ℝ) + 1) / 3) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (-((((m + 1 : ℕ) : ℝ) + 1) / 3)) *
              (2 : ℝ) ^ (-((((m + 2 : ℕ) : ℝ) + 1) / 3))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((((m + 1 : ℕ) : ℝ) + 1) / 3)) *
              (2 : ℝ) ^ (-((((m + 2 : ℕ) : ℝ) + 1) / 3)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ ((1 : ℝ) + -((((m + 1 : ℕ) : ℝ) + 1) / 3) +
              -((((m + 2 : ℕ) : ℝ) + 1) / 3)) := by
            rw [← Real.rpow_add h2, ← Real.rpow_add h2]
        _ = (2 : ℝ) ^ (-2 * ((m : ℝ) + 1) / 3) := by congr 1; push_cast; ring
    rw [hsq, hprod, sub_self, mul_zero]

/-- The stationary Kolmogorov profile `k41Seq` solves the ideal dyadic IBVP with `b(t) = 1`. -/
theorem isIdealDyadicSolution_k41Seq :
    IsIdealDyadicSolution 2 k41Seq (fun _ ↦ 1) (fun _ ↦ k41Seq) :=
  ⟨fun _ ↦ rfl, fun k t _ ↦ by
    rw [dyadicShellField_k41Seq k]; exact hasDerivWithinAt_const t (Ici 0) (k41Seq k)⟩

/-- The Kolmogorov profile `k41Seq` has finite kinetic energy $\sum_{n \ge 1} 2^{-2n/3} < \infty$.
-/
theorem hasFiniteShellEnergy_k41Seq : HasFiniteShellEnergy k41Seq := by
  have h2 : (0 : ℝ) < 2 := two_pos
  let r : ℝ := (2 : ℝ) ^ (-(2 : ℝ) / 3)
  have hr0 : 0 ≤ r := Real.rpow_nonneg h2.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine ((summable_geometric_of_lt_one hr0 hr1).mul_left r).congr (fun k ↦ ?_)
  dsimp only [r, k41Seq]
  rw [← pow_succ', ← Real.rpow_natCast r (k + 1), ← Real.rpow_mul h2.le,
    ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul h2.le]
  congr 1; push_cast; ring

/-- Explicit closed-form stationary sequence $u_n = -\frac{4}{15} \nu 2^n$ solving the viscous
dyadic equations at all shells with boundary $b(t) = -\frac{4}{15} \nu$. -/
@[expose] noncomputable def viscousStationarySeq (ν : ℝ) : ℕ → ℝ :=
  fun k ↦ -(4 / 15 : ℝ) * ν * (2 : ℝ) ^ (k + 1)

theorem viscousStationarySeq_def (ν : ℝ) (k : ℕ) :
    viscousStationarySeq ν k = -(4 / 15 : ℝ) * ν * (2 : ℝ) ^ (k + 1) := rfl

theorem isViscousDyadicSolution_viscousStationarySeq (ν : ℝ) :
    IsViscousDyadicSolution 2 ν (viscousStationarySeq ν) (fun _ ↦ -(4 / 15 : ℝ) * ν)
      (fun _ ↦ viscousStationarySeq ν) := by
  refine ⟨fun _ ↦ rfl, fun k t _ ↦ ?_⟩
  have hzero : viscousDyadicShellField 2 ν (-(4 / 15 : ℝ) * ν) (viscousStationarySeq ν) k = 0 := by
    cases k with
    | zero =>
      simp only [viscousDyadicShellField, dyadicShellField_zero, wavenumber_zero, dyadicCoupling,
        viscousStationarySeq]; ring
    | succ m =>
      simp only [viscousDyadicShellField, dyadicShellField_succ, wavenumber, dyadicCoupling,
        viscousStationarySeq, pow_succ]; ring
  rw [hzero]; exact hasDerivWithinAt_const t (Ici 0) (viscousStationarySeq ν k)

/-- Concrete witness that `IsViscousDyadicSolution 2 ν` is not invariant under time rescaling
at fixed nonzero viscosity `ν ≠ 0` and scale factor `α > 0`, `α ≠ 1`. -/
theorem exists_viscous_not_timeScale_invariant {ν α : ℝ} (hν : ν ≠ 0) (hα : 0 < α)
    (hα₁ : α ≠ 1) :
    ∃ (a : ℕ → ℝ) (b : ℝ → ℝ) (u : ℝ → ℕ → ℝ),
      IsViscousDyadicSolution 2 ν a b u ∧
        ¬ IsViscousDyadicSolution 2 ν (α • a) (timeScaleBoundary α b) (timeScaleTraj α u) := by
  refine ⟨viscousStationarySeq ν, fun _ ↦ -(4 / 15 : ℝ) * ν, fun _ ↦ viscousStationarySeq ν,
    isViscousDyadicSolution_viscousStationarySeq ν, ?_⟩
  refine not_isViscousDyadicSolution_timeScale_of_ne_zero two_ne_zero hν hα hα₁ ⟨0, ?_⟩
    (isViscousDyadicSolution_viscousStationarySeq ν)
  simp only [viscousStationarySeq, zero_add, pow_one]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hν) two_ne_zero

/-! ## Regularized Flow Maps, $N$-Level Regularizations, and the RG Operator -/

/-- A flow map `Φ = {Φ_t}_{t ≥ 0}` of a regularized shell-model IBVP, mapping a finite-energy
initial shell sequence `a : ℕ → ℝ` (`HasFiniteShellEnergy a`) and a $C^1$ boundary function
`b : ℝ → ℝ` (`ContDiffOn ℝ 1 b (Ici 0)`) to the finite-energy shell state `Φ.flow t a b : ℕ → ℝ`
at time `t ≥ 0`, canonically normalized to `a` outside `t ≥ 0` or outside the energy/$C^1$ domain.
-/
@[ext]
structure ShellFlowMap where
  /-- Evolution map `(t, a, b) ↦ Φ_t(a, b)`. -/
  flow : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → (ℕ → ℝ)
  /-- Initial condition `Φ_0(a, b) = a`. -/
  init : ∀ (a : ℕ → ℝ) (b : ℝ → ℝ), flow 0 a b = a
  /-- Energy finiteness: `Φ_t(a, b)` remains in `ℓ^2` for `t ≥ 0`, `a ∈ ℓ^2`, `b ∈ C^1`. -/
  energy : ∀ {t : ℝ}, 0 ≤ t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
    ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) → HasFiniteShellEnergy (flow t a b)
  /-- Causality: on `[0, t]` (`t ≥ 0`), `Φ_t(a, b)` depends only on `b` restricted to `[0, t]`. -/
  causal : ∀ {t : ℝ}, 0 ≤ t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
    ∀ {b₁ b₂ : ℝ → ℝ}, ContDiffOn ℝ 1 b₁ (Ici 0) → ContDiffOn ℝ 1 b₂ (Ici 0) →
    EqOn b₁ b₂ (Icc 0 t) → flow t a b₁ = flow t a b₂
  /-- Non-autonomous semigroup law `Φ_{t+s}(a, b) = Φ_s(Φ_t(a, b), b(t + ·))` for `t, s ≥ 0`. -/
  semigroup : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
    ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
    flow (t + s) a b = flow s (flow t a b) (timeShiftBoundary t b)
  /-- Canonical normalization for negative times `t < 0`. -/
  flow_of_neg : ∀ {t : ℝ}, t < 0 → ∀ (a : ℕ → ℝ) (b : ℝ → ℝ), flow t a b = a
  /-- Canonical normalization when `a` does not have finite shell energy. -/
  flow_of_not_energy : ∀ (t : ℝ) {a : ℕ → ℝ} (b : ℝ → ℝ),
    ¬ HasFiniteShellEnergy a → flow t a b = a
  /-- Canonical normalization when `b` is not $C^1$ on `[0, ∞)`. -/
  flow_of_not_contDiffOn : ∀ (t : ℝ) (a : ℕ → ℝ) {b : ℝ → ℝ},
    ¬ ContDiffOn ℝ 1 b (Ici 0) → flow t a b = a

namespace ShellFlowMap

attribute [simp] init

/-- Trajectory `t ↦ Φ_t(a, b)` generated by a `ShellFlowMap`. -/
@[expose] def traj (Φ : ShellFlowMap) (a : ℕ → ℝ) (b : ℝ → ℝ) : ℝ → ℕ → ℝ :=
  fun t ↦ Φ.flow t a b

theorem traj_def (Φ : ShellFlowMap) (a : ℕ → ℝ) (b : ℝ → ℝ) :
    Φ.traj a b = fun t ↦ Φ.flow t a b := rfl

@[simp, grind =]
theorem traj_apply (Φ : ShellFlowMap) (a : ℕ → ℝ) (b : ℝ → ℝ) (t : ℝ) :
    Φ.traj a b t = Φ.flow t a b := rfl

theorem traj_zero (Φ : ShellFlowMap) (a : ℕ → ℝ) (b : ℝ → ℝ) : Φ.traj a b 0 = a := Φ.init a b

theorem traj_causal (Φ : ShellFlowMap) {t : ℝ} (ht : 0 ≤ t) {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b₁ b₂ : ℝ → ℝ} (hb₁ : ContDiffOn ℝ 1 b₁ (Ici 0))
    (hb₂ : ContDiffOn ℝ 1 b₂ (Ici 0)) (heq : EqOn b₁ b₂ (Icc 0 t)) :
    Φ.traj a b₁ t = Φ.traj a b₂ t := Φ.causal ht ha hb₁ hb₂ heq

theorem traj_add (Φ : ShellFlowMap) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    Φ.traj a b (t + s) = Φ.traj (Φ.traj a b t) (timeShiftBoundary t b) s :=
  Φ.semigroup ht hs ha hb

/-- Two `ShellFlowMap`s agree if their flows agree on `t > 0`, finite-energy `a`, and $C^1$ `b`. -/
theorem ext_of_pos {Φ₁ Φ₂ : ShellFlowMap}
    (h : ∀ {t : ℝ}, 0 < t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
      ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) → Φ₁.flow t a b = Φ₂.flow t a b) :
    Φ₁ = Φ₂ := by
  ext t a b k
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [Φ₁.flow_of_neg hlt, Φ₂.flow_of_neg hlt]
  · rw [Φ₁.init, Φ₂.init]
  · by_cases ha : HasFiniteShellEnergy a
    · by_cases hb : ContDiffOn ℝ 1 b (Ici 0)
      · exact congr_fun (h hgt ha hb) k
      · rw [Φ₁.flow_of_not_contDiffOn t a hb, Φ₂.flow_of_not_contDiffOn t a hb]
    · rw [Φ₁.flow_of_not_energy t b ha, Φ₂.flow_of_not_energy t b ha]

/-- Two `ShellFlowMap`s agree if their flows agree on `t ≥ 0`, finite-energy `a`, and $C^1$ `b`. -/
theorem ext_on {Φ₁ Φ₂ : ShellFlowMap}
    (h : ∀ {t : ℝ}, 0 ≤ t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
      ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) → Φ₁.flow t a b = Φ₂.flow t a b) :
    Φ₁ = Φ₂ := ext_of_pos (fun {_} ht {_} ha {_} hb ↦ h ht.le ha hb)

/-- Smart constructor building a normalized `ShellFlowMap` from `rawFlow` verified on `t ≥ 0`,
finite-energy `a`, and $C^1$ boundary functions on `[0, ∞)`. -/
@[expose] noncomputable def ofRawFlow (rawFlow : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → (ℕ → ℝ))
    (hinit : ∀ {a}, HasFiniteShellEnergy a → ∀ {b}, ContDiffOn ℝ 1 b (Ici 0) → rawFlow 0 a b = a)
    (henergy : ∀ {t}, 0 ≤ t → ∀ {a}, HasFiniteShellEnergy a →
      ∀ {b}, ContDiffOn ℝ 1 b (Ici 0) → HasFiniteShellEnergy (rawFlow t a b))
    (hcausal : ∀ {t}, 0 ≤ t → ∀ {a}, HasFiniteShellEnergy a →
      ∀ {b₁ b₂}, ContDiffOn ℝ 1 b₁ (Ici 0) → ContDiffOn ℝ 1 b₂ (Ici 0) →
      EqOn b₁ b₂ (Icc 0 t) → rawFlow t a b₁ = rawFlow t a b₂)
    (hsemi : ∀ {t s}, 0 ≤ t → 0 ≤ s → ∀ {a}, HasFiniteShellEnergy a →
      ∀ {b}, ContDiffOn ℝ 1 b (Ici 0) →
      rawFlow (t + s) a b = rawFlow s (rawFlow t a b) (timeShiftBoundary t b)) :
    ShellFlowMap where
  flow t a b := @ite _ (0 < t ∧ HasFiniteShellEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0))
    (Classical.propDecidable _) (rawFlow t a b) a
  init _ _ := ite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim)
  energy {t} ht {a} ha {b} hb := by
    rcases ht.eq_or_lt with rfl | hgt
    · simpa [ite_eq_right (fun h : 0 < (0 : ℝ) ∧ _ ↦ (lt_irrefl 0 h.1).elim)] using ha
    · rw [ite_eq_left ⟨hgt, ha, hb⟩]; exact henergy ht ha hb
  causal {t} ht {a} ha {b₁ b₂} hb₁ hb₂ heq := by
    rcases ht.eq_or_lt with rfl | hgt
    · rw [ite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim),
        ite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim)]
    · rw [ite_eq_left ⟨hgt, ha, hb₁⟩, ite_eq_left ⟨hgt, ha, hb₂⟩]
      exact hcausal ht ha hb₁ hb₂ heq
  semigroup {t s} ht hs {a} ha {b} hb := by
    have hagree : ∀ {τ}, 0 ≤ τ → ∀ {x}, HasFiniteShellEnergy x →
        ∀ {c}, ContDiffOn ℝ 1 c (Ici 0) →
        @ite _ (0 < τ ∧ HasFiniteShellEnergy x ∧ ContDiffOn ℝ 1 c (Ici 0))
          (Classical.propDecidable _) (rawFlow τ x c) x = rawFlow τ x c := by
      intro τ hτ x hx c hc
      rcases hτ.eq_or_lt with rfl | hgt
      · rw [ite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim), hinit hx hc]
      · exact ite_eq_left ⟨hgt, hx, hc⟩
    rw [hagree (add_nonneg ht hs) ha hb, hagree ht ha hb,
      hagree hs (henergy ht ha hb) (contDiffOn_timeShiftBoundary ht hb)]
    exact hsemi ht hs ha hb
  flow_of_neg {_} ht _ _ := ite_eq_right (fun h ↦ (not_lt_of_gt ht h.1).elim)
  flow_of_not_energy _ {_} _ ha := ite_eq_right (fun h ↦ ha h.2.1)
  flow_of_not_contDiffOn _ _ {_} hb := ite_eq_right (fun h ↦ hb h.2.2)

@[simp] theorem ofRawFlow_apply_nonneg (rawFlow : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → (ℕ → ℝ))
    (hinit : ∀ {a}, HasFiniteShellEnergy a → ∀ {b}, ContDiffOn ℝ 1 b (Ici 0) → rawFlow 0 a b = a)
    (henergy : ∀ {t}, 0 ≤ t → ∀ {a}, HasFiniteShellEnergy a →
      ∀ {b}, ContDiffOn ℝ 1 b (Ici 0) → HasFiniteShellEnergy (rawFlow t a b))
    (hcausal : ∀ {t}, 0 ≤ t → ∀ {a}, HasFiniteShellEnergy a →
      ∀ {b₁ b₂}, ContDiffOn ℝ 1 b₁ (Ici 0) → ContDiffOn ℝ 1 b₂ (Ici 0) →
      EqOn b₁ b₂ (Icc 0 t) → rawFlow t a b₁ = rawFlow t a b₂)
    (hsemi : ∀ {t s}, 0 ≤ t → 0 ≤ s → ∀ {a}, HasFiniteShellEnergy a →
      ∀ {b}, ContDiffOn ℝ 1 b (Ici 0) →
      rawFlow (t + s) a b = rawFlow s (rawFlow t a b) (timeShiftBoundary t b))
    {t : ℝ} (ht : 0 ≤ t) {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a)
    {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    (ofRawFlow rawFlow hinit henergy hcausal hsemi).flow t a b = rawFlow t a b := by
  change @ite _ (0 < t ∧ HasFiniteShellEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0))
    (Classical.propDecidable _) (rawFlow t a b) a = rawFlow t a b
  rcases ht.eq_or_lt with rfl | hgt
  · rw [ite_eq_right (fun h ↦ (lt_irrefl 0 h.1).elim), hinit ha hb]
  · exact ite_eq_left ⟨hgt, ha, hb⟩

end ShellFlowMap

/-- Time-rescaled flow map $(t, a, b) \mapsto \frac{1}{\alpha} \Phi_{t / \alpha}(\alpha a,
\tilde{b})$ for `α > 0`. -/
@[expose] noncomputable def timeScaleFlowMap (α : ℝ) (hα : 0 < α) (Φ : ShellFlowMap) :
    ShellFlowMap :=
  ShellFlowMap.ofRawFlow
    (fun t a b ↦ (1 / α) • Φ.flow (t / α) (α • a) (timeScaleBoundary α b))
    (fun {_} _ {_} _ ↦ by simp [zero_div, smul_smul, inv_mul_cancel₀ hα.ne'])
    (fun {t} ht {a} ha {b} hb ↦
      (Φ.energy (div_nonneg ht hα.le) (ha.smul α) (contDiffOn_timeScaleBoundary hα.le hb)).smul _)
    (fun {t} ht {a} ha {b₁ b₂} hb₁ hb₂ heq ↦ by
      congr 1
      refine Φ.causal (div_nonneg ht hα.le) (ha.smul α) (contDiffOn_timeScaleBoundary hα.le hb₁)
        (contDiffOn_timeScaleBoundary hα.le hb₂) (fun s hs ↦ ?_)
      simp [timeScaleBoundary, heq ⟨mul_nonneg hα.le hs.1, (le_div_iff₀' hα).mp hs.2⟩])
    (fun {t s} ht hs {a} ha {b} hb ↦ by
      rw [add_div, Φ.semigroup (div_nonneg ht hα.le) (div_nonneg hs hα.le) (ha.smul α)
        (contDiffOn_timeScaleBoundary hα.le hb), smul_smul, mul_one_div_cancel hα.ne', one_smul,
        timeShiftBoundary_timeScaleBoundary hα.ne'])

@[simp] theorem timeScaleFlowMap_apply {α : ℝ} (hα : 0 < α) (Φ : ShellFlowMap) {t : ℝ} (ht : 0 ≤ t)
    {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    (timeScaleFlowMap α hα Φ).flow t a b =
      (1 / α) • Φ.flow (t / α) (α • a) (timeScaleBoundary α b) := by
  unfold timeScaleFlowMap ShellFlowMap.ofRawFlow; dsimp only
  rcases ht.eq_or_lt with rfl | hgt
  · simp [zero_div, smul_smul, inv_mul_cancel₀ hα.ne']
  · exact ite_eq_left ⟨hgt, ha, hb⟩

/-- A `ShellFlowMap` is an `$N$-level regularization` at inter-shell ratio `lam` if for every
finite-energy initial sequence `a`, every $C^1$ boundary function `b` on `[0, ∞)`, and every
`0`-indexed shell `k < N` (shells $1, \ldots, N$), `Φ.traj a b` satisfies `IsIdealDyadicShellAt` at
`k`. -/
@[expose] def IsNLevelRegularization (lam : ℝ) (N : ℕ) (Φ : ShellFlowMap) : Prop :=
  ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
    ∀ k < N, IsIdealDyadicShellAt lam b (Φ.traj a b) k
theorem isNLevelRegularization_def (lam : ℝ) (N : ℕ) (Φ : ShellFlowMap) :
    IsNLevelRegularization lam N Φ =
      (∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        ∀ k < N, IsIdealDyadicShellAt lam b (Φ.traj a b) k) := rfl
@[grind =] theorem isNLevelRegularization_iff {lam : ℝ} {N : ℕ} {Φ : ShellFlowMap} :
    IsNLevelRegularization lam N Φ ↔
      ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        ∀ k < N, IsIdealDyadicShellAt lam b (Φ.traj a b) k := Iff.rfl
@[simp] theorem isNLevelRegularization_zero (lam : ℝ) (Φ : ShellFlowMap) :
    IsNLevelRegularization lam 0 Φ := fun {_} _ {_} _ _ hk ↦ (Nat.not_lt_zero _ hk).elim
theorem IsNLevelRegularization.mono {lam : ℝ} {M N : ℕ} {Φ : ShellFlowMap} (hMN : M ≤ N)
    (h : IsNLevelRegularization lam N Φ) : IsNLevelRegularization lam M Φ :=
  fun {_} ha {_} hb k hk ↦ h ha hb k (lt_of_lt_of_le hk hMN)

/-- Time rescaling of a `ShellFlowMap` by `α > 0` preserves `IsNLevelRegularization`. -/
theorem IsNLevelRegularization.timeScaleFlowMap {lam α : ℝ} (hα : 0 < α) {N : ℕ}
    {Φ : ShellFlowMap} (h : IsNLevelRegularization lam N Φ) :
    IsNLevelRegularization lam N (Papers.arxiv_2408_04659.timeScaleFlowMap α hα Φ) := by
  intro a ha b hb k hk t ht
  have hinner := (h (ha.smul α) (contDiffOn_timeScaleBoundary hα.le hb) k hk).timeScale
    (inv_pos.mpr hα)
  rw [timeScaleBoundary_mul, inv_mul_cancel₀ hα.ne', timeScaleBoundary_one] at hinner
  have htraj_eq : EqOn (fun s ↦ (Papers.arxiv_2408_04659.timeScaleFlowMap α hα Φ).traj a b s)
      (timeScaleTraj α⁻¹ (Φ.traj (α • a) (timeScaleBoundary α b))) (Ici 0) := fun s hs ↦ by
    ext j; simp [ShellFlowMap.traj, Papers.arxiv_2408_04659.timeScaleFlowMap_apply hα Φ hs ha hb,
      timeScaleTraj, div_eq_inv_mul]
  have hd := hinner t ht; rw [← htraj_eq ht] at hd
  exact hd.congr (fun s hs ↦ congr_fun (htraj_eq hs) k) (congr_fun (htraj_eq ht) k)

/-- Predicate that `u₁ : ℝ → ℝ` is a $C^1$ solution of the first-shell RG initial value problem on
`[0, ∞)` associated to `Φ`, initial sequence `a`, and boundary function `b`: `u₁(0) = a_1` and
`du₁/dt = k_1 f(b(t), u₁(t), u₂(t))` where `u₂(t) = Φ_t(S^+ a, λ u₁)_1 / λ`. -/
@[expose] def IsRGShellOneSol (lam : ℝ) (Φ : ShellFlowMap) (a : ℕ → ℝ) (b u₁ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u₁ (Ici 0) ∧ u₁ 0 = a 0 ∧ ∀ t ∈ Ici 0,
    HasDerivWithinAt u₁
      (wavenumber lam 0 *
        dyadicCoupling lam (b t) (u₁ t)
          (Φ.flow t (scaleUp lam a) (fun s ↦ lam * u₁ s) 0 / lam))
      (Ici 0) t
theorem isRGShellOneSol_def (lam : ℝ) (Φ : ShellFlowMap) (a : ℕ → ℝ) (b u₁ : ℝ → ℝ) :
    IsRGShellOneSol lam Φ a b u₁ =
      (ContDiffOn ℝ 1 u₁ (Ici 0) ∧ u₁ 0 = a 0 ∧ ∀ t ∈ Ici 0,
        HasDerivWithinAt u₁
          (wavenumber lam 0 *
            dyadicCoupling lam (b t) (u₁ t)
              (Φ.flow t (scaleUp lam a) (fun s ↦ lam * u₁ s) 0 / lam))
          (Ici 0) t) := rfl
@[grind =] theorem isRGShellOneSol_iff {lam : ℝ} {Φ : ShellFlowMap} {a : ℕ → ℝ} {b u₁ : ℝ → ℝ} :
    IsRGShellOneSol lam Φ a b u₁ ↔
      ContDiffOn ℝ 1 u₁ (Ici 0) ∧ u₁ 0 = a 0 ∧ ∀ t ∈ Ici 0,
        HasDerivWithinAt u₁
          (wavenumber lam 0 *
            dyadicCoupling lam (b t) (u₁ t)
              (Φ.flow t (scaleUp lam a) (fun s ↦ lam * u₁ s) 0 / lam))
          (Ici 0) t := Iff.rfl
theorem IsRGShellOneSol.contDiffOn {lam : ℝ} {Φ : ShellFlowMap} {a : ℕ → ℝ} {b u₁ : ℝ → ℝ}
    (hu : IsRGShellOneSol lam Φ a b u₁) : ContDiffOn ℝ 1 u₁ (Ici 0) := hu.1
theorem IsRGShellOneSol.continuousOn {lam : ℝ} {Φ : ShellFlowMap} {a : ℕ → ℝ} {b u₁ : ℝ → ℝ}
    (hu : IsRGShellOneSol lam Φ a b u₁) : ContinuousOn u₁ (Ici 0) := hu.1.continuousOn

theorem IsRGShellOneSol.congr {lam : ℝ} {Φ : ShellFlowMap} {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b u₁ v₁ : ℝ → ℝ}
    (hu : IsRGShellOneSol lam Φ a b u₁) (huv : EqOn v₁ u₁ (Ici 0)) :
    IsRGShellOneSol lam Φ a b v₁ := by
  refine ⟨hu.contDiffOn.congr huv, (huv self_mem_Ici).trans hu.2.1, fun t ht ↦ ?_⟩
  have hflow := Φ.causal ht (ha.scaleUp lam)
    (contDiffOn_one_const_mul lam (hu.contDiffOn.congr huv))
    (contDiffOn_one_const_mul lam hu.contDiffOn) (fun s hs ↦ congr_arg (lam * ·) (huv hs.1))
  rw [huv ht, hflow]
  exact (hu.2.2 t ht).congr huv (huv ht)

/-- A flow map `Φ` is renormalizable at inter-shell ratio `lam` if for every finite-energy initial
sequence `a` and every $C^1$ boundary function `b` on `[0, ∞)`, there exists a global $C^1$
solution `u₁` of `IsRGShellOneSol lam Φ a b u₁` that is unique on `[0, ∞)`. -/
@[expose] def IsRenormalizable (lam : ℝ) (Φ : ShellFlowMap) : Prop :=
  ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
    ∃ u₁ : ℝ → ℝ, IsRGShellOneSol lam Φ a b u₁ ∧
      ∀ v₁ : ℝ → ℝ, IsRGShellOneSol lam Φ a b v₁ → EqOn v₁ u₁ (Ici 0)
theorem isRenormalizable_def (lam : ℝ) (Φ : ShellFlowMap) :
    IsRenormalizable lam Φ =
      (∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        ∃ u₁ : ℝ → ℝ, IsRGShellOneSol lam Φ a b u₁ ∧
          ∀ v₁ : ℝ → ℝ, IsRGShellOneSol lam Φ a b v₁ → EqOn v₁ u₁ (Ici 0)) := rfl
@[grind =] theorem isRenormalizable_iff {lam : ℝ} {Φ : ShellFlowMap} :
    IsRenormalizable lam Φ ↔
      ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        ∃ u₁ : ℝ → ℝ, IsRGShellOneSol lam Φ a b u₁ ∧
          ∀ v₁ : ℝ → ℝ, IsRGShellOneSol lam Φ a b v₁ → EqOn v₁ u₁ (Ici 0) := Iff.rfl

/-- Selected first-shell RG trajectory `u₁` on `[0, ∞)` for a renormalizable flow map `Φ`. -/
@[expose] noncomputable def rgShellOneSol (lam : ℝ) (Φ : ShellFlowMap)
    (hΦ : IsRenormalizable lam Φ) (a : ℕ → ℝ) (b : ℝ → ℝ) : ℝ → ℝ :=
  @dite _ (HasFiniteShellEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0)) (Classical.propDecidable _)
    (fun h ↦ (hΦ h.1 h.2).choose) (fun _ ↦ fun _ ↦ a 0)

theorem rgShellOneSol_spec {lam : ℝ} {Φ : ShellFlowMap} (hΦ : IsRenormalizable lam Φ)
    {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    IsRGShellOneSol lam Φ a b (rgShellOneSol lam Φ hΦ a b) := by
  unfold rgShellOneSol; rw [dite_eq_left ⟨ha, hb⟩]; exact (hΦ ha hb).choose_spec.1

theorem rgShellOneSol_unique {lam : ℝ} {Φ : ShellFlowMap} (hΦ : IsRenormalizable lam Φ)
    {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b v₁ : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0))
    (hv : IsRGShellOneSol lam Φ a b v₁) :
    EqOn v₁ (rgShellOneSol lam Φ hΦ a b) (Ici 0) := by
  unfold rgShellOneSol; rw [dite_eq_left ⟨ha, hb⟩]; exact (hΦ ha hb).choose_spec.2 v₁ hv

@[simp]
theorem rgShellOneSol_zero {lam : ℝ} {Φ : ShellFlowMap} (hΦ : IsRenormalizable lam Φ)
    (a : ℕ → ℝ) (b : ℝ → ℝ) : rgShellOneSol lam Φ hΦ a b 0 = a 0 := by
  by_cases h : HasFiniteShellEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0)
  · exact (rgShellOneSol_spec hΦ h.1 h.2).2.1
  · unfold rgShellOneSol; rw [dite_eq_right h]

theorem rgShellOneSol_contDiffOn {lam : ℝ} {Φ : ShellFlowMap} (hΦ : IsRenormalizable lam Φ)
    (a : ℕ → ℝ) (b : ℝ → ℝ) : ContDiffOn ℝ 1 (rgShellOneSol lam Φ hΦ a b) (Ici 0) := by
  by_cases h : HasFiniteShellEnergy a ∧ ContDiffOn ℝ 1 b (Ici 0)
  · exact (rgShellOneSol_spec hΦ h.1 h.2).contDiffOn
  · unfold rgShellOneSol; rw [dite_eq_right h]; exact contDiffOn_const

theorem rgShellOneSol_continuousOn {lam : ℝ} {Φ : ShellFlowMap} (hΦ : IsRenormalizable lam Φ)
    (a : ℕ → ℝ) (b : ℝ → ℝ) : ContinuousOn (rgShellOneSol lam Φ hΦ a b) (Ici 0) :=
  (rgShellOneSol_contDiffOn hΦ a b).continuousOn

private lemma Icc_mem_nhdsWithin_Ici_of_lt {T t : ℝ} (ht : t < T) : Icc 0 T ∈ 𝓝[Ici 0] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht)) (fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

private lemma Ici_mem_nhdsWithin_Ici_of_gt {T t : ℝ} (ht : T < t) : Ici T ∈ 𝓝[Ici 0] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Ioi_mem_nhds ht)) (fun _ hs ↦ hs.2.le)

private lemma Icc_union_Ici_eq_Ici {T : ℝ} (hT : 0 ≤ T) : Icc 0 T ∪ Ici T = Ici 0 := by
  ext s; simp only [mem_union, mem_Icc, mem_Ici]
  exact ⟨fun h ↦ h.elim And.left (hT.trans ·), fun hs ↦ (le_total s T).imp (fun hle ↦ ⟨hs, hle⟩) id⟩

private lemma continuousOn_ite_le {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Ici T)) (heq : f T = g T) :
    ContinuousOn (fun t ↦ if t ≤ T then f t else g t) (Ici 0) := by
  let v : ℝ → ℝ := fun t ↦ if t ≤ T then f t else g t
  have hvl : EqOn v f (Icc 0 T) := fun τ hτ ↦ ite_eq_left hτ.2
  have hvr : EqOn v g (Ici T) := fun τ hτ ↦ hτ.eq_or_lt.elim
    (fun h ↦ by dsimp only [v]; rw [← h, ite_eq_left le_rfl, heq])
    (fun h ↦ ite_eq_right (not_le.mpr h))
  intro t ht; rcases lt_trichotomy t T with hlt | rfl | hgt
  · exact ((hf t ⟨ht, hlt.le⟩).congr hvl (hvl ⟨ht, hlt.le⟩)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_of_lt hlt)
  · rw [← Icc_union_Ici_eq_Ici hT]
    exact continuousWithinAt_union.mpr ⟨(hf t ⟨hT, le_rfl⟩).congr hvl (hvl ⟨hT, le_rfl⟩),
      (hg t le_rfl).congr hvr (hvr le_rfl)⟩
  · exact ((hg t hgt.le).congr hvr (hvr hgt.le)).mono_of_mem_nhdsWithin
      (Ici_mem_nhdsWithin_Ici_of_gt hgt)

private lemma hasDerivWithinAt_ite_le {f g k : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (heq : f T = g T)
    (hf : ∀ τ ∈ Icc 0 T, HasDerivWithinAt f (k τ) (Icc 0 T) τ)
    (hg : ∀ τ ∈ Ici T, HasDerivWithinAt g (k τ) (Ici T) τ) :
    ∀ t ∈ Ici 0, HasDerivWithinAt (fun τ ↦ if τ ≤ T then f τ else g τ) (k t) (Ici 0) t := by
  let v : ℝ → ℝ := fun t ↦ if t ≤ T then f t else g t
  have hvl : EqOn v f (Icc 0 T) := fun τ hτ ↦ ite_eq_left hτ.2
  have hvr : EqOn v g (Ici T) := fun τ hτ ↦ hτ.eq_or_lt.elim
    (fun h ↦ by dsimp only [v]; rw [← h, ite_eq_left le_rfl, heq])
    (fun h ↦ ite_eq_right (not_le.mpr h))
  intro t ht; rcases lt_trichotomy t T with hlt | rfl | hgt
  · exact ((hf t ⟨ht, hlt.le⟩).congr hvl (hvl ⟨ht, hlt.le⟩)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_of_lt hlt)
  · rw [← Icc_union_Ici_eq_Ici hT]
    exact ((hf t ⟨hT, le_rfl⟩).congr hvl (hvl ⟨hT, le_rfl⟩)).union
      ((hg t le_rfl).congr hvr (hvr le_rfl))
  · exact ((hg t hgt.le).congr hvr (hvr hgt.le)).mono_of_mem_nhdsWithin
      (Ici_mem_nhdsWithin_Ici_of_gt hgt)

private theorem isRGShellOneSol_glue {lam : ℝ} (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    {T : ℝ} (hT : 0 ≤ T) {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b₁ b₂ u₁ w₁ : ℝ → ℝ}
    (hb₂_eq : EqOn b₁ b₂ (Icc 0 T)) (hu₁ : IsRGShellOneSol lam Φ a b₁ u₁)
    (hw₁ : IsRGShellOneSol lam Φ
      (prependShell (u₁ T) (Φ.flow T (scaleUp lam a) (fun s ↦ lam * u₁ s)) lam)
      (timeShiftBoundary T b₂) w₁) :
    IsRGShellOneSol lam Φ a b₂ (fun t ↦ if t ≤ T then u₁ t else w₁ (t - T)) ∧
      EqOn (fun s ↦ Φ.flow (T + s) (scaleUp lam a)
        (fun τ ↦ lam * (if τ ≤ T then u₁ τ else w₁ (τ - T))))
        (fun s ↦ Φ.flow s
          (scaleUp lam (prependShell (u₁ T) (Φ.flow T (scaleUp lam a) (fun τ ↦ lam * u₁ τ)) lam))
          (fun r ↦ lam * w₁ r)) (Ici 0) := by
  let a' := prependShell (u₁ T) (Φ.flow T (scaleUp lam a) (fun s ↦ lam * u₁ s)) lam
  let v₁ : ℝ → ℝ := fun t ↦ if t ≤ T then u₁ t else w₁ (t - T)
  have hT_eq : u₁ T = w₁ (T - T) := by rw [sub_self, hw₁.2.1]; rfl
  have hlam_u_cd := contDiffOn_one_const_mul lam hu₁.contDiffOn
  have hlam_w_cd := contDiffOn_one_const_mul lam hw₁.contDiffOn
  have ha_up := ha.scaleUp lam
  have ha'_up : HasFiniteShellEnergy (scaleUp lam a') := by
    rw [scaleUp_prependShell hlam]; exact Φ.energy hT ha_up hlam_u_cd
  have hmaps : MapsTo (fun u : ℝ ↦ u - T) (Ici T) (Ici 0) :=
    fun u hu ↦ mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hu))
  have hv_cd : ContDiffOn ℝ 1 v₁ (Ici 0) := by
    have hmatch_deriv : derivWithin u₁ (Ici 0) T = derivWithin w₁ (Ici 0) (T - T) := by
      rw [(hu₁.2.2 T hT).derivWithin (uniqueDiffOn_Ici 0 T hT), sub_self,
        (hw₁.2.2 0 self_mem_Ici).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici),
        Φ.init, scaleUp_prependShell hlam]
      have hTw : u₁ T = w₁ 0 := by rw [hw₁.2.1]; rfl
      simp only [timeShiftBoundary_apply, add_zero, hb₂_eq ⟨hT, le_rfl⟩, hTw]
    refine contDiffOn_one_of_hasDerivWithinAt
      (hasDerivWithinAt_ite_le hT hT_eq
        (k := fun t ↦ if t ≤ T then derivWithin u₁ (Ici 0) t else derivWithin w₁ (Ici 0) (t - T))
        (fun τ hτ ↦ by
          rw [ite_eq_left hτ.2]
          exact ((hu₁.contDiffOn.differentiableOn (by simp) τ hτ.1).hasDerivWithinAt).mono
            Icc_subset_Ici_self)
        (fun τ (hτ : T ≤ τ) ↦ by
          rw [hτ.eq_or_lt.elim
            (fun h ↦ by subst h; rw [ite_eq_left le_rfl, hmatch_deriv])
            (fun hgt ↦ ite_eq_right (not_le.mpr hgt))]
          have hdw := (hw₁.contDiffOn.differentiableOn (by simp) (τ - T)
            (sub_nonneg.mpr hτ)).hasDerivWithinAt
          simpa [Function.comp_def, one_smul] using
            hdw.scomp τ ((hasDerivAt_id' τ).sub_const T).hasDerivWithinAt hmaps))
      (continuousOn_ite_le hT
        ((hu₁.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
          Icc_subset_Ici_self)
        ((hw₁.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp
          (continuousOn_id.sub continuousOn_const) hmaps) hmatch_deriv)
  have hlam_v_cd := contDiffOn_one_const_mul lam hv_cd
  have hflow_left : ∀ t ∈ Icc 0 T,
      Φ.flow t (scaleUp lam a) (fun s ↦ lam * v₁ s) =
        Φ.flow t (scaleUp lam a) (fun s ↦ lam * u₁ s) :=
    fun t ht ↦ Φ.causal ht.1 ha_up hlam_v_cd hlam_u_cd
      (fun s hs ↦ congr_arg (lam * ·) (ite_eq_left (hs.2.trans ht.2)))
  have hflow_right : ∀ s ∈ Ici (0 : ℝ),
      Φ.flow (T + s) (scaleUp lam a) (fun τ ↦ lam * v₁ τ) =
        Φ.flow s (scaleUp lam a') (fun r ↦ lam * w₁ r) := by
    intro s hs
    rw [Φ.semigroup hT hs ha_up hlam_v_cd, hflow_left T ⟨hT, le_rfl⟩,
      ← scaleUp_prependShell hlam (u₁ T) (Φ.flow T (scaleUp lam a) (fun τ ↦ lam * u₁ τ))]
    refine Φ.causal hs ha'_up (contDiffOn_timeShiftBoundary hT hlam_v_cd) hlam_w_cd (fun r hr ↦ ?_)
    change lam * v₁ (T + r) = lam * w₁ r
    rcases hr.1.eq_or_lt with rfl | hpos
    · simp [v₁, hw₁.2.1]
    · simp [v₁, not_le.mpr (lt_add_of_pos_right T hpos)]
  let rhs : ℝ → ℝ := fun τ ↦ wavenumber lam 0 *
    dyadicCoupling lam (b₂ τ) (v₁ τ) (Φ.flow τ (scaleUp lam a) (fun s ↦ lam * v₁ s) 0 / lam)
  refine ⟨⟨hv_cd, by dsimp only [v₁]; rw [ite_eq_left hT, hu₁.2.1], ?_⟩, hflow_right⟩
  refine hasDerivWithinAt_ite_le hT hT_eq (k := rhs) (fun τ hτ ↦ ?_) (fun τ (hτ : T ≤ τ) ↦ ?_)
  · have hrhs : rhs τ = wavenumber lam 0 * dyadicCoupling lam (b₁ τ) (u₁ τ)
        (Φ.flow τ (scaleUp lam a) (fun s ↦ lam * u₁ s) 0 / lam) := by
      simp only [rhs, hb₂_eq hτ, v₁, ite_eq_left hτ.2, hflow_left τ hτ]
    rw [hrhs]; exact (hu₁.2.2 τ hτ.1).mono Icc_subset_Ici_self
  · have hs : 0 ≤ τ - T := sub_nonneg.mpr hτ
    have hTsub : T + (τ - T) = τ := add_sub_cancel T τ
    have hvτ : v₁ τ = w₁ (τ - T) := hτ.eq_or_lt.elim
      (fun h ↦ by dsimp only [v₁]; rw [← h, ite_eq_left le_rfl, hT_eq])
      (fun h ↦ ite_eq_right (not_le.mpr h))
    have hrhs : rhs τ = wavenumber lam 0 *
        dyadicCoupling lam (timeShiftBoundary T b₂ (τ - T)) (w₁ (τ - T))
          (Φ.flow (τ - T) (scaleUp lam a') (fun r ↦ lam * w₁ r) 0 / lam) := by
      have hf := hflow_right (τ - T) hs; rw [hTsub] at hf
      simp only [rhs, timeShiftBoundary_apply, hTsub, hvτ, hf]
    rw [hrhs]; simpa [Function.comp_def, one_smul] using
      (hw₁.2.2 (τ - T) hs).scomp τ ((hasDerivAt_id' τ).sub_const T).hasDerivWithinAt hmaps

/-- Causality of the selected first-shell RG trajectory `rgShellOneSol`. -/
theorem rgShellOneSol_causal {lam : ℝ} (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (hΦ : IsRenormalizable lam Φ) {T : ℝ} (hT : 0 ≤ T) {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b₁ b₂ : ℝ → ℝ}
    (hb₁ : ContDiffOn ℝ 1 b₁ (Ici 0)) (hb₂ : ContDiffOn ℝ 1 b₂ (Ici 0))
    (heq : EqOn b₁ b₂ (Icc 0 T)) :
    EqOn (rgShellOneSol lam Φ hΦ a b₁) (rgShellOneSol lam Φ hΦ a b₂) (Icc 0 T) := by
  let u₁ := rgShellOneSol lam Φ hΦ a b₁
  let a' := prependShell (u₁ T) (Φ.flow T (scaleUp lam a) (fun s ↦ lam * u₁ s)) lam
  have ha' : HasFiniteShellEnergy a' := (Φ.energy hT (ha.scaleUp lam)
    (contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hΦ a b₁))).prependShell _ lam
  let w₁ := rgShellOneSol lam Φ hΦ a' (timeShiftBoundary T b₂)
  have hglue := (isRGShellOneSol_glue hlam hT ha heq (rgShellOneSol_spec hΦ ha hb₁)
    (rgShellOneSol_spec hΦ ha' (contDiffOn_timeShiftBoundary hT hb₂))).1
  have huniq := rgShellOneSol_unique hΦ ha hb₂ hglue
  intro s hs; exact (ite_eq_left hs.2).symm.trans (huniq hs.1)

/-- Renormalization group (RG) operator `Φ ↦ R[Φ]` acting on a renormalizable `ShellFlowMap`. -/
@[expose] noncomputable def rgOp (lam : ℝ) (hlam : lam ≠ 0) (Φ : ShellFlowMap)
    (hΦ : IsRenormalizable lam Φ) : ShellFlowMap :=
  ShellFlowMap.ofRawFlow
    (fun t a b ↦
      let u₁ := rgShellOneSol lam Φ hΦ a b
      prependShell (u₁ t) (Φ.flow t (scaleUp lam a) (fun s ↦ lam * u₁ s)) lam)
    (fun {_} _ {_} _ ↦ by simp [rgShellOneSol_zero hΦ, prependShell_scaleUp hlam])
    (fun {t} ht {a} ha {b} hb ↦ (Φ.energy ht (ha.scaleUp lam)
      (contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hΦ a b))).prependShell _ lam)
    (fun {t} ht {a} ha {b₁ b₂} hb₁ hb₂ heq ↦ by
      have hu_eq := rgShellOneSol_causal hlam hΦ ht ha hb₁ hb₂ heq
      have hflow_eq := Φ.causal ht (ha.scaleUp lam)
        (contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hΦ a b₁))
        (contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hΦ a b₂))
        (fun s hs ↦ congr_arg (lam * ·) (hu_eq hs))
      simp only [hu_eq ⟨ht, le_rfl⟩, hflow_eq])
    (fun {t s} ht hs {a} ha {b} hb ↦ by
      let u₁ := rgShellOneSol lam Φ hΦ a b
      let a' := prependShell (u₁ t) (Φ.flow t (scaleUp lam a) (fun τ ↦ lam * u₁ τ)) lam
      have ha' : HasFiniteShellEnergy a' := (Φ.energy ht (ha.scaleUp lam)
        (contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hΦ a b))).prependShell _ lam
      let w₁ := rgShellOneSol lam Φ hΦ a' (timeShiftBoundary t b)
      obtain ⟨hsol, hflow_right⟩ := isRGShellOneSol_glue hlam ht ha (eqOn_refl b (Icc 0 t))
        (rgShellOneSol_spec hΦ ha hb)
        (rgShellOneSol_spec hΦ ha' (contDiffOn_timeShiftBoundary ht hb))
      have huniq := rgShellOneSol_unique hΦ ha hb hsol
      let v₁ : ℝ → ℝ := fun τ ↦ if τ ≤ t then u₁ τ else w₁ (τ - t)
      have hv_ts : v₁ (t + s) = w₁ s := by
        dsimp only [v₁]
        rcases hs.eq_or_lt with rfl | hgt
        · rw [add_zero, ite_eq_left le_rfl]; exact (rgShellOneSol_zero hΦ a' _).symm
        · rw [ite_eq_right (not_le.mpr (lt_add_of_pos_right t hgt)), add_sub_cancel_left]
      have hu_ts : u₁ (t + s) = w₁ s := (huniq (add_nonneg ht hs)).symm.trans hv_ts
      have hflow_v_u := Φ.causal (add_nonneg ht hs) (ha.scaleUp lam)
        (contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hΦ a b))
        (contDiffOn_one_const_mul lam ((rgShellOneSol_contDiffOn hΦ a b).congr huniq))
        (fun τ hτ ↦ congr_arg (lam * ·) (huniq hτ.1).symm)
      change prependShell (u₁ (t + s)) (Φ.flow (t + s) (scaleUp lam a) (fun τ ↦ lam * u₁ τ)) lam =
        prependShell (w₁ s) (Φ.flow s (scaleUp lam a') (fun r ↦ lam * w₁ r)) lam
      rw [hu_ts, hflow_v_u]; congr 1; exact hflow_right hs)

/-- Explicit formula for `(rgOp lam hlam Φ hΦ).flow t a b` on `t ≥ 0`, `a ∈ ℓ^2`, and $C^1$ `b`.
-/
@[simp, grind =]
theorem rgOp_apply {lam : ℝ} (hlam : lam ≠ 0) (Φ : ShellFlowMap) (hΦ : IsRenormalizable lam Φ)
    {t : ℝ} (ht : 0 ≤ t) {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    (rgOp lam hlam Φ hΦ).flow t a b =
      prependShell (rgShellOneSol lam Φ hΦ a b t)
        (Φ.flow t (scaleUp lam a) (fun s ↦ lam * rgShellOneSol lam Φ hΦ a b s)) lam := by
  unfold rgOp ShellFlowMap.ofRawFlow; dsimp only
  rcases ht.eq_or_lt with rfl | hgt
  · simp [rgShellOneSol_zero hΦ, prependShell_scaleUp hlam]
  · exact ite_eq_left ⟨hgt, ha, hb⟩

/-- Decomposition `(rgOp lam hlam Φ hΦ).flow t a b = S^- uTilde(t) + (u₁(t), 0, 0, ...)`. -/
theorem rgOp_apply_eq_add_scaleDown {lam : ℝ} (hlam : lam ≠ 0) (Φ : ShellFlowMap)
    (hΦ : IsRenormalizable lam Φ) {t : ℝ} (ht : 0 ≤ t) {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    (rgOp lam hlam Φ hΦ).flow t a b =
      scaleDown lam (Φ.flow t (scaleUp lam a) (fun s ↦ lam * rgShellOneSol lam Φ hΦ a b s)) +
        firstShellVec (rgShellOneSol lam Φ hΦ a b t) := by
  rw [rgOp_apply hlam Φ hΦ ht ha hb, prependShell_eq_add_scaleDown]

/-- Level-raising theorem for the RG operator: if `Φ` is a renormalizable `$N$-level
regularization` at `lam ≠ 0`, then `rgOp lam hlam Φ hΦ` is an `$(N + 1)$-level regularization`. -/
theorem isNLevelRegularization_rgOp {lam : ℝ} (hlam : lam ≠ 0) {N : ℕ} {Φ : ShellFlowMap}
    (hΦ : IsRenormalizable lam Φ) (hN : IsNLevelRegularization lam N Φ) :
    IsNLevelRegularization lam (N + 1) (rgOp lam hlam Φ hΦ) := by
  intro a ha b hb k hk
  let u₁ := rgShellOneSol lam Φ hΦ a b
  let uTilde : ℝ → ℕ → ℝ := Φ.traj (scaleUp lam a) (fun s ↦ lam * u₁ s)
  have htraj_eq : EqOn ((rgOp lam hlam Φ hΦ).traj a b)
      (fun t ↦ prependShell (u₁ t) (uTilde t) lam) (Ici 0) :=
    fun t ht ↦ rgOp_apply hlam Φ hΦ ht ha hb
  have hcongr : IsIdealDyadicShellAt lam b (fun t ↦ prependShell (u₁ t) (uTilde t) lam) k →
      IsIdealDyadicShellAt lam b ((rgOp lam hlam Φ hΦ).traj a b) k := fun hideal t ht ↦ by
    have hd := hideal t ht; rw [← htraj_eq ht] at hd
    exact hd.congr (fun s hs ↦ congr_fun (htraj_eq hs) k) (congr_fun (htraj_eq ht) k)
  refine hcongr ?_
  cases k with
  | zero =>
    intro t ht
    simpa [dyadicShellField_zero, prependShell_zero, prependShell_succ, uTilde,
      ShellFlowMap.traj] using (rgShellOneSol_spec hΦ ha hb).2.2 t ht
  | succ m =>
    rw [isIdealDyadicShellAt_prependShell_succ_iff hlam]
    exact hN (ha.scaleUp lam) (contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hΦ a b))
      m (Nat.lt_of_succ_lt_succ hk)

/-! ## Time-Scale Invariance, Ambiguity Elimination, and Canonical Regularizations -/

/-- A `ShellFlowMap` is time-scale invariant if for every `α > 0`, `t ≥ 0`, finite-energy initial
sequence `a`, and $C^1$ `b` on `[0, ∞)`,
`Φ_t(a, b) = (1 / α) • Φ_{t / α}(α • a, timeScaleBoundary α b)`. -/
@[expose] def IsTimeScaleInvariant (Φ : ShellFlowMap) : Prop :=
  ∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
    ∀ ⦃b : ℝ → ℝ⦄, ContDiffOn ℝ 1 b (Ici 0) →
    Φ.flow t a b = (1 / α) • Φ.flow (t / α) (α • a) (timeScaleBoundary α b)

theorem isTimeScaleInvariant_def (Φ : ShellFlowMap) :
    IsTimeScaleInvariant Φ =
      (∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
        ∀ ⦃b : ℝ → ℝ⦄, ContDiffOn ℝ 1 b (Ici 0) →
        Φ.flow t a b = (1 / α) • Φ.flow (t / α) (α • a) (timeScaleBoundary α b)) := rfl

/-- Characterization of `IsTimeScaleInvariant` via `timeScaleFlowMap`. -/
theorem isTimeScaleInvariant_iff_timeScaleFlowMap_eq {Φ : ShellFlowMap} :
    IsTimeScaleInvariant Φ ↔ ∀ (α : ℝ) (hα : 0 < α), timeScaleFlowMap α hα Φ = Φ := by
  refine ⟨fun hTS α hα ↦ ShellFlowMap.ext_on (fun {t} ht {a} ha {b} hb ↦ ?_),
    fun h α hα t ht a ha b hb ↦ ?_⟩
  · rw [timeScaleFlowMap_apply hα Φ ht ha hb, ← hTS hα ht ha hb]
  · conv_lhs => rw [← h α hα]
    exact timeScaleFlowMap_apply hα Φ ht ha hb

/-- Auxiliary `α`-rescaled small-scale trajectory
$\tilde{u}^{(\alpha)}(t) = \frac{1}{\alpha} \Phi_{t / \alpha}(\alpha S^+ a,
s \mapsto \alpha \lambda u_1(\alpha s))$. -/
@[expose] noncomputable def rescaledAuxTraj (lam α : ℝ) (Φ : ShellFlowMap) (a : ℕ → ℝ)
    (u₁ : ℝ → ℝ) (t : ℝ) : ℕ → ℝ :=
  (1 / α) • Φ.flow (t / α) (α • scaleUp lam a) (fun s ↦ α * lam * u₁ (α * s))

theorem rescaledAuxTraj_def (lam α : ℝ) (Φ : ShellFlowMap) (a : ℕ → ℝ) (u₁ : ℝ → ℝ) (t : ℝ) :
    rescaledAuxTraj lam α Φ a u₁ t =
      (1 / α) • Φ.flow (t / α) (α • scaleUp lam a) (fun s ↦ α * lam * u₁ (α * s)) := rfl

/-- Elimination of RG rescaling ambiguity: when `Φ` is time-scale invariant, `rescaledAuxTraj` is
independent of `α > 0` for all `t ≥ 0`, finite-energy `a`, and $C^1$ `u₁` on `[0, ∞)`. -/
theorem rescaledAuxTraj_eq_of_isTimeScaleInvariant {Φ : ShellFlowMap}
    (hTS : IsTimeScaleInvariant Φ) (lam : ℝ) {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t)
    {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {u₁ : ℝ → ℝ} (hu₁ : ContDiffOn ℝ 1 u₁ (Ici 0)) :
    rescaledAuxTraj lam α Φ a u₁ t = Φ.flow t (scaleUp lam a) (fun s ↦ lam * u₁ s) := by
  have hb_eq : (fun s ↦ α * lam * u₁ (α * s)) = timeScaleBoundary α (fun s ↦ lam * u₁ s) := by
    ext s; simp [timeScaleBoundary, mul_assoc]
  rw [rescaledAuxTraj, hb_eq, ← hTS hα ht (ha.scaleUp lam) (contDiffOn_one_const_mul lam hu₁)]

/-- Time-scaling equivariance of first-shell RG solutions for a time-scale invariant `Φ`. -/
theorem IsRGShellOneSol.timeScale {lam α : ℝ} (hα : 0 < α) {Φ : ShellFlowMap}
    (hTS : IsTimeScaleInvariant Φ) {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b u₁ : ℝ → ℝ}
    (hu₁ : IsRGShellOneSol lam Φ a b u₁) :
    IsRGShellOneSol lam Φ (α • a) (timeScaleBoundary α b) (fun s ↦ α * u₁ (α * s)) := by
  refine ⟨contDiffOn_timeScaleBoundary hα.le hu₁.contDiffOn, by simp [hu₁.2.1], fun s hs ↦ ?_⟩
  have hflow_inv := hTS hα (mul_nonneg hα.le hs) (ha.scaleUp lam)
    (contDiffOn_one_const_mul lam hu₁.contDiffOn)
  have hdiv : α * s / α = s := mul_div_cancel_left₀ s hα.ne'
  have hb_eq : timeScaleBoundary α (fun τ ↦ lam * u₁ τ) = fun τ ↦ lam * (α * u₁ (α * τ)) := by
    ext τ; simp [timeScaleBoundary, mul_left_comm]
  rw [hdiv, ← scaleUp_smul, hb_eq] at hflow_inv
  have hflow : Φ.flow s (scaleUp lam (α • a)) (fun τ ↦ lam * (α * u₁ (α * τ))) =
      α • Φ.flow (α * s) (scaleUp lam a) (fun τ ↦ lam * u₁ τ) := by
    rw [hflow_inv, smul_smul, mul_one_div_cancel hα.ne', one_smul]
  have hd := hasDerivWithinAt_timeScale hα (hu₁.2.2 (α * s) (mul_nonneg hα.le hs))
  rw [hflow]; convert hd using 1
  simp only [timeScaleBoundary_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    dyadicCoupling_smul]; ring

/-- Time-scale invariance of `Φ` implies time-scale invariance of `rgOp lam hlam Φ hΦ`. -/
theorem isTimeScaleInvariant_rgOp {lam : ℝ} (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (hΦ : IsRenormalizable lam Φ) (hTS : IsTimeScaleInvariant Φ) :
    IsTimeScaleInvariant (rgOp lam hlam Φ hΦ) := by
  intro α hα t ht a ha b hb
  let u₁ := rgShellOneSol lam Φ hΦ a b
  let u₁_α := rgShellOneSol lam Φ hΦ (α • a) (timeScaleBoundary α b)
  have hb_α := contDiffOn_timeScaleBoundary hα.le hb
  have huniq := rgShellOneSol_unique hΦ (ha.smul α) hb_α
    ((rgShellOneSol_spec hΦ ha hb).timeScale hα hTS ha)
  have hts : 0 ≤ t / α := div_nonneg ht hα.le
  have hu₁_eq : u₁_α (t / α) = α * u₁ t := by
    have h := (huniq hts).symm; dsimp only at h; rwa [mul_div_cancel₀ t hα.ne'] at h
  have hu_cd := contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hΦ a b)
  have hflow_congr :
      Φ.flow (t / α) (scaleUp lam (α • a)) (fun s ↦ lam * u₁_α s) =
        Φ.flow (t / α) (α • scaleUp lam a) (timeScaleBoundary α (fun s ↦ lam * u₁ s)) := by
    rw [scaleUp_smul]
    refine Φ.causal hts ((ha.scaleUp lam).smul α) (contDiffOn_one_const_mul lam
      (rgShellOneSol_contDiffOn hΦ (α • a) (timeScaleBoundary α b)))
      (contDiffOn_timeScaleBoundary hα.le hu_cd) (fun s hs ↦ ?_)
    have h : u₁_α s = α * u₁ (α * s) := (huniq hs.1).symm
    change lam * u₁_α s = α * (lam * u₁ (α * s)); rw [h]; ring
  rw [rgOp_apply hlam Φ hΦ ht ha hb, rgOp_apply hlam Φ hΦ hts (ha.smul α) hb_α]
  change prependShell (u₁ t) (Φ.flow t (scaleUp lam a) (fun s ↦ lam * u₁ s)) lam =
    (1 / α) • prependShell (u₁_α (t / α))
      (Φ.flow (t / α) (scaleUp lam (α • a)) (fun s ↦ lam * u₁_α s)) lam
  rw [hu₁_eq, hflow_congr, ← prependShell_smul (1 / α), one_div, inv_mul_cancel_left₀ hα.ne',
    ← one_div, (hTS hα ht (ha.scaleUp lam) hu_cd).symm]

/-- Step-by-step renormalizability of a `ShellFlowMap` up to `N` RG iterations. -/
@[expose] def IsRenormalizableUpTo (lam : ℝ) (hlam : lam ≠ 0) : ℕ → ShellFlowMap → Prop
  | 0, _ => True
  | N + 1, Φ => ∃ hΦ : IsRenormalizable lam Φ, IsRenormalizableUpTo lam hlam N (rgOp lam hlam Φ hΦ)

@[simp] theorem isRenormalizableUpTo_zero (lam : ℝ) (hlam : lam ≠ 0) (Φ : ShellFlowMap) :
    IsRenormalizableUpTo lam hlam 0 Φ ↔ True := Iff.rfl

@[simp] theorem isRenormalizableUpTo_succ (lam : ℝ) (hlam : lam ≠ 0) (N : ℕ) (Φ : ShellFlowMap) :
    IsRenormalizableUpTo lam hlam (N + 1) Φ ↔
      ∃ hΦ : IsRenormalizable lam Φ, IsRenormalizableUpTo lam hlam N (rgOp lam hlam Φ hΦ) :=
  Iff.rfl

/-- The `N`-th RG iterate `R^N[Φ]` of a flow map `Φ` renormalizable up to order `N`. -/
@[expose] noncomputable def rgIterate (lam : ℝ) (hlam : lam ≠ 0) :
    (N : ℕ) → (Φ : ShellFlowMap) → IsRenormalizableUpTo lam hlam N Φ → ShellFlowMap
  | 0, Φ, _ => Φ
  | N + 1, Φ, h => rgIterate lam hlam N (rgOp lam hlam Φ h.choose) h.choose_spec

@[simp] theorem rgIterate_zero (lam : ℝ) (hlam : lam ≠ 0) (Φ : ShellFlowMap)
    (h : IsRenormalizableUpTo lam hlam 0 Φ) : rgIterate lam hlam 0 Φ h = Φ := rfl

private theorem isRenormalizable_rgIterate_and_succ {lam : ℝ} (hlam : lam ≠ 0) :
    ∀ (N : ℕ) (Φ : ShellFlowMap) (hN : IsRenormalizableUpTo lam hlam N Φ)
      (hS : IsRenormalizableUpTo lam hlam (N + 1) Φ),
      ∃ hRen : IsRenormalizable lam (rgIterate lam hlam N Φ hN),
        rgIterate lam hlam (N + 1) Φ hS = rgOp lam hlam (rgIterate lam hlam N Φ hN) hRen
  | 0, _, _, hS => ⟨hS.choose, rfl⟩
  | N + 1, Φ, hN, hS => isRenormalizable_rgIterate_and_succ hlam N
      (rgOp lam hlam Φ hN.choose) hN.choose_spec hS.choose_spec

/-- A `ShellFlowMap` is infinitely renormalizable at `lam` if `R^N[Φ]` is renormalizable for all
`N : ℕ`. -/
@[expose] def IsInfinitelyRenormalizable (lam : ℝ) (hlam : lam ≠ 0) (Φ : ShellFlowMap) : Prop :=
  ∀ N : ℕ, IsRenormalizableUpTo lam hlam N Φ

theorem isInfinitelyRenormalizable_def (lam : ℝ) (hlam : lam ≠ 0) (Φ : ShellFlowMap) :
    IsInfinitelyRenormalizable lam hlam Φ = ∀ N : ℕ, IsRenormalizableUpTo lam hlam N Φ := rfl

/-- Unconditional `N`-th RG iterate `R^N[Φ]` for an infinitely renormalizable flow map `Φ`. -/
@[expose] noncomputable def rgIter (lam : ℝ) (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (hInf : IsInfinitelyRenormalizable lam hlam Φ) (N : ℕ) : ShellFlowMap :=
  rgIterate lam hlam N Φ (hInf N)

theorem rgIter_def (lam : ℝ) (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (hInf : IsInfinitelyRenormalizable lam hlam Φ) (N : ℕ) :
    rgIter lam hlam hInf N = rgIterate lam hlam N Φ (hInf N) := rfl

@[simp, grind =] theorem rgIter_zero (lam : ℝ) (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (hInf : IsInfinitelyRenormalizable lam hlam Φ) : rgIter lam hlam hInf 0 = Φ := rfl

/-- Every RG iterate `R^N[Φ]` of an infinitely renormalizable flow map is renormalizable. -/
theorem isRenormalizable_rgIter (lam : ℝ) (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (hInf : IsInfinitelyRenormalizable lam hlam Φ) (N : ℕ) :
    IsRenormalizable lam (rgIter lam hlam hInf N) :=
  (isRenormalizable_rgIterate_and_succ hlam N Φ (hInf N) (hInf (N + 1))).choose

/-- Exact one-step RG recursion `R^{N+1}[Φ] = R[R^N[Φ]]`. -/
theorem rgIter_succ (lam : ℝ) (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (hInf : IsInfinitelyRenormalizable lam hlam Φ) (N : ℕ) :
    rgIter lam hlam hInf (N + 1) =
      rgOp lam hlam (rgIter lam hlam hInf N) (isRenormalizable_rgIter lam hlam hInf N) :=
  (isRenormalizable_rgIterate_and_succ hlam N Φ (hInf N) (hInf (N + 1))).choose_spec

/-- Every `N`-th RG iterate `R^N[Φ]` is an `$N$-level regularization`. -/
theorem isNLevelRegularization_rgIter (lam : ℝ) (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (hInf : IsInfinitelyRenormalizable lam hlam Φ) (N : ℕ) :
    IsNLevelRegularization lam N (rgIter lam hlam hInf N) := by
  induction N with
  | zero => exact isNLevelRegularization_zero lam Φ
  | succ N ih =>
    rw [rgIter_succ]
    exact isNLevelRegularization_rgOp hlam (isRenormalizable_rgIter lam hlam hInf N) ih

/-- Time-scale invariance of `Φ` propagates to all RG iterates `R^N[Φ]`. -/
theorem isTimeScaleInvariant_rgIter (lam : ℝ) (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (hInf : IsInfinitelyRenormalizable lam hlam Φ) (hTS : IsTimeScaleInvariant Φ) (N : ℕ) :
    IsTimeScaleInvariant (rgIter lam hlam hInf N) := by
  induction N with
  | zero => exact hTS
  | succ N ih =>
    rw [rgIter_succ]
    exact isTimeScaleInvariant_rgOp hlam (isRenormalizable_rgIter lam hlam hInf N) ih

/-- A `ShellFlowMap` `Φ` is a **canonical regularization** at `lam` if `Φ` is infinitely
renormalizable and both `Φ` and all RG iterates `R^N[Φ]` (`N ≥ 1`) are time-scale invariant. -/
@[expose] def IsCanonicalRegularization (lam : ℝ) (hlam : lam ≠ 0) (Φ : ShellFlowMap) : Prop :=
  ∃ hInf : IsInfinitelyRenormalizable lam hlam Φ,
    ∀ N : ℕ, IsTimeScaleInvariant (rgIter lam hlam hInf N)

theorem isCanonicalRegularization_def (lam : ℝ) (hlam : lam ≠ 0) (Φ : ShellFlowMap) :
    IsCanonicalRegularization lam hlam Φ =
      (∃ hInf : IsInfinitelyRenormalizable lam hlam Φ,
        ∀ N : ℕ, IsTimeScaleInvariant (rgIter lam hlam hInf N)) := rfl

/-- Characterization of canonical regularizations: since time-scale invariance of `Φ` propagates to
all `R^N[Φ]`, `Φ` is canonical iff `Φ` is time-scale invariant and infinitely renormalizable. -/
@[grind =]
theorem isCanonicalRegularization_iff {lam : ℝ} (hlam : lam ≠ 0) {Φ : ShellFlowMap} :
    IsCanonicalRegularization lam hlam Φ ↔
      IsTimeScaleInvariant Φ ∧ IsInfinitelyRenormalizable lam hlam Φ :=
  ⟨fun ⟨hInf, hTS⟩ ↦ ⟨hTS 0, hInf⟩,
    fun ⟨hTS, hInf⟩ ↦ ⟨hInf, isTimeScaleInvariant_rgIter lam hlam hInf hTS⟩⟩

theorem IsCanonicalRegularization.isTimeScaleInvariant {lam : ℝ} {hlam : lam ≠ 0}
    {Φ : ShellFlowMap} (h : IsCanonicalRegularization lam hlam Φ) : IsTimeScaleInvariant Φ :=
  ((isCanonicalRegularization_iff hlam).mp h).1

theorem IsCanonicalRegularization.isInfinitelyRenormalizable {lam : ℝ} {hlam : lam ≠ 0}
    {Φ : ShellFlowMap} (h : IsCanonicalRegularization lam hlam Φ) :
    IsInfinitelyRenormalizable lam hlam Φ := ((isCanonicalRegularization_iff hlam).mp h).2

theorem IsCanonicalRegularization.isRenormalizable {lam : ℝ} {hlam : lam ≠ 0}
    {Φ : ShellFlowMap} (h : IsCanonicalRegularization lam hlam Φ) : IsRenormalizable lam Φ :=
  isRenormalizable_rgIter lam hlam h.isInfinitelyRenormalizable 0

/-- Stability of the space of canonical regularizations under the RG operator `R`. -/
theorem IsCanonicalRegularization.rgOp {lam : ℝ} (hlam : lam ≠ 0) {Φ : ShellFlowMap}
    (h : IsCanonicalRegularization lam hlam Φ) :
    IsCanonicalRegularization lam hlam
      (Papers.arxiv_2408_04659.rgOp lam hlam Φ h.isRenormalizable) :=
  (isCanonicalRegularization_iff hlam).mpr
    ⟨isTimeScaleInvariant_rgOp hlam h.isRenormalizable h.isTimeScaleInvariant,
      fun N ↦ (h.isInfinitelyRenormalizable (N + 1)).choose_spec⟩

/-- Explicit RG tower criterion for infinite renormalizability along `Φ_seq (N + 1) = R[Φ_seq N]`.
-/
theorem isInfinitelyRenormalizable_of_tower {lam : ℝ} (hlam : lam ≠ 0)
    (Φ_seq : ℕ → ShellFlowMap) (hRen : ∀ N : ℕ, IsRenormalizable lam (Φ_seq N))
    (hStep : ∀ N : ℕ, Φ_seq (N + 1) = rgOp lam hlam (Φ_seq N) (hRen N)) (N : ℕ) :
    IsInfinitelyRenormalizable lam hlam (Φ_seq N) := by
  have hup : ∀ (M K : ℕ), IsRenormalizableUpTo lam hlam M (Φ_seq K) := fun M ↦ by
    induction M with
    | zero => intro _; trivial
    | succ M ih => intro K; exact ⟨hRen K, hStep K ▸ ih (K + 1)⟩
  exact fun M ↦ hup M N

/-- Explicit evaluation of `rgIter` along an RG tower `Φ_seq (N + 1) = R[Φ_seq N]`. -/
theorem rgIter_of_tower {lam : ℝ} (hlam : lam ≠ 0) (Φ_seq : ℕ → ShellFlowMap)
    (hRen : ∀ N : ℕ, IsRenormalizable lam (Φ_seq N))
    (hStep : ∀ N : ℕ, Φ_seq (N + 1) = rgOp lam hlam (Φ_seq N) (hRen N)) (N M : ℕ) :
    rgIter lam hlam (isInfinitelyRenormalizable_of_tower hlam Φ_seq hRen hStep N) M =
      Φ_seq (N + M) := by
  induction M with
  | zero => simp | succ M ih => rw [rgIter_succ, Nat.add_succ, hStep (N + M)]; congr 1

/-- Explicit canonical-regularization criterion along an RG tower `Φ_seq (N + 1) = R[Φ_seq N]`. -/
theorem isCanonicalRegularization_of_tower {lam : ℝ} (hlam : lam ≠ 0)
    (Φ_seq : ℕ → ShellFlowMap) (hTS₀ : IsTimeScaleInvariant (Φ_seq 0))
    (hRen : ∀ N : ℕ, IsRenormalizable lam (Φ_seq N))
    (hStep : ∀ N : ℕ, Φ_seq (N + 1) = rgOp lam hlam (Φ_seq N) (hRen N)) (N : ℕ) :
    IsCanonicalRegularization lam hlam (Φ_seq N) := by
  have hInf₀ := isInfinitelyRenormalizable_of_tower hlam Φ_seq hRen hStep 0
  have heq : rgIter lam hlam hInf₀ N = Φ_seq N := by
    simpa using rgIter_of_tower hlam Φ_seq hRen hStep 0 N
  exact (isCanonicalRegularization_iff hlam).mpr
    ⟨heq ▸ isTimeScaleInvariant_rgIter lam hlam hInf₀ hTS₀ N,
      isInfinitelyRenormalizable_of_tower hlam Φ_seq hRen hStep N⟩

/-! ## Concrete `0`-Level and `1`-Level Regularization Flow-Map Witnesses -/

/-- Frozen (`0`-level cutoff) shell flow map `Φ_t(a, b) = a` holding all shells stationary. -/
@[expose] def staticFlowMap : ShellFlowMap where
  flow _ a _ := a
  init _ _ := rfl
  energy {_} _ {_} ha {_} _ := ha
  causal := by intros; rfl
  semigroup := by intros; rfl
  flow_of_neg := by intros; rfl
  flow_of_not_energy := by intros; rfl
  flow_of_not_contDiffOn := by intros; rfl

@[simp, grind =] theorem staticFlowMap_flow (t : ℝ) (a : ℕ → ℝ) (b : ℝ → ℝ) :
    staticFlowMap.flow t a b = a := rfl
theorem isNLevelRegularization_staticFlowMap (lam : ℝ) :
    IsNLevelRegularization lam 0 staticFlowMap := isNLevelRegularization_zero lam staticFlowMap
theorem isTimeScaleInvariant_staticFlowMap : IsTimeScaleInvariant staticFlowMap := by
  intro α hα _ _ a _ b _; simp [smul_smul, inv_mul_cancel₀ hα.ne']

/-- The frozen `0`-level flow map `staticFlowMap` is renormalizable at every `lam ≠ 0`. -/
theorem isRenormalizable_staticFlowMap {lam : ℝ} (hlam : lam ≠ 0) :
    IsRenormalizable lam staticFlowMap := by
  intro a ha b hb
  let f : ℝ → ℝ → ℝ := fun t u ↦ wavenumber lam 0 * dyadicCoupling lam (b t) u (a 1)
  let L : ℝ → ℝ := fun _ ↦ |lam ^ 2 * a 1|
  have hf_cont : ∀ u : ℝ, ContinuousOn (fun t ↦ f t u) (Ici 0) := fun _ ↦
    continuousOn_const.mul ((hb.continuousOn.pow 2).sub continuousOn_const)
  have hf_lip : ∀ t ∈ Ici 0, ∀ u v : ℝ, ‖f t u - f t v‖ ≤ L t * ‖u - v‖ := fun t _ u v ↦ by
    have hdiff : f t u - f t v = -(lam ^ 2 * a 1) * (u - v) := by
      simp only [f, wavenumber_zero, dyadicCoupling]; ring
    rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg]
  obtain ⟨u₁, hu₁⟩ := ODE.exists_isGlobalODESolutionIci continuousOn_const hf_cont hf_lip (a 0)
  have hu₁_cd : ContDiffOn ℝ 1 u₁ (Ici 0) := contDiffOn_one_of_hasDerivWithinAt
    (fun t ht ↦ hu₁.hasDerivWithinAt ht) (continuousOn_const.mul
      ((hb.continuousOn.pow 2).sub ((continuousOn_const.mul hu₁.continuousOn).mul
        continuousOn_const)))
  refine ⟨u₁, ⟨hu₁_cd, hu₁.apply_zero, fun t ht ↦ by
      simpa [f, scaleUp, mul_div_cancel_left₀ _ hlam] using hu₁.hasDerivWithinAt ht⟩,
    fun v₁ hv₁ ↦ ODE.eqOn_of_isGlobalODESolutionIci continuousOn_const hf_lip
      ⟨hv₁.continuousOn, hv₁.2.1, fun t ht ↦ by
        simpa [f, scaleUp, mul_div_cancel_left₀ _ hlam] using hv₁.2.2 t ht⟩ hu₁⟩

/-- Concrete `1`-level time-scale invariant `ShellFlowMap` from one RG step on `staticFlowMap`. -/
@[expose] noncomputable def rgStaticFlowMap (lam : ℝ) (hlam : lam ≠ 0) : ShellFlowMap :=
  rgOp lam hlam staticFlowMap (isRenormalizable_staticFlowMap hlam)
theorem isNLevelRegularization_rgStaticFlowMap {lam : ℝ} (hlam : lam ≠ 0) :
    IsNLevelRegularization lam 1 (rgStaticFlowMap lam hlam) :=
  isNLevelRegularization_rgOp hlam (isRenormalizable_staticFlowMap hlam)
    (isNLevelRegularization_staticFlowMap lam)
theorem isTimeScaleInvariant_rgStaticFlowMap {lam : ℝ} (hlam : lam ≠ 0) :
    IsTimeScaleInvariant (rgStaticFlowMap lam hlam) :=
  isTimeScaleInvariant_rgOp hlam (isRenormalizable_staticFlowMap hlam)
    isTimeScaleInvariant_staticFlowMap

end Papers.arxiv_2408_04659
