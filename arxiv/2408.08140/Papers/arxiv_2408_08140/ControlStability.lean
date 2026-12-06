module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Ivan, "Dynamical behaviors of the
   special fractional-order Chen-Lee system", arXiv:2408.08140,
   https://arxiv.org/abs/2408.08140v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08140.ChenLeeSystem
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Stabilization of the Special Fractional-Order Chen–Lee System

Formalizes Section 4 ("Controlling the chaotic behavior of the special fractional model", lines
303–394 of `Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`)
for Mihai Ivan, *"Dynamical behaviors of the special fractional-order Chen-Lee system"*,
`arXiv:2408.08140`:

1. **Controlled system and Jacobian**: defines the controlled special fractional Chen–Lee vector
   field `controlledSpecialChenLeeVec` with feedback control $k(x^2 - m)$, verifies that
   $e_2^m = (0, m, 0)$ remains an equilibrium
   (`controlledSpecialChenLeeEquilibrium_isEquilibriumPoint`), and computes the Jacobian matrix
   `controlledSpecialChenLeeJacobian` (`jacobianMatrix_controlledSpecialChenLeeVec_eq`).
2. **Stability and instability of $e_0 = (0, 0, 0)$ (Theorem 3)**: factors the characteristic
   polynomial at $e_0$ (`charpoly_controlledSpecialChenLeeJacobian_zero`) and establishes both
   Matignon spectral and nonlinear trajectory-level asymptotic stability for $k < 0, a < 0, c > 0$
   (`theorem3_1_i`) and instability for $k < 0$ with $ac > 0$ or $(a > 0 \land c < 0)$
   (`theorem3_1_ii`) as well as for $k > 0$ (`theorem3_2`).
3. **Stability and instability of $e_2^m = (0, m, 0)$, $m \ne 0$ (Theorem 4)**: defines the
   discriminant `chenLeeDiscriminant` and critical fractional order `chenLeeCriticalOrder`,
   factors the characteristic polynomial at $e_2^m$
   (`charpoly_controlledSpecialChenLeeJacobian_equilibrium`), proves the complex-conjugate root
   regimes (`theorem4_1_i`, `theorem4_1_ii_a_asymp`, `theorem4_1_ii_a_stable`, `theorem4_1_ii_b`),
   the positive-discriminant regimes (`theorem4_2_i`, `theorem4_2_ii_repaired_unstable`,
   `theorem4_2_ii_repaired_asympStable`) together with a counterexample to the unconditioned
   statement of Theorem 4.2(ii) (`theorem4_2_ii_counterexample`), and instability for $k > 0$
   (`theorem4_3`), including trajectory-level `ODE.IsCaputoLocallyAsymptoticallyStable` and
   `¬ ODE.IsCaputoLyapunovStable` conclusions in all non-critical regimes.
4. **Numerical benchmark parameter sets (Section 4.2)**: verifies Examples 1(1)–(2) and 2(1)–(3)
   in `example1_1`, `example1_2`, `example2_1`, `example2_2`, and `example2_3`.

## Main declarations

- `Papers.arxiv_2408_08140.controlledSpecialChenLeeVec`,
  `Papers.arxiv_2408_08140.controlledSpecialChenLeeEquilibrium_isEquilibriumPoint`,
  `Papers.arxiv_2408_08140.controlledSpecialChenLeeJacobian`,
  `Papers.arxiv_2408_08140.jacobianMatrix_controlledSpecialChenLeeVec_eq`: controlled vector
  field, equilibrium preservation, and Jacobian matrix.
- `Papers.arxiv_2408_08140.charpoly_controlledSpecialChenLeeJacobian_zero`,
  `Papers.arxiv_2408_08140.theorem3_1_i`,
  `Papers.arxiv_2408_08140.theorem3_1_ii`,
  `Papers.arxiv_2408_08140.theorem3_2`: Theorem 3 stability analysis at $e_0 = (0, 0, 0)$.
- `Papers.arxiv_2408_08140.chenLeeDiscriminant`,
  `Papers.arxiv_2408_08140.chenLeeCriticalOrder`,
  `Papers.arxiv_2408_08140.chenLeeDiscriminant_lt_zero_iff`,
  `Papers.arxiv_2408_08140.chenLeeDiscriminant_pos_iff`,
  `Papers.arxiv_2408_08140.charpoly_controlledSpecialChenLeeJacobian_equilibrium`: discriminant,
  critical order, and characteristic polynomial at $e_2^m$.
- `Papers.arxiv_2408_08140.theorem4_1_i`,
  `Papers.arxiv_2408_08140.theorem4_1_ii_a_asymp`,
  `Papers.arxiv_2408_08140.theorem4_1_ii_a_stable`,
  `Papers.arxiv_2408_08140.theorem4_1_ii_b`,
  `Papers.arxiv_2408_08140.theorem4_2_i`,
  `Papers.arxiv_2408_08140.theorem4_2_ii_repaired_unstable`,
  `Papers.arxiv_2408_08140.theorem4_2_ii_repaired_asympStable`,
  `Papers.arxiv_2408_08140.theorem4_2_ii_counterexample`,
  `Papers.arxiv_2408_08140.theorem4_3`: Theorem 4 stability analysis at $e_2^m$ ($m \ne 0$).
- `Papers.arxiv_2408_08140.example1_1`,
  `Papers.arxiv_2408_08140.example1_2`,
  `Papers.arxiv_2408_08140.example2_1`,
  `Papers.arxiv_2408_08140.example2_2`,
  `Papers.arxiv_2408_08140.example2_3`: Section 4.2 examples.

## Source correspondence

* `Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`
  (Section 4):
  - Equation `(15)` and $J_k(x, a, c)$:
    `Papers.arxiv_2408_08140.controlledSpecialChenLeeVec`,
    `Papers.arxiv_2408_08140.controlledSpecialChenLeeEquilibrium_isEquilibriumPoint`,
    `Papers.arxiv_2408_08140.controlledSpecialChenLeeJacobian`,
    `Papers.arxiv_2408_08140.jacobianMatrix_controlledSpecialChenLeeVec_eq`.
  - Theorem 3: `Papers.arxiv_2408_08140.charpoly_controlledSpecialChenLeeJacobian_zero`,
    `Papers.arxiv_2408_08140.theorem3_1_i`,
    `Papers.arxiv_2408_08140.theorem3_1_ii`,
    `Papers.arxiv_2408_08140.theorem3_2`.
  - Theorem 4: `Papers.arxiv_2408_08140.chenLeeDiscriminant`,
    `Papers.arxiv_2408_08140.chenLeeCriticalOrder`,
    `Papers.arxiv_2408_08140.chenLeeDiscriminant_lt_zero_iff`,
    `Papers.arxiv_2408_08140.chenLeeDiscriminant_pos_iff`,
    `Papers.arxiv_2408_08140.charpoly_controlledSpecialChenLeeJacobian_equilibrium`,
    `Papers.arxiv_2408_08140.theorem4_1_i`,
    `Papers.arxiv_2408_08140.theorem4_1_ii_a_asymp`,
    `Papers.arxiv_2408_08140.theorem4_1_ii_a_stable`,
    `Papers.arxiv_2408_08140.theorem4_1_ii_b`,
    `Papers.arxiv_2408_08140.theorem4_2_i`,
    `Papers.arxiv_2408_08140.theorem4_2_ii_repaired_unstable`,
    `Papers.arxiv_2408_08140.theorem4_2_ii_repaired_asympStable`,
    `Papers.arxiv_2408_08140.theorem4_2_ii_counterexample`,
    `Papers.arxiv_2408_08140.theorem4_3`.
  - Examples 1 and 2: `Papers.arxiv_2408_08140.example1_1`,
    `Papers.arxiv_2408_08140.example1_2`,
    `Papers.arxiv_2408_08140.example2_1`,
    `Papers.arxiv_2408_08140.example2_2`,
    `Papers.arxiv_2408_08140.example2_3`.

## Formalization Notes

* Theorem 4.2(ii) in `arXiv:2408.08140v1` (lines 361 and 378) considers $k < 0$, $\Delta > 0$,
  and $ac < 0$, states the $m$-interval as $(-\sqrt{3ac}, \sqrt{3ac})$ (where $\sqrt{3ac}$ is not
  real since $ac < 0$, whereas $\Delta > 0$ with $m \ne 0$ is $0 < |m| < |a + c|\sqrt{3}/2$), and
  concludes that the quadratic eigenvalues satisfy $\lambda_2 > 0$ and $\lambda_3 > 0$ (hence
  $e_2^m$ is unstable) for all $a, c \in \mathbb{R}^*$. Since $\lambda_2 \lambda_3 = m^2/3 - ac > 0$
  and $\lambda_2 + \lambda_3 = a - c$, both roots are positive (and $e_2^m$ is unstable) when
  $a > c$, whereas both roots are strictly negative (and $e_2^m$ is asymptotically stable for all
  $q \in (0, 1)$) when $a < c$. Disproved at $a = -2, c = 1, k = -1, m = 1/2$ in
  `theorem4_2_ii_counterexample` and repaired in `theorem4_2_ii_repaired_unstable` and
  `theorem4_2_ii_repaired_asympStable`.
* At the critical fractional order $q = q_2$ in Theorem 4.1(ii)(a), the complex-conjugate
  eigenvalues lie on the sector boundary $|\arg(\lambda_{2,3})| = q_2 \pi / 2$ (non-hyperbolic
  regime); `theorem4_1_ii_a_stable` establishes Matignon spectral local stability
  (`IsMatignonLocallyStable`), whereas nonlinear Lyapunov stability at the critical Hopf boundary
  is governed by higher-order nonlinear terms rather than linearization alone.
-/

public section

namespace Papers.arxiv_2408_08140

/-! ### 1. Controlled Special Fractional Chen–Lee System and Jacobian -/

section ControlledSystem

/-- Vector field of the special fractional-order Chen–Lee system with linear feedback control
$k(x^2 - m)$ targeting $e_2^m = (0, m, 0)$:
$f_k(x^1, x^2, x^3) = (-x^2 x^3 + a x^1,\, x^1 x^3 + k(x^2 - m),\, \frac{1}{3} x^1 x^2 - c x^3)$.
-/
@[expose] noncomputable def controlledSpecialChenLeeVec (a c k m : ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![-x 1 * x 2 + a * x 0, x 0 * x 2 + k * (x 1 - m), (1 / 3) * x 0 * x 1 - c * x 2]

/-- First component of `controlledSpecialChenLeeVec`. -/
@[simp, grind =] theorem controlledSpecialChenLeeVec_zero (a c k m : ℝ) (x : Fin 3 → ℝ) :
    controlledSpecialChenLeeVec a c k m x 0 = -x 1 * x 2 + a * x 0 := rfl

/-- Second component of `controlledSpecialChenLeeVec`. -/
@[simp, grind =] theorem controlledSpecialChenLeeVec_one (a c k m : ℝ) (x : Fin 3 → ℝ) :
    controlledSpecialChenLeeVec a c k m x 1 = x 0 * x 2 + k * (x 1 - m) := rfl

/-- Third component of `controlledSpecialChenLeeVec`. -/
@[simp, grind =] theorem controlledSpecialChenLeeVec_two (a c k m : ℝ) (x : Fin 3 → ℝ) :
    controlledSpecialChenLeeVec a c k m x 2 = (1 / 3) * x 0 * x 1 - c * x 2 := rfl

private lemma specialChenLeeEquilibrium_zero (m : ℝ) : specialChenLeeEquilibrium m 0 = 0 := rfl

private lemma specialChenLeeEquilibrium_one (m : ℝ) : specialChenLeeEquilibrium m 1 = m := rfl

private lemma specialChenLeeEquilibrium_two (m : ℝ) : specialChenLeeEquilibrium m 2 = 0 := rfl

/-- The target state $e_2^m = (0, m, 0)$ is an equilibrium point of the controlled special
fractional Chen–Lee vector field `controlledSpecialChenLeeVec a c k m`. -/
theorem controlledSpecialChenLeeEquilibrium_isEquilibriumPoint (a c k m : ℝ) :
    IsEquilibriumPoint (controlledSpecialChenLeeVec a c k m) (specialChenLeeEquilibrium m) := by
  rw [isEquilibriumPoint_iff]
  ext i
  fin_cases i <;>
    simp [specialChenLeeEquilibrium_zero, specialChenLeeEquilibrium_one,
      specialChenLeeEquilibrium_two]

/-- Jacobian matrix $J_k(x, a, c)$ of the controlled special fractional-order Chen–Lee system at
$x \in \mathbb{R}^3$:
$$J_k(x, a, c) = \begin{pmatrix} a & -x^3 & -x^2 \\ x^3 & k & x^1 \\ \frac{1}{3} x^2 &
\frac{1}{3} x^1 & -c \end{pmatrix}.$$ -/
noncomputable def controlledSpecialChenLeeJacobian (a c k : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => -x 2
    | 0, 2 => -x 1
    | 1, 0 => x 2
    | 1, 1 => k
    | 1, 2 => x 0
    | 2, 0 => (1 / 3) * x 1
    | 2, 1 => (1 / 3) * x 0
    | 2, 2 => -c
    | _, _ => 0

/-- The Fréchet-derivative Jacobian matrix of `controlledSpecialChenLeeVec a c k m` at $x$ equals
`controlledSpecialChenLeeJacobian a c k x`. -/
theorem jacobianMatrix_controlledSpecialChenLeeVec_eq (a c k m : ℝ) (x : Fin 3 → ℝ) :
    jacobianMatrix (controlledSpecialChenLeeVec a c k m) x =
      controlledSpecialChenLeeJacobian a c k x := by
  have hd0 : ∃ L₀ : (Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ controlledSpecialChenLeeVec a c k m y 0) L₀ x ∧
      ∀ v : Fin 3 → ℝ, L₀ v = (-x 1) * v 2 + (-x 2) * v 1 + a * v 0 := by
    have h12 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x).neg.mul
      (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x)
    have ha0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).const_mul a
    refine ⟨_, (h12.add ha0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [controlledSpecialChenLeeVec_zero]), fun v ↦ ?_⟩
    simp [ContinuousLinearMap.proj_apply]
  have hd1 : ∃ L₁ : (Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ controlledSpecialChenLeeVec a c k m y 1) L₁ x ∧
      ∀ v : Fin 3 → ℝ, L₁ v = x 0 * v 2 + x 2 * v 0 + k * v 1 := by
    have h02 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x)
    have hk1 := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x).sub_const m).const_mul k
    refine ⟨_, (h02.add hk1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [controlledSpecialChenLeeVec_one]), fun v ↦ ?_⟩
    simp [ContinuousLinearMap.proj_apply]
  have hd2 : ∃ L₂ : (Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ controlledSpecialChenLeeVec a c k m y 2) L₂ x ∧
      ∀ v : Fin 3 → ℝ, L₂ v = ((1 / 3) * x 0) * v 1 + ((1 / 3) * x 1) * v 0 - c * v 2 := by
    have h01 := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).const_mul ((1 : ℝ) / 3)).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x)
    have hc2 := (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x).const_mul c
    refine ⟨_, (h01.sub hc2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [controlledSpecialChenLeeVec_two]), fun v ↦ ?_⟩
    simp [ContinuousLinearMap.proj_apply]
    ring
  obtain ⟨L₀, hL₀_deriv, hL₀⟩ := hd0
  obtain ⟨L₁, hL₁_deriv, hL₁⟩ := hd1
  obtain ⟨L₂, hL₂_deriv, hL₂⟩ := hd2
  have hderiv : HasFDerivAt (controlledSpecialChenLeeVec a c k m)
      (ContinuousLinearMap.pi ![L₀, L₁, L₂]) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hL₀_deriv
    · exact hL₁_deriv
    · exact hL₂_deriv
  ext i j
  rw [jacobianMatrix_apply, hderiv.fderiv, ContinuousLinearMap.pi_apply]
  fin_cases i <;> fin_cases j <;>
    simp [controlledSpecialChenLeeJacobian, hL₀, hL₁, hL₂]

private lemma contDiff_controlledSpecialChenLeeVec (a c k m : ℝ) :
    ContDiff ℝ 2 (controlledSpecialChenLeeVec a c k m) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hcoord : ∀ j : Fin 3, ContDiff ℝ 2 (fun x : Fin 3 → ℝ ↦ x j) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff
  fin_cases i
  · simpa [controlledSpecialChenLeeVec_zero] using
      (((hcoord 1).neg.mul (hcoord 2)).add (contDiff_const.mul (hcoord 0)))
  · simpa [controlledSpecialChenLeeVec_one] using
      (((hcoord 0).mul (hcoord 2)).add (contDiff_const.mul ((hcoord 1).sub contDiff_const)))
  · simpa [controlledSpecialChenLeeVec_two] using
      (((contDiff_const.mul (hcoord 0)).mul (hcoord 1)).sub (contDiff_const.mul (hcoord 2)))

private lemma controlled_locallyAsymptoticallyStable_of_matignon {q a c k m : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hmat : IsMatignonAsymptoticallyStable q
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m))) :
    ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSpecialChenLeeVec a c k m)
      (specialChenLeeEquilibrium m) := by
  refine isCaputoLocallyAsymptoticallyStable_of_isMatignonAsymptoticallyStable hq0 hq1 one_pos
    (controlledSpecialChenLeeEquilibrium_isEquilibriumPoint a c k m)
    (contDiff_controlledSpecialChenLeeVec a c k m).continuous.continuousOn
    ((contDiff_controlledSpecialChenLeeVec a c k m).differentiable (by decide) _) ?_
  rw [jacobianMatrix_controlledSpecialChenLeeVec_eq]
  exact hmat

private lemma controlled_not_lyapunovStable_of_eigval {q a c k m : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (heig : ∃ μ : ℂ, Polynomial.aeval μ
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).charpoly = 0 ∧
      μ ≠ 0 ∧ |Complex.arg μ| < q * Real.pi / 2) :
    ¬ ODE.IsCaputoLyapunovStable q (controlledSpecialChenLeeVec a c k m)
      (specialChenLeeEquilibrium m) := by
  refine not_isCaputoLyapunovStable_of_eigval_sector hq0 hq1
    (controlledSpecialChenLeeEquilibrium_isEquilibriumPoint a c k m)
    (contDiff_controlledSpecialChenLeeVec a c k m).contDiffAt ?_
  rw [jacobianMatrix_controlledSpecialChenLeeVec_eq]
  exact heig

private lemma controlled_not_lyapunovStable_of_pos_root {q r a c k m : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r)
    (hroot : Polynomial.aeval (r : ℂ)
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).charpoly = 0) :
    ¬ ODE.IsCaputoLyapunovStable q (controlledSpecialChenLeeVec a c k m)
      (specialChenLeeEquilibrium m) := by
  refine not_isCaputoLyapunovStable_of_pos_root hq0 hq1 hr
    (controlledSpecialChenLeeEquilibrium_isEquilibriumPoint a c k m)
    (contDiff_controlledSpecialChenLeeVec a c k m).contDiffAt ?_
  rw [jacobianMatrix_controlledSpecialChenLeeVec_eq]
  exact hroot

end ControlledSystem

/-! ### 2. Theorem 3: Stability and Instability at $e_0 = (0, 0, 0)$ -/

section Theorem3

/-- Characteristic polynomial of $J_k(e_0, a, c)$ at $e_0 = (0, 0, 0)$:
$p_0(X) = (X - a)(X - k)(X + c)$. -/
theorem charpoly_controlledSpecialChenLeeJacobian_zero (a c k : ℝ) :
    (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium 0)).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C k) *
        (Polynomial.X + Polynomial.C c) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [controlledSpecialChenLeeJacobian, specialChenLeeEquilibrium_zero,
    specialChenLeeEquilibrium_one, specialChenLeeEquilibrium_two]

private lemma aeval_charpoly_zero_iff (a c k : ℝ) (μ : ℂ) :
    Polynomial.aeval μ
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium 0)).charpoly = 0 ↔
      μ = (a : ℂ) ∨ μ = (k : ℂ) ∨ μ = ((-c : ℝ) : ℂ) := by
  rw [charpoly_controlledSpecialChenLeeJacobian_zero]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- Theorem 3.1(i): for $k < 0$, $a < 0$, and $c > 0$, the equilibrium $e_0 = (0, 0, 0)$ of the
controlled special fractional Chen–Lee system is Matignon asymptotically stable and
trajectory-level locally asymptotically stable for every $q \in (0, 1)$. -/
theorem theorem3_1_i {q a c k : ℝ} (hq : q ∈ Set.Ioo 0 1) (hk : k < 0) (ha : a < 0) (hc : 0 < c) :
    IsMatignonAsymptoticallyStable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium 0)) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSpecialChenLeeVec a c k 0)
        (specialChenLeeEquilibrium 0) := by
  have hmat : IsMatignonAsymptoticallyStable q
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium 0)) := by
    refine isMatignonAsymptoticallyStable_of_neg_real_roots hq.2 fun μ hμ ↦ ?_
    rcases (aeval_charpoly_zero_iff a c k μ).mp hμ with rfl | rfl | rfl
    · exact ⟨a, ha, rfl⟩
    · exact ⟨k, hk, rfl⟩
    · exact ⟨-c, neg_lt_zero.mpr hc, rfl⟩
  exact ⟨hmat, controlled_locallyAsymptoticallyStable_of_matignon hq.1 hq.2 hmat⟩

/-- Theorem 3.1(ii): for $k < 0$ and $a, c \in \mathbb{R}^*$, if $ac > 0$ or ($a > 0$ and $c < 0$),
then $e_0 = (0, 0, 0)$ is Matignon unstable and not trajectory-level Lyapunov stable for every
$q \in (0, 1)$. -/
theorem theorem3_1_ii {q a c k : ℝ} (hq : q ∈ Set.Ioo 0 1) (hk : k < 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hac : a * c > 0 ∨ (a > 0 ∧ c < 0)) :
    IsMatignonUnstable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium 0)) ∧
      ¬ ODE.IsCaputoLyapunovStable q (controlledSpecialChenLeeVec a c k 0)
        (specialChenLeeEquilibrium 0) := by
  let r : ℝ := if k < 0 then max a (-c) else k
  have hr_eq : r = max a (-c) := ite_eq_left hk
  have hr_pos : 0 < r := by
    rw [hr_eq]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      · exact lt_max_of_lt_right (neg_pos.mpr hc_neg)
      · exfalso
        have hprod_neg : a * c < 0 := mul_neg_of_neg_of_pos ha_neg hc_pos
        rcases hac with hac_pos | ⟨ha_pos, _⟩ <;> linarith
    · exact lt_max_of_lt_left ha_pos
  have hr_root : (r : ℂ) = (a : ℂ) ∨ (r : ℂ) = (k : ℂ) ∨ (r : ℂ) = ((-c : ℝ) : ℂ) := by
    rw [hr_eq]
    rcases le_total a (-c) with hle | hle
    · rw [max_eq_right hle]
      exact Or.inr (Or.inr rfl)
    · rw [max_eq_left hle]
      exact Or.inl rfl
  have hchar : Polynomial.aeval (r : ℂ)
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium 0)).charpoly = 0 :=
    (aeval_charpoly_zero_iff a c k (r : ℂ)).mpr hr_root
  exact ⟨isMatignonUnstable_of_nonneg_real_root hq.1 hr_pos.le hchar,
    controlled_not_lyapunovStable_of_pos_root hq.1 hq.2 hr_pos hchar⟩

/-- Theorem 3.2: for $k > 0$ and $a, c \in \mathbb{R}^*$, the equilibrium $e_0 = (0, 0, 0)$ is
Matignon unstable and not trajectory-level Lyapunov stable for every $q \in (0, 1)$. -/
theorem theorem3_2 {q a c k : ℝ} (hq : q ∈ Set.Ioo 0 1) (hk : 0 < k) (ha : a ≠ 0) (hc : c ≠ 0) :
    IsMatignonUnstable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium 0)) ∧
      ¬ ODE.IsCaputoLyapunovStable q (controlledSpecialChenLeeVec a c k 0)
        (specialChenLeeEquilibrium 0) := by
  obtain ⟨r, hr_pos, hr_root⟩ : ∃ r : ℝ, 0 < r ∧ (r : ℂ) = (k : ℂ) := by
    by_cases h0 : a = 0 ∨ c = 0
    · rcases h0 with rfl | rfl
      · exact absurd rfl ha
      · exact absurd rfl hc
    · exact ⟨k, hk, rfl⟩
  have hchar : Polynomial.aeval (r : ℂ)
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium 0)).charpoly = 0 :=
    (aeval_charpoly_zero_iff a c k (r : ℂ)).mpr (Or.inr (Or.inl hr_root))
  exact ⟨isMatignonUnstable_of_nonneg_real_root hq.1 hr_pos.le hchar,
    controlled_not_lyapunovStable_of_pos_root hq.1 hq.2 hr_pos hchar⟩

end Theorem3

/-! ### 3. Theorem 4: Stability and Instability at $e_2^m = (0, m, 0)$ ($m \ne 0$) -/

section Theorem4

/-- Discriminant $\Delta = (a + c)^2 - \frac{4}{3} m^2$ governing the quadratic factor of the
characteristic polynomial of $J_k(e_2^m, a, c)$. -/
noncomputable def chenLeeDiscriminant (a c m : ℝ) : ℝ :=
  (a + c) ^ 2 - (4 / 3) * m ^ 2

/-- Critical fractional order $q_2 = \frac{2}{\pi} \arctan\!\left(\frac{\sqrt{-\Delta}}{a - c}
\right)$ at which $e_2^m$ undergoes a Hopf-type stability transition for $\Delta < 0$ and
$a > c$. -/
noncomputable def chenLeeCriticalOrder (a c m : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c))

/-- Equivalence between $\Delta < 0$ and $|m| > \frac{|a + c|\sqrt{3}}{2}$. -/
theorem chenLeeDiscriminant_lt_zero_iff (a c m : ℝ) :
    chenLeeDiscriminant a c m < 0 ↔ |a + c| * Real.sqrt 3 / 2 < |m| := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg₁ : 0 ≤ |a + c| * Real.sqrt 3 / 2 := by positivity
  have hnonneg₂ : 0 ≤ |m| := abs_nonneg m
  constructor
  · intro hΔ
    have hsq : (|a + c| * Real.sqrt 3 / 2) ^ 2 < |m| ^ 2 := by
      calc (|a + c| * Real.sqrt 3 / 2) ^ 2
          = ((a + c) ^ 2 * Real.sqrt 3 ^ 2) / 4 := by rw [div_pow, mul_pow, sq_abs]; ring
        _ = (3 / 4) * (a + c) ^ 2 := by rw [hs3]; ring
        _ < m ^ 2 := by dsimp only [chenLeeDiscriminant] at hΔ; linarith
        _ = |m| ^ 2 := (sq_abs m).symm
    nlinarith
  · intro hm
    have hsq : (|a + c| * Real.sqrt 3 / 2) ^ 2 < |m| ^ 2 := by nlinarith
    have hsq' : (3 / 4) * (a + c) ^ 2 < m ^ 2 := by
      calc (3 / 4) * (a + c) ^ 2
          = ((a + c) ^ 2 * Real.sqrt 3 ^ 2) / 4 := by rw [hs3]; ring
        _ = (|a + c| * Real.sqrt 3 / 2) ^ 2 := by rw [div_pow, mul_pow, sq_abs]; ring
        _ < |m| ^ 2 := hsq
        _ = m ^ 2 := sq_abs m
    dsimp only [chenLeeDiscriminant]
    linarith

/-- Equivalence between $\Delta > 0$ and $|m| < \frac{|a + c|\sqrt{3}}{2}$. -/
theorem chenLeeDiscriminant_pos_iff (a c m : ℝ) :
    0 < chenLeeDiscriminant a c m ↔ |m| < |a + c| * Real.sqrt 3 / 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg₁ : 0 ≤ |m| := abs_nonneg m
  have hnonneg₂ : 0 ≤ |a + c| * Real.sqrt 3 / 2 := by positivity
  constructor
  · intro hΔ
    have hsq : |m| ^ 2 < (|a + c| * Real.sqrt 3 / 2) ^ 2 := by
      calc |m| ^ 2 = m ^ 2 := sq_abs m
        _ < (3 / 4) * (a + c) ^ 2 := by dsimp only [chenLeeDiscriminant] at hΔ; linarith
        _ = ((a + c) ^ 2 * Real.sqrt 3 ^ 2) / 4 := by rw [hs3]; ring
        _ = (|a + c| * Real.sqrt 3 / 2) ^ 2 := by rw [div_pow, mul_pow, sq_abs]; ring
    nlinarith
  · intro hm
    have hsq : |m| ^ 2 < (|a + c| * Real.sqrt 3 / 2) ^ 2 := by nlinarith
    have hsq' : m ^ 2 < (3 / 4) * (a + c) ^ 2 := by
      calc m ^ 2 = |m| ^ 2 := (sq_abs m).symm
        _ < (|a + c| * Real.sqrt 3 / 2) ^ 2 := hsq
        _ = ((a + c) ^ 2 * Real.sqrt 3 ^ 2) / 4 := by rw [div_pow, mul_pow, sq_abs]; ring
        _ = (3 / 4) * (a + c) ^ 2 := by rw [hs3]; ring
    dsimp only [chenLeeDiscriminant]
    linarith

/-- Characteristic polynomial of $J_k(e_2^m, a, c)$ at $e_2^m = (0, m, 0)$:
$p_2(X) = (X - k)\bigl(X^2 - (a - c)X + \frac{m^2}{3} - ac\bigr)$. -/
theorem charpoly_controlledSpecialChenLeeJacobian_equilibrium (a c k m : ℝ) :
    (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).charpoly =
      (Polynomial.X - Polynomial.C k) *
        (Polynomial.X ^ 2 - Polynomial.C (a - c) * Polynomial.X +
          Polynomial.C (m ^ 2 / 3 - a * c)) := by
  have hdet :
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).charpoly =
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C k) *
          (Polynomial.X - Polynomial.C (-c)) -
          Polynomial.C (-m) * (Polynomial.X - Polynomial.C k) * Polynomial.C ((1 / 3) * m) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [controlledSpecialChenLeeJacobian, specialChenLeeEquilibrium_zero,
      specialChenLeeEquilibrium_one, specialChenLeeEquilibrium_two]
  rw [hdet]
  simp only [map_one, map_neg, map_sub, div_eq_mul_inv, map_mul, map_pow]
  ring

private lemma quad_disc_eq_chenLeeDiscriminant (a c m : ℝ) :
    (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) = chenLeeDiscriminant a c m := by
  dsimp only [chenLeeDiscriminant]
  ring

private lemma aeval_charpoly_equilibrium_iff (a c k m : ℝ) (μ : ℂ) :
    Polynomial.aeval μ
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).charpoly = 0 ↔
      μ = (k : ℂ) ∨
        μ ^ 2 - ((a - c : ℝ) : ℂ) * μ + ((m ^ 2 / 3 - a * c : ℝ) : ℂ) = 0 := by
  rw [charpoly_controlledSpecialChenLeeJacobian_equilibrium]
  simp [sub_eq_zero]

private lemma quad_roots_of_disc_neg {b d : ℝ} (hΔ : b ^ 2 - 4 * d < 0) (μ : ℂ) :
    μ ^ 2 - (b : ℂ) * μ + (d : ℂ) = 0 ↔
      μ = ⟨b / 2, Real.sqrt (-(b ^ 2 - 4 * d)) / 2⟩ ∨
        μ = ⟨b / 2, -(Real.sqrt (-(b ^ 2 - 4 * d)) / 2)⟩ := by
  set ω := Real.sqrt (-(b ^ 2 - 4 * d))
  have hω_sq : ω ^ 2 = -(b ^ 2 - 4 * d) := Real.sq_sqrt (by linarith)
  set μ₁ : ℂ := ⟨b / 2, ω / 2⟩
  set μ₂ : ℂ := ⟨b / 2, -(ω / 2)⟩
  have hsum : μ₁ + μ₂ = (b : ℂ) := by
    apply Complex.ext <;> simp [μ₁, μ₂]
  have hprod : μ₁ * μ₂ = (d : ℂ) := by
    apply Complex.ext
    · simp only [μ₁, μ₂, Complex.mul_re, Complex.ofReal_re]
      nlinarith
    · simp only [μ₁, μ₂, Complex.mul_im, Complex.ofReal_im]
      ring
  have hfac : μ ^ 2 - (b : ℂ) * μ + (d : ℂ) = (μ - μ₁) * (μ - μ₂) := by
    calc μ ^ 2 - (b : ℂ) * μ + (d : ℂ)
        = μ ^ 2 - (μ₁ + μ₂) * μ + μ₁ * μ₂ := by rw [hsum, hprod]
      _ = (μ - μ₁) * (μ - μ₂) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma abs_arg_mk_of_re_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    |Complex.arg ⟨x, y⟩| = Real.arctan (|y| / x) := by
  set z : ℂ := ⟨x, y⟩
  have hlt : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hbounds := abs_lt.mp hlt
  have harg : Complex.arg z = Real.arctan (y / x) := by
    have htan : Real.tan (Complex.arg z) = y / x := Complex.tan_arg z
    rw [← htan, Real.arctan_tan hbounds.1 hbounds.2]
  rw [harg]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr (div_nonneg hy hx.le)), abs_of_nonneg hy]
  · rw [abs_of_nonpos (Real.arctan_le_zero.mpr (div_nonpos_of_nonpos_of_nonneg hy hx.le)),
      ← Real.arctan_neg, ← neg_div, abs_of_nonpos hy]

private lemma quad_roots_of_disc_pos {b d : ℝ} (hΔ : 0 < b ^ 2 - 4 * d) (μ : ℂ) :
    μ ^ 2 - (b : ℂ) * μ + (d : ℂ) = 0 ↔
      μ = (((b + Real.sqrt (b ^ 2 - 4 * d)) / 2 : ℝ) : ℂ) ∨
        μ = (((b - Real.sqrt (b ^ 2 - 4 * d)) / 2 : ℝ) : ℂ) := by
  set s := Real.sqrt (b ^ 2 - 4 * d)
  have hs_sq : s ^ 2 = b ^ 2 - 4 * d := Real.sq_sqrt hΔ.le
  set r₁ : ℝ := (b + s) / 2
  set r₂ : ℝ := (b - s) / 2
  have hsum : (r₁ : ℂ) + (r₂ : ℂ) = (b : ℂ) := by
    norm_cast
    dsimp only [r₁, r₂]
    ring
  have hprod : (r₁ : ℂ) * (r₂ : ℂ) = (d : ℂ) := by
    norm_cast
    dsimp only [r₁, r₂]
    nlinarith
  have hfac : μ ^ 2 - (b : ℂ) * μ + (d : ℂ) = (μ - (r₁ : ℂ)) * (μ - (r₂ : ℂ)) := by
    calc μ ^ 2 - (b : ℂ) * μ + (d : ℂ)
        = μ ^ 2 - ((r₁ : ℂ) + (r₂ : ℂ)) * μ + (r₁ : ℂ) * (r₂ : ℂ) := by rw [hsum, hprod]
      _ = (μ - (r₁ : ℂ)) * (μ - (r₂ : ℂ)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma controlledJac_eq_row0 (a c k m : ℝ) (v : Fin 3 → ℂ) :
    (Matrix.toLin'
      ((controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).map
        (algebraMap ℝ ℂ))) v 0 = (a : ℂ) * v 0 - (m : ℂ) * v 2 := by
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    controlledSpecialChenLeeJacobian, specialChenLeeEquilibrium_zero,
    specialChenLeeEquilibrium_one, specialChenLeeEquilibrium_two]
  ring

private lemma controlledJac_eq_row1 (a c k m : ℝ) (v : Fin 3 → ℂ) :
    (Matrix.toLin'
      ((controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).map
        (algebraMap ℝ ℂ))) v 1 = (k : ℂ) * v 1 := by
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    controlledSpecialChenLeeJacobian, specialChenLeeEquilibrium_zero,
    specialChenLeeEquilibrium_one, specialChenLeeEquilibrium_two]

private lemma controlledJac_eq_row2 (a c k m : ℝ) (v : Fin 3 → ℂ) :
    (Matrix.toLin'
      ((controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).map
        (algebraMap ℝ ℂ))) v 2 = ((1 / 3 : ℝ) : ℂ) * (m : ℂ) * v 0 - (c : ℂ) * v 2 := by
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    controlledSpecialChenLeeJacobian, specialChenLeeEquilibrium_zero,
    specialChenLeeEquilibrium_one, specialChenLeeEquilibrium_two]
  ring

private lemma eigenspace_finrank_eq_one_of_im_ne_zero {a c k m : ℝ} {μ : ℂ}
    (hμ_im : μ.im ≠ 0)
    (hμ_quad : μ ^ 2 - ((a - c : ℝ) : ℂ) * μ + ((m ^ 2 / 3 - a * c : ℝ) : ℂ) = 0) :
    Module.finrank ℂ
      (Module.End.eigenspace
        (Matrix.toLin'
          ((controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).map
            (algebraMap ℝ ℂ))) μ) = 1 := by
  set M := controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)
  set T : Module.End ℂ (Fin 3 → ℂ) := Matrix.toLin' (M.map (algebraMap ℝ ℂ))
  have hk_ne : (k : ℂ) - μ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
    exact hμ_im him
  have ha_ne : (a : ℂ) - μ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
    exact hμ_im him
  let w : Fin 3 → ℂ := ![(m : ℂ) / ((a : ℂ) - μ), 0, 1]
  have hw_ne : w ≠ 0 := by
    intro h
    have h2 := congrFun h 2
    simp [w] at h2
  have hw_mem : w ∈ Module.End.eigenspace T μ := by
    rw [Module.End.mem_genEigenspace_one]
    ext i
    fin_cases i
    · change T w 0 = μ * w 0
      rw [controlledJac_eq_row0]
      simp [w]
      field_simp [ha_ne]
      ring
    · change T w 1 = μ * w 1
      rw [controlledJac_eq_row1]
      simp [w]
    · change T w 2 = μ * w 2
      rw [controlledJac_eq_row2]
      simp [w]
      field_simp [ha_ne]
      push_cast at hμ_quad
      have h3 : (3 : ℂ) ≠ 0 := by norm_num
      field_simp [h3] at hμ_quad ⊢
      linear_combination hμ_quad
  have hle : Module.End.eigenspace T μ ≤ Submodule.span ℂ {w} := by
    intro v hv
    rw [Module.End.mem_genEigenspace_one] at hv
    have hv0 : T v 0 = μ * v 0 := congrFun hv 0
    have hv1 : T v 1 = μ * v 1 := congrFun hv 1
    rw [controlledJac_eq_row0] at hv0
    rw [controlledJac_eq_row1] at hv1
    have hv1_zero : v 1 = 0 := by
      have hmul : ((k : ℂ) - μ) * v 1 = 0 := by linear_combination hv1
      exact (mul_eq_zero.mp hmul).resolve_left hk_ne
    have hv0_eq : v 0 = v 2 * ((m : ℂ) / ((a : ℂ) - μ)) := by
      have hmul : ((a : ℂ) - μ) * v 0 = (m : ℂ) * v 2 := by linear_combination hv0
      rw [← mul_div_assoc, eq_div_iff ha_ne]
      linear_combination hmul
    refine Submodule.mem_span_singleton.mpr ⟨v 2, ?_⟩
    ext i
    fin_cases i
    · simp [w, hv0_eq]
    · simp [w, hv1_zero]
    · simp [w]
  have hfin_le : Module.finrank ℂ (Module.End.eigenspace T μ) ≤ 1 :=
    (Submodule.finrank_mono hle).trans (finrank_span_singleton hw_ne).le
  have hfin_ge : 1 ≤ Module.finrank ℂ (Module.End.eigenspace T μ) :=
    (finrank_span_singleton hw_ne).symm.trans_le
      (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)))
  exact le_antisymm hfin_le hfin_ge

/-- Theorem 4.1(i): for $k < 0$, $\Delta < 0$ (equivalently $|m| > |a + c|\sqrt{3}/2$), and
$a < c$, the equilibrium $e_2^m = (0, m, 0)$ is Matignon asymptotically stable and
trajectory-level locally asymptotically stable for all $q \in (0, 1)$. -/
theorem theorem4_1_i {q a c k m : ℝ} (hk : k < 0) (hΔ : chenLeeDiscriminant a c m < 0)
    (hac : a < c) (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonAsymptoticallyStable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSpecialChenLeeVec a c k m)
        (specialChenLeeEquilibrium m) := by
  have hdisc : (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) < 0 := by
    rw [quad_disc_eq_chenLeeDiscriminant]
    exact hΔ
  have hmat : IsMatignonAsymptoticallyStable q
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) := by
    rw [isMatignonAsymptoticallyStable_iff]
    intro μ hμ
    rcases (aeval_charpoly_equilibrium_iff a c k m μ).mp hμ with rfl | hquad
    · rw [Complex.arg_ofReal_of_neg hk, abs_of_pos Real.pi_pos]
      nlinarith [hq.2, Real.pi_pos]
    · have hre_neg : μ.re < 0 := by
        rcases (quad_roots_of_disc_neg hdisc μ).mp hquad with rfl | rfl <;>
          dsimp only <;> linarith
      have hgt : Real.pi / 2 < |Complex.arg μ| := by
        rw [← not_le, Complex.abs_arg_le_pi_div_two_iff]
        exact not_le.mpr hre_neg
      nlinarith [hq.2, Real.pi_pos]
  exact ⟨hmat, controlled_locallyAsymptoticallyStable_of_matignon hq.1 hq.2 hmat⟩

/-- Theorem 4.1(ii)(a) (asymptotic stability regime): for $k < 0$, $\Delta < 0$, and $a > c$, the
equilibrium $e_2^m = (0, m, 0)$ is Matignon asymptotically stable and trajectory-level locally
asymptotically stable for all $q \in (0, q_2)$. -/
theorem theorem4_1_ii_a_asymp {q a c k m : ℝ} (hk : k < 0) (hΔ : chenLeeDiscriminant a c m < 0)
    (hac : c < a) (hq0 : 0 < q) (hq2 : q < chenLeeCriticalOrder a c m) :
    IsMatignonAsymptoticallyStable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSpecialChenLeeVec a c k m)
        (specialChenLeeEquilibrium m) := by
  have hdisc : (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) < 0 := by
    rw [quad_disc_eq_chenLeeDiscriminant]
    exact hΔ
  have hb_pos : 0 < (a - c) / 2 := by linarith
  have hq2_lt_one : chenLeeCriticalOrder a c m < 1 := by
    dsimp only [chenLeeCriticalOrder]
    have harctan := Real.arctan_lt_pi_div_two (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c))
    have hpi : 0 < Real.pi := Real.pi_pos
    calc (2 / Real.pi) * Real.arctan (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c))
        < (2 / Real.pi) * (Real.pi / 2) := by gcongr
      _ = 1 := by field_simp
  have hq_mem : q ∈ Set.Ioo 0 1 := ⟨hq0, hq2.trans hq2_lt_one⟩
  have hmat : IsMatignonAsymptoticallyStable q
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) := by
    rw [isMatignonAsymptoticallyStable_iff]
    intro μ hμ
    rcases (aeval_charpoly_equilibrium_iff a c k m μ).mp hμ with rfl | hquad
    · rw [Complex.arg_ofReal_of_neg hk, abs_of_pos Real.pi_pos]
      nlinarith [hq_mem.2, Real.pi_pos]
    · set ω := Real.sqrt (-((a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c)))
      have hω_half : 0 ≤ ω / 2 := by positivity
      have htwo : (2 : ℝ) ≠ 0 := two_ne_zero
      have harg_eq : |Complex.arg μ| = Real.arctan (ω / (a - c)) := by
        rcases (quad_roots_of_disc_neg hdisc μ).mp hquad with rfl | rfl
        · rw [abs_arg_mk_of_re_pos hb_pos, abs_of_nonneg hω_half,
            div_div_div_cancel_right₀ htwo]
        · rw [abs_arg_mk_of_re_pos hb_pos, abs_neg, abs_of_nonneg hω_half,
            div_div_div_cancel_right₀ htwo]
      have hω_eq : ω = Real.sqrt (-chenLeeDiscriminant a c m) := by
        dsimp only [ω]
        rw [quad_disc_eq_chenLeeDiscriminant]
      rw [harg_eq, hω_eq]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hmul : q * (Real.pi / 2) <
          ((2 / Real.pi) * Real.arctan (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c))) *
            (Real.pi / 2) :=
        mul_lt_mul_of_pos_right hq2 (half_pos hpi)
      have hcancel :
          ((2 / Real.pi) * Real.arctan (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c))) *
            (Real.pi / 2) =
            Real.arctan (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c)) := by
        field_simp
      linarith
  exact ⟨hmat, controlled_locallyAsymptoticallyStable_of_matignon hq_mem.1 hq_mem.2 hmat⟩

/-- Theorem 4.1(ii)(a) (critical stability boundary): for $k < 0$, $\Delta < 0$, and $a > c$, at
the critical order $q = q_2$ the equilibrium $e_2^m = (0, m, 0)$ is Matignon locally stable. -/
theorem theorem4_1_ii_a_stable {q a c k m : ℝ} (hk : k < 0) (hΔ : chenLeeDiscriminant a c m < 0)
    (hac : c < a) (hq : q = chenLeeCriticalOrder a c m) :
    IsMatignonLocallyStable q
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) := by
  have hdisc : (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) < 0 := by
    rw [quad_disc_eq_chenLeeDiscriminant]
    exact hΔ
  have hb_pos : 0 < (a - c) / 2 := by linarith
  have hq_lt_one : q < 1 := by
    rw [hq]
    dsimp only [chenLeeCriticalOrder]
    have harctan := Real.arctan_lt_pi_div_two (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c))
    have hpi : 0 < Real.pi := Real.pi_pos
    calc (2 / Real.pi) * Real.arctan (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c))
        < (2 / Real.pi) * (Real.pi / 2) := by gcongr
      _ = 1 := by field_simp
  rw [isMatignonLocallyStable_iff]
  intro μ hμ
  rcases (aeval_charpoly_equilibrium_iff a c k m μ).mp hμ with rfl | hquad
  · refine Or.inl ?_
    rw [Complex.arg_ofReal_of_neg hk, abs_of_pos Real.pi_pos]
    nlinarith [hq_lt_one, Real.pi_pos]
  · refine Or.inr ⟨?_, ?_⟩
    · set ω := Real.sqrt (-((a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c)))
      have hω_half : 0 ≤ ω / 2 := by positivity
      have htwo : (2 : ℝ) ≠ 0 := two_ne_zero
      have harg_eq : |Complex.arg μ| = Real.arctan (ω / (a - c)) := by
        rcases (quad_roots_of_disc_neg hdisc μ).mp hquad with rfl | rfl
        · rw [abs_arg_mk_of_re_pos hb_pos, abs_of_nonneg hω_half,
            div_div_div_cancel_right₀ htwo]
        · rw [abs_arg_mk_of_re_pos hb_pos, abs_neg, abs_of_nonneg hω_half,
            div_div_div_cancel_right₀ htwo]
      have hω_eq : ω = Real.sqrt (-chenLeeDiscriminant a c m) := by
        dsimp only [ω]
        rw [quad_disc_eq_chenLeeDiscriminant]
      rw [harg_eq, hω_eq, hq]
      dsimp only [chenLeeCriticalOrder]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    · set ω := Real.sqrt (-((a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c)))
      have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
      have him_ne : μ.im ≠ 0 := by
        rcases (quad_roots_of_disc_neg hdisc μ).mp hquad with rfl | rfl <;>
          dsimp only <;> linarith
      exact eigenspace_finrank_eq_one_of_im_ne_zero him_ne hquad

/-- Theorem 4.1(ii)(b): for $k < 0$, $\Delta < 0$, and $a > c$, the equilibrium $e_2^m = (0, m, 0)$
is Matignon unstable and not trajectory-level Lyapunov stable for every $q \in (q_2, 1)$. -/
theorem theorem4_1_ii_b {q a c k m : ℝ} (hk : k < 0) (hΔ : chenLeeDiscriminant a c m < 0)
    (hac : c < a) (hq2 : chenLeeCriticalOrder a c m < q) (hq1 : q < 1) :
    IsMatignonUnstable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) ∧
      ¬ ODE.IsCaputoLyapunovStable q (controlledSpecialChenLeeVec a c k m)
        (specialChenLeeEquilibrium m) := by
  have hdisc : (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) < 0 := by
    rw [quad_disc_eq_chenLeeDiscriminant]
    exact hΔ
  have hb_pos : 0 < (a - c) / 2 := by linarith
  have hq2_pos : 0 < chenLeeCriticalOrder a c m := by
    dsimp only [chenLeeCriticalOrder]
    have hnum_pos : 0 < Real.sqrt (-chenLeeDiscriminant a c m) / (a - c) :=
      div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)) (sub_pos.mpr hac)
    exact mul_pos (div_pos two_pos Real.pi_pos) (Real.arctan_pos.mpr hnum_pos)
  have hq0 : 0 < q := hq2_pos.trans hq2
  set ω := Real.sqrt (-((a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c)))
  let μ : ℂ := if k < 0 ∧ q < 1 then ⟨(a - c) / 2, ω / 2⟩ else (k : ℂ)
  have hμ_eq : μ = ⟨(a - c) / 2, ω / 2⟩ := ite_eq_left ⟨hk, hq1⟩
  have hμ_root : Polynomial.aeval μ
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).charpoly = 0 := by
    rw [hμ_eq]
    exact (aeval_charpoly_equilibrium_iff a c k m _).mpr
      (Or.inr ((quad_roots_of_disc_neg hdisc _).mpr (Or.inl rfl)))
  have hμ_ne : μ ≠ 0 := by
    rw [hμ_eq]
    intro hzero
    have hre : ((⟨(a - c) / 2, ω / 2⟩ : ℂ)).re = 0 := by rw [hzero]; simp
    dsimp only at hre
    linarith
  have hμ_arg : |Complex.arg μ| < q * Real.pi / 2 := by
    rw [hμ_eq]
    have hω_half : 0 ≤ ω / 2 := by positivity
    rw [abs_arg_mk_of_re_pos hb_pos, abs_of_nonneg hω_half,
      div_div_div_cancel_right₀ (two_ne_zero)]
    have hω_eq : ω = Real.sqrt (-chenLeeDiscriminant a c m) := by
      dsimp only [ω]
      rw [quad_disc_eq_chenLeeDiscriminant]
    rw [hω_eq]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul :
        ((2 / Real.pi) * Real.arctan (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c))) *
          (Real.pi / 2) < q * (Real.pi / 2) :=
      mul_lt_mul_of_pos_right hq2 (half_pos hpi)
    have hcancel :
        ((2 / Real.pi) * Real.arctan (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c))) *
          (Real.pi / 2) =
          Real.arctan (Real.sqrt (-chenLeeDiscriminant a c m) / (a - c)) := by
      field_simp
    linarith
  exact ⟨isMatignonUnstable_of_abs_arg_lt ⟨μ, hμ_root, hμ_arg⟩,
    controlled_not_lyapunovStable_of_eigval hq0 hq1 ⟨μ, hμ_root, hμ_ne, hμ_arg⟩⟩

/-- Theorem 4.2(i): for $k < 0$, $ac > 0$, $a < c$, and $\sqrt{3ac} < |m| < |a + c|\sqrt{3}/2$,
the equilibrium $e_2^m = (0, m, 0)$ is Matignon asymptotically stable and trajectory-level locally
asymptotically stable for all $q \in (0, 1)$. -/
theorem theorem4_2_i {q a c k m : ℝ} (hk : k < 0) (hac_pos : 0 < a * c) (hac : a < c)
    (hm_lo : Real.sqrt (3 * a * c) < |m|) (hm_hi : |m| < |a + c| * Real.sqrt 3 / 2)
    (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonAsymptoticallyStable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSpecialChenLeeVec a c k m)
        (specialChenLeeEquilibrium m) := by
  have hΔ : 0 < chenLeeDiscriminant a c m := (chenLeeDiscriminant_pos_iff a c m).mpr hm_hi
  have hdisc : 0 < (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) := by
    rw [quad_disc_eq_chenLeeDiscriminant]
    exact hΔ
  have hd_pos : 0 < m ^ 2 / 3 - a * c := by
    have h3ac_nonneg : 0 ≤ 3 * a * c := by linarith
    have hsq : 3 * a * c < m ^ 2 := by
      calc 3 * a * c = Real.sqrt (3 * a * c) ^ 2 := (Real.sq_sqrt h3ac_nonneg).symm
        _ < |m| ^ 2 := by nlinarith [Real.sqrt_nonneg (3 * a * c)]
        _ = m ^ 2 := sq_abs m
    linarith
  set s := Real.sqrt ((a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c))
  have hs_sq : s ^ 2 = (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) := Real.sq_sqrt hdisc.le
  set r₁ : ℝ := (a - c + s) / 2
  set r₂ : ℝ := (a - c - s) / 2
  have hsum : r₁ + r₂ < 0 := by dsimp only [r₁, r₂]; linarith
  have hprod : 0 < r₁ * r₂ := by dsimp only [r₁, r₂]; nlinarith
  have hr₁_neg : r₁ < 0 := by nlinarith
  have hr₂_neg : r₂ < 0 := by nlinarith
  have hmat : IsMatignonAsymptoticallyStable q
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) := by
    refine isMatignonAsymptoticallyStable_of_neg_real_roots hq.2 fun μ hμ ↦ ?_
    rcases (aeval_charpoly_equilibrium_iff a c k m μ).mp hμ with rfl | hquad
    · exact ⟨k, hk, rfl⟩
    · rcases (quad_roots_of_disc_pos hdisc μ).mp hquad with rfl | rfl
      · exact ⟨r₁, hr₁_neg, rfl⟩
      · exact ⟨r₂, hr₂_neg, rfl⟩
  exact ⟨hmat, controlled_locallyAsymptoticallyStable_of_matignon hq.1 hq.2 hmat⟩

/-- Repaired Theorem 4.2(ii) (instability branch): for $k < 0$, $ac < 0$, $a > c$, and
$0 < |m| < |a + c|\sqrt{3}/2$ (so $\Delta > 0$ and $m \ne 0$), both quadratic eigenvalues are
strictly positive and $e_2^m = (0, m, 0)$ is Matignon unstable and not trajectory-level Lyapunov
stable for all $q \in (0, 1)$. -/
theorem theorem4_2_ii_repaired_unstable {q a c k m : ℝ} (hk : k < 0) (hac_neg : a * c < 0)
    (hac : c < a) (hm_pos : 0 < |m|) (hm_hi : |m| < |a + c| * Real.sqrt 3 / 2)
    (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonUnstable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) ∧
      ¬ ODE.IsCaputoLyapunovStable q (controlledSpecialChenLeeVec a c k m)
        (specialChenLeeEquilibrium m) := by
  have hΔ : 0 < chenLeeDiscriminant a c m := (chenLeeDiscriminant_pos_iff a c m).mpr hm_hi
  have hdisc : 0 < (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) := by
    rw [quad_disc_eq_chenLeeDiscriminant]
    exact hΔ
  have hm_sq : 0 < m ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hm_pos)
  have hd_pos : 0 < m ^ 2 / 3 - a * c := by linarith
  set s := Real.sqrt ((a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c))
  have hs_sq : s ^ 2 = (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) := Real.sq_sqrt hdisc.le
  set r₁ : ℝ := (a - c + s) / 2
  set r₂ : ℝ := (a - c - s) / 2
  have hsum : 0 < r₁ + r₂ := by dsimp only [r₁, r₂]; linarith
  have hprod : 0 < r₁ * r₂ := by dsimp only [r₁, r₂]; nlinarith
  have hr₁_pos : 0 < r₁ := by nlinarith
  let r : ℝ := if k < 0 then r₁ else k
  have hr_eq : r = r₁ := ite_eq_left hk
  have hchar : Polynomial.aeval (r : ℂ)
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).charpoly = 0 := by
    rw [hr_eq]
    exact (aeval_charpoly_equilibrium_iff a c k m (r₁ : ℂ)).mpr
      (Or.inr ((quad_roots_of_disc_pos hdisc (r₁ : ℂ)).mpr (Or.inl rfl)))
  exact ⟨isMatignonUnstable_of_nonneg_real_root hq.1 (hr_eq ▸ hr₁_pos.le) hchar,
    controlled_not_lyapunovStable_of_pos_root hq.1 hq.2 (hr_eq ▸ hr₁_pos) hchar⟩

/-- Repaired Theorem 4.2(ii) (asymptotic stability branch): for $k < 0$, $ac < 0$, $a < c$, and
$0 < |m| < |a + c|\sqrt{3}/2$ (so $\Delta > 0$ and $m \ne 0$), all three eigenvalues are strictly
negative and $e_2^m = (0, m, 0)$ is Matignon asymptotically stable and trajectory-level locally
asymptotically stable for all $q \in (0, 1)$. -/
theorem theorem4_2_ii_repaired_asympStable {q a c k m : ℝ} (hk : k < 0) (hac_neg : a * c < 0)
    (hac : a < c) (hm_pos : 0 < |m|) (hm_hi : |m| < |a + c| * Real.sqrt 3 / 2)
    (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonAsymptoticallyStable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSpecialChenLeeVec a c k m)
        (specialChenLeeEquilibrium m) := by
  have hΔ : 0 < chenLeeDiscriminant a c m := (chenLeeDiscriminant_pos_iff a c m).mpr hm_hi
  have hdisc : 0 < (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) := by
    rw [quad_disc_eq_chenLeeDiscriminant]
    exact hΔ
  have hm_sq : 0 < m ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hm_pos)
  have hd_pos : 0 < m ^ 2 / 3 - a * c := by linarith
  set s := Real.sqrt ((a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c))
  have hs_sq : s ^ 2 = (a - c) ^ 2 - 4 * (m ^ 2 / 3 - a * c) := Real.sq_sqrt hdisc.le
  set r₁ : ℝ := (a - c + s) / 2
  set r₂ : ℝ := (a - c - s) / 2
  have hsum : r₁ + r₂ < 0 := by dsimp only [r₁, r₂]; linarith
  have hprod : 0 < r₁ * r₂ := by dsimp only [r₁, r₂]; nlinarith
  have hr₁_neg : r₁ < 0 := by nlinarith
  have hr₂_neg : r₂ < 0 := by nlinarith
  have hmat : IsMatignonAsymptoticallyStable q
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) := by
    refine isMatignonAsymptoticallyStable_of_neg_real_roots hq.2 fun μ hμ ↦ ?_
    rcases (aeval_charpoly_equilibrium_iff a c k m μ).mp hμ with rfl | hquad
    · exact ⟨k, hk, rfl⟩
    · rcases (quad_roots_of_disc_pos hdisc μ).mp hquad with rfl | rfl
      · exact ⟨r₁, hr₁_neg, rfl⟩
      · exact ⟨r₂, hr₂_neg, rfl⟩
  exact ⟨hmat, controlled_locallyAsymptoticallyStable_of_matignon hq.1 hq.2 hmat⟩

/-- Counterexample to the unconditioned instability claim of Theorem 4.2(ii) in
`arXiv:2408.08140v1`: at $a = -2$, $c = 1$, $k = -1$, $m = 1/2$ (which satisfy $k < 0$,
$ac = -2 < 0$, $m \ne 0$, and $\Delta = 2/3 > 0$), the equilibrium $e_2^{1/2}$ is Matignon
asymptotically stable, trajectory-level locally asymptotically stable, and not Matignon unstable
for every $q \in (0, 1)$. -/
theorem theorem4_2_ii_counterexample {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonAsymptoticallyStable q
        (controlledSpecialChenLeeJacobian (-2) 1 (-1) (specialChenLeeEquilibrium (1 / 2))) ∧
      ¬ IsMatignonUnstable q
        (controlledSpecialChenLeeJacobian (-2) 1 (-1) (specialChenLeeEquilibrium (1 / 2))) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSpecialChenLeeVec (-2) 1 (-1) (1 / 2))
        (specialChenLeeEquilibrium (1 / 2)) := by
  have hm_hi : |(1 / 2 : ℝ)| < |-2 + 1| * Real.sqrt 3 / 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by
      have hsq : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    norm_num
    linarith
  obtain ⟨hasymp, htraj⟩ :=
    theorem4_2_ii_repaired_asympStable (q := q) (a := -2) (c := 1) (k := -1) (m := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm_hi hq
  refine ⟨hasymp, ?_, htraj⟩
  rw [isMatignonUnstable_iff, not_not]
  exact hasymp.isMatignonLocallyStable

/-- Theorem 4.3: for $k > 0$ and $a, c, m \in \mathbb{R}^*$, the equilibrium $e_2^m = (0, m, 0)$
is Matignon unstable and not trajectory-level Lyapunov stable for every $q \in (0, 1)$. -/
theorem theorem4_3 {q a c k m : ℝ} (hk : 0 < k) (ha : a ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0)
    (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonUnstable q
        (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)) ∧
      ¬ ODE.IsCaputoLyapunovStable q (controlledSpecialChenLeeVec a c k m)
        (specialChenLeeEquilibrium m) := by
  obtain ⟨r, hr_pos, hr_root⟩ : ∃ r : ℝ, 0 < r ∧ (r : ℂ) = (k : ℂ) := by
    by_cases h0 : a = 0 ∨ c = 0 ∨ m = 0
    · rcases h0 with rfl | rfl | rfl
      · exact absurd rfl ha
      · exact absurd rfl hc
      · exact absurd rfl hm
    · exact ⟨k, hk, rfl⟩
  have hchar : Polynomial.aeval (r : ℂ)
      (controlledSpecialChenLeeJacobian a c k (specialChenLeeEquilibrium m)).charpoly = 0 :=
    (aeval_charpoly_equilibrium_iff a c k m (r : ℂ)).mpr (Or.inl hr_root)
  exact ⟨isMatignonUnstable_of_nonneg_real_root hq.1 hr_pos.le hchar,
    controlled_not_lyapunovStable_of_pos_root hq.1 hq.2 hr_pos hchar⟩

end Theorem4

/-! ### 4. Section 4.2 Numerical Benchmark Examples -/

section Examples

/-- Example 1(1): at $a = -0.25$, $c = 1$, $k = -0.25$, the equilibrium $e_0 = (0, 0, 0)$ is
Matignon asymptotically stable and trajectory-level locally asymptotically stable for every
$q \in (0, 1)$. -/
theorem example1_1 {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonAsymptoticallyStable q
        (controlledSpecialChenLeeJacobian (-0.25) 1 (-0.25) (specialChenLeeEquilibrium 0)) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSpecialChenLeeVec (-0.25) 1 (-0.25) 0)
        (specialChenLeeEquilibrium 0) :=
  theorem3_1_i hq (by norm_num) (by norm_num) (by norm_num)

/-- Example 1(2): at $a = 0.5$, $c = 0.8$, $k = -0.75$, the equilibrium $e_0 = (0, 0, 0)$ is
Matignon unstable and not trajectory-level Lyapunov stable for every $q \in (0, 1)$. -/
theorem example1_2 {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonUnstable q
        (controlledSpecialChenLeeJacobian 0.5 0.8 (-0.75) (specialChenLeeEquilibrium 0)) ∧
      ¬ ODE.IsCaputoLyapunovStable q (controlledSpecialChenLeeVec 0.5 0.8 (-0.75) 0)
        (specialChenLeeEquilibrium 0) :=
  theorem3_1_ii hq (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- Example 2(1): at $a = -2$, $c = 1$, $k = -0.8$, $m = 1$, the equilibrium $e_2^1 = (0, 1, 0)$
is Matignon asymptotically stable and trajectory-level locally asymptotically stable for every
$q \in (0, 1)$. -/
theorem example2_1 {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonAsymptoticallyStable q
        (controlledSpecialChenLeeJacobian (-2) 1 (-0.8) (specialChenLeeEquilibrium 1)) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSpecialChenLeeVec (-2) 1 (-0.8) 1)
        (specialChenLeeEquilibrium 1) :=
  theorem4_1_i (by norm_num) (by dsimp only [chenLeeDiscriminant]; norm_num) (by norm_num) hq

/-- Example 2(2): at $a = 2$, $c = 1$, $k = -2$, $m = \sqrt{7}$, the critical order equals
$q_2 = 1/3$, so $e_2^{\sqrt{7}}$ is Matignon asymptotically stable and trajectory-level locally
asymptotically stable for every $q \in (0, 1/3)$, and Matignon locally stable at $q = 1/3$. -/
theorem example2_2 :
    chenLeeCriticalOrder 2 1 (Real.sqrt 7) = 1 / 3 ∧
    (∀ q ∈ Set.Ioo (0 : ℝ) (1 / 3),
      IsMatignonAsymptoticallyStable q
          (controlledSpecialChenLeeJacobian 2 1 (-2) (specialChenLeeEquilibrium (Real.sqrt 7))) ∧
        ODE.IsCaputoLocallyAsymptoticallyStable q
          (controlledSpecialChenLeeVec 2 1 (-2) (Real.sqrt 7))
          (specialChenLeeEquilibrium (Real.sqrt 7))) ∧
    IsMatignonLocallyStable (1 / 3)
      (controlledSpecialChenLeeJacobian 2 1 (-2) (specialChenLeeEquilibrium (Real.sqrt 7))) := by
  have hΔ : chenLeeDiscriminant 2 1 (Real.sqrt 7) = -(1 / 3) := by
    dsimp only [chenLeeDiscriminant]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hq2 : chenLeeCriticalOrder 2 1 (Real.sqrt 7) = 1 / 3 := by
    dsimp only [chenLeeCriticalOrder]
    rw [hΔ, neg_neg, show (2 : ℝ) - 1 = 1 by norm_num, div_one, one_div,
      Real.sqrt_inv, Real.arctan_inv_sqrt_three]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  refine ⟨hq2, fun q hq ↦ ?_, ?_⟩
  · exact theorem4_1_ii_a_asymp (by norm_num) (by rw [hΔ]; norm_num) (by norm_num) hq.1
      (hq2.symm ▸ hq.2)
  · exact theorem4_1_ii_a_stable (by norm_num) (by rw [hΔ]; norm_num) (by norm_num) hq2.symm

/-- Example 2(3): at $a = -1$, $c = -0.5$, $k = -0.4$, $m = -1.24$, the equilibrium
$e_2^{-1.24} = (0, -1.24, 0)$ is Matignon asymptotically stable and trajectory-level locally
asymptotically stable for every $q \in (0, 1)$. -/
theorem example2_3 {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    IsMatignonAsymptoticallyStable q
        (controlledSpecialChenLeeJacobian (-1) (-0.5) (-0.4)
          (specialChenLeeEquilibrium (-1.24))) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q
        (controlledSpecialChenLeeVec (-1) (-0.5) (-0.4) (-1.24))
        (specialChenLeeEquilibrium (-1.24)) := by
  have hm_lo : Real.sqrt (3 * (-1) * (-0.5)) < |(-1.24 : ℝ)| := by
    have hsq : Real.sqrt (3 * (-1) * (-0.5)) ^ 2 < |(-1.24 : ℝ)| ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (3 * (-1) * (-0.5))]
  have hm_hi : |(-1.24 : ℝ)| < |-1 + -0.5| * Real.sqrt 3 / 2 := by
    have hsq : |(-1.24 : ℝ)| ^ 2 < (|-1 + -0.5| * Real.sqrt 3 / 2) ^ 2 := by
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc |(-1.24 : ℝ)| ^ 2 = 1.24 ^ 2 := by norm_num
        _ < (3 / 2) ^ 2 * Real.sqrt 3 ^ 2 / 4 := by rw [hs3]; norm_num
        _ = (|-1 + -0.5| * Real.sqrt 3 / 2) ^ 2 := by
            have habs : |-1 + (-0.5 : ℝ)| = 3 / 2 := by norm_num
            rw [habs]
            ring
    nlinarith [Real.sqrt_nonneg 3]
  exact theorem4_2_i (by norm_num) (by norm_num) (by norm_num) hm_lo hm_hi hq

end Examples

end Papers.arxiv_2408_08140
