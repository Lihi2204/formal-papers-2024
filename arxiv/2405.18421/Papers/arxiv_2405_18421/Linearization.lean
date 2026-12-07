module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittal Srinivasan, Nak-seung Patrick Hyun,
   "Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems", arXiv:2405.18421 (v1),
   https://arxiv.org/abs/2405.18421v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2405_18421.FixedPoints

/-!
# Linearization, Characteristic Polynomial, and Saddle Conditions

This module formalizes Section 3.3 of Vittal Srinivasan and
Nak-seung Patrick Hyun, *"Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems"*
(`arXiv:2405.18421v1`).

## Main declarations

* `Papers.arxiv_2405_18421.trueJacobianA`, `trueJacobianB`, `trueJacobianGamma`,
  `trueJacobianDelta`: the exact partial-derivative entries of the Fréchet derivative of
  `latchedVectorField` at a stationary state $x^* = (p^*, 0, l^*, 0)^\top$.
* `Papers.arxiv_2405_18421.latchedJacobian`: the $4 \times 4$ block Jacobian matrix $J$ from
  Equation (7).
* `Papers.arxiv_2405_18421.hasFDerivAt_latchedVectorField`,
  `fderiv_latchedVectorField_eq_latchedJacobian`: proves that the Fréchet derivative of
  `latchedVectorField` at $x^* = (p^*, 0, l^*, 0)^\top$ equals
  `latchedJacobian` with the exact partial-derivative entries.
* `Papers.arxiv_2405_18421.hasFDerivAt_unlatchedVectorField`: proves that the Fréchet derivative
  of `unlatchedVectorField` is `latchedJacobian (-k / m) 0 0 0` (Remark 5).
* `Papers.arxiv_2405_18421.jacobianA`, `jacobianB`, `jacobianGamma`, `jacobianDelta`,
  `jacobianDeltaAlt`: the displayed algebraic entries in `initial_submission.tex:389-408`, together
  with `displayed_jacobian_ne_true_jacobian` and `displayed_jacobian_ne_true_jacobian_interior`
  recording their discrepancy from the true partial derivatives.
* `Papers.arxiv_2405_18421.det_sub_latchedJacobian`,
  `latchedCharPoly_eq_zero_iff_exists_eigenvector`: Equation (8),
  $\det(\lambda I - J) = \lambda^4 - (\mathrm{A} + \Delta)\lambda^2 + (\mathrm{A}\Delta -
  \mathrm{B}\Gamma)$, and its equivalence with the existence of a nonzero real eigenvector of $J$.
* `Papers.arxiv_2405_18421.trueSaddleH1_eq_zero_of_movingLatchedEquilibrium`,
  `trueSaddleH2_pos_of_movingLatchedEquilibrium`,
  `trueJacobian_hasRealSaddleEigenvalues_of_movingLatchedEquilibrium`: proves that for the true
  linearization of `latchedVectorField`, every moving latched equilibrium has $h_1 = 0$ and
  $h_2 > 0$, hence genuine real saddle eigenvalues $0, 0, \pm\sqrt{h_2}$.
* `Papers.arxiv_2405_18421.saddleH1`, `saddleH2`, `IsInSaddleSet`, `HasRealSaddleEigenvalues`,
  `hasRealSaddleEigenvalues_iff`, `hasRealSaddleEigenvalues_iff_exists_opposite_eigenvectors`,
  `hasRealSaddleEigenvalues_iff_isInSaddleSet_of_disc_nonneg`, `lemma_saddles_counterexample`,
  `lemma_saddles_counterexample_alt`: Lemma 3.3 together with the missing
  discriminant hypothesis $h_2^2 - 4h_1 \ge 0$ and explicit counterexamples.
* `Papers.arxiv_2405_18421.latchedCharPoly_neg`, `not_hasFourNegEigenvalues`,
  `unlatchedCharPoly_no_real_saddle`: Remarks 4 and 5.

## Source correspondence

* Equation (7) (`initial_submission.tex:377-409`):
  `latchedJacobian`, `hasFDerivAt_latchedVectorField`,
  `fderiv_latchedVectorField_eq_latchedJacobian`, `jacobianA`, `jacobianB`, `jacobianGamma`,
  `jacobianDelta`, `displayed_jacobian_ne_true_jacobian`,
  `displayed_jacobian_ne_true_jacobian_interior`.
* Equation (8) (`initial_submission.tex:413-425`):
  `latchedCharPoly`, `det_sub_latchedJacobian`, `latchedCharPoly_eq_zero_iff_exists_eigenvector`.
* Lemma 3.3 (`initial_submission.tex:428-483`):
  `hasRealSaddleEigenvalues_iff_isInSaddleSet_of_disc_nonneg`, `hasRealSaddleEigenvalues_iff`,
  `hasRealSaddleEigenvalues_iff_exists_opposite_eigenvectors`,
  `trueJacobian_hasRealSaddleEigenvalues_of_movingLatchedEquilibrium`,
  `lemma_saddles_counterexample`, `lemma_saddles_counterexample_alt`.
* Remark 4 (`initial_submission.tex:484`): `latchedCharPoly_neg`, `not_hasFourNegEigenvalues`.
* Remark 5 (`initial_submission.tex:486-502`): `hasFDerivAt_unlatchedVectorField`,
  `unlatchedCharPoly_no_real_saddle`.

## Formalization Notes

1. In Equation (7) (`initial_submission.tex:377-409`), the Fréchet
   derivative of `latchedVectorField` at $x^* = (p^*, 0, l^*, 0)^\top$ genuinely has the block
   form `latchedJacobian` (`hasFDerivAt_latchedVectorField`), but the displayed algebraic
   expressions for $\mathrm{A}, \mathrm{B}, \Gamma, \Delta$ in lines 389–408 disagree with the
   true partial derivatives (`displayed_jacobian_ne_true_jacobian`). Under the true Jacobian,
   every moving equilibrium satisfies $h_1 = 0$ and $h_2 > 0$
   (`trueJacobian_hasRealSaddleEigenvalues_of_movingLatchedEquilibrium`).
2. In Lemma 3.3 (`initial_submission.tex:428-483`), Case 2 of the proof
   (`h_1 > 0 ∧ h_2 > 0`) uses Descartes' Rule of Signs to assert that
   $\lambda^4 - h_2\lambda^2 + h_1$ always has two positive and two negative real roots. When
   $h_1 > 0$, $h_2 > 0$, and $h_2^2 - 4h_1 < 0$, the polynomial has no real roots
   (`lemma_saddles_counterexample`, `lemma_saddles_counterexample_alt`). Adding $h_2^2 - 4h_1 \ge 0$
   restores the exact biconditional (`hasRealSaddleEigenvalues_iff_isInSaddleSet_of_disc_nonneg`).
-/

public section

namespace Papers.arxiv_2405_18421

/-! ### True Linearized Jacobian of `latchedVectorField` (Equation (7)) -/

/-- The exact partial derivative $\mathrm{A}_{\mathrm{true}} = \frac{\partial f_2}{\partial p}$
of `latchedVectorField` at $x^* = (p^*, 0, l^*, 0)^\top$. -/
@[expose] noncomputable def trueJacobianA (m M R k p₀ F_L p l : ℝ) : ℝ :=
  let denom := l ^ 2 * m + M * (p - R) ^ 2;
  (-l) * (F_L * M * (l ^ 2 * m - M * (p - R) ^ 2) +
    M * k * l * m * (R - p) * (R + p - 2 * p₀) + k * l ^ 3 * m ^ 2) / (m * denom ^ 2)

lemma trueJacobianA_def (m M R k p₀ F_L p l : ℝ) :
    trueJacobianA m M R k p₀ F_L p l =
      let denom := l ^ 2 * m + M * (p - R) ^ 2;
      (-l) * (F_L * M * (l ^ 2 * m - M * (p - R) ^ 2) +
        M * k * l * m * (R - p) * (R + p - 2 * p₀) + k * l ^ 3 * m ^ 2) / (m * denom ^ 2) := rfl

/-- The exact partial derivative $\mathrm{B}_{\mathrm{true}} = \frac{\partial f_2}{\partial l}$
of `latchedVectorField` at $x^* = (p^*, 0, l^*, 0)^\top$. -/
@[expose] noncomputable def trueJacobianB (m M R k p₀ F_L p l : ℝ) : ℝ :=
  let denom := l ^ 2 * m + M * (p - R) ^ 2;
  M * (p - R) * (F_L * (l ^ 2 * m - M * (p - R) ^ 2) +
    2 * k * l * m * (p - R) * (p₀ - p)) / (m * denom ^ 2)

lemma trueJacobianB_def (m M R k p₀ F_L p l : ℝ) :
    trueJacobianB m M R k p₀ F_L p l =
      let denom := l ^ 2 * m + M * (p - R) ^ 2;
      M * (p - R) * (F_L * (l ^ 2 * m - M * (p - R) ^ 2) +
        2 * k * l * m * (p - R) * (p₀ - p)) / (m * denom ^ 2) := rfl

/-- The exact partial derivative $\Gamma_{\mathrm{true}} = \frac{\partial f_4}{\partial p}$
of `latchedVectorField` at $x^* = (p^*, 0, l^*, 0)^\top$. -/
@[expose] noncomputable def trueJacobianGamma (m M R k p₀ F_L p l : ℝ) : ℝ :=
  let denom := l ^ 2 * m + M * (p - R) ^ 2;
  l * (2 * F_L * M * l * (p - R) + k * M * (p - R) ^ 2 * (p₀ - R) +
    k * l ^ 2 * m * (2 * p - p₀ - R)) / denom ^ 2

lemma trueJacobianGamma_def (m M R k p₀ F_L p l : ℝ) :
    trueJacobianGamma m M R k p₀ F_L p l =
      let denom := l ^ 2 * m + M * (p - R) ^ 2;
      l * (2 * F_L * M * l * (p - R) + k * M * (p - R) ^ 2 * (p₀ - R) +
        k * l ^ 2 * m * (2 * p - p₀ - R)) / denom ^ 2 := rfl

/-- The exact partial derivative $\Delta_{\mathrm{true}} = \frac{\partial f_4}{\partial l}$
of `latchedVectorField` at $x^* = (p^*, 0, l^*, 0)^\top$. -/
@[expose] noncomputable def trueJacobianDelta (m M R k p₀ F_L p l : ℝ) : ℝ :=
  let denom := l ^ 2 * m + M * (p - R) ^ 2;
  (-(p - R)) * (2 * F_L * M * l * (p - R) +
    k * (p₀ - p) * (M * (p - R) ^ 2 - l ^ 2 * m)) / denom ^ 2

lemma trueJacobianDelta_def (m M R k p₀ F_L p l : ℝ) :
    trueJacobianDelta m M R k p₀ F_L p l =
      let denom := l ^ 2 * m + M * (p - R) ^ 2;
      (-(p - R)) * (2 * F_L * M * l * (p - R) +
        k * (p₀ - p) * (M * (p - R) ^ 2 - l ^ 2 * m)) / denom ^ 2 := rfl

/-- The $4 \times 4$ linearized Jacobian matrix
$$J = \begin{bmatrix} 0 & 1 & 0 & 0 \\ \mathrm{A} & 0 & \mathrm{B} & 0 \\
0 & 0 & 0 & 1 \\ \Gamma & 0 & \Delta & 0 \end{bmatrix}$$
from Equation (7) (`initial_submission.tex:378-383`). -/
@[expose] def latchedJacobian (A B Gamma Delta : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![A, 0, B, 0], ![0, 0, 0, 1], ![Gamma, 0, Delta, 0]]

private lemma hasFDerivAt_coord (i : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt

private lemma hasFDerivAt_effectiveMassDenom {m M R p l : ℝ} :
    HasFDerivAt (fun x : Fin 4 → ℝ => effectiveMassDenom m M R (projPos x) (latchPos x))
      (((2 * (p - R) / m) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) +
        ((2 * l / M) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)))
      (mkState p 0 l 0) := by
  have hp : HasFDerivAt (fun x : Fin 4 → ℝ => R - x 0)
      (-(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4))) (mkState p 0 l 0) :=
    ((hasFDerivAt_const R (mkState p 0 l 0)).sub
      (hasFDerivAt_coord 0 (mkState p 0 l 0))).congr_fderiv (by ext v; simp)
  have hp_sq : HasFDerivAt (fun x : Fin 4 → ℝ => (R - x 0) ^ 2 / m)
      (((2 * (p - R) / m) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)))
      (mkState p 0 l 0) := by
    refine (((hp.pow 2).mul_const m⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · exact div_eq_mul_inv _ _
    · ext v
      simp [mkState_def]
      ring
  have hl : HasFDerivAt (fun x : Fin 4 → ℝ => (x 2) ^ 2 / M)
      (((2 * l / M) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)))
      (mkState p 0 l 0) := by
    refine ((((hasFDerivAt_coord 2 (mkState p 0 l 0)).pow 2).mul_const M⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · exact div_eq_mul_inv _ _
    · ext v
      simp [mkState_def]
      ring
  exact (hp_sq.add hl).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      simp [effectiveMassDenom_def, projPos_def, latchPos_def])

private lemma hasFDerivAt_contactTermVel_zero_vel {m M R p l : ℝ}
    (hdenom : effectiveMassDenom m M R p l ≠ 0) :
    HasFDerivAt (contactTermVel m M R) (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) (mkState p 0 l 0) := by
  have hdenom' :
      effectiveMassDenom m M R (projPos (mkState p 0 l 0)) (latchPos (mkState p 0 l 0)) ≠ 0 := by
    simpa [projPos_mkState, latchPos_mkState] using hdenom
  let dd : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ((2 * (p - R) / m) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) +
      ((2 * l / M) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4))
  have hinv : HasFDerivAt
      (fun x : Fin 4 → ℝ => -(effectiveMassDenom m M R (projPos x) (latchPos x))⁻¹)
      (-(-(effectiveMassDenom m M R p l ^ 2)⁻¹ • dd)) (mkState p 0 l 0) := by
    refine (((hasDerivAt_inv hdenom').comp_hasFDerivAt (mkState p 0 l 0)
      (hasFDerivAt_effectiveMassDenom (m := m) (M := M) (R := R) (p := p) (l := l))).neg
        |>.congr_fderiv ?_)
    ext v
    simp [dd, projPos_mkState, latchPos_mkState]
  have hvel : HasFDerivAt (fun x : Fin 4 → ℝ => (x 1) ^ 2 + (x 3) ^ 2)
      (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) (mkState p 0 l 0) := by
    refine (((hasFDerivAt_coord 1 (mkState p 0 l 0)).pow 2).add
      ((hasFDerivAt_coord 3 (mkState p 0 l 0)).pow 2)).congr_fderiv ?_
    ext v
    simp [mkState_def]
  refine ((hinv.mul hvel).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
  · simp [contactTermVel_def, projVel_def, latchVel_def]
  · ext v
    simp [mkState_def]

private lemma hasFDerivAt_activeContactForce {m M R k p₀ F_L p l : ℝ}
    (hdenom : effectiveMassDenom m M R p l ≠ 0) :
    let d := effectiveMassDenom m M R p l
    let dd : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ((2 * (p - R) / m) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) +
        ((2 * l / M) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4))
    let num0 := ((p - R) / m) * springForce k p₀ p + (l / m) * F_L
    let dnum : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      (((springForce k p₀ p - k * (p - R)) / m) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) +
        ((F_L / m) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4))
    HasFDerivAt (activeContactForce m M R k p₀ F_L)
      ((d⁻¹ ^ 2 * num0) • dd - d⁻¹ • dnum) (mkState p 0 l 0) := by
  intro d dd num0 dnum
  have hdenom' :
      effectiveMassDenom m M R (projPos (mkState p 0 l 0)) (latchPos (mkState p 0 l 0)) ≠ 0 := by
    simpa [projPos_mkState, latchPos_mkState] using hdenom
  have hinv : HasFDerivAt
      (fun x : Fin 4 → ℝ => (effectiveMassDenom m M R (projPos x) (latchPos x))⁻¹)
      (-(d ^ 2)⁻¹ • dd) (mkState p 0 l 0) := by
    refine ((hasDerivAt_inv hdenom').comp_hasFDerivAt (mkState p 0 l 0)
      (hasFDerivAt_effectiveMassDenom (m := m) (M := M) (R := R) (p := p) (l := l))).congr_fderiv ?_
    ext v
    simp [d, dd, projPos_mkState, latchPos_mkState]
  have hFs : HasFDerivAt (fun x : Fin 4 → ℝ => springForce k p₀ (x 0))
      ((-k) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) (mkState p 0 l 0) := by
    refine ((((hasFDerivAt_coord 0 (mkState p 0 l 0)).sub
      (hasFDerivAt_const p₀ (mkState p 0 l 0))).const_mul (-k)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [springForce_def]
    · ext v
      simp
  have hpR : HasFDerivAt (fun x : Fin 4 → ℝ => (x 0 - R) / m)
      ((1 / m) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) (mkState p 0 l 0) := by
    refine ((((hasFDerivAt_coord 0 (mkState p 0 l 0)).sub
      (hasFDerivAt_const R (mkState p 0 l 0))).mul_const m⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · exact div_eq_mul_inv _ _
    · ext v
      simp
  have hl_term : HasFDerivAt (fun x : Fin 4 → ℝ => x 2 / m * F_L)
      ((F_L / m) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) (mkState p 0 l 0) := by
    have hbase := ((hasFDerivAt_coord 2 (mkState p 0 l 0)).mul_const m⁻¹).mul_const F_L
    refine (hbase.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · rw [div_eq_mul_inv]
    · ext v
      simp
      ring
  have hnum : HasFDerivAt
      (fun x : Fin 4 → ℝ => (x 0 - R) / m * springForce k p₀ (x 0) + x 2 / m * F_L)
      dnum (mkState p 0 l 0) := by
    refine ((hpR.mul hFs).add hl_term).congr_fderiv ?_
    ext v
    simp [dnum, mkState_def]
    ring
  have hsum := (hasFDerivAt_contactTermVel_zero_vel (m := m) (M := M) (R := R) hdenom).add
    ((hinv.neg).mul hnum)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
  · simp only [activeContactForce_def, contactTermSpring_def, contactTermLatch_def, projPos_def,
      latchPos_def, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    ring
  · ext v
    have hmk0 : mkState p 0 l 0 0 = p := rfl
    have hmk2 : mkState p 0 l 0 2 = l := rfl
    simp only [add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply,
      Pi.neg_apply, smul_eq_mul, zero_add, d, dd, num0, dnum, projPos_def, latchPos_def,
      hmk0, hmk2]
    field_simp [hdenom]
    ring

/-- **Equation (7) (True Fréchet derivative of the latched vector field)**
(`initial_submission.tex:377-384`): at any stationary state
$x^* = (p^*, 0, l^*, 0)^\top$ with positive masses $m, M > 0$ and non-zero effective mass
denominator $\frac{(R - p^*)^2}{m} + \frac{l^{*2}}{M} \neq 0$, the Fréchet derivative of
`latchedVectorField` equals the $4 \times 4$ block matrix `latchedJacobian` evaluated at the
exact partial derivatives `trueJacobianA`, `trueJacobianB`, `trueJacobianGamma`,
`trueJacobianDelta`. -/
theorem hasFDerivAt_latchedVectorField {m M R k p₀ F_L p l : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hdenom : effectiveMassDenom m M R p l ≠ 0) :
    HasFDerivAt (latchedVectorField m M R k p₀ F_L)
      (Matrix.toLin' (latchedJacobian
        (trueJacobianA m M R k p₀ F_L p l) (trueJacobianB m M R k p₀ F_L p l)
        (trueJacobianGamma m M R k p₀ F_L p l) (trueJacobianDelta m M R k p₀ F_L p l))
        |>.toContinuousLinearMap)
      (mkState p 0 l 0) := by
  set D := l ^ 2 * m + M * (p - R) ^ 2 with hD_def
  have hden_ne : D ≠ 0 := by
    intro h0
    apply hdenom
    rw [effectiveMassDenom_def]
    have hcalc : (R - p) ^ 2 / m + l ^ 2 / M = D / (m * M) := by
      rw [hD_def]
      field_simp [hm.ne', hM.ne']
      ring
    rw [hcalc, h0, zero_div]
  have htau := hasFDerivAt_activeContactForce (m := m) (M := M) (R := R) (k := k) (p₀ := p₀)
    (F_L := F_L) hdenom
  have hFs : HasFDerivAt (fun x : Fin 4 → ℝ => springForce k p₀ (x 0))
      ((-k) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) (mkState p 0 l 0) := by
    refine ((((hasFDerivAt_coord 0 (mkState p 0 l 0)).sub
      (hasFDerivAt_const p₀ (mkState p 0 l 0))).const_mul (-k)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [springForce_def]
    · ext v
      simp
  have hpR : HasFDerivAt (fun x : Fin 4 → ℝ => x 0 - R)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) (mkState p 0 l 0) :=
    ((hasFDerivAt_coord 0 (mkState p 0 l 0)).sub
      (hasFDerivAt_const R (mkState p 0 l 0))).congr_fderiv (by ext v; simp)
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · dsimp only
    refine ((hasFDerivAt_coord 1 (mkState p 0 l 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [latchedVectorField_def, mkState_def, projVel_def]
    · ext v
      simp [latchedJacobian, dotProduct, Fin.sum_univ_four]
  · dsimp only
    refine (((hFs.add (hpR.mul htau)).mul_const m⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp only [latchedVectorField_def, mkState_def, projPos_def, Pi.add_apply, Pi.mul_apply]
      exact div_eq_mul_inv _ _
    · ext v
      have hmat :
          (ContinuousLinearMap.proj (R := ℝ) (⟨1, by omega⟩ : Fin 4) ∘L
            (Matrix.toLin' (latchedJacobian
              (trueJacobianA m M R k p₀ F_L p l) (trueJacobianB m M R k p₀ F_L p l)
              (trueJacobianGamma m M R k p₀ F_L p l)
              (trueJacobianDelta m M R k p₀ F_L p l))).toContinuousLinearMap) v =
            trueJacobianA m M R k p₀ F_L p l * v 0 +
              trueJacobianB m M R k p₀ F_L p l * v 2 := by
        simp [latchedJacobian, dotProduct, Fin.sum_univ_four]
      have hmk0 : mkState p 0 l 0 0 = p := rfl
      rw [hmat]
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        activeContactForce_mkState_zero_vel, contactTermSpring_def, contactTermLatch_def,
        hmk0, trueJacobianA_def, trueJacobianB_def, springForce_def, effectiveMassDenom_def]
      have hden_eff : (R - p) ^ 2 / m + l ^ 2 / M = D / (m * M) := by
        rw [hD_def]
        field_simp [hm.ne', hM.ne']
        ring
      rw [hden_eff, ← hD_def]
      field_simp [hm.ne', hM.ne', hden_ne]
      rw [hD_def]
      ring
  · dsimp only
    refine ((hasFDerivAt_coord 3 (mkState p 0 l 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [latchedVectorField_def, mkState_def, latchVel_def]
    · ext v
      simp [latchedJacobian, dotProduct, Fin.sum_univ_four]
  · dsimp only
    refine ((((hasFDerivAt_const F_L (mkState p 0 l 0)).add
      ((hasFDerivAt_coord 2 (mkState p 0 l 0)).mul htau)).mul_const M⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp only [latchedVectorField_def, mkState_def, latchPos_def, Pi.add_apply, Pi.mul_apply]
      exact div_eq_mul_inv _ _
    · ext v
      have hmat :
          (ContinuousLinearMap.proj (R := ℝ) (⟨3, by omega⟩ : Fin 4) ∘L
            (Matrix.toLin' (latchedJacobian
              (trueJacobianA m M R k p₀ F_L p l) (trueJacobianB m M R k p₀ F_L p l)
              (trueJacobianGamma m M R k p₀ F_L p l)
              (trueJacobianDelta m M R k p₀ F_L p l))).toContinuousLinearMap) v =
            trueJacobianGamma m M R k p₀ F_L p l * v 0 +
              trueJacobianDelta m M R k p₀ F_L p l * v 2 := by
        simp [latchedJacobian, dotProduct, Fin.sum_univ_four]
      have hmk2 : mkState p 0 l 0 2 = l := rfl
      rw [hmat]
      simp only [add_apply, sub_apply, smul_apply, zero_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, activeContactForce_mkState_zero_vel, contactTermSpring_def,
        contactTermLatch_def, hmk2, trueJacobianGamma_def, trueJacobianDelta_def, springForce_def,
        effectiveMassDenom_def]
      have hden_eff : (R - p) ^ 2 / m + l ^ 2 / M = D / (m * M) := by
        rw [hD_def]
        field_simp [hm.ne', hM.ne']
        ring
      rw [hden_eff, ← hD_def]
      field_simp [hm.ne', hM.ne', hden_ne]
      rw [hD_def]
      ring

/-- The Fréchet derivative `fderiv ℝ` of `latchedVectorField` at $x^* = (p^*, 0, l^*, 0)^\top$
equals the $4 \times 4$ Jacobian matrix `latchedJacobian` with the exact partial derivatives. -/
theorem fderiv_latchedVectorField_eq_latchedJacobian {m M R k p₀ F_L p l : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hdenom : effectiveMassDenom m M R p l ≠ 0) :
    fderiv ℝ (latchedVectorField m M R k p₀ F_L) (mkState p 0 l 0) =
      (Matrix.toLin' (latchedJacobian
        (trueJacobianA m M R k p₀ F_L p l) (trueJacobianB m M R k p₀ F_L p l)
        (trueJacobianGamma m M R k p₀ F_L p l) (trueJacobianDelta m M R k p₀ F_L p l))
        |>.toContinuousLinearMap) :=
  (hasFDerivAt_latchedVectorField hm hM hdenom).fderiv

/-- **Remark 5 (Unlatched linearization)** (`initial_submission.tex:486-502`): the Fréchet
derivative of `unlatchedVectorField` at every state $x \in \mathbb{R}^4$ is the constant matrix
`latchedJacobian (-k / m) 0 0 0`. -/
theorem hasFDerivAt_unlatchedVectorField (m M k p₀ F_L : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (unlatchedVectorField m M k p₀ F_L)
      (Matrix.toLin' (latchedJacobian (-k / m) 0 0 0) |>.toContinuousLinearMap) x := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · dsimp only
    refine ((hasFDerivAt_coord 1 x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [unlatchedVectorField_def, mkState_def, projVel_def]
    · ext v
      simp [latchedJacobian, dotProduct, Fin.sum_univ_four]
  · dsimp only
    refine (((((hasFDerivAt_coord 0 x).sub
      (hasFDerivAt_const p₀ x)).const_mul (-k)).mul_const m⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp only [unlatchedVectorField_def, mkState_def, projPos_def, springForce_def, Pi.sub_apply]
      exact div_eq_mul_inv _ _
    · ext v
      simp [latchedJacobian, dotProduct, Fin.sum_univ_four]
      ring
  · dsimp only
    refine ((hasFDerivAt_coord 3 x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [unlatchedVectorField_def, mkState_def, latchVel_def]
    · ext v
      simp [latchedJacobian, dotProduct, Fin.sum_univ_four]
  · dsimp only
    refine ((hasFDerivAt_const (F_L / M) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [unlatchedVectorField_def, mkState_def]
    · ext v
      simp [latchedJacobian, dotProduct, Fin.sum_univ_four]

/-! ### Displayed Jacobian Entries in `initial_submission.tex:389-408` -/

/-- Displayed entry $\mathrm{A}$ in Equation (7) (`initial_submission.tex:389-391`). -/
@[expose] noncomputable def jacobianA (m M R k p₀ F_L p l : ℝ) : ℝ :=
  let denom := l ^ 2 * m + M * (p - R) ^ 2
  (-1 / m ^ 2) *
    (k * m +
      M * (F_L * l + 2 * k * p₀ * p - k * (3 * p ^ 2 + 4 * p * R - 2 * p₀ * R + R ^ 2)) / denom +
      2 * M ^ 2 * (p - R) *
        (R * (-F_L * l + k * p₀ * R) + p * (F_L * l + k * (2 * p₀ - R) * R) +
          p ^ 2 * (k * (p₀ - 2 * R)) - p ^ 3 * k) / denom ^ 2)

lemma jacobianA_def (m M R k p₀ F_L p l : ℝ) :
    jacobianA m M R k p₀ F_L p l =
      let denom := l ^ 2 * m + M * (p - R) ^ 2
      (-1 / m ^ 2) *
        (k * m +
          M * (F_L * l + 2 * k * p₀ * p -
            k * (3 * p ^ 2 + 4 * p * R - 2 * p₀ * R + R ^ 2)) / denom +
          2 * M ^ 2 * (p - R) *
            (R * (-F_L * l + k * p₀ * R) + p * (F_L * l + k * (2 * p₀ - R) * R) +
              p ^ 2 * (k * (p₀ - 2 * R)) - p ^ 3 * k) / denom ^ 2) := rfl

/-- Displayed entry $\mathrm{B}$ in Equation (7) (`initial_submission.tex:394`). -/
@[expose] noncomputable def jacobianB (m M R F_L p l : ℝ) : ℝ :=
  let denom := l ^ 2 * m + M * (p - R) ^ 2
  F_L * M * (l ^ 2 * m - M * (p - R) ^ 2) * (p - R) / (m * denom ^ 2)

lemma jacobianB_def (m M R F_L p l : ℝ) :
    jacobianB m M R F_L p l =
      let denom := l ^ 2 * m + M * (p - R) ^ 2
      F_L * M * (l ^ 2 * m - M * (p - R) ^ 2) * (p - R) / (m * denom ^ 2) := rfl

/-- Displayed entry $\Gamma$ in Equation (7) (`initial_submission.tex:405-408`). -/
@[expose] noncomputable def jacobianGamma (m M R k p₀ F_L p l : ℝ) : ℝ :=
  let denom := l ^ 2 * m + M * (p - R) ^ 2
  l *
    (2 * F_L * l * m * M * (p - R) +
      k * (2 * m * M * (-p + p₀) + m * M * (2 * p - p₀ - R)) * (p - R) ^ 2 +
      k * l ^ 2 * m ^ 2 * (2 * p - p₀ - R)) / denom ^ 2

lemma jacobianGamma_def (m M R k p₀ F_L p l : ℝ) :
    jacobianGamma m M R k p₀ F_L p l =
      let denom := l ^ 2 * m + M * (p - R) ^ 2
      l *
        (2 * F_L * l * m * M * (p - R) +
          k * (2 * m * M * (-p + p₀) + m * M * (2 * p - p₀ - R)) * (p - R) ^ 2 +
          k * l ^ 2 * m ^ 2 * (2 * p - p₀ - R)) / denom ^ 2 := rfl

/-- Displayed entry $\Delta$ in Equation (7) (`initial_submission.tex:397-398`). -/
@[expose] noncomputable def jacobianDelta (m M R k p₀ F_L p l : ℝ) : ℝ :=
  let denom := l ^ 2 * m + M * (p - R) ^ 2
  F_L * l * (m - 2 * l ^ 2 * m - 2 * M * (p - R) ^ 2) / denom ^ 2 +
    k * (p₀ - p) * (-l ^ 2 * m + M * (p - R) ^ 2) * (p - R)

lemma jacobianDelta_def (m M R k p₀ F_L p l : ℝ) :
    jacobianDelta m M R k p₀ F_L p l =
      let denom := l ^ 2 * m + M * (p - R) ^ 2
      F_L * l * (m - 2 * l ^ 2 * m - 2 * M * (p - R) ^ 2) / denom ^ 2 +
        k * (p₀ - p) * (-l ^ 2 * m + M * (p - R) ^ 2) * (p - R) := rfl

/-- Variant of displayed entry $\Delta$ when both terms in `initial_submission.tex:397-398` are
placed over the common denominator $(l^{*2}m + M(p^* - R)^2)^2$. -/
@[expose] noncomputable def jacobianDeltaAlt (m M R k p₀ F_L p l : ℝ) : ℝ :=
  let denom := l ^ 2 * m + M * (p - R) ^ 2
  (F_L * l * (m - 2 * l ^ 2 * m - 2 * M * (p - R) ^ 2) +
    k * (p₀ - p) * (-l ^ 2 * m + M * (p - R) ^ 2) * (p - R)) / denom ^ 2

/-- **Discrepancy witness for Equation (7)** (`initial_submission.tex:389-408`): at the stationary
origin equilibrium $(0, 0, 0, 0)^\top$ with $F_L = 0$ and the Section 5 parameters
$(m, M, R, k, p_0) = (1, 5, 5, 1, 10)$, the true partial derivative $\Delta_{\mathrm{true}}$ of
`latchedVectorField` equals $2/5 > 0$, whereas the displayed $\Delta$ equals $-6250 < 0$ (and
`jacobianDeltaAlt` equals $-2/5 < 0$); similarly, at $m = 2$, $A_{\mathrm{true}} = 0$ while the
displayed $A$ equals $-1/4$. -/
theorem displayed_jacobian_ne_true_jacobian :
    trueJacobianDelta 1 5 5 1 10 0 0 0 = 2 / 5 ∧
      jacobianDelta 1 5 5 1 10 0 0 0 = -6250 ∧
      jacobianDeltaAlt 1 5 5 1 10 0 0 0 = -(2 / 5) ∧
      trueJacobianA 2 5 5 1 10 0 0 0 = 0 ∧
      jacobianA 2 5 5 1 10 0 0 0 = -(1 / 4) := by
  unfold trueJacobianDelta jacobianDelta jacobianDeltaAlt trueJacobianA jacobianA
  norm_num

/-! ### Characteristic Polynomial (Equation (8)) and True-Jacobian Invariants -/

/-- The biquadratic characteristic polynomial function
$P(\lambda) = \lambda^4 - (\mathrm{A} + \Delta)\lambda^2 + (\mathrm{A}\Delta - \mathrm{B}\Gamma)$
from Equation (8) (`initial_submission.tex:424`). -/
@[expose] def latchedCharPoly (A B Gamma Delta lam : ℝ) : ℝ :=
  lam ^ 4 - (A + Delta) * lam ^ 2 + (A * Delta - B * Gamma)

/-- **Equation (8)** (`initial_submission.tex:413-425`): the characteristic
determinant $|\lambda I - J|$ of the $4 \times 4$ Jacobian matrix $J$ in Equation (7) simplifies to
$\lambda^4 - (\mathrm{A} + \Delta)\lambda^2 + (\mathrm{A}\Delta - \mathrm{B}\Gamma)$. -/
theorem det_sub_latchedJacobian (A B Gamma Delta lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - latchedJacobian A B Gamma Delta) =
      latchedCharPoly A B Gamma Delta lam := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  simp [latchedJacobian, latchedCharPoly]
  ring

/-- A real scalar $\lambda$ is a root of `latchedCharPoly` if and only if $\lambda$ is a real
eigenvalue of the $4 \times 4$ Jacobian matrix `latchedJacobian` (i.e., admits a nonzero real
eigenvector $v \in \mathbb{R}^4$ satisfying $J v = \lambda v$). -/
theorem latchedCharPoly_eq_zero_iff_exists_eigenvector (A B Gamma Delta lam : ℝ) :
    latchedCharPoly A B Gamma Delta lam = 0 ↔
      ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ (latchedJacobian A B Gamma Delta).mulVec v = lam • v := by
  rw [← det_sub_latchedJacobian, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- The constant term $h_1 = \mathrm{A}\Delta - \mathrm{B}\Gamma$ of the characteristic polynomial
Equation (8) (`initial_submission.tex:433`). -/
@[expose] def saddleH1 (A B Gamma Delta : ℝ) : ℝ :=
  A * Delta - B * Gamma

lemma saddleH1_def (A B Gamma Delta : ℝ) :
    saddleH1 A B Gamma Delta = A * Delta - B * Gamma := rfl

/-- The quadratic coefficient $h_2 = \mathrm{A} + \Delta$ of the characteristic polynomial
Equation (8) (`initial_submission.tex:433`). -/
@[expose] def saddleH2 (A Delta : ℝ) : ℝ :=
  A + Delta

lemma saddleH2_def (A Delta : ℝ) :
    saddleH2 A Delta = A + Delta := rfl

lemma latchedCharPoly_eq_invariants (A B Gamma Delta lam : ℝ) :
    latchedCharPoly A B Gamma Delta lam =
      lam ^ 4 - saddleH2 A Delta * lam ^ 2 + saddleH1 A B Gamma Delta := rfl

/-- **Interior discrepancy witness for Equation (7)** (`initial_submission.tex:389-408`): at the
interior moving latched equilibrium $p^* = 1/8$, $l^* = 3/8$, $F_L^* = -9/4$ with parameters
$(m, M, R, k, p_0) = (2, 2, 5/8, 1, 25/8)$, the true Jacobian satisfies $h_1 = 0$ whereas the
displayed Jacobian formulas yield $h_1 > 0$. -/
theorem displayed_jacobian_ne_true_jacobian_interior :
    let m : ℝ := 2
    let M : ℝ := 2
    let R : ℝ := 5 / 8
    let k : ℝ := 1
    let p₀ : ℝ := 25 / 8
    let F_L : ℝ := -9 / 4
    let p : ℝ := 1 / 8
    let l : ℝ := 3 / 8
    saddleH1 (trueJacobianA m M R k p₀ F_L p l) (trueJacobianB m M R k p₀ F_L p l)
      (trueJacobianGamma m M R k p₀ F_L p l) (trueJacobianDelta m M R k p₀ F_L p l) = 0 ∧
      0 < saddleH1 (jacobianA m M R k p₀ F_L p l) (jacobianB m M R F_L p l)
        (jacobianGamma m M R k p₀ F_L p l) (jacobianDelta m M R k p₀ F_L p l) := by
  dsimp only
  simp only [saddleH1_def, trueJacobianA_def, trueJacobianB_def, trueJacobianGamma_def,
    trueJacobianDelta_def, jacobianA_def, jacobianB_def, jacobianGamma_def, jacobianDelta_def]
  norm_num

/-- Membership in the set $S = \{(p^*, F_L^*) \mid h_1 < 0 \vee (h_1 \ge 0 \wedge h_2 > 0)\}$
from Lemma 3.3 (`initial_submission.tex:431`). -/
@[expose] def IsInSaddleSet (h₁ h₂ : ℝ) : Prop :=
  h₁ < 0 ∨ (0 ≤ h₁ ∧ 0 < h₂)

@[simp]
lemma isInSaddleSet_iff (h₁ h₂ : ℝ) :
    IsInSaddleSet h₁ h₂ ↔ h₁ < 0 ∨ (0 ≤ h₁ ∧ 0 < h₂) :=
  Iff.rfl

/-- A biquadratic characteristic polynomial $\lambda^4 - h_2\lambda^2 + h_1 = 0$ has real saddle
eigenvalues (at least one pair of real eigenvalues of opposite signs $\lambda_1 < 0 < \lambda_2$,
`initial_submission.tex:448-476`). -/
@[expose] def HasRealSaddleEigenvalues (h₁ h₂ : ℝ) : Prop :=
  ∃ lam₁ < 0, ∃ lam₂ > 0,
    lam₁ ^ 4 - h₂ * lam₁ ^ 2 + h₁ = 0 ∧ lam₂ ^ 4 - h₂ * lam₂ ^ 2 + h₁ = 0

/-- Exact characterization of when the biquadratic characteristic equation
$\lambda^4 - h_2\lambda^2 + h_1 = 0$ has a negative real root and a positive real root:
this holds if and only if $h_1 < 0$ or ($h_1 \ge 0$, $h_2 > 0$, and $h_2^2 - 4h_1 \ge 0$). -/
theorem hasRealSaddleEigenvalues_iff (h₁ h₂ : ℝ) :
    HasRealSaddleEigenvalues h₁ h₂ ↔
      h₁ < 0 ∨ (0 ≤ h₁ ∧ 0 < h₂ ∧ 0 ≤ h₂ ^ 2 - 4 * h₁) := by
  constructor
  · rintro ⟨lam₁, _, lam₂, hlam₂, _, hroot₂⟩
    set u : ℝ := lam₂ ^ 2
    have hu_pos : 0 < u := sq_pos_of_pos hlam₂
    have hu_eq : u ^ 2 - h₂ * u + h₁ = 0 := by
      dsimp [u]
      linarith
    have hdisc : 0 ≤ h₂ ^ 2 - 4 * h₁ := by
      have hsq : (2 * u - h₂) ^ 2 = h₂ ^ 2 - 4 * h₁ := by linear_combination 4 * hu_eq
      rw [← hsq]
      exact sq_nonneg _
    rcases lt_or_ge h₁ 0 with hh₁ | hh₁
    · exact Or.inl hh₁
    · right
      refine ⟨hh₁, ?_, hdisc⟩
      have hprod : h₂ * u = u ^ 2 + h₁ := by linarith
      have hpos : 0 < h₂ * u := by
        rw [hprod]
        exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hu_pos) hh₁
      exact pos_of_mul_pos_left hpos hu_pos.le
  · intro h
    suffices ∃ u > 0, u ^ 2 - h₂ * u + h₁ = 0 by
      rcases this with ⟨u, hu_pos, hu_eq⟩
      refine ⟨-Real.sqrt u, neg_lt_zero.mpr (Real.sqrt_pos.mpr hu_pos),
        Real.sqrt u, Real.sqrt_pos.mpr hu_pos, ?_, ?_⟩
      · have hsq : (-Real.sqrt u) ^ 2 = u := by
          rw [neg_sq, Real.sq_sqrt hu_pos.le]
        have hpow4 : (-Real.sqrt u) ^ 4 = u ^ 2 := by
          calc (-Real.sqrt u) ^ 4 = ((-Real.sqrt u) ^ 2) ^ 2 := by ring
          _ = u ^ 2 := by rw [hsq]
        rw [hpow4, hsq]
        exact hu_eq
      · have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu_pos.le
        have hpow4 : (Real.sqrt u) ^ 4 = u ^ 2 := by
          calc (Real.sqrt u) ^ 4 = ((Real.sqrt u) ^ 2) ^ 2 := by ring
          _ = u ^ 2 := by rw [hsq]
        rw [hpow4, hsq]
        exact hu_eq
    rcases h with hh₁ | ⟨hh₁, hh₂, hdisc⟩
    · have hdisc : 0 < h₂ ^ 2 - 4 * h₁ := by
        have : 0 ≤ h₂ ^ 2 := sq_nonneg h₂
        linarith
      refine ⟨(h₂ + Real.sqrt (h₂ ^ 2 - 4 * h₁)) / 2, ?_, ?_⟩
      · have hgt : |h₂| < Real.sqrt (h₂ ^ 2 - 4 * h₁) := by
          rw [← Real.sqrt_sq_eq_abs]
          apply Real.sqrt_lt_sqrt (sq_nonneg h₂)
          linarith
        have hge : -h₂ ≤ |h₂| := neg_le_abs h₂
        linarith
      · have hsq : (Real.sqrt (h₂ ^ 2 - 4 * h₁)) ^ 2 = h₂ ^ 2 - 4 * h₁ :=
          Real.sq_sqrt hdisc.le
        linear_combination (1 / 4 : ℝ) * hsq
    · refine ⟨(h₂ + Real.sqrt (h₂ ^ 2 - 4 * h₁)) / 2, ?_, ?_⟩
      · have hnonneg : 0 ≤ Real.sqrt (h₂ ^ 2 - 4 * h₁) := Real.sqrt_nonneg _
        linarith
      · have hsq : (Real.sqrt (h₂ ^ 2 - 4 * h₁)) ^ 2 = h₂ ^ 2 - 4 * h₁ :=
          Real.sq_sqrt hdisc
        linear_combination (1 / 4 : ℝ) * hsq

/-- `HasRealSaddleEigenvalues` for the invariants `saddleH1` and `saddleH2` holds if and only if
`latchedJacobian` admits both a negative real eigenvalue and a positive real eigenvalue with
nonzero real eigenvectors. -/
theorem hasRealSaddleEigenvalues_iff_exists_opposite_eigenvectors (A B Gamma Delta : ℝ) :
    HasRealSaddleEigenvalues (saddleH1 A B Gamma Delta) (saddleH2 A Delta) ↔
      ∃ lam₁ < (0 : ℝ), ∃ lam₂ > (0 : ℝ),
        (∃ v₁ : Fin 4 → ℝ, v₁ ≠ 0 ∧ (latchedJacobian A B Gamma Delta).mulVec v₁ = lam₁ • v₁) ∧
        (∃ v₂ : Fin 4 → ℝ, v₂ ≠ 0 ∧ (latchedJacobian A B Gamma Delta).mulVec v₂ = lam₂ • v₂) := by
  simp only [HasRealSaddleEigenvalues, ← latchedCharPoly_eq_invariants,
    latchedCharPoly_eq_zero_iff_exists_eigenvector]

/-- **Lemma 3.3 (Repaired under real quadratic roots $h_2^2 - 4h_1 \ge 0$)**
(`initial_submission.tex:428-483`): when the characteristic polynomial
factors over $\mathbb{R}$ as $(\lambda^2 - r_1)(\lambda^2 - r_2) = 0$ with $r_1, r_2 \in \mathbb{R}$
(equivalently $h_2^2 - 4h_1 \ge 0$, as assumed in `initial_submission.tex:461`), the fixed point
has opposite-sign real eigenvalues if and only if $(h_1, h_2)$ satisfies `IsInSaddleSet`. -/
theorem hasRealSaddleEigenvalues_iff_isInSaddleSet_of_disc_nonneg {h₁ h₂ : ℝ}
    (hdisc : 0 ≤ h₂ ^ 2 - 4 * h₁) :
    HasRealSaddleEigenvalues h₁ h₂ ↔ IsInSaddleSet h₁ h₂ := by
  rw [hasRealSaddleEigenvalues_iff, isInSaddleSet_iff]
  tauto

/-- For the true Fréchet derivative of `latchedVectorField`, the invariant $h_1 = A\Delta - B\Gamma$
vanishes identically along every moving latched equilibrium $(p^*, F_L^*)$ with $p^* \in [0, R)$. -/
theorem trueSaddleH1_eq_zero_of_movingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hp₀_ge : 0 ≤ p) (hpR : p < R)
    (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    let l := latchPosOfProjPos R p
    saddleH1 (trueJacobianA m M R k p₀ F_L p l) (trueJacobianB m M R k p₀ F_L p l)
      (trueJacobianGamma m M R k p₀ F_L p l) (trueJacobianDelta m M R k p₀ F_L p l) = 0 := by
  intro l
  have _ := hp₀_ge
  have hRp : R - p ≠ 0 := (sub_pos.mpr hpR).ne'
  set D := l ^ 2 * m + M * (p - R) ^ 2 with hD_def
  have hden : D ≠ 0 := by
    have h1 : 0 ≤ l ^ 2 * m := mul_nonneg (sq_nonneg l) hm.le
    have h2 : 0 < M * (p - R) ^ 2 := mul_pos hM (sq_pos_of_ne_zero (sub_ne_zero.mpr hpR.ne))
    linarith
  have hFL : F_L = -(m * k * (p₀ - p) * l) / (M * (R - p)) := by
    rw [isMovingLatchedEquilibrium_iff] at heq
    rw [springForce_eq_mul_sub] at heq
    rw [eq_div_iff (mul_ne_zero hM.ne' hRp)]
    have h1 : k * (p₀ - p) * (l / M) * (m * M) = (p - R) / m * F_L * (m * M) := by
      simpa [l] using congrArg (· * (m * M)) heq
    field_simp [hm.ne', hM.ne'] at h1
    linarith
  simp only [saddleH1_def, trueJacobianA_def, trueJacobianB_def, trueJacobianGamma_def,
    trueJacobianDelta_def, hFL, ← hD_def]
  field_simp [hm.ne', hM.ne', hRp, hden]
  ring

/-- For the true Fréchet derivative of `latchedVectorField`, the invariant $h_2 = A + \Delta$ is
strictly positive along every moving latched equilibrium $p^* \in [0, R)$, equal to
$\frac{k((p_0 - R)l^{*2} + (p_0 - p^*)(R - p^*)^2)}{(R - p^*)(M(R - p^*)^2 + m l^{*2})}$. -/
theorem trueSaddleH2_pos_of_movingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) (hp₀ : R < p₀) (hp₀_ge : 0 ≤ p) (hpR : p < R)
    (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    let l := latchPosOfProjPos R p
    0 < saddleH2 (trueJacobianA m M R k p₀ F_L p l) (trueJacobianDelta m M R k p₀ F_L p l) := by
  intro l
  have _ := hp₀_ge
  have hRp_pos : 0 < R - p := sub_pos.mpr hpR
  set D := l ^ 2 * m + M * (p - R) ^ 2 with hD_def
  have hden_pos : 0 < D :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg l) hm.le)
      (mul_pos hM (sq_pos_of_ne_zero (sub_ne_zero.mpr hpR.ne)))
  have hFL : F_L = -(m * k * (p₀ - p) * l) / (M * (R - p)) := by
    rw [isMovingLatchedEquilibrium_iff] at heq
    rw [springForce_eq_mul_sub] at heq
    rw [eq_div_iff (mul_ne_zero hM.ne' hRp_pos.ne')]
    have h1 : k * (p₀ - p) * (l / M) * (m * M) = (p - R) / m * F_L * (m * M) := by
      simpa [l] using congrArg (· * (m * M)) heq
    field_simp [hm.ne', hM.ne'] at h1
    linarith
  have hformula :
      saddleH2 (trueJacobianA m M R k p₀ F_L p l) (trueJacobianDelta m M R k p₀ F_L p l) =
        k * ((p₀ - R) * l ^ 2 + (p₀ - p) * (R - p) ^ 2) / ((R - p) * D) := by
    simp only [saddleH2_def, trueJacobianA_def, trueJacobianDelta_def, hFL, ← hD_def]
    field_simp [hm.ne', hM.ne', hRp_pos.ne', hden_pos.ne']
    rw [hD_def]
    ring
  rw [hformula]
  apply div_pos _ (mul_pos hRp_pos hden_pos)
  apply mul_pos hk
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hp₀).le (sq_nonneg l))
    (mul_pos (by linarith) (sq_pos_of_pos hRp_pos))

/-- Every moving latched equilibrium $(p^*, F_L^*)$ with $p^* \in [0, R)$ lies in the saddle set
$S$ and has genuine real saddle eigenvalues under the true Fréchet derivative of
`latchedVectorField`. -/
theorem trueJacobian_hasRealSaddleEigenvalues_of_movingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) (hp₀ : R < p₀) (hp₀_ge : 0 ≤ p) (hpR : p < R)
    (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    let l := latchPosOfProjPos R p
    let h₁ := saddleH1 (trueJacobianA m M R k p₀ F_L p l) (trueJacobianB m M R k p₀ F_L p l)
      (trueJacobianGamma m M R k p₀ F_L p l) (trueJacobianDelta m M R k p₀ F_L p l)
    let h₂ := saddleH2 (trueJacobianA m M R k p₀ F_L p l) (trueJacobianDelta m M R k p₀ F_L p l)
    IsInSaddleSet h₁ h₂ ∧ HasRealSaddleEigenvalues h₁ h₂ := by
  dsimp only
  have hh₁ := trueSaddleH1_eq_zero_of_movingLatchedEquilibrium hm hM hp₀_ge hpR heq
  have hh₂ := trueSaddleH2_pos_of_movingLatchedEquilibrium hm hM hk hp₀ hp₀_ge hpR heq
  refine ⟨Or.inr ⟨hh₁.ge, hh₂⟩, ?_⟩
  rw [hasRealSaddleEigenvalues_iff]
  right
  refine ⟨hh₁.ge, hh₂, ?_⟩
  rw [hh₁]
  nlinarith

/-! ### Counterexamples to Lemma 3.3 without $h_2^2 - 4h_1 \ge 0$ and Remarks 4–5 -/

/-- **Counterexample to Lemma 3.3 without the discriminant condition $h_2^2 - 4h_1 \ge 0$**
(`initial_submission.tex:428-453`): on the genuine LaMSA system with positive physical parameters
$m = 2$, $M = 2$, $R = 5/8$, $k = 1$, $p_0 = 25/8 > R$ and the latched fixed point
$p^* = 1/8 \in (0, R)$, $l^* = 3/8 \in (0, R)$, $F_L^* = -9/4 < 0$ (which satisfies Equations
(1)–(4) and (6), $(p^*, 0, l^*, 0) \in \mathrm{M}$, and $f(x^*, F_L^*) = 0$), the displayed
Jacobian invariants $h_1, h_2$ satisfy $(p^*, F_L^*) \in S$ ($h_1 > 0$ and $h_2 > 0$), yet
$h_2^2 - 4h_1 < 0$ so the characteristic polynomial has no real roots. -/
theorem lemma_saddles_counterexample :
    let m : ℝ := 2
    let M : ℝ := 2
    let R : ℝ := 5 / 8
    let k : ℝ := 1
    let p₀ : ℝ := 25 / 8
    let p : ℝ := 1 / 8
    let l : ℝ := 3 / 8
    let F_L : ℝ := -9 / 4
    let A := jacobianA m M R k p₀ F_L p l
    let B := jacobianB m M R F_L p l
    let Gamma := jacobianGamma m M R k p₀ F_L p l
    let Delta := jacobianDelta m M R k p₀ F_L p l
    let h₁ := saddleH1 A B Gamma Delta
    let h₂ := saddleH2 A Delta
    0 < m ∧ 0 < M ∧ 0 < R ∧ 0 < k ∧ R < p₀ ∧
      p ∈ Set.Ioo 0 R ∧ l = latchPosOfProjPos R p ∧ F_L ≤ 0 ∧
      IsMovingLatchedEquilibrium m M R k p₀ F_L p ∧
      fixedPointQuartic m M R k p₀ F_L p = 0 ∧
      mkState p 0 l 0 ∈ latchedManifold m M R k p₀ F_L ∧
      IsInSaddleSet h₁ h₂ ∧
      ¬HasRealSaddleEigenvalues h₁ h₂ ∧
      vectorField m M R k p₀ F_L (mkState p 0 l 0) = 0 := by
  dsimp only
  have hl : (3 / 8 : ℝ) = latchPosOfProjPos (5 / 8) (1 / 8) := by
    rw [latchPosOfProjPos_def]
    have hrad : (5 / 8 : ℝ) ^ 2 - (5 / 8 - 1 / 8) ^ 2 = (3 / 8) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have hmov : IsMovingLatchedEquilibrium 2 2 (5 / 8) 1 (25 / 8) (-9 / 4) (1 / 8) := by
    rw [isMovingLatchedEquilibrium_iff, springForce_def, ← hl]
    norm_num
  have hmem : mkState (1 / 8) 0 (3 / 8) 0 ∈ latchedManifold 2 2 (5 / 8) 1 (25 / 8) (-9 / 4) := by
    rw [hl]
    exact mem_latchedManifold_of_movingLatchedEquilibrium
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hmov
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, hl, by norm_num, hmov, ?_, hmem, ?_, ?_, ?_⟩
  · rw [fixedPointQuartic_def]
    norm_num
  · unfold IsInSaddleSet saddleH1 saddleH2 jacobianA jacobianB jacobianGamma jacobianDelta
    norm_num
  · rw [hasRealSaddleEigenvalues_iff]
    unfold saddleH1 saddleH2 jacobianA jacobianB jacobianGamma jacobianDelta
    norm_num
  · rw [vectorField_eq_latchedVectorField hmem, latchedVectorField_def, mkState_eq_zero_iff]
    have htau :
        activeContactForce 2 2 (5 / 8) 1 (25 / 8) (-9 / 4) (mkState (1 / 8) 0 (3 / 8) 0) =
          springForce 1 (25 / 8) (1 / 8) / (5 / 8 - 1 / 8) := by
      rw [hl]
      exact activeContactForce_of_movingLatchedEquilibrium
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmov
    refine ⟨rfl, ?_, rfl, ?_⟩
    · simp only [projPos_mkState, htau, springForce_def]
      norm_num
    · simp only [latchPos_mkState, htau, springForce_def]
      norm_num

/-- Counterexample to Lemma 3.3 using `jacobianDeltaAlt` (with both terms of $\Delta$ placed over
$(l^{*2}m + M(p^* - R)^2)^2$): at $m = 1$, $M = 1$, $R = 5$, $k = 1$, $p_0 = 25 > R$,
$p^* = 1 \in (0, R)$, $l^* = 3 \in (0, R)$, $F_L^* = -18 < 0$, all standing assumptions, Equations
(1)–(4) and (6), and $f(x^*, F_L^*) = 0$ hold and $(p^*, F_L^*) \in S$, yet $h_2^2 - 4h_1 < 0$ so
no real saddle eigenvalues exist. -/
theorem lemma_saddles_counterexample_alt :
    let m : ℝ := 1
    let M : ℝ := 1
    let R : ℝ := 5
    let k : ℝ := 1
    let p₀ : ℝ := 25
    let p : ℝ := 1
    let l : ℝ := 3
    let F_L : ℝ := -18
    let A := jacobianA m M R k p₀ F_L p l
    let B := jacobianB m M R F_L p l
    let Gamma := jacobianGamma m M R k p₀ F_L p l
    let Delta := jacobianDeltaAlt m M R k p₀ F_L p l
    let h₁ := saddleH1 A B Gamma Delta
    let h₂ := saddleH2 A Delta
    0 < m ∧ 0 < M ∧ 0 < R ∧ 0 < k ∧ R < p₀ ∧
      p ∈ Set.Ioo 0 R ∧ l = latchPosOfProjPos R p ∧ F_L ≤ 0 ∧
      IsMovingLatchedEquilibrium m M R k p₀ F_L p ∧
      fixedPointQuartic m M R k p₀ F_L p = 0 ∧
      mkState p 0 l 0 ∈ latchedManifold m M R k p₀ F_L ∧
      IsInSaddleSet h₁ h₂ ∧
      ¬HasRealSaddleEigenvalues h₁ h₂ ∧
      vectorField m M R k p₀ F_L (mkState p 0 l 0) = 0 := by
  dsimp only
  have hl : (3 : ℝ) = latchPosOfProjPos 5 1 := by
    rw [latchPosOfProjPos_def]
    have hrad : (5 : ℝ) ^ 2 - (5 - 1) ^ 2 = 3 ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have hmov : IsMovingLatchedEquilibrium 1 1 5 1 25 (-18) 1 := by
    rw [isMovingLatchedEquilibrium_iff, springForce_def, ← hl]
    norm_num
  have hmem : mkState 1 0 3 0 ∈ latchedManifold 1 1 5 1 25 (-18) := by
    rw [hl]
    exact mem_latchedManifold_of_movingLatchedEquilibrium
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hmov
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, hl, by norm_num, hmov, ?_, hmem, ?_, ?_, ?_⟩
  · rw [fixedPointQuartic_def]
    norm_num
  · unfold IsInSaddleSet saddleH1 saddleH2 jacobianA jacobianB jacobianGamma jacobianDeltaAlt
    norm_num
  · rw [hasRealSaddleEigenvalues_iff]
    unfold saddleH1 saddleH2 jacobianA jacobianB jacobianGamma jacobianDeltaAlt
    norm_num
  · rw [vectorField_eq_latchedVectorField hmem, latchedVectorField_def, mkState_eq_zero_iff]
    have htau :
        activeContactForce 1 1 5 1 25 (-18) (mkState 1 0 3 0) =
          springForce 1 25 1 / (5 - 1) := by
      rw [hl]
      exact activeContactForce_of_movingLatchedEquilibrium
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmov
    refine ⟨rfl, ?_, rfl, ?_⟩
    · simp only [projPos_mkState, htau, springForce_def]
      norm_num
    · simp only [latchPos_mkState, htau, springForce_def]
      norm_num

/-- **Remark 4 (Symmetry of roots and absence of 4 negative real eigenvalues)**
(`initial_submission.tex:484`): the biquadratic characteristic polynomial
$P(\lambda) = \lambda^4 - h_2\lambda^2 + h_1$ is even ($P(-\lambda) = P(\lambda)$), so any negative
real root $\lambda < 0$ is paired with a positive real root $-\lambda > 0$, and at most two distinct
negative real roots can exist (never four negative real roots). -/
theorem latchedCharPoly_neg (A B Gamma Delta lam : ℝ) :
    latchedCharPoly A B Gamma Delta (-lam) = latchedCharPoly A B Gamma Delta lam := by
  unfold latchedCharPoly
  ring

/-- **Remark 4 (At most two distinct negative real eigenvalues)** (`initial_submission.tex:484`):
given any three negative real roots $\lambda_1, \lambda_2, \lambda_3 < 0$ of the characteristic
equation $\lambda^4 - h_2\lambda^2 + h_1 = 0$, at least two of them must be equal. -/
theorem not_hasFourNegEigenvalues {h₁ h₂ lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0) (hlam₃ : lam₃ < 0)
    (hr₁ : lam₁ ^ 4 - h₂ * lam₁ ^ 2 + h₁ = 0)
    (hr₂ : lam₂ ^ 4 - h₂ * lam₂ ^ 2 + h₁ = 0)
    (hr₃ : lam₃ ^ 4 - h₂ * lam₃ ^ 2 + h₁ = 0) :
    lam₁ = lam₂ ∨ lam₁ = lam₃ ∨ lam₂ = lam₃ := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨h12, h13, h23⟩
  have hu12 : lam₁ ^ 2 ≠ lam₂ ^ 2 := by
    intro hsq
    have habs : |lam₁| = |lam₂| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsq]
    rw [abs_of_neg hlam₁, abs_of_neg hlam₂] at habs
    exact h12 (neg_inj.mp habs)
  have hu13 : lam₁ ^ 2 ≠ lam₃ ^ 2 := by
    intro hsq
    have habs : |lam₁| = |lam₃| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsq]
    rw [abs_of_neg hlam₁, abs_of_neg hlam₃] at habs
    exact h13 (neg_inj.mp habs)
  have hsub12 : (lam₁ ^ 2 - lam₂ ^ 2) * (lam₁ ^ 2 + lam₂ ^ 2 - h₂) = 0 := by
    linear_combination hr₁ - hr₂
  have hsub13 : (lam₁ ^ 2 - lam₃ ^ 2) * (lam₁ ^ 2 + lam₃ ^ 2 - h₂) = 0 := by
    linear_combination hr₁ - hr₃
  have hsum12 : lam₁ ^ 2 + lam₂ ^ 2 - h₂ = 0 :=
    (mul_eq_zero.mp hsub12).resolve_left (sub_ne_zero.mpr hu12)
  have hsum13 : lam₁ ^ 2 + lam₃ ^ 2 - h₂ = 0 :=
    (mul_eq_zero.mp hsub13).resolve_left (sub_ne_zero.mpr hu13)
  have hu23 : lam₂ ^ 2 = lam₃ ^ 2 := by linarith
  have habs : |lam₂| = |lam₃| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hu23]
  rw [abs_of_neg hlam₂, abs_of_neg hlam₃] at habs
  exact h23 (neg_inj.mp habs)

/-- **Remark 5 (Unlatched mode has no saddle-node)** (`initial_submission.tex:486-502`): in the
unlatched mode ($\lambda = 0$), the Jacobian is `latchedJacobian (-k / m) 0 0 0`
(`hasFDerivAt_unlatchedVectorField`), whose characteristic polynomial
$\lambda^4 + \frac{k}{m}\lambda^2 = \lambda^2\left(\lambda^2 + \frac{k}{m}\right)$ has no non-zero
real roots (and thus no saddle eigenvalues). -/
theorem unlatchedCharPoly_no_real_saddle {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    ¬HasRealSaddleEigenvalues (saddleH1 (-k / m) 0 0 0) (saddleH2 (-k / m) 0) := by
  rw [hasRealSaddleEigenvalues_iff]
  unfold saddleH1 saddleH2
  have hkm : -k / m < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hk) hm
  rintro (h1 | ⟨_, h2, _⟩) <;> linarith

end Papers.arxiv_2405_18421
