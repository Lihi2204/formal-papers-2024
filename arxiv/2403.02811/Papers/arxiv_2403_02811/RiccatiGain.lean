module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Caldarelli, Antoine Chatalic, Adrià
   Colomé, Cesare Molinari, Carlos Ocampo-Martinez, Carme Torras, Lorenzo Rosasco, "Linear
   quadratic control of nonlinear systems with Koopman operator learning and the Nyström
   method", arXiv:2403.02811, https://arxiv.org/abs/2403.02811v1, DOI:
   https://doi.org/10.1016/j.automatica.2025.112302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.HilbertStein
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Infinite-Dimensional Riccati Operator, State-Action Value, and Gain Perturbation Bounds

Formalizes the state-action value function, discrete-time algebraic Riccati operator (Joseph and
Woodbury identities), strongly convex minimizer stability, Riccati feedback gain perturbation bound,
and closed-loop stability transfer (`document.tex` and
`proof_lqr_objective.tex`) of Caldarelli, Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras,
and Rosasco, *Linear quadratic control of nonlinear systems with Koopman operator learning and the
Nyström method* (`arXiv:2403.02811`), on arbitrary complete real Hilbert spaces `H₁` and `U`.

## Main declarations

- `norm_sub_le_div_of_strongConvexOn`: strongly convex minimizer stability.
- `stateActionVal`, `strongConvexOn_stateActionVal`, `controlHessian`, `riccatiGain`,
  `riccatiOp`, `riccatiOp_eq_joseph`, `riccatiOp_eq_woodbury`,
  `hasFDerivAt_stateActionVal`, `isMinOn_stateActionVal_iff`,
  `gammaConst`, `one_le_gammaConst`.
- `norm_riccatiGain_sub_le_of_isMinOn`, `norm_riccatiGain_sub_le`.
- `norm_riccatiGain_sub_le_of_le_riccatiError`,
  `stabilityConst_closedLoop_le`: Appendix G gain-error and closed-loop stability transfer.

## Source correspondence

* :
  `Papers.arxiv_2403_02811.KoopmanLQR.norm_sub_le_div_of_strongConvexOn`.
* , :
  `Papers.arxiv_2403_02811.KoopmanLQR.riccatiGain`,
  `Papers.arxiv_2403_02811.KoopmanLQR.hasFDerivAt_stateActionVal`.
* :
  `Papers.arxiv_2403_02811.KoopmanLQR.norm_riccatiGain_sub_le`.
* Appendix G Proposition:
  `Papers.arxiv_2403_02811.KoopmanLQR.norm_riccatiGain_sub_le_of_le_riccatiError`,
  `Papers.arxiv_2403_02811.KoopmanLQR.stabilityConst_closedLoop_le`.

## Formalization Notes

1. **Threshold exponent and `g < 1` in Appendix G Proposition (`proof_lqr_objective.tex`, line
   113)**: line 113 omits `‖B‖` from the denominator (contrast line 122) and requires `g < 1`
   when invoking .
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_02811.KoopmanLQR

/-! ### Strong Convexity Minimizer Perturbation -/

section StronglyConvex

/-- **Minimizer stability for strongly convex functions:** if `f : E → ℝ` is `μ`-strongly convex
(`0 < μ`), attains a global minimum at `x₁` where it is differentiable, and has Fréchet
derivative `f'` at `x₂` with `‖f'‖ ≤ ε`, then `‖x₁ - x₂‖ ≤ ε / μ`. -/
theorem norm_sub_le_div_of_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {μ ε : ℝ} {x₁ x₂ : E}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hx₁ : IsMinOn f Set.univ x₁) (hd₁ : DifferentiableAt ℝ f x₁)
    (hd₂ : HasFDerivAt f f' x₂) (hε : ‖f'‖ ≤ ε) :
    ‖x₁ - x₂‖ ≤ ε / μ := by
  have hf'1 : fderiv ℝ f x₁ = 0 :=
    (hx₁.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hd₁.hasFDerivAt
  have hd₀ : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₁ := hf'1 ▸ hd₁.hasFDerivAt
  have h1 := hf.add_add_le_of_hasFDerivWithinAt (Set.mem_univ x₂) (Set.mem_univ x₁)
    hd₂.hasFDerivWithinAt
  have h2 := hf.add_add_le_of_hasFDerivWithinAt (Set.mem_univ x₁) (Set.mem_univ x₂)
    hd₀.hasFDerivWithinAt
  simp only [zero_apply, add_zero, norm_sub_rev x₂ x₁] at h2
  have hsum : f' (x₁ - x₂) + μ * ‖x₁ - x₂‖ ^ 2 ≤ 0 := by linarith
  have hquad : μ * ‖x₁ - x₂‖ ^ 2 ≤ ‖f'‖ * ‖x₁ - x₂‖ := by
    calc μ * ‖x₁ - x₂‖ ^ 2 ≤ -f' (x₁ - x₂) := by linarith
      _ = f' (x₂ - x₁) := by rw [← map_neg, neg_sub]
      _ ≤ ‖f' (x₂ - x₁)‖ := le_abs_self _
      _ ≤ ‖f'‖ * ‖x₂ - x₁‖ := f'.le_opNorm _
      _ = ‖f'‖ * ‖x₁ - x₂‖ := by rw [norm_sub_rev]
  rcases eq_or_ne x₁ x₂ with rfl | hne
  · simp only [sub_self, norm_zero]
    exact div_nonneg ((norm_nonneg f').trans hε) hμ.le
  · have hpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle : μ * ‖x₁ - x₂‖ ≤ ‖f'‖ := by
      refine le_of_mul_le_mul_right ?_ hpos
      nlinarith [sq (‖x₁ - x₂‖)]
    exact (le_div_iff₀ hμ).mpr (by linarith [hle.trans hε])

end StronglyConvex

/-! ### State-Action Value Function, Riccati Gain, and DARE Operators -/

section StateActionValDef

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The LQR state-action value function
`f(u, z) = (1 / 2) * ⟪u, R u⟫ + (1 / 2) * ⟪A z + B u, P (A z + B u)⟫`. -/
def stateActionVal (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁)
    (u : U) (z : H₁) : ℝ :=
  (1 / 2 : ℝ) * ⟪u, R u⟫_ℝ + (1 / 2 : ℝ) * ⟪A z + B u, P (A z + B u)⟫_ℝ

/-- Definitional unfolding of `KoopmanLQR.stateActionVal`. -/
theorem stateActionVal_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁)
    (u : U) (z : H₁) :
    stateActionVal A B R P u z =
      (1 / 2 : ℝ) * ⟪u, R u⟫_ℝ + (1 / 2 : ℝ) * ⟪A z + B u, P (A z + B u)⟫_ℝ := by rfl

private lemma nonneg_of_pos_smul_one_le {R : U →L[ℝ] U} {μ : ℝ} (hμ : 0 ≤ μ)
    (hR : μ • (1 : U →L[ℝ] U) ≤ R) : 0 ≤ R :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg hμ)).trans hR

private lemma one_le_opNorm_of_one_le [Nontrivial U] {R : U →L[ℝ] U}
    (hR : (1 : U →L[ℝ] U) ≤ R) : 1 ≤ ‖R‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hdiff := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr hR)).re_inner_nonneg_left u
  rw [RCLike.re_to_real, sub_apply, one_apply_eq_self, inner_sub_left,
    real_inner_self_eq_norm_sq, sub_nonneg] at hdiff
  have hub : ⟪R u, u⟫_ℝ ≤ ‖R‖ * ‖u‖ ^ 2 := by
    calc ⟪R u, u⟫_ℝ ≤ ‖R u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (‖R‖ * ‖u‖) * ‖u‖ := by gcongr; exact R.le_opNorm u
      _ = ‖R‖ * ‖u‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right (by nlinarith) hpos

private lemma inner_apply_le_opNorm_mul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (x : E) : ⟪x, T x⟫_ℝ ≤ ‖T‖ * ‖x‖ ^ 2 :=
  (real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)).trans_eq (by ring)

private lemma convexOn_quadForm_comp_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT : 0 ≤ T) (L : U →L[ℝ] E) (c : E) :
    ConvexOn ℝ Set.univ (fun u : U ↦ (1 / 2 : ℝ) * ⟪L u + c, T (L u + c)⟫_ℝ) := by
  have hT_pos : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  set w₁ := L u₁ + c; set w₂ := L u₂ + c
  have hcomb : L (a • u₁ + b • u₂) + c = a • w₁ + b • w₂ := by
    rw [map_add, map_smul, map_smul]
    calc a • L u₁ + b • L u₂ + c = a • L u₁ + b • L u₂ + (a + b) • c := by rw [hab, one_smul]
      _ = a • (L u₁ + c) + b • (L u₂ + c) := by rw [add_smul, smul_add, smul_add]; abel
  dsimp only; rw [hcomb, smul_eq_mul, smul_eq_mul]
  have hsym : ⟪w₁, T w₂⟫_ℝ = ⟪w₂, T w₁⟫_ℝ := by
    rw [← hT_pos.inner_left_eq_inner_right, real_inner_comm]
  have hquad_comb : ⟪a • w₁ + b • w₂, T (a • w₁ + b • w₂)⟫_ℝ =
      a ^ 2 * ⟪w₁, T w₁⟫_ℝ + 2 * a * b * ⟪w₁, T w₂⟫_ℝ + b ^ 2 * ⟪w₂, T w₂⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, hsym]; ring
  have hnonneg : 0 ≤ ⟪w₁ - w₂, T (w₁ - w₂)⟫_ℝ := hT_pos.inner_nonneg_right (w₁ - w₂)
  have hdiff_id : ⟪w₁ - w₂, T (w₁ - w₂)⟫_ℝ =
      ⟪w₁, T w₁⟫_ℝ - 2 * ⟪w₁, T w₂⟫_ℝ + ⟪w₂, T w₂⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]; ring
  have hab1 : a ^ 2 = a * (1 - b) := by nlinarith
  have hbb1 : b ^ 2 = b * (1 - a) := by nlinarith
  have hgap : a * ((1 / 2 : ℝ) * ⟪w₁, T w₁⟫_ℝ) + b * ((1 / 2 : ℝ) * ⟪w₂, T w₂⟫_ℝ) -
      (1 / 2 : ℝ) * ⟪a • w₁ + b • w₂, T (a • w₁ + b • w₂)⟫_ℝ =
      (1 / 2 : ℝ) * (a * b) * ⟪w₁ - w₂, T (w₁ - w₂)⟫_ℝ := by
    rw [hquad_comb, hdiff_id, hab1, hbb1]; ring
  have hrhs : 0 ≤ (1 / 2 : ℝ) * (a * b) * ⟪w₁ - w₂, T (w₁ - w₂)⟫_ℝ := by positivity
  linarith

/-- Strong convexity of `u ↦ stateActionVal A B R P u z` with modulus `μ` whenever `0 ≤ P` and
`μ • 1 ≤ R`. -/
theorem strongConvexOn_stateActionVal (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (z : H₁) :
    StrongConvexOn Set.univ μ (fun u ↦ stateActionVal A B R P u z) := by
  rw [strongConvexOn_iff_convex]
  have hc1 := convexOn_quadForm_comp_add (sub_nonneg.mpr hR) (ContinuousLinearMap.id ℝ U) 0
  have hc2 := convexOn_quadForm_comp_add hP B (A z)
  have hsum : (fun u : U ↦ stateActionVal A B R P u z - μ / 2 * ‖u‖ ^ 2) =
      (fun u : U ↦ (1 / 2 : ℝ) * ⟪ContinuousLinearMap.id ℝ U u + 0,
        (R - μ • (1 : U →L[ℝ] U)) (ContinuousLinearMap.id ℝ U u + 0)⟫_ℝ) +
      (fun u : U ↦ (1 / 2 : ℝ) * ⟪B u + A z, P (B u + A z)⟫_ℝ) := by
    ext u
    simp only [Pi.add_apply, ContinuousLinearMap.id_apply, add_zero, sub_apply, inner_sub_right,
      smul_apply, one_apply_eq_self, inner_smul_right, real_inner_self_eq_norm_sq,
      add_comm (B u) (A z), stateActionVal]
    ring
  rw [hsum]; exact hc1.add hc2

end StateActionValDef

section RiccatiOperators

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma isSelfAdjoint_of_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : 0 ≤ T) : IsSelfAdjoint T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint

private lemma isSelfAdjoint_of_pos_smul_one_le {R : U →L[ℝ] U} {μ : ℝ} (hμ : 0 ≤ μ)
    (hR : μ • (1 : U →L[ℝ] U) ≤ R) : IsSelfAdjoint R :=
  isSelfAdjoint_of_nonneg (nonneg_of_pos_smul_one_le hμ hR)

/-- The LQR control Hessian $R + B^* P B$ on `U`. -/
def controlHessian (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁) : U →L[ℝ] U :=
  R + B.adjoint ∘L P ∘L B

/-- Definitional unfolding of `KoopmanLQR.controlHessian`. -/
theorem controlHessian_def (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁) :
    controlHessian B R P = R + B.adjoint ∘L P ∘L B := by rfl

/-- Evaluation of `KoopmanLQR.controlHessian`. -/
@[simp, grind =]
theorem controlHessian_apply (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁) (u : U) :
    controlHessian B R P u = R u + B.adjoint (P (B u)) := by rfl

/-- Symmetry of `controlHessian B R P` when `R` and `P` are self-adjoint. -/
theorem isSelfAdjoint_controlHessian (B : U →L[ℝ] H₁) {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁}
    (hR : IsSelfAdjoint R) (hP : IsSelfAdjoint P) : IsSelfAdjoint (controlHessian B R P) := by
  rw [controlHessian_def]; exact hR.add (hP.adjoint_conj B)

/-- Lower Loewner bound `μ • 1 ≤ controlHessian B R P` when `0 ≤ P` and `μ • 1 ≤ R`. -/
theorem smul_one_le_controlHessian (B : U →L[ℝ] H₁) {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁}
    {μ : ℝ} (hP : 0 ≤ P) (hR : μ • (1 : U →L[ℝ] U) ≤ R) :
    μ • (1 : U →L[ℝ] U) ≤ controlHessian B R P := by
  rw [controlHessian_def]
  exact hR.trans (le_add_of_nonneg_right (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hP).adjoint_conj B)))

/-- Strict positivity and invertibility of `controlHessian B R P` when `0 ≤ P`, `0 < μ`, and
`μ • 1 ≤ R`. -/
theorem isUnit_controlHessian (B : U →L[ℝ] H₁) {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁}
    {μ : ℝ} (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) :
    IsUnit (controlHessian B R P) :=
  (ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
    (isSelfAdjoint_controlHessian B (isSelfAdjoint_of_pos_smul_one_le hμ.le hR)
      (isSelfAdjoint_of_nonneg hP))
    hμ (smul_one_le_controlHessian B hP hR)).isUnit

/-- The LQR Riccati feedback gain $K = -(R + B^* P B)^{-1} B^* P A$. -/
def riccatiGain (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁) :
    H₁ →L[ℝ] U :=
  -(Ring.inverse (controlHessian B R P) ∘L B.adjoint ∘L P ∘L A)

/-- Definitional unfolding of `KoopmanLQR.riccatiGain`. -/
theorem riccatiGain_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁) :
    riccatiGain A B R P = -(Ring.inverse (controlHessian B R P) ∘L B.adjoint ∘L P ∘L A) := by rfl

/-- Evaluation of `KoopmanLQR.riccatiGain`. -/
@[simp, grind =]
theorem riccatiGain_apply (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁)
    (z : H₁) :
    riccatiGain A B R P z = -(Ring.inverse (controlHessian B R P) (B.adjoint (P (A z)))) := by rfl

/-- First-order optimality relation `(R + B^* P B) K + B^* P A = 0` when `R + B^* P B` is a unit.
-/
theorem controlHessian_comp_riccatiGain_add (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} (hH : IsUnit (controlHessian B R P)) :
    controlHessian B R P ∘L riccatiGain A B R P + B.adjoint ∘L P ∘L A = 0 := by
  ext z
  simp only [add_apply, ContinuousLinearMap.comp_apply, riccatiGain_apply, map_neg,
    ContinuousLinearMap.apply_ringInverse_apply hH, neg_add_cancel, zero_apply]

/-- Pointwise first-order optimality relation `controlHessian B R P (K z) + B^* P A z = 0`. -/
theorem controlHessian_apply_riccatiGain_add (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} (hH : IsUnit (controlHessian B R P)) (z : H₁) :
    controlHessian B R P (riccatiGain A B R P z) + B.adjoint (P (A z)) = 0 := by
  simpa using DFunLike.congr_fun (controlHessian_comp_riccatiGain_add A B hH) z

/-- The discrete-time algebraic Riccati operator
`Q + A^* P A - A^* P B (R + B^* P B)⁻¹ B^* P A`. -/
def riccatiOp (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) : H₁ →L[ℝ] H₁ :=
  Q + A.adjoint ∘L P ∘L A -
    A.adjoint ∘L P ∘L B ∘L Ring.inverse (controlHessian B R P) ∘L B.adjoint ∘L P ∘L A

/-- Definitional unfolding of `KoopmanLQR.riccatiOp`. -/
theorem riccatiOp_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) :
    riccatiOp A B Q R P =
      Q + A.adjoint ∘L P ∘L A -
        A.adjoint ∘L P ∘L B ∘L Ring.inverse (controlHessian B R P) ∘L B.adjoint ∘L P ∘L A := by rfl

/-- Evaluation of `KoopmanLQR.riccatiOp`. -/
@[simp, grind =]
theorem riccatiOp_apply (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) (z : H₁) :
    riccatiOp A B Q R P z =
      Q z + A.adjoint (P (A z)) -
        A.adjoint (P (B (Ring.inverse (controlHessian B R P) (B.adjoint (P (A z)))))) := by rfl

/-- Stabilized Joseph identity: whenever `R + B^* P B` is invertible,
`riccatiOp A B Q R P = Q + K^* R K + (A + B K)^* P (A + B K)`. -/
theorem riccatiOp_eq_joseph (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁) (hH : IsUnit (controlHessian B R P)) :
    let K := riccatiGain A B R P
    let L := A + B ∘L K
    riccatiOp A B Q R P = Q + K.adjoint ∘L R ∘L K + L.adjoint ∘L P ∘L L := by
  intro K L
  have hric : riccatiOp A B Q R P = Q + A.adjoint ∘L P ∘L A + A.adjoint ∘L P ∘L B ∘L K := by
    rw [riccatiOp_def, sub_eq_add_neg]; congr 1; ext z; simp [K]
  have hLadj : L.adjoint = A.adjoint + K.adjoint ∘L B.adjoint := by
    simp [L, map_add, ContinuousLinearMap.adjoint_comp]
  have hzero : K.adjoint ∘L (controlHessian B R P ∘L K + B.adjoint ∘L P ∘L A) = 0 := by
    rw [controlHessian_comp_riccatiGain_add A B hH, ContinuousLinearMap.comp_zero]
  rw [hric]
  calc Q + A.adjoint ∘L P ∘L A + A.adjoint ∘L P ∘L B ∘L K
      = Q + A.adjoint ∘L P ∘L A + A.adjoint ∘L P ∘L B ∘L K +
          K.adjoint ∘L (controlHessian B R P ∘L K + B.adjoint ∘L P ∘L A) := by rw [hzero, add_zero]
    _ = Q + K.adjoint ∘L R ∘L K +
          (A.adjoint + K.adjoint ∘L B.adjoint) ∘L P ∘L (A + B ∘L K) := by
          simp only [controlHessian_def, ContinuousLinearMap.add_comp,
            ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc]; abel
    _ = Q + K.adjoint ∘L R ∘L K + L.adjoint ∘L P ∘L L := by rw [hLadj]

/-- Woodbury / Searle identity connecting the two algebraic forms of the Riccati operator:
for `0 ≤ P` and `μ • 1 ≤ R` (`0 < μ`), `1 + (B R⁻¹ B^*) P` is invertible and
`riccatiOp A B Q R P = Q + A^* P (1 + B R⁻¹ B^* P)⁻¹ A`. -/
theorem riccatiOp_eq_woodbury (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) :
    IsUnit (1 + (B ∘L Ring.inverse R ∘L B.adjoint) ∘L P) ∧
      riccatiOp A B Q R P =
        Q + A.adjoint ∘L P ∘L
          Ring.inverse (1 + (B ∘L Ring.inverse R ∘L B.adjoint) ∘L P) ∘L A := by
  have hR_sp : _root_.IsStrictlyPositive R :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
      (isSelfAdjoint_of_pos_smul_one_le hμ.le hR) hμ hR
  have hR_inv_nonneg : 0 ≤ Ring.inverse R := by
    rw [← ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hR_sp]
    have hpos := ContinuousLinearMap.isPositive_adjoint_comp_self (ContinuousLinearMap.invSqrt R)
    rw [ContinuousLinearMap.adjoint_invSqrt] at hpos
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos
  have hN_nonneg : 0 ≤ B ∘L Ring.inverse R ∘L B.adjoint :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hR_inv_nonneg).conj_adjoint B)
  have h1NP := ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hN_nonneg hP
  refine ⟨h1NP, ?_⟩
  set H := controlHessian B R P
  have hH : IsUnit H := isUnit_controlHessian B hP hμ hR
  have hres_comp : Ring.inverse H ∘L B.adjoint ∘L P ∘L B ∘L Ring.inverse R =
      Ring.inverse R - Ring.inverse H := by
    have hdiff : B.adjoint ∘L P ∘L B = H - R := by
      simp only [H, controlHessian_def, add_sub_cancel_left]
    have hres : Ring.inverse H * (B.adjoint ∘L P ∘L B) * Ring.inverse R =
        Ring.inverse R - Ring.inverse H := by
      rw [hdiff, mul_sub, sub_mul, Ring.inverse_mul_cancel H hH, one_mul,
        mul_assoc (Ring.inverse H) R (Ring.inverse R), Ring.mul_inverse_cancel R hR_sp.isUnit,
        mul_one]
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hres
  have hprod : (P - P ∘L B ∘L Ring.inverse H ∘L B.adjoint ∘L P) *
      (1 + (B ∘L Ring.inverse R ∘L B.adjoint) ∘L P) = P := by
    rw [mul_add, mul_one, sub_mul]
    have h4 : P ∘L B ∘L Ring.inverse H ∘L B.adjoint ∘L P *
        ((B ∘L Ring.inverse R ∘L B.adjoint) ∘L P) =
        P ∘L B ∘L (Ring.inverse R - Ring.inverse H) ∘L B.adjoint ∘L P := by
      rw [← hres_comp]; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    rw [h4]; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc]; abel
  have hmid : P - P ∘L B ∘L Ring.inverse H ∘L B.adjoint ∘L P =
      P ∘L Ring.inverse (1 + (B ∘L Ring.inverse R ∘L B.adjoint) ∘L P) := by
    calc P - P ∘L B ∘L Ring.inverse H ∘L B.adjoint ∘L P
        = ((P - P ∘L B ∘L Ring.inverse H ∘L B.adjoint ∘L P) *
            (1 + (B ∘L Ring.inverse R ∘L B.adjoint) ∘L P)) *
            Ring.inverse (1 + (B ∘L Ring.inverse R ∘L B.adjoint) ∘L P) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ h1NP, mul_one]
      _ = P ∘L Ring.inverse (1 + (B ∘L Ring.inverse R ∘L B.adjoint) ∘L P) := by
          rw [hprod, ContinuousLinearMap.mul_def]
  have hcomp : A.adjoint ∘L (P - P ∘L B ∘L Ring.inverse H ∘L B.adjoint ∘L P) ∘L A =
      A.adjoint ∘L P ∘L Ring.inverse (1 + (B ∘L Ring.inverse R ∘L B.adjoint) ∘L P) ∘L A := by
    rw [hmid]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [riccatiOp_def, ← hcomp]
  simp only [H, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_assoc]
  abel

/-- Exact Fréchet derivative of `u ↦ stateActionVal A B R P u z` with respect to `u`. -/
theorem hasFDerivAt_stateActionVal (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} (hR : IsSelfAdjoint R) (hP : IsSelfAdjoint P)
    (u : U) (z : H₁) :
    HasFDerivAt (fun v ↦ stateActionVal A B R P v z)
      (innerSL ℝ (B.adjoint (P (A z)) + controlHessian B R P u)) u := by
  have h1_base := ((hasFDerivAt_id u).inner ℝ R.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have h1 : HasFDerivAt (fun v ↦ (1 / 2 : ℝ) * ⟪v, R v⟫_ℝ) (innerSL ℝ (R u)) u := by
    refine h1_base.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      smul_eq_mul, id_eq]
    have hsym : ⟪u, R v⟫_ℝ = ⟪R u, v⟫_ℝ := (hR.isSymmetric u v).symm
    have hcomm : ⟪v, R u⟫_ℝ = ⟪R u, v⟫_ℝ := real_inner_comm _ _
    linarith
  have haff : HasFDerivAt (fun v ↦ A z + B v) B u := B.hasFDerivAt.const_add (A z)
  have hPaff : HasFDerivAt (fun v ↦ P (A z + B v)) (P.comp B) u := P.hasFDerivAt.comp u haff
  have h2 : HasFDerivAt (fun v ↦ (1 / 2 : ℝ) * ⟪A z + B v, P (A z + B v)⟫_ℝ)
      (innerSL ℝ (B.adjoint (P (A z + B u)))) u := by
    refine ((haff.inner ℝ hPaff).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, innerSL_apply_apply, smul_eq_mul]
    have hsym : ⟪A z + B u, P (B v)⟫_ℝ = ⟪B.adjoint (P (A z + B u)), v⟫_ℝ :=
      (hP.isSymmetric (A z + B u) (B v)).symm.trans <| by
        rw [ContinuousLinearMap.coe_coe, real_inner_comm,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    have hcomm : ⟪B v, P (A z + B u)⟫_ℝ = ⟪B.adjoint (P (A z + B u)), v⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left B v (P (A z + B u)), real_inner_comm]
    linarith
  have hgrad : innerSL ℝ (R u) + innerSL ℝ (B.adjoint (P (A z + B u))) =
      innerSL ℝ (B.adjoint (P (A z)) + controlHessian B R P u) := by
    rw [← map_add (innerSL ℝ)]; congr 1; simp only [map_add, controlHessian_apply]; abel
  exact hgrad ▸ h1.fun_add h2

/-- Global minimization characterization of the state-action value function:
for `0 ≤ P`, `0 < μ`, `μ • 1 ≤ R`, `u` minimizes `stateActionVal A B R P · z` on `U` if and only
if `u = riccatiGain A B R P z`. -/
theorem isMinOn_stateActionVal_iff (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (u : U) (z : H₁) :
    IsMinOn (fun v ↦ stateActionVal A B R P v z) Set.univ u ↔ u = riccatiGain A B R P z := by
  set u₀ := riccatiGain A B R P z
  have hR_sa := isSelfAdjoint_of_pos_smul_one_le hμ.le hR
  have hP_sa := isSelfAdjoint_of_nonneg hP
  have hH : IsUnit (controlHessian B R P) := isUnit_controlHessian B hP hμ hR
  have hsc := strongConvexOn_stateActionVal A B hP hR z
  have hgrad0 : B.adjoint (P (A z)) + controlHessian B R P u₀ = 0 := by
    rw [add_comm]; exact controlHessian_apply_riccatiGain_add A B hH z
  have hd0 : HasFDerivAt (fun v ↦ stateActionVal A B R P v z) (0 : U →L[ℝ] ℝ) u₀ := by
    simpa only [hgrad0, map_zero] using hasFDerivAt_stateActionVal A B hR_sa hP_sa u₀ z
  have hquad (v : U) :
      stateActionVal A B R P u₀ z + μ / 2 * ‖v - u₀‖ ^ 2 ≤ stateActionVal A B R P v z := by
    simpa only [zero_apply, add_zero] using
      hsc.add_add_le_of_hasFDerivWithinAt (Set.mem_univ u₀) (Set.mem_univ v)
        hd0.hasFDerivWithinAt
  have hmin0 : IsMinOn (fun v ↦ stateActionVal A B R P v z) Set.univ u₀ := fun v _ ↦
    le_trans (le_add_of_nonneg_right (by positivity)) (hquad v)
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hmin0⟩
  have hle : stateActionVal A B R P u z ≤ stateActionVal A B R P u₀ z := hu (Set.mem_univ u₀)
  have hsq : μ / 2 * ‖u - u₀‖ ^ 2 ≤ 0 := by linarith [hquad u]
  have hsq0 : ‖u - u₀‖ ^ 2 ≤ 0 := by
    by_contra! hpos
    nlinarith [half_pos hμ]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

end RiccatiOperators

/-! ### Riccati Gain Perturbation and Closed-Loop Stability Preservation -/

section GammaConstDef

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The composite operator-norm constant
$\Gamma = 1 + \max\{\|A\|, \|B\|, \|P\|, \|K\|\}$. -/
def gammaConst (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (P : H₁ →L[ℝ] H₁) (K : H₁ →L[ℝ] U) : ℝ :=
  1 + max (max ‖A‖ ‖B‖) (max ‖P‖ ‖K‖)

/-- Definitional unfolding of `KoopmanLQR.gammaConst`. -/
theorem gammaConst_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (P : H₁ →L[ℝ] H₁)
    (K : H₁ →L[ℝ] U) :
    gammaConst A B P K = 1 + max (max ‖A‖ ‖B‖) (max ‖P‖ ‖K‖) := by rfl

/-- Lower bound `1 ≤ gammaConst A B P K`. -/
theorem one_le_gammaConst (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (P : H₁ →L[ℝ] H₁)
    (K : H₁ →L[ℝ] U) : 1 ≤ gammaConst A B P K := by
  rw [gammaConst_def]
  have h0 : 0 ≤ max (max ‖A‖ ‖B‖) (max ‖P‖ ‖K‖) := by positivity
  linarith

end GammaConstDef

section RiccatiGainPerturbation

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma norm_adjoint_comp_comp_sub_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W]
    (X₁ X₂ : U →L[ℝ] H₁) (Y₁ Y₂ : H₁ →L[ℝ] H₁) (Z₁ Z₂ : W →L[ℝ] H₁)
    {ε Λ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hX : ‖X₁ - X₂‖ ≤ ε) (hY : ‖Y₁ - Y₂‖ ≤ ε) (hZ : ‖Z₁ - Z₂‖ ≤ ε)
    (hXΛ : ‖X₁‖ ≤ Λ) (hYΛ : ‖Y₁‖ ≤ Λ) (hZΛ : ‖Z₁‖ ≤ Λ) :
    ‖X₁.adjoint ∘L Y₁ ∘L Z₁ - X₂.adjoint ∘L Y₂ ∘L Z₂‖ ≤ 3 * ε * (1 + Λ) ^ 2 := by
  set dX := X₁ - X₂
  set dY := Y₁ - Y₂
  set dZ := Z₁ - Z₂
  have hdX_adj : ‖dX.adjoint‖ ≤ ε := by
    rwa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint dX]
  have hXadj : ‖X₁.adjoint‖ ≤ Λ := by
    rwa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint X₁]
  have hsplit : X₁.adjoint ∘L Y₁ ∘L Z₁ - X₂.adjoint ∘L Y₂ ∘L Z₂ =
      dX.adjoint ∘L Y₁ ∘L Z₁ + X₁.adjoint ∘L dY ∘L Z₁ + X₁.adjoint ∘L Y₁ ∘L dZ -
        dX.adjoint ∘L dY ∘L Z₁ - dX.adjoint ∘L Y₁ ∘L dZ - X₁.adjoint ∘L dY ∘L dZ +
        dX.adjoint ∘L dY ∘L dZ := by
    have hX2 : X₂.adjoint = X₁.adjoint - dX.adjoint := by rw [← map_sub]; congr 1; simp [dX]
    have hY2 : Y₂ = Y₁ - dY := by simp [dY]
    have hZ2 : Z₂ = Z₁ - dZ := by simp [dZ]
    rw [hX2, hY2, hZ2]
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
  have h3 {a : H₁ →L[ℝ] U} {b : H₁ →L[ℝ] H₁} {c : W →L[ℝ] H₁} {na nb nc : ℝ}
      (ha : ‖a‖ ≤ na) (hb : ‖b‖ ≤ nb) (hc : ‖c‖ ≤ nc) : ‖a ∘L b ∘L c‖ ≤ na * nb * nc := by
    have hna : 0 ≤ na := (norm_nonneg a).trans ha
    have hnb : 0 ≤ nb := (norm_nonneg b).trans hb
    calc ‖a ∘L b ∘L c‖ ≤ ‖a‖ * ‖b ∘L c‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖a‖ * (‖b‖ * ‖c‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ na * (nb * nc) := by gcongr
      _ = na * nb * nc := by ring
  have hΛ0 : 0 ≤ Λ := (norm_nonneg X₁).trans hXΛ
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith
  rw [hsplit]
  have ht1 := h3 hdX_adj hYΛ hZΛ; have ht2 := h3 hXadj hY hZΛ; have ht3 := h3 hXadj hYΛ hZ
  have ht4 := h3 hdX_adj hY hZΛ; have ht5 := h3 hdX_adj hYΛ hZ; have ht6 := h3 hXadj hY hZ
  have ht7 := h3 hdX_adj hY hZ
  have htri : ‖dX.adjoint ∘L Y₁ ∘L Z₁ + X₁.adjoint ∘L dY ∘L Z₁ + X₁.adjoint ∘L Y₁ ∘L dZ -
      dX.adjoint ∘L dY ∘L Z₁ - dX.adjoint ∘L Y₁ ∘L dZ - X₁.adjoint ∘L dY ∘L dZ +
      dX.adjoint ∘L dY ∘L dZ‖ ≤ 3 * ε * Λ ^ 2 + 3 * ε ^ 2 * Λ + ε ^ 3 := by
    grw [norm_add_le, norm_sub_le, norm_sub_le, norm_sub_le, norm_add_le, norm_add_le]; linarith
  calc _ ≤ 3 * ε * Λ ^ 2 + 3 * ε ^ 2 * Λ + ε ^ 3 := htri
    _ ≤ 3 * ε * Λ ^ 2 + 3 * ε * Λ + ε := by nlinarith
    _ ≤ 3 * ε * (1 + Λ) ^ 2 := by nlinarith [mul_nonneg hε0 (sq_nonneg Λ), mul_nonneg hε0 hΛ0]

private lemma norm_riccatiGain_sub_le_aux (A₁ A₂ : H₁ →L[ℝ] H₁) (B₁ B₂ : U →L[ℝ] H₁)
    (R : U →L[ℝ] U) (P₁ P₂ : H₁ →L[ℝ] H₁) (K₁ K₂ : H₁ →L[ℝ] U) {μ ε : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hK₁ : ∀ z, IsMinOn (fun u ↦ stateActionVal A₁ B₁ R P₁ u z) Set.univ (K₁ z))
    (hK₂ : ∀ z, IsMinOn (fun u ↦ stateActionVal A₂ B₂ R P₂ u z) Set.univ (K₂ z))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hA : ‖A₁ - A₂‖ ≤ ε) (hB : ‖B₁ - B₂‖ ≤ ε) (hP : ‖P₁ - P₂‖ ≤ ε) :
    ‖K₁ - K₂‖ ≤ 3 * ε * (gammaConst A₁ B₁ P₁ K₁) ^ 3 / μ := by
  set Λ := max (max ‖A₁‖ ‖B₁‖) (max ‖P₁‖ ‖K₁‖)
  set Γ := gammaConst A₁ B₁ P₁ K₁
  have hΓ_eq : Γ = 1 + Λ := by rfl
  have hAΛ : ‖A₁‖ ≤ Λ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBΛ : ‖B₁‖ ≤ Λ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hPΛ : ‖P₁‖ ≤ Λ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKΛ : ‖K₁‖ ≤ Λ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hBPB : ‖B₁.adjoint ∘L P₁ ∘L B₁ - B₂.adjoint ∘L P₂ ∘L B₂‖ ≤ 3 * ε * Γ ^ 2 := by
    simpa only [← hΓ_eq] using
      norm_adjoint_comp_comp_sub_le B₁ B₂ P₁ P₂ B₁ B₂ hε0 hε1 hB hP hB hBΛ hPΛ hBΛ
  have hBPA : ‖B₁.adjoint ∘L P₁ ∘L A₁ - B₂.adjoint ∘L P₂ ∘L A₂‖ ≤ 3 * ε * Γ ^ 2 := by
    simpa only [← hΓ_eq] using
      norm_adjoint_comp_comp_sub_le B₁ B₂ P₁ P₂ A₁ A₂ hε0 hε1 hB hP hA hBΛ hPΛ hAΛ
  have hR_sa := isSelfAdjoint_of_pos_smul_one_le hμ.le hR
  have hP₁_sa := isSelfAdjoint_of_nonneg hP₁; have hP₂_sa := isSelfAdjoint_of_nonneg hP₂
  have hΓ0 : 0 ≤ Γ := zero_le_one.trans (one_le_gammaConst A₁ B₁ P₁ K₁)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hd₁ := hasFDerivAt_stateActionVal A₁ B₁ hR_sa hP₁_sa (K₁ z) z
  have hf1_zero : B₁.adjoint (P₁ (A₁ z)) + controlHessian B₁ R P₁ (K₁ z) = 0 := by
    have h0 := ((hK₁ z).isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hd₁
    rw [← (innerSL ℝ).map_zero] at h0; exact innerSL_inj.mp h0
  have hd₂ := hasFDerivAt_stateActionVal A₂ B₂ hR_sa hP₂_sa (K₁ z) z
  have hgrad_bound :
      ‖innerSL ℝ (B₂.adjoint (P₂ (A₂ z)) + controlHessian B₂ R P₂ (K₁ z))‖ ≤
        3 * ε * Γ ^ 3 * ‖z‖ := by
    rw [innerSL_apply_norm]
    have heq : B₂.adjoint (P₂ (A₂ z)) + controlHessian B₂ R P₂ (K₁ z) =
        -((B₁.adjoint ∘L P₁ ∘L A₁ - B₂.adjoint ∘L P₂ ∘L A₂) z +
          (B₁.adjoint ∘L P₁ ∘L B₁ - B₂.adjoint ∘L P₂ ∘L B₂) (K₁ z)) := by
      have h0 : B₁.adjoint (P₁ (A₁ z)) + controlHessian B₁ R P₁ (K₁ z) -
          (B₂.adjoint (P₂ (A₂ z)) + controlHessian B₂ R P₂ (K₁ z)) =
          (B₁.adjoint ∘L P₁ ∘L A₁ - B₂.adjoint ∘L P₂ ∘L A₂) z +
            (B₁.adjoint ∘L P₁ ∘L B₁ - B₂.adjoint ∘L P₂ ∘L B₂) (K₁ z) := by
        simp only [controlHessian_apply, sub_apply, ContinuousLinearMap.comp_apply]; abel
      rw [← h0, hf1_zero, zero_sub, neg_neg]
    rw [heq, norm_neg]
    calc ‖(B₁.adjoint ∘L P₁ ∘L A₁ - B₂.adjoint ∘L P₂ ∘L A₂) z +
            (B₁.adjoint ∘L P₁ ∘L B₁ - B₂.adjoint ∘L P₂ ∘L B₂) (K₁ z)‖
        ≤ ‖(B₁.adjoint ∘L P₁ ∘L A₁ - B₂.adjoint ∘L P₂ ∘L A₂) z‖ +
            ‖(B₁.adjoint ∘L P₁ ∘L B₁ - B₂.adjoint ∘L P₂ ∘L B₂) (K₁ z)‖ := norm_add_le _ _
      _ ≤ (3 * ε * Γ ^ 2) * ‖z‖ + (3 * ε * Γ ^ 2) * (Λ * ‖z‖) := by
          gcongr
          · exact (B₁.adjoint ∘L P₁ ∘L A₁ - B₂.adjoint ∘L P₂ ∘L A₂).le_of_opNorm_le hBPA z
          · exact ((B₁.adjoint ∘L P₁ ∘L B₁ - B₂.adjoint ∘L P₂ ∘L B₂).le_of_opNorm_le hBPB
              (K₁ z)).trans (mul_le_mul_of_nonneg_left (K₁.le_of_opNorm_le hKΛ z) (by positivity))
      _ = 3 * ε * Γ ^ 3 * ‖z‖ := by rw [hΓ_eq]; ring
  have hstep := norm_sub_le_div_of_strongConvexOn (strongConvexOn_stateActionVal A₂ B₂ hP₂ hR z)
    hμ (hK₂ z) (hasFDerivAt_stateActionVal A₂ B₂ hR_sa hP₂_sa (K₂ z) z).differentiableAt hd₂
    hgrad_bound
  rw [sub_apply, norm_sub_rev]; exact hstep.trans_eq (by ring)

/-- **Riccati gain perturbation bound:**
if `0 ≤ P₁`, `0 ≤ P₂`, `0 < μ`, `μ • 1 ≤ R`, `K₁`, `K₂` minimize `stateActionVal` pointwise,
and `‖A₁ - A₂‖, ‖B₁ - B₂‖, ‖P₁ - P₂‖ ≤ ε` with `0 ≤ ε < 1`, then
`‖K₁ - K₂‖ ≤ 3 * ε * (gammaConst A₁ B₁ P₁ K₁) ^ 3 / μ`. -/
theorem norm_riccatiGain_sub_le_of_isMinOn (A₁ A₂ : H₁ →L[ℝ] H₁) (B₁ B₂ : U →L[ℝ] H₁)
    (R : U →L[ℝ] U) (P₁ P₂ : H₁ →L[ℝ] H₁) (K₁ K₂ : H₁ →L[ℝ] U) {μ ε : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hK₁ : ∀ z, IsMinOn (fun u ↦ stateActionVal A₁ B₁ R P₁ u z) Set.univ (K₁ z))
    (hK₂ : ∀ z, IsMinOn (fun u ↦ stateActionVal A₂ B₂ R P₂ u z) Set.univ (K₂ z))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hA : ‖A₁ - A₂‖ ≤ ε) (hB : ‖B₁ - B₂‖ ≤ ε) (hP : ‖P₁ - P₂‖ ≤ ε) :
    ‖K₁ - K₂‖ ≤ 3 * ε * (gammaConst A₁ B₁ P₁ K₁) ^ 3 / μ :=
  norm_riccatiGain_sub_le_aux A₁ A₂ B₁ B₂ R P₁ P₂ K₁ K₂ hP₁ hP₂ hμ hR hK₁ hK₂ hε0 hε1.le
    hA hB hP

/-- Explicit-gain form of `norm_riccatiGain_sub_le_of_isMinOn` for `riccatiGain`. -/
theorem norm_riccatiGain_sub_le (A₁ A₂ : H₁ →L[ℝ] H₁) (B₁ B₂ : U →L[ℝ] H₁)
    (R : U →L[ℝ] U) (P₁ P₂ : H₁ →L[ℝ] H₁) {μ ε : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hA : ‖A₁ - A₂‖ ≤ ε) (hB : ‖B₁ - B₂‖ ≤ ε) (hP : ‖P₁ - P₂‖ ≤ ε) :
    ‖riccatiGain A₁ B₁ R P₁ - riccatiGain A₂ B₂ R P₂‖ ≤
      3 * ε * (gammaConst A₁ B₁ P₁ (riccatiGain A₁ B₁ R P₁)) ^ 3 / μ :=
  norm_riccatiGain_sub_le_of_isMinOn A₁ A₂ B₁ B₂ R P₁ P₂
    (riccatiGain A₁ B₁ R P₁) (riccatiGain A₂ B₂ R P₂) hP₁ hP₂ hμ hR
    (fun z ↦ (isMinOn_stateActionVal_iff A₁ B₁ hP₁ hμ hR _ z).mpr rfl)
    (fun z ↦ (isMinOn_stateActionVal_iff A₂ B₂ hP₂ hμ hR _ z).mpr rfl)
    hε0 hε1 hA hB hP

/-- **Gain error transfer (Appendix G Proposition, Part 1):** if `0 ≤ ε ≤ g < 1`,
`‖A - Ã‖ ≤ ε`, `‖B - B̃‖ ≤ ε`, `‖P - P̃‖ ≤ g`, and `1 ≤ R`, then
`‖K̃ - K‖ ≤ 3 * (gammaConst A B P K) ^ 3 * g`. -/
theorem norm_riccatiGain_sub_le_of_le_riccatiError (A Atilde : H₁ →L[ℝ] H₁)
    (B Btilde : U →L[ℝ] H₁) (R : U →L[ℝ] U) (P Ptilde : H₁ →L[ℝ] H₁) {ε g : ℝ}
    (hP : 0 ≤ P) (hPtilde : 0 ≤ Ptilde) (hR : (1 : U →L[ℝ] U) ≤ R)
    (hε0 : 0 ≤ ε) (hεg : ε ≤ g) (hg1 : g < 1)
    (hA : ‖A - Atilde‖ ≤ ε) (hB : ‖B - Btilde‖ ≤ ε) (hP_err : ‖P - Ptilde‖ ≤ g) :
    ‖riccatiGain Atilde Btilde R Ptilde - riccatiGain A B R P‖ ≤
      3 * (gammaConst A B P (riccatiGain A B R P)) ^ 3 * g := by
  have hR' : (1 : ℝ) • (1 : U →L[ℝ] U) ≤ R := by simpa only [one_smul] using hR
  have hle := norm_riccatiGain_sub_le A Atilde B Btilde R P Ptilde hP hPtilde zero_lt_one hR'
    (hε0.trans hεg) hg1 (hA.trans hεg) (hB.trans hεg) hP_err
  rw [norm_sub_rev]
  exact hle.trans_eq (by ring)

/-- **Closed-loop stability transfer (Appendix G Proposition, Part 2, repaired):**
under `0 ≤ ε ≤ g < 1`, `1 ≤ R`, `0 < ρ < 1`, bounded powers `‖L ^ k‖ / ρ ^ k` for
`L = A + B ∘L K`, and `3 * ‖B‖ * (gammaConst A B P K) ^ 3 * g ≤ (1 - ρ) / (2 * L.stabilityConst ρ)`,
the Nyström gain `K̃` stabilizes `(A, B)` with
`(A + B ∘L K̃).stabilityConst ((1 + ρ) / 2) ≤ L.stabilityConst ρ`,
`gelfandRadius (A + B ∘L K̃) ≤ (1 + ρ) / 2`, and explicit geometric power bounds. -/
theorem stabilityConst_closedLoop_le (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (R : U →L[ℝ] U) (P Ptilde : H₁ →L[ℝ] H₁) {ρ ε g : ℝ}
    (hP : 0 ≤ P) (hPtilde : 0 ≤ Ptilde) (hR : (1 : U →L[ℝ] U) ≤ R)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖(A + B ∘L riccatiGain A B R P) ^ k‖ / ρ ^ k))
    (hε0 : 0 ≤ ε) (hεg : ε ≤ g) (hg1 : g < 1)
    (hA : ‖A - Atilde‖ ≤ ε) (hB : ‖B - Btilde‖ ≤ ε) (hP_err : ‖P - Ptilde‖ ≤ g)
    (hg_thresh : 3 * ‖B‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 3 * g ≤
      (1 - ρ) / (2 * (A + B ∘L riccatiGain A B R P).stabilityConst ρ)) :
    let K := riccatiGain A B R P
    let Ktilde := riccatiGain Atilde Btilde R Ptilde
    let L := A + B ∘L K
    let Ltilde := A + B ∘L Ktilde
    Ltilde.stabilityConst ((1 + ρ) / 2) ≤ L.stabilityConst ρ ∧
      gelfandRadius Ltilde ≤ (1 + ρ) / 2 ∧
      ∀ k : ℕ, ‖Ltilde ^ k‖ ≤ L.stabilityConst ρ * ((1 + ρ) / 2) ^ k := by
  intro K Ktilde L Ltilde
  have hK_err := norm_riccatiGain_sub_le_of_le_riccatiError A Atilde B Btilde R P Ptilde hP hPtilde
    hR hε0 hεg hg1 hA hB hP_err
  have hΔ_eq : Ltilde = L + B ∘L (Ktilde - K) := by
    simp only [Ltilde, L, ContinuousLinearMap.comp_sub]; abel
  have hΔ_norm : ‖B ∘L (Ktilde - K)‖ ≤ (1 - ρ) / (2 * L.stabilityConst ρ) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      ((mul_le_mul_of_nonneg_left hK_err (norm_nonneg B)).trans_eq (by ring)).trans hg_thresh
  obtain ⟨hstab, hrad⟩ := ContinuousLinearMap.stabilityConst_add_midpoint_le
    L (B ∘L (Ktilde - K)) hρ0 hρ1 hBdd hΔ_norm
  have hτ0 : 0 ≤ L.stabilityConst ρ := ContinuousLinearMap.stabilityConst_nonneg L hρ0.le
  have hmid : L.stabilityConst ρ * ‖B ∘L (Ktilde - K)‖ + ρ ≤ (1 + ρ) / 2 := by
    rcases eq_or_lt_of_le hτ0 with h0 | hpos
    · rw [← h0, zero_mul, zero_add]; linarith
    · have hmul : L.stabilityConst ρ * ‖B ∘L (Ktilde - K)‖ ≤ (1 - ρ) / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hΔ_norm hpos.le
        have h2 : L.stabilityConst ρ * ((1 - ρ) / (2 * L.stabilityConst ρ)) = (1 - ρ) / 2 := by
          field_simp [hpos.ne']
        exact h1.trans_eq h2
      linarith
  have hpow (k : ℕ) : ‖Ltilde ^ k‖ ≤ L.stabilityConst ρ * ((1 + ρ) / 2) ^ k := by
    rw [hΔ_eq]
    exact (ContinuousLinearMap.norm_pow_add_le_stabilityConst L (B ∘L (Ktilde - K))
      hρ0 hBdd k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmid k) hτ0)
  rw [← hΔ_eq] at hstab hrad
  exact ⟨hstab, hrad, hpow⟩

end RiccatiGainPerturbation

end Papers.arxiv_2403_02811.KoopmanLQR
