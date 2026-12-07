module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Caldarelli, Antoine Chatalic, Adrià
   Colomé, Cesare Molinari, Carlos Ocampo-Martinez, Carme Torras, Lorenzo Rosasco, "Linear
   quadratic control of nonlinear systems with Koopman operator learning and the Nyström
   method", arXiv:2403.02811, https://arxiv.org/abs/2403.02811v4, DOI:
   https://doi.org/10.1016/j.automatica.2025.112302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.HilbertStein
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2403_02811.InfiniteDimLqr

import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Perturbation Bound for the Discrete-Time Algebraic Riccati Operator

Formalizes Section 5.3 and Appendix F (`document.tex` and
`proof_riccati_bound.tex`) of Caldarelli, Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras,
and Rosasco, *Linear quadratic control of nonlinear systems with Koopman operator learning and the
Nyström method* (`arXiv:2403.02811`), on arbitrary complete real Hilbert spaces `H₁` and `U`.

## Main declarations

- `riccatiPerturbationSet`, `riccatiBall`, `controlGram`, `riccatiRemainder`,
  `riccatiOp_add_eq_steinOp_add_remainder`: perturbed DARE expansion around the exact solution
  (`Proposition 10`, ).
- `riccatiFixedPointOp`, `riccatiFixedPointOp_eq_self_iff`, `eq_sub_of_riccatiFixedPointOp_eq_self`,
  `exists_counterexample_riccatiFixedPointOp_sign`:
  Lyapunov fixed-point reformulation (`Proposition 11`, ) and sign-typo
  counterexample.
- `norm_controlGram_sub_le` (`Proposition 12`, ),
  `norm_riccatiRemainder_le` (`Proposition 14`, ),
  `norm_riccatiDiff_sub_le` (`Proposition 15`),
  `norm_riccatiFixedPointOp_le` (`Proposition 16`, ).
  See `PaperLib.Optimization.Control.DiscreteLyapunov.HilbertStein` for Proposition 13
  and `Papers.arxiv_2403_02811.RiccatiBound` for Proposition 17, Lemmas 18–19, Lemma 7, and
  concrete witnesses.

## Source correspondence

* :
  `Papers.arxiv_2403_02811.KoopmanLQR.riccatiOp_add_eq_steinOp_add_remainder`.
* :
  `Papers.arxiv_2403_02811.KoopmanLQR.riccatiFixedPointOp_eq_self_iff`,
  `Papers.arxiv_2403_02811.KoopmanLQR.eq_sub_of_riccatiFixedPointOp_eq_self`.
* :
  `Papers.arxiv_2403_02811.KoopmanLQR.norm_controlGram_sub_le`.
* :
  `Papers.arxiv_2403_02811.KoopmanLQR.norm_riccatiRemainder_le`.
* `Proposition 15` (`proof_riccati_bound.tex`, line 248):
  `Papers.arxiv_2403_02811.KoopmanLQR.norm_riccatiDiff_sub_le`.
* :
  `Papers.arxiv_2403_02811.KoopmanLQR.norm_riccatiFixedPointOp_le`.

## Formalization notes

1. **Sign typo in  (`proof_riccati_bound.tex`, line 72)**: states the unique
   fixed point in $\mathcal{S}$ as $X = P - \tilde{P}$, whereas lines 115 and 123 prove
   $X = \tilde{P} - P$ so that $P + X = \tilde{P}$ solves $F(P + X, \tilde{A}, \tilde{B}) = 0$
   (`exists_counterexample_riccatiFixedPointOp_sign`).
-/

public section
noncomputable section

namespace Papers.arxiv_2403_02811.KoopmanLQR

open Filter Topology
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### Perturbation Sets, Control Gramian, and Remainder Expansion (Proposition 10) -/

section PerturbedRiccati

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma isSelfAdjoint_of_nonneg' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : 0 ≤ T) : IsSelfAdjoint T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint

private lemma nonneg_of_pos_smul_one_le' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {μ : ℝ} (hμ : 0 ≤ μ)
    (hT : μ • (1 : E →L[ℝ] E) ≤ T) : 0 ≤ T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg hμ)).trans hT

private lemma isSelfAdjoint_of_pos_smul_one_le' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} {μ : ℝ} (hμ : 0 ≤ μ)
    (hT : μ • (1 : E →L[ℝ] E) ≤ T) : IsSelfAdjoint T :=
  isSelfAdjoint_of_nonneg' (nonneg_of_pos_smul_one_le' hμ hT)

private lemma half_smul_one_le_add_of_selfAdjoint {P X : H₁ →L[ℝ] H₁}
    (hP : (1 : H₁ →L[ℝ] H₁) ≤ P) (hX_sa : IsSelfAdjoint X) (hX_norm : ‖X‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) • (1 : H₁ →L[ℝ] H₁) ≤ P + X := by
  have hneg : -(1 / 2 : ℝ) • (1 : H₁ →L[ℝ] H₁) ≤ X := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨hX_sa.sub (by
      rw [IsSelfAdjoint, star_smul, star_neg, star_one, star_trivial]),
      fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    have h1 : ⟪X x, x⟫_ℝ ≥ -(‖X‖ * ‖x‖ ^ 2) := by
      have habs : |⟪X x, x⟫_ℝ| ≤ ‖X‖ * ‖x‖ ^ 2 := by
        calc |⟪X x, x⟫_ℝ| ≤ ‖X x‖ * ‖x‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖X‖ * ‖x‖) * ‖x‖ := by gcongr; exact X.le_opNorm x
          _ = ‖X‖ * ‖x‖ ^ 2 := by ring
      linarith [neg_abs_le ⟪X x, x⟫_ℝ]
    have h2 : ‖X‖ * ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by gcongr
    linarith
  have hsum : (1 : H₁ →L[ℝ] H₁) + -(1 / 2 : ℝ) • (1 : H₁ →L[ℝ] H₁) ≤ P + X :=
    add_le_add hP hneg
  have hhalf : (1 : H₁ →L[ℝ] H₁) + -(1 / 2 : ℝ) • (1 : H₁ →L[ℝ] H₁) =
      (1 / 2 : ℝ) • (1 : H₁ →L[ℝ] H₁) := by
    ext x
    simp only [add_apply, one_apply_eq_self, smul_apply]
    module
  rwa [hhalf] at hsum

private lemma nonneg_add_of_one_le {P X : H₁ →L[ℝ] H₁}
    (hP : (1 : H₁ →L[ℝ] H₁) ≤ P) (hX_sa : IsSelfAdjoint X) (hX_norm : ‖X‖ ≤ 1 / 2) :
    0 ≤ P + X :=
  (nonneg_of_pos_smul_one_le' (by norm_num) (le_rfl)).trans
    (half_smul_one_le_add_of_selfAdjoint hP hX_sa hX_norm)

/-- The set $\mathcal{S} = \{X : H_1 \to_L H_1 \mid X = X^*, P + X \succcurlyeq 0\}$ of
self-adjoint perturbations preserving positive semidefiniteness of `P + X`. -/
def riccatiPerturbationSet (P : H₁ →L[ℝ] H₁) : Set (H₁ →L[ℝ] H₁) :=
  {X | IsSelfAdjoint X ∧ 0 ≤ P + X}

/-- Membership characterization for `KoopmanLQR.riccatiPerturbationSet`. -/
@[simp, grind =]
theorem mem_riccatiPerturbationSet_iff (P X : H₁ →L[ℝ] H₁) :
    X ∈ riccatiPerturbationSet P ↔ IsSelfAdjoint X ∧ 0 ≤ P + X :=
  Iff.rfl

/-- The norm-bounded perturbation set $\mathcal{S}_\nu = \{X \in \mathcal{S} \mid \|X\| \le \nu\}$.
-/
def riccatiBall (P : H₁ →L[ℝ] H₁) (ν : ℝ) : Set (H₁ →L[ℝ] H₁) :=
  {X | IsSelfAdjoint X ∧ 0 ≤ P + X ∧ ‖X‖ ≤ ν}

/-- Membership characterization for `KoopmanLQR.riccatiBall`. -/
@[simp, grind =]
theorem mem_riccatiBall_iff (P : H₁ →L[ℝ] H₁) (ν : ℝ) (X : H₁ →L[ℝ] H₁) :
    X ∈ riccatiBall P ν ↔ IsSelfAdjoint X ∧ 0 ≤ P + X ∧ ‖X‖ ≤ ν :=
  Iff.rfl

/-- The norm-bounded self-adjoint perturbation set `riccatiBall P ν` is closed in `H₁ →L[ℝ] H₁`.
-/
theorem isClosed_riccatiBall (P : H₁ →L[ℝ] H₁) (ν : ℝ) : IsClosed (riccatiBall P ν) := by
  have h1 : IsClosed {X : H₁ →L[ℝ] H₁ | IsSelfAdjoint X} :=
    isClosed_eq continuous_star continuous_id
  have h2 : IsClosed {X : H₁ →L[ℝ] H₁ | 0 ≤ P + X} := by
    have h2a : {X : H₁ →L[ℝ] H₁ | 0 ≤ P + X} =
        {X : H₁ →L[ℝ] H₁ | IsSelfAdjoint (P + X)} ∩
          ⋂ x : H₁, {X : H₁ →L[ℝ] H₁ | 0 ≤ ⟪(P + X) x, x⟫_ℝ} := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def',
        ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    rw [h2a]
    refine IsClosed.inter (h1.preimage (continuous_const.add continuous_id))
      (isClosed_iInter fun x ↦ ?_)
    have hcont : Continuous fun X : H₁ →L[ℝ] H₁ ↦ ⟪(P + X) x, x⟫_ℝ :=
      ((ContinuousLinearMap.apply ℝ H₁ x).continuous.comp
        (continuous_const.add continuous_id)).inner continuous_const
    exact isClosed_Ici.preimage hcont
  have h3 : IsClosed {X : H₁ →L[ℝ] H₁ | ‖X‖ ≤ ν} := isClosed_le continuous_norm continuous_const
  have heq : riccatiBall P ν =
      {X | IsSelfAdjoint X} ∩ ({X | 0 ≤ P + X} ∩ {X | ‖X‖ ≤ ν}) := by
    ext X; simp [riccatiBall]
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- The weighted control Gramian $N = B R^{-1} B^* : H_1 \to_L H_1$. -/
@[expose] def controlGram (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) : H₁ →L[ℝ] H₁ :=
  B ∘L Ring.inverse R ∘L B.adjoint

/-- Definitional unfolding of `KoopmanLQR.controlGram`. -/
theorem controlGram_def (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) :
    controlGram B R = B ∘L Ring.inverse R ∘L B.adjoint := rfl

/-- Evaluation of `KoopmanLQR.controlGram`. -/
@[simp, grind =]
theorem controlGram_apply (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) (z : H₁) :
    controlGram B R z = B (Ring.inverse R (B.adjoint z)) := rfl

private lemma nonneg_ringInverse_of_pos_smul_one_le {R : U →L[ℝ] U} {μ : ℝ} (hμ : 0 < μ)
    (hR : μ • (1 : U →L[ℝ] U) ≤ R) : 0 ≤ Ring.inverse R := by
  have hR_sp : _root_.IsStrictlyPositive R :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
      (isSelfAdjoint_of_pos_smul_one_le' hμ.le hR) hμ hR
  rw [← ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hR_sp]
  have hpos := ContinuousLinearMap.isPositive_adjoint_comp_self (ContinuousLinearMap.invSqrt R)
  rw [ContinuousLinearMap.adjoint_invSqrt] at hpos
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos

/-- Loewner nonnegativity of `controlGram B R` when `0 < μ` and `μ • 1 ≤ R`. -/
theorem nonneg_controlGram (B : U →L[ℝ] H₁) {R : U →L[ℝ] U} {μ : ℝ} (hμ : 0 < μ)
    (hR : μ • (1 : U →L[ℝ] U) ≤ R) : 0 ≤ controlGram B R := by
  rw [controlGram_def]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp
      (nonneg_ringInverse_of_pos_smul_one_le hμ hR)).conj_adjoint B)

/-- Self-adjointness of `controlGram B R` when `0 < μ` and `μ • 1 ≤ R`. -/
theorem isSelfAdjoint_controlGram (B : U →L[ℝ] H₁) {R : U →L[ℝ] U} {μ : ℝ} (hμ : 0 < μ)
    (hR : μ • (1 : U →L[ℝ] U) ≤ R) : IsSelfAdjoint (controlGram B R) :=
  isSelfAdjoint_of_nonneg' (nonneg_controlGram B hμ hR)

/-- Operator-norm bound `‖controlGram B R‖ ≤ ‖B‖ ^ 2 * ‖Ring.inverse R‖`. -/
theorem norm_controlGram_le (B : U →L[ℝ] H₁) (R : U →L[ℝ] U) :
    ‖controlGram B R‖ ≤ ‖B‖ ^ 2 * ‖Ring.inverse R‖ := by
  rw [controlGram_def]
  calc ‖B ∘L Ring.inverse R ∘L B.adjoint‖
      ≤ ‖B‖ * ‖Ring.inverse R ∘L B.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖B‖ * (‖Ring.inverse R‖ * ‖B.adjoint‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg B)
    _ = ‖B‖ ^ 2 * ‖Ring.inverse R‖ := by
        rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint B]; ring

/-- The quadratic remainder operator
$\mathcal{R}(X) = L^* X (I + N (P + X))^{-1} N X L$ in the perturbed DARE expansion, where
$L = A + B K$ and $N = B R^{-1} B^*$. -/
@[expose] def riccatiRemainder (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P X : H₁ →L[ℝ] H₁) : H₁ →L[ℝ] H₁ :=
  let L := A + B ∘L riccatiGain A B R P
  let N := controlGram B R
  L.adjoint ∘L X ∘L Ring.inverse (1 + N ∘L (P + X)) ∘L N ∘L X ∘L L

/-- Definitional unfolding of `KoopmanLQR.riccatiRemainder`. -/
theorem riccatiRemainder_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P X : H₁ →L[ℝ] H₁) :
    riccatiRemainder A B R P X =
      (A + B ∘L riccatiGain A B R P).adjoint ∘L X ∘L
        Ring.inverse (1 + controlGram B R ∘L (P + X)) ∘L controlGram B R ∘L X ∘L
        (A + B ∘L riccatiGain A B R P) := rfl

/-- Evaluation of `KoopmanLQR.riccatiRemainder`. -/
@[simp, grind =]
theorem riccatiRemainder_apply (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P X : H₁ →L[ℝ] H₁) (z : H₁) :
    riccatiRemainder A B R P X z =
      (A + B ∘L riccatiGain A B R P).adjoint
        (X (Ring.inverse (1 + controlGram B R ∘L (P + X))
          (controlGram B R (X ((A + B ∘L riccatiGain A B R P) z))))) := rfl

private lemma closedLoop_eq_ringInverse_one_add_comp (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ : ℝ} (hP : 0 ≤ P) (hμ : 0 < μ)
    (hR : μ • (1 : U →L[ℝ] U) ≤ R) :
    A + B ∘L riccatiGain A B R P =
      Ring.inverse (1 + controlGram B R ∘L P) ∘L A := by
  set N := controlGram B R
  set H := controlHessian B R P
  have hN : 0 ≤ N := nonneg_controlGram B hμ hR
  have h1NP : IsUnit (1 + N ∘L P) := ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hN hP
  have hR_sp : _root_.IsStrictlyPositive R :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
      (isSelfAdjoint_of_pos_smul_one_le' hμ.le hR) hμ hR
  have hH : IsUnit H := isUnit_controlHessian B hP hμ hR
  have hHR : (R + B.adjoint ∘L P ∘L B) * Ring.inverse H = 1 := by
    rw [← controlHessian_def B R P]; exact Ring.mul_inverse_cancel H hH
  have hmul : (1 + N ∘L P) * (B ∘L Ring.inverse H ∘L B.adjoint ∘L P) = N ∘L P := by
    have hinner : Ring.inverse H + (Ring.inverse R * (B.adjoint ∘L P ∘L B)) * Ring.inverse H =
        Ring.inverse R := by
      have hRR : Ring.inverse R * R = 1 := Ring.inverse_mul_cancel R hR_sp.isUnit
      calc Ring.inverse H + (Ring.inverse R * (B.adjoint ∘L P ∘L B)) * Ring.inverse H
          = 1 * Ring.inverse H + Ring.inverse R * (B.adjoint ∘L P ∘L B) * Ring.inverse H := by
            rw [one_mul]
        _ = (Ring.inverse R * R) * Ring.inverse H +
              Ring.inverse R * (B.adjoint ∘L P ∘L B) * Ring.inverse H := by rw [hRR]
        _ = Ring.inverse R * ((R + B.adjoint ∘L P ∘L B) * Ring.inverse H) := by noncomm_ring
        _ = Ring.inverse R := by rw [hHR, mul_one]
    calc (1 + N ∘L P) * (B ∘L Ring.inverse H ∘L B.adjoint ∘L P)
        = 1 * (B ∘L Ring.inverse H ∘L B.adjoint ∘L P) +
            (N ∘L P) * (B ∘L Ring.inverse H ∘L B.adjoint ∘L P) := add_mul _ _ _
      _ = B ∘L (Ring.inverse H + (Ring.inverse R * (B.adjoint ∘L P ∘L B)) * Ring.inverse H) ∘L
            B.adjoint ∘L P := by
          simp only [N, controlGram_def, one_mul, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
            ContinuousLinearMap.comp_assoc]
      _ = B ∘L Ring.inverse R ∘L B.adjoint ∘L P := by rw [hinner]
      _ = N ∘L P := by simp only [N, controlGram_def, ContinuousLinearMap.comp_assoc]
  have hid : (1 + N ∘L P) * (1 - B ∘L Ring.inverse H ∘L B.adjoint ∘L P) = 1 := by
    rw [mul_sub, mul_one, hmul]; abel
  have hinv_eq : 1 - B ∘L Ring.inverse H ∘L B.adjoint ∘L P = Ring.inverse (1 + N ∘L P) := by
    calc 1 - B ∘L Ring.inverse H ∘L B.adjoint ∘L P
        = (Ring.inverse (1 + N ∘L P) * (1 + N ∘L P)) *
            (1 - B ∘L Ring.inverse H ∘L B.adjoint ∘L P) := by
          rw [Ring.inverse_mul_cancel _ h1NP, one_mul]
      _ = Ring.inverse (1 + N ∘L P) *
            ((1 + N ∘L P) * (1 - B ∘L Ring.inverse H ∘L B.adjoint ∘L P)) := mul_assoc _ _ _
      _ = Ring.inverse (1 + N ∘L P) := by rw [hid, mul_one]
  calc A + B ∘L riccatiGain A B R P
      = (1 - B ∘L Ring.inverse H ∘L B.adjoint ∘L P) ∘L A := by
          rw [riccatiGain_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.sub_comp,
            sub_eq_add_neg]
          simp only [H, ContinuousLinearMap.comp_assoc]
          rfl
    _ = Ring.inverse (1 + N ∘L P) ∘L A := by rw [hinv_eq]

/-- **Proposition 10:**
For an exact DARE solution `P ≥ 0` (`riccatiOp A B Q R P = P`), closed-loop operator
`L = A + B K`, and any self-adjoint perturbation `X` with `0 ≤ P + X`,
`riccatiOp A B Q R (P + X) - (P + X) = -(steinOp L X + riccatiRemainder A B R P X)`. -/
theorem riccatiOp_add_eq_steinOp_add_remainder (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) {R : U →L[ℝ] U} {P X : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hdare : riccatiOp A B Q R P = P) (hX : X ∈ riccatiPerturbationSet P) :
    riccatiOp A B Q R (P + X) - (P + X) =
      -(ContinuousLinearMap.steinOp (A + B ∘L riccatiGain A B R P) X +
        riccatiRemainder A B R P X) := by
  set N := controlGram B R
  set L := A + B ∘L riccatiGain A B R P
  have hN : 0 ≤ N := nonneg_controlGram B hμ hR
  have hN_sa : IsSelfAdjoint N := isSelfAdjoint_of_nonneg' hN
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_of_nonneg' hP
  have h1NP : IsUnit (1 + N ∘L P) := ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hN hP
  have h1PN : IsUnit (1 + P ∘L N) := ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hP hN
  have h1NPX : IsUnit (1 + N ∘L (P + X)) :=
    ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hN hX.2
  have h1NP' : IsUnit (1 + N * P) := by simpa only [ContinuousLinearMap.mul_def] using h1NP
  have h1PN' : IsUnit (1 + P * N) := by simpa only [ContinuousLinearMap.mul_def] using h1PN
  have h1NPX' : IsUnit (1 + N * (P + X)) := by
    simpa only [ContinuousLinearMap.mul_def] using h1NPX
  set W := Ring.inverse (1 + N ∘L P)
  set W' := Ring.inverse (1 + P ∘L N)
  set WX := Ring.inverse (1 + N ∘L (P + X))
  have hL_eq : L = W ∘L A := closedLoop_eq_ringInverse_one_add_comp A B hP hμ hR
  have hW_adj : W.adjoint = W' := by
    have hadj : (1 + N ∘L P).adjoint = 1 + P ∘L N := by
      rw [map_add, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_comp,
        hN_sa.adjoint_eq, hP_sa.adjoint_eq]
    have hmul_adj : W.adjoint * (1 + P ∘L N) = 1 := by
      rw [← hadj, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ h1NP,
        ContinuousLinearMap.adjoint_one]
    calc W.adjoint = W.adjoint * ((1 + P ∘L N) * W') := by
          rw [Ring.mul_inverse_cancel _ h1PN, mul_one]
      _ = (W.adjoint * (1 + P ∘L N)) * W' := (mul_assoc _ _ _).symm
      _ = W' := by rw [hmul_adj, one_mul]
  have hL_adj : L.adjoint = A.adjoint ∘L W' := by
    rw [hL_eq, ContinuousLinearMap.adjoint_comp, hW_adj]
  have hmid1 : (WX ∘L N ∘L X - 1) ∘L L = -(WX ∘L A) := by
    have h1 : WX * (1 + N * (P + X)) = 1 := Ring.inverse_mul_cancel _ h1NPX'
    have h2 : (1 + N * P) * W = 1 := Ring.mul_inverse_cancel _ h1NP'
    have hsub : WX * N * X - 1 = -(WX * (1 + N * P)) := by
      calc WX * N * X - 1
          = WX * N * X - WX * (1 + N * (P + X)) := congrArg (WX * N * X - ·) h1.symm
        _ = -(WX * (1 + N * P)) := by noncomm_ring
    calc (WX ∘L N ∘L X - 1) ∘L L
        = (WX * N * X - 1) * (W * A) := by
          rw [hL_eq]; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = -(WX * ((1 + N * P) * W) * A) := by rw [hsub]; noncomm_ring
      _ = -(WX ∘L A) := by
          rw [h2, mul_one]; simp only [ContinuousLinearMap.mul_def]
  have hmid2 : W' ∘L X ∘L WX + P ∘L W = (P + X) ∘L WX := by
    have hW'_mul : W' * (1 + P * N) = 1 := Ring.inverse_mul_cancel _ h1PN'
    have hW_mul : W * (1 + N * P) = 1 := Ring.inverse_mul_cancel _ h1NP'
    have hW_rmul : (1 + N * P) * W = 1 := Ring.mul_inverse_cancel _ h1NP'
    have hWX_mul : WX * (1 + N * (P + X)) = 1 := Ring.inverse_mul_cancel _ h1NPX'
    have hWX_rmul : (1 + N * (P + X)) * WX = 1 := Ring.mul_inverse_cancel _ h1NPX'
    have hPW : P * W = W' * P := by
      calc P * W = (W' * (1 + P * N)) * P * W := by rw [hW'_mul, one_mul]
        _ = W' * P * ((1 + N * P) * W) := by noncomm_ring
        _ = W' * P := by rw [hW_rmul, mul_one]
    have hprod : (W' * X * WX + P * W) * (1 + N * (P + X)) = P + X := by
      calc (W' * X * WX + P * W) * (1 + N * (P + X))
          = W' * X * (WX * (1 + N * (P + X))) + P * (W * (1 + N * P)) + (P * W) * N * X := by
            noncomm_ring
        _ = W' * X + P + W' * P * N * X := by rw [hWX_mul, mul_one, hW_mul, mul_one, hPW]
        _ = P + (W' * (1 + P * N)) * X := by noncomm_ring
        _ = P + X := by rw [hW'_mul, one_mul]
    calc W' ∘L X ∘L WX + P ∘L W
        = ((W' * X * WX + P * W) * (1 + N * (P + X))) * WX := by
          rw [mul_assoc, hWX_rmul, mul_one]
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = (P + X) ∘L WX := by
          rw [hprod]; simp only [ContinuousLinearMap.mul_def]
  have hP_eq : P = Q + A.adjoint ∘L P ∘L W ∘L A := by
    have hw := (riccatiOp_eq_woodbury A B Q hP hμ hR).2
    rw [hdare] at hw
    simpa only [N, W, controlGram_def] using hw
  have hwoodX : riccatiOp A B Q R (P + X) = Q + A.adjoint ∘L (P + X) ∘L WX ∘L A := by
    simpa only [N, WX, controlGram_def] using (riccatiOp_eq_woodbury A B Q hX.2 hμ hR).2
  have hmain : ContinuousLinearMap.steinOp L X + riccatiRemainder A B R P X =
      (P + X) - riccatiOp A B Q R (P + X) := by
    have h1 : ContinuousLinearMap.steinOp L X + riccatiRemainder A B R P X =
        X + L.adjoint ∘L X ∘L ((WX ∘L N ∘L X - 1) ∘L L) := by
      rw [ContinuousLinearMap.steinOp_apply, riccatiRemainder_def]
      have hsub : L.adjoint ∘L X ∘L ((WX ∘L N ∘L X - 1) ∘L L) =
          L.adjoint ∘L X ∘L WX ∘L N ∘L X ∘L L - L.adjoint ∘L X ∘L L := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.comp_sub]
        simp only [N, WX, ContinuousLinearMap.comp_assoc]
        rfl
      rw [hsub]
      abel
    rw [h1, hmid1, hL_adj, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_assoc]
    calc X + -(A.adjoint ∘L W' ∘L X ∘L WX ∘L A)
        = (P + X) - P - A.adjoint ∘L W' ∘L X ∘L WX ∘L A := by abel
      _ = (P + X) - (Q + A.adjoint ∘L P ∘L W ∘L A) - A.adjoint ∘L W' ∘L X ∘L WX ∘L A := by
          nth_rw 2 [hP_eq]
      _ = (P + X) - Q - A.adjoint ∘L (W' ∘L X ∘L WX + P ∘L W) ∘L A := by
          simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
            ContinuousLinearMap.comp_assoc]
          abel
      _ = (P + X) - (Q + A.adjoint ∘L (P + X) ∘L WX ∘L A) := by
          rw [hmid2]; abel
      _ = (P + X) - riccatiOp A B Q R (P + X) := by rw [← hwoodX]
  rw [hmain]; abel

end PerturbedRiccati

/-! ### Fixed-Point Reformulation of the Perturbed DARE (Proposition 11) -/

section FixedPointOp

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The fixed-point operator
$\Phi(X) = \mathcal{T}_L^{-1}[F(P + X, A, B) - F(P + X, \tilde{A}, \tilde{B}) - \mathcal{R}(X)]$,
written without `Q` since `Q` cancels in $F(P + X, A, B) - F(P + X, \tilde{A}, \tilde{B})$. -/
def riccatiFixedPointOp (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (R : U →L[ℝ] U) (P X : H₁ →L[ℝ] H₁) : H₁ →L[ℝ] H₁ :=
  let L := A + B ∘L riccatiGain A B R P
  ContinuousLinearMap.steinInv L
    ((riccatiOp Atilde Btilde 0 R (P + X) - (P + X)) -
      (riccatiOp A B 0 R (P + X) - (P + X)) -
      riccatiRemainder A B R P X)

/-- Definitional unfolding of `KoopmanLQR.riccatiFixedPointOp`. -/
theorem riccatiFixedPointOp_def (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (R : U →L[ℝ] U) (P X : H₁ →L[ℝ] H₁) :
    riccatiFixedPointOp A Atilde B Btilde R P X =
      ContinuousLinearMap.steinInv (A + B ∘L riccatiGain A B R P)
        ((riccatiOp Atilde Btilde 0 R (P + X) - (P + X)) -
          (riccatiOp A B 0 R (P + X) - (P + X)) -
          riccatiRemainder A B R P X) := by
  rw [riccatiFixedPointOp]

/-- Evaluation of `KoopmanLQR.riccatiFixedPointOp` with an arbitrary state-cost operator `Q`. -/
theorem riccatiFixedPointOp_eq (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U) (P X : H₁ →L[ℝ] H₁) :
    riccatiFixedPointOp A Atilde B Btilde R P X =
      ContinuousLinearMap.steinInv (A + B ∘L riccatiGain A B R P)
        ((riccatiOp Atilde Btilde Q R (P + X) - (P + X)) -
          (riccatiOp A B Q R (P + X) - (P + X)) -
          riccatiRemainder A B R P X) := by
  rw [riccatiFixedPointOp_def]
  congr 1
  have hQ : (riccatiOp Atilde Btilde Q R (P + X) - (P + X)) -
      (riccatiOp A B Q R (P + X) - (P + X)) =
      (riccatiOp Atilde Btilde 0 R (P + X) - (P + X)) -
        (riccatiOp A B 0 R (P + X) - (P + X)) := by
    simp only [riccatiOp_def, zero_add]; abel
  rw [hQ]

/-- **Proposition 11 (, fixed-point equivalence):**
For `X ∈ riccatiPerturbationSet P` and `gelfandRadius (A + B K) < 1`, `Φ X = X` if and only if
`P + X` solves the perturbed DARE `riccatiOp Atilde Btilde Q R (P + X) = P + X`. -/
theorem riccatiFixedPointOp_eq_self_iff (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) {R : U →L[ℝ] U} {P X : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hdare : riccatiOp A B Q R P = P)
    (hL : gelfandRadius (A + B ∘L riccatiGain A B R P) < 1)
    (hX : X ∈ riccatiPerturbationSet P) :
    riccatiFixedPointOp A Atilde B Btilde R P X = X ↔
      riccatiOp Atilde Btilde Q R (P + X) = P + X := by
  set L := A + B ∘L riccatiGain A B R P
  have hexp := riccatiOp_add_eq_steinOp_add_remainder A B Q hP hμ hR hdare hX
  have harg : (riccatiOp Atilde Btilde Q R (P + X) - (P + X)) -
      (riccatiOp A B Q R (P + X) - (P + X)) - riccatiRemainder A B R P X =
      (riccatiOp Atilde Btilde Q R (P + X) - (P + X)) + ContinuousLinearMap.steinOp L X := by
    rw [hexp]; abel
  rw [riccatiFixedPointOp_eq A Atilde B Btilde Q R P X, harg]
  refine ⟨fun hfix ↦ ?_, fun hdare' ↦ ?_⟩
  · have happ := congrArg (ContinuousLinearMap.steinOp L) hfix
    have hcomp := DFunLike.congr_fun (ContinuousLinearMap.steinOp_comp_steinInv hL)
      ((riccatiOp Atilde Btilde Q R (P + X) - (P + X)) + ContinuousLinearMap.steinOp L X)
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hcomp
    rw [hcomp] at happ
    exact sub_eq_zero.mp (add_right_cancel (by simpa only [zero_add] using happ))
  · rw [hdare', sub_self, zero_add]
    have hcomp := DFunLike.congr_fun (ContinuousLinearMap.steinInv_comp_steinOp hL) X
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hcomp
    exact hcomp

/-- **Proposition 11 (, uniqueness of `X = Ptilde - P`):**
Under `0 ≤ Q` and `IsDetectable Atilde Q`, if `Ptilde` is a positive semidefinite solution of
`riccatiOp Atilde Btilde Q R Ptilde = Ptilde`, then `Ptilde - P` belongs to
`riccatiPerturbationSet P` and is the unique fixed point of `Φ` in `riccatiPerturbationSet P`.
(Corrects the sign typo $X = P - \tilde{P}$ in `proof_riccati_bound.tex`, line 72.) -/
theorem eq_sub_of_riccatiFixedPointOp_eq_self (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) {R : U →L[ℝ] U} {P Ptilde : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hdare : riccatiOp A B Q R P = P)
    (hL : gelfandRadius (A + B ∘L riccatiGain A B R P) < 1)
    (hQ : 0 ≤ Q) (hPtilde_nonneg : 0 ≤ Ptilde)
    (hPtilde_dare : riccatiOp Atilde Btilde Q R Ptilde = Ptilde)
    (hDet : IsDetectable Atilde Q) :
    Ptilde - P ∈ riccatiPerturbationSet P ∧
      riccatiFixedPointOp A Atilde B Btilde R P (Ptilde - P) = Ptilde - P ∧
      ∀ X ∈ riccatiPerturbationSet P,
        riccatiFixedPointOp A Atilde B Btilde R P X = X → X = Ptilde - P := by
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_of_nonneg' hP
  have hPtilde_sa : IsSelfAdjoint Ptilde := isSelfAdjoint_of_nonneg' hPtilde_nonneg
  have hmem : Ptilde - P ∈ riccatiPerturbationSet P := by
    refine ⟨hPtilde_sa.sub hP_sa, ?_⟩
    have hsum : P + (Ptilde - P) = Ptilde := add_sub_cancel P Ptilde
    rwa [hsum]
  have hfix : riccatiFixedPointOp A Atilde B Btilde R P (Ptilde - P) = Ptilde - P := by
    rw [riccatiFixedPointOp_eq_self_iff A Atilde B Btilde Q hP hμ hR hdare hL hmem,
      add_sub_cancel P Ptilde]
    exact hPtilde_dare
  refine ⟨hmem, hfix, fun X hX hX_fix ↦ ?_⟩
  have hX_dare : riccatiOp Atilde Btilde Q R (P + X) = P + X :=
    (riccatiFixedPointOp_eq_self_iff A Atilde B Btilde Q hP hμ hR hdare hL hX).mp hX_fix
  have hPX_eq : P + X = Ptilde :=
    eq_of_isDetectable_dare Atilde Btilde hQ hμ hR hDet hX.2 hPtilde_nonneg hX_dare hPtilde_dare
  calc X = (P + X) - P := (add_sub_cancel_left P X).symm
    _ = Ptilde - P := by rw [hPX_eq]

end FixedPointOp

/-! ### Technical Norm Bounds (Propositions 12, 14, 15, 16, and 17) -/

section NormBounds

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma norm_adjoint_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) : ‖T.adjoint‖ = ‖T‖ :=
  LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T

private lemma opNorm_comp3_le {E₁ E₂ E₃ E₄ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    (A : E₃ →L[ℝ] E₄) (B : E₂ →L[ℝ] E₃) (C : E₁ →L[ℝ] E₂) :
    ‖A ∘L B ∘L C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
  calc ‖A ∘L B ∘L C‖ ≤ ‖A‖ * ‖B ∘L C‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A‖ * (‖B‖ * ‖C‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖A‖ * ‖B‖ * ‖C‖ := by ring

private lemma opNorm_comp4_le {E₁ E₂ E₃ E₄ E₅ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [NormedAddCommGroup E₅] [NormedSpace ℝ E₅]
    (A : E₄ →L[ℝ] E₅) (B : E₃ →L[ℝ] E₄) (C : E₂ →L[ℝ] E₃) (D : E₁ →L[ℝ] E₂) :
    ‖A ∘L B ∘L C ∘L D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ := by
  calc ‖A ∘L B ∘L C ∘L D‖ ≤ ‖A‖ * ‖B ∘L C ∘L D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A‖ * (‖B‖ * ‖C‖ * ‖D‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp3_le _ _ _) (norm_nonneg _)
    _ = ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ := by ring

private lemma opNorm_comp5_le {E₁ E₂ E₃ E₄ E₅ E₆ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [NormedAddCommGroup E₅]
    [NormedSpace ℝ E₅] [NormedAddCommGroup E₆] [NormedSpace ℝ E₆]
    (A : E₅ →L[ℝ] E₆) (B : E₄ →L[ℝ] E₅) (C : E₃ →L[ℝ] E₄) (D : E₂ →L[ℝ] E₃) (E : E₁ →L[ℝ] E₂) :
    ‖A ∘L B ∘L C ∘L D ∘L E‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ * ‖E‖ := by
  calc ‖A ∘L B ∘L C ∘L D ∘L E‖ ≤ ‖A‖ * ‖B ∘L C ∘L D ∘L E‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A‖ * (‖B‖ * ‖C‖ * ‖D‖ * ‖E‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp4_le _ _ _ _) (norm_nonneg _)
    _ = ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ * ‖E‖ := by ring

/-- **Proposition 12:**
If `‖B - Btilde‖ ≤ ε` and `ε ≤ ‖B‖`, then
`‖controlGram Btilde R - controlGram B R‖ ≤ 3 * ε * ‖Ring.inverse R‖ * ‖B‖`. -/
theorem norm_controlGram_sub_le (B Btilde : U →L[ℝ] H₁) (R : U →L[ℝ] U) {ε : ℝ}
    (hB_err : ‖B - Btilde‖ ≤ ε) (hε_B : ε ≤ ‖B‖) :
    ‖controlGram Btilde R - controlGram B R‖ ≤ 3 * ε * ‖Ring.inverse R‖ * ‖B‖ := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hB_err
  have hdB : ‖Btilde - B‖ ≤ ε := by rwa [norm_sub_rev]
  have hBt_norm : ‖Btilde‖ ≤ 2 * ‖B‖ := by
    calc ‖Btilde‖ = ‖B + (Btilde - B)‖ := by rw [add_sub_cancel]
      _ ≤ ‖B‖ + ‖Btilde - B‖ := norm_add_le _ _
      _ ≤ 2 * ‖B‖ := by linarith
  have hdecomp : controlGram Btilde R - controlGram B R =
      (Btilde - B) ∘L Ring.inverse R ∘L Btilde.adjoint +
        B ∘L Ring.inverse R ∘L (Btilde - B).adjoint := by
    rw [controlGram_def, controlGram_def]
    have h1 : Btilde = B + (Btilde - B) := (add_sub_cancel B Btilde).symm
    have h2 : Btilde.adjoint = B.adjoint + (Btilde - B).adjoint := by
      rw [← map_add, add_sub_cancel]
    calc Btilde ∘L Ring.inverse R ∘L Btilde.adjoint - B ∘L Ring.inverse R ∘L B.adjoint
        = (B + (Btilde - B)) ∘L Ring.inverse R ∘L (B.adjoint + (Btilde - B).adjoint) -
            B ∘L Ring.inverse R ∘L B.adjoint := by nth_rw 1 [h1, h2]
      _ = (Btilde - B) ∘L Ring.inverse R ∘L Btilde.adjoint +
            B ∘L Ring.inverse R ∘L (Btilde - B).adjoint := by
          rw [h2]
          simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
          abel
  have ht1 : ‖(Btilde - B) ∘L Ring.inverse R ∘L Btilde.adjoint‖ ≤
      ε * ‖Ring.inverse R‖ * (2 * ‖B‖) := by
    calc ‖(Btilde - B) ∘L Ring.inverse R ∘L Btilde.adjoint‖
        ≤ ‖Btilde - B‖ * ‖Ring.inverse R‖ * ‖Btilde.adjoint‖ := opNorm_comp3_le _ _ _
      _ = ‖Btilde - B‖ * ‖Ring.inverse R‖ * ‖Btilde‖ := by rw [norm_adjoint_eq]
      _ ≤ ε * ‖Ring.inverse R‖ * (2 * ‖B‖) := by gcongr
  have ht2 : ‖B ∘L Ring.inverse R ∘L (Btilde - B).adjoint‖ ≤ ‖B‖ * ‖Ring.inverse R‖ * ε := by
    calc ‖B ∘L Ring.inverse R ∘L (Btilde - B).adjoint‖
        ≤ ‖B‖ * ‖Ring.inverse R‖ * ‖(Btilde - B).adjoint‖ := opNorm_comp3_le _ _ _
      _ = ‖B‖ * ‖Ring.inverse R‖ * ‖Btilde - B‖ := by rw [norm_adjoint_eq]
      _ ≤ ‖B‖ * ‖Ring.inverse R‖ * ε := by gcongr
  rw [hdecomp]
  calc ‖(Btilde - B) ∘L Ring.inverse R ∘L Btilde.adjoint +
          B ∘L Ring.inverse R ∘L (Btilde - B).adjoint‖
      ≤ ‖(Btilde - B) ∘L Ring.inverse R ∘L Btilde.adjoint‖ +
          ‖B ∘L Ring.inverse R ∘L (Btilde - B).adjoint‖ := norm_add_le _ _
    _ ≤ ε * ‖Ring.inverse R‖ * (2 * ‖B‖) + ‖B‖ * ‖Ring.inverse R‖ * ε := add_le_add ht1 ht2
    _ = 3 * ε * ‖Ring.inverse R‖ * ‖B‖ := by ring

/-- **Proposition 14:**
For `0 < μ`, `μ • 1 ≤ R`, and `X ∈ riccatiPerturbationSet P`,
`‖riccatiRemainder A B R P X‖ ≤ ‖A + B ∘L riccatiGain A B R P‖ ^ 2 * ‖X‖ ^ 2 * ‖controlGram B R‖`.
-/
theorem norm_riccatiRemainder_le (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P X : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (hX : X ∈ riccatiPerturbationSet P) :
    ‖riccatiRemainder A B R P X‖ ≤
      ‖A + B ∘L riccatiGain A B R P‖ ^ 2 * ‖X‖ ^ 2 * ‖controlGram B R‖ := by
  set L := A + B ∘L riccatiGain A B R P
  set N := controlGram B R
  set M := Ring.inverse (1 + N ∘L (P + X)) ∘L N
  have hM : ‖M‖ ≤ ‖N‖ :=
    ContinuousLinearMap.norm_ringInverse_one_add_comp_comp_le hX.2 (nonneg_controlGram B hμ hR)
  have heq : riccatiRemainder A B R P X = L.adjoint ∘L X ∘L M ∘L X ∘L L := by
    rw [riccatiRemainder_def]; simp only [L, N, M, ContinuousLinearMap.comp_assoc]
  rw [heq]
  calc ‖L.adjoint ∘L X ∘L M ∘L X ∘L L‖
      ≤ ‖L.adjoint‖ * ‖X‖ * ‖M‖ * ‖X‖ * ‖L‖ := opNorm_comp5_le _ _ _ _ _
    _ = ‖L‖ * ‖X‖ * ‖M‖ * ‖X‖ * ‖L‖ := by rw [norm_adjoint_eq]
    _ ≤ ‖L‖ * ‖X‖ * ‖N‖ * ‖X‖ * ‖L‖ := by gcongr
    _ = ‖L‖ ^ 2 * ‖X‖ ^ 2 * ‖N‖ := by ring

private lemma riccatiDiff_sub_eq (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) {R : U →L[ℝ] U} {PX : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (hPX : 0 ≤ PX) :
    let N := controlGram B R
    let Nt := controlGram Btilde R
    let W := Ring.inverse (1 + N ∘L PX)
    let Wt := Ring.inverse (1 + Nt ∘L PX)
    let ΔA := Atilde - A
    let ΔN := Nt - N
    (riccatiOp Atilde Btilde Q R PX - PX) - (riccatiOp A B Q R PX - PX) =
      -(A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A) +
        A.adjoint ∘L (PX ∘L Wt) ∘L ΔA +
        ΔA.adjoint ∘L (PX ∘L Wt) ∘L A +
        ΔA.adjoint ∘L (PX ∘L Wt) ∘L ΔA := by
  intro N Nt W Wt ΔA ΔN
  have h1NPX : IsUnit (1 + N ∘L PX) :=
    ContinuousLinearMap.isUnit_one_add_comp_of_nonneg (nonneg_controlGram B hμ hR) hPX
  have h1NtPX : IsUnit (1 + Nt ∘L PX) :=
    ContinuousLinearMap.isUnit_one_add_comp_of_nonneg (nonneg_controlGram Btilde hμ hR) hPX
  have h1NPX' : IsUnit (1 + N * PX) := by simpa only [ContinuousLinearMap.mul_def] using h1NPX
  have h1NtPX' : IsUnit (1 + Nt * PX) := by simpa only [ContinuousLinearMap.mul_def] using h1NtPX
  have hW_diff : W - Wt = W ∘L ΔN ∘L PX ∘L Wt := by
    have hsub : (1 + Nt * PX) - (1 + N * PX) = ΔN * PX := by
      simp only [ΔN, ContinuousLinearMap.mul_def, ContinuousLinearMap.sub_comp]; abel
    have hWt_rmul : (1 + Nt * PX) * Wt = 1 := Ring.mul_inverse_cancel _ h1NtPX'
    have hW_lmul : W * (1 + N * PX) = 1 := Ring.inverse_mul_cancel _ h1NPX'
    calc W - Wt = W * ((1 + Nt * PX) * Wt) - (W * (1 + N * PX)) * Wt := by
          rw [hWt_rmul, mul_one, hW_lmul, one_mul]
      _ = W * ((1 + Nt * PX) - (1 + N * PX)) * Wt := by noncomm_ring
      _ = W ∘L ΔN ∘L PX ∘L Wt := by
          rw [hsub]; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hwood1 : riccatiOp Atilde Btilde Q R PX - PX =
      Q + Atilde.adjoint ∘L PX ∘L Wt ∘L Atilde - PX := by
    simpa only [Nt, Wt, controlGram_def] using
      congrArg (· - PX) (riccatiOp_eq_woodbury Atilde Btilde Q hPX hμ hR).2
  have hwood2 : riccatiOp A B Q R PX - PX = Q + A.adjoint ∘L PX ∘L W ∘L A - PX := by
    simpa only [N, W, controlGram_def] using
      congrArg (· - PX) (riccatiOp_eq_woodbury A B Q hPX hμ hR).2
  rw [hwood1, hwood2]
  have hAt : Atilde = A + ΔA := (add_sub_cancel A Atilde).symm
  have hAt_adj : Atilde.adjoint = A.adjoint + ΔA.adjoint := by rw [← map_add, add_sub_cancel]
  have hwt_split : A.adjoint ∘L PX ∘L Wt ∘L A - A.adjoint ∘L PX ∘L W ∘L A =
      -(A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A) := by
    have h1 : A.adjoint ∘L PX ∘L Wt ∘L A - A.adjoint ∘L PX ∘L W ∘L A =
        -(A.adjoint ∘L PX ∘L (W - Wt) ∘L A) := by
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    rw [h1, hW_diff]; simp only [ContinuousLinearMap.comp_assoc]
  calc (Q + Atilde.adjoint ∘L PX ∘L Wt ∘L Atilde - PX) -
          (Q + A.adjoint ∘L PX ∘L W ∘L A - PX)
      = (A.adjoint + ΔA.adjoint) ∘L PX ∘L Wt ∘L (A + ΔA) -
          A.adjoint ∘L PX ∘L W ∘L A := by nth_rw 1 [hAt_adj, hAt]; abel
    _ = (A.adjoint ∘L PX ∘L Wt ∘L A - A.adjoint ∘L PX ∘L W ∘L A) +
          A.adjoint ∘L (PX ∘L Wt) ∘L ΔA +
          ΔA.adjoint ∘L (PX ∘L Wt) ∘L A +
          ΔA.adjoint ∘L (PX ∘L Wt) ∘L ΔA := by
        simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.comp_assoc]; abel
    _ = -(A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A) +
          A.adjoint ∘L (PX ∘L Wt) ∘L ΔA +
          ΔA.adjoint ∘L (PX ∘L Wt) ∘L A +
          ΔA.adjoint ∘L (PX ∘L Wt) ∘L ΔA := by rw [hwt_split]

/-- **Proposition 15 (`proof_riccati_bound.tex`, line 248):**
For `0 < μ`, `μ • 1 ≤ R`, `0 ≤ P + X`, and `‖A - Atilde‖ ≤ ε`,
`‖(riccatiOp Atilde Btilde Q R (P + X) - (P + X)) - (riccatiOp A B Q R (P + X) - (P + X))‖ ≤`
`‖A‖ ^ 2 * ‖P + X‖ ^ 2 * ‖controlGram Btilde R - controlGram B R‖ + 2 * ‖A‖ * ‖P + X‖ * ε +`
`‖P + X‖ * ε ^ 2`. -/
theorem norm_riccatiDiff_sub_le (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) {R : U →L[ℝ] U} {P X : H₁ →L[ℝ] H₁} {μ ε : ℝ}
    (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (hPX : 0 ≤ P + X) (hA_err : ‖A - Atilde‖ ≤ ε) :
    ‖(riccatiOp Atilde Btilde Q R (P + X) - (P + X)) -
        (riccatiOp A B Q R (P + X) - (P + X))‖ ≤
      ‖A‖ ^ 2 * ‖P + X‖ ^ 2 * ‖controlGram Btilde R - controlGram B R‖ +
        2 * ‖A‖ * ‖P + X‖ * ε + ‖P + X‖ * ε ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hA_err
  set PX := P + X
  set N := controlGram B R
  set Nt := controlGram Btilde R
  set W := Ring.inverse (1 + N ∘L PX)
  set Wt := Ring.inverse (1 + Nt ∘L PX)
  set ΔA := Atilde - A
  set ΔN := Nt - N
  have hPXW : ‖PX ∘L W‖ ≤ ‖PX‖ :=
    ContinuousLinearMap.norm_comp_ringInverse_one_add_comp_le (nonneg_controlGram B hμ hR) hPX
  have hPXWt : ‖PX ∘L Wt‖ ≤ ‖PX‖ :=
    ContinuousLinearMap.norm_comp_ringInverse_one_add_comp_le (nonneg_controlGram Btilde hμ hR) hPX
  have hΔA : ‖ΔA‖ ≤ ε := by rwa [norm_sub_rev]
  have hb1 : ‖A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A‖ ≤
      ‖A‖ ^ 2 * ‖PX‖ ^ 2 * ‖ΔN‖ := by
    calc ‖A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A‖
        ≤ ‖A.adjoint‖ * ‖PX ∘L W‖ * ‖ΔN‖ * ‖PX ∘L Wt‖ * ‖A‖ := opNorm_comp5_le _ _ _ _ _
      _ = ‖A‖ * ‖PX ∘L W‖ * ‖ΔN‖ * ‖PX ∘L Wt‖ * ‖A‖ := by rw [norm_adjoint_eq]
      _ ≤ ‖A‖ * ‖PX‖ * ‖ΔN‖ * ‖PX‖ * ‖A‖ := by gcongr
      _ = ‖A‖ ^ 2 * ‖PX‖ ^ 2 * ‖ΔN‖ := by ring
  have hb2 : ‖A.adjoint ∘L (PX ∘L Wt) ∘L ΔA‖ ≤ ‖A‖ * ‖PX‖ * ε := by
    calc ‖A.adjoint ∘L (PX ∘L Wt) ∘L ΔA‖
        ≤ ‖A.adjoint‖ * ‖PX ∘L Wt‖ * ‖ΔA‖ := opNorm_comp3_le _ _ _
      _ = ‖A‖ * ‖PX ∘L Wt‖ * ‖ΔA‖ := by rw [norm_adjoint_eq]
      _ ≤ ‖A‖ * ‖PX‖ * ε := by gcongr
  have hb3 : ‖ΔA.adjoint ∘L (PX ∘L Wt) ∘L A‖ ≤ ‖A‖ * ‖PX‖ * ε := by
    calc ‖ΔA.adjoint ∘L (PX ∘L Wt) ∘L A‖
        ≤ ‖ΔA.adjoint‖ * ‖PX ∘L Wt‖ * ‖A‖ := opNorm_comp3_le _ _ _
      _ = ‖ΔA‖ * ‖PX ∘L Wt‖ * ‖A‖ := by rw [norm_adjoint_eq]
      _ ≤ ε * ‖PX‖ * ‖A‖ := by gcongr
      _ = ‖A‖ * ‖PX‖ * ε := by ring
  have hb4 : ‖ΔA.adjoint ∘L (PX ∘L Wt) ∘L ΔA‖ ≤ ‖PX‖ * ε ^ 2 := by
    calc ‖ΔA.adjoint ∘L (PX ∘L Wt) ∘L ΔA‖
        ≤ ‖ΔA.adjoint‖ * ‖PX ∘L Wt‖ * ‖ΔA‖ := opNorm_comp3_le _ _ _
      _ = ‖ΔA‖ * ‖PX ∘L Wt‖ * ‖ΔA‖ := by rw [norm_adjoint_eq]
      _ ≤ ε * ‖PX‖ * ε := by gcongr
      _ = ‖PX‖ * ε ^ 2 := by ring
  rw [riccatiDiff_sub_eq A Atilde B Btilde Q hμ hR hPX]
  have htri : ‖-(A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A) +
      A.adjoint ∘L (PX ∘L Wt) ∘L ΔA + ΔA.adjoint ∘L (PX ∘L Wt) ∘L A +
      ΔA.adjoint ∘L (PX ∘L Wt) ∘L ΔA‖ ≤
      ‖A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A‖ +
      ‖A.adjoint ∘L (PX ∘L Wt) ∘L ΔA‖ + ‖ΔA.adjoint ∘L (PX ∘L Wt) ∘L A‖ +
      ‖ΔA.adjoint ∘L (PX ∘L Wt) ∘L ΔA‖ := by
    have h1 := norm_add_le (-(A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A) +
      A.adjoint ∘L (PX ∘L Wt) ∘L ΔA + ΔA.adjoint ∘L (PX ∘L Wt) ∘L A)
      (ΔA.adjoint ∘L (PX ∘L Wt) ∘L ΔA)
    have h2 := norm_add_le (-(A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A) +
      A.adjoint ∘L (PX ∘L Wt) ∘L ΔA) (ΔA.adjoint ∘L (PX ∘L Wt) ∘L A)
    have h3 := norm_add_le (-(A.adjoint ∘L (PX ∘L W) ∘L ΔN ∘L (PX ∘L Wt) ∘L A))
      (A.adjoint ∘L (PX ∘L Wt) ∘L ΔA)
    rw [norm_neg] at h3
    linarith
  linarith

/-- **Proposition 16:**
For `0 < μ`, `μ • 1 ≤ R`, `X ∈ riccatiPerturbationSet P` with `‖X‖ ≤ ν`, `ν ≤ 1 / 2`,
`‖A - Atilde‖ ≤ ε`, `‖B - Btilde‖ ≤ ε`, `ε ≤ ‖B‖`, and `gelfandRadius L < ρ < 1`,
`‖Φ X‖ ≤ ((L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *`
`(‖L‖ ^ 2 * ‖controlGram B R‖ * ν ^ 2 +`
`3 * ε * (‖P‖ + 1) ^ 2 * (‖A‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) * (‖B‖ + 1))`. -/
theorem norm_riccatiFixedPointOp_le (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P X : H₁ →L[ℝ] H₁} {μ ν ε ρ : ℝ}
    (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hX : X ∈ riccatiPerturbationSet P) (hX_norm : ‖X‖ ≤ ν) (hν_half : ν ≤ 1 / 2)
    (hA_err : ‖A - Atilde‖ ≤ ε) (hB_err : ‖B - Btilde‖ ≤ ε) (hε_B : ε ≤ ‖B‖)
    (hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ) (hρ1 : ρ < 1) :
    ‖riccatiFixedPointOp A Atilde B Btilde R P X‖ ≤
      (((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
        (‖A + B ∘L riccatiGain A B R P‖ ^ 2 * ‖controlGram B R‖ * ν ^ 2 +
          3 * ε * (‖P‖ + 1) ^ 2 * (‖A‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) * (‖B‖ + 1)) := by
  set L := A + B ∘L riccatiGain A B R P
  set N := controlGram B R
  set Cτ := (L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hA_err
  have hρ0 : 0 < ρ := (gelfandRadius_nonneg L).trans_lt hL_rad
  have hCτ0 : 0 ≤ Cτ := div_nonneg (sq_nonneg _) (by nlinarith)
  have hstein : ‖ContinuousLinearMap.steinInv L‖ ≤ Cτ :=
    ContinuousLinearMap.norm_steinInv_le_of_gelfandRadius_lt hL_rad hρ1
  have hPX_norm : ‖P + X‖ ≤ ‖P‖ + 1 := by
    calc ‖P + X‖ ≤ ‖P‖ + ‖X‖ := norm_add_le P X
      _ ≤ ‖P‖ + 1 := by linarith
  have hrem : ‖riccatiRemainder A B R P X‖ ≤ ‖L‖ ^ 2 * ‖N‖ * ν ^ 2 := by
    calc ‖riccatiRemainder A B R P X‖ ≤ ‖L‖ ^ 2 * ‖X‖ ^ 2 * ‖N‖ :=
          norm_riccatiRemainder_le A B hμ hR hX
      _ ≤ ‖L‖ ^ 2 * ν ^ 2 * ‖N‖ := by gcongr
      _ = ‖L‖ ^ 2 * ‖N‖ * ν ^ 2 := by ring
  have hdiff : ‖(riccatiOp Atilde Btilde 0 R (P + X) - (P + X)) -
      (riccatiOp A B 0 R (P + X) - (P + X))‖ ≤
      3 * ε * (‖P‖ + 1) ^ 2 * (‖A‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) * (‖B‖ + 1) := by
    have hd1 := norm_riccatiDiff_sub_le A Atilde B Btilde 0 hμ hR hX.2 hA_err
    have hdN := norm_controlGram_sub_le B Btilde R hB_err hε_B
    set a := ‖A‖; set p := ‖P‖ + 1; set b := ‖B‖; set r := ‖Ring.inverse R‖
    have ha : 0 ≤ a := norm_nonneg A; have hp : 1 ≤ p := by linarith [norm_nonneg P]
    have hb : 0 ≤ b := norm_nonneg B; have hr : 0 ≤ r := norm_nonneg (Ring.inverse R)
    have hpoly : 3 * a ^ 2 * b * r + 2 * a + b ≤ 3 * (a + 1) ^ 2 * (b + 1) * (r + 1) := by
      have : 0 ≤ 3 * a ^ 2 * b + 3 * a ^ 2 * r + 3 * a ^ 2 + 6 * a * b * r + 6 * a * b +
          6 * a * r + 4 * a + 3 * b * r + 2 * b + 3 * r + 3 := by positivity
      linarith [show 3 * (a + 1) ^ 2 * (b + 1) * (r + 1) - (3 * a ^ 2 * b * r + 2 * a + b) =
        3 * a ^ 2 * b + 3 * a ^ 2 * r + 3 * a ^ 2 + 6 * a * b * r + 6 * a * b + 6 * a * r +
          4 * a + 3 * b * r + 2 * b + 3 * r + 3 by ring]
    calc ‖(riccatiOp Atilde Btilde 0 R (P + X) - (P + X)) -
            (riccatiOp A B 0 R (P + X) - (P + X))‖
        ≤ a ^ 2 * ‖P + X‖ ^ 2 * ‖controlGram Btilde R - N‖ +
            2 * a * ‖P + X‖ * ε + ‖P + X‖ * ε ^ 2 := hd1
      _ ≤ a ^ 2 * p ^ 2 * (3 * ε * r * b) + 2 * a * p * ε + p * (ε * b) := by
          have : ε ^ 2 ≤ ε * b := by nlinarith
          gcongr
      _ = ε * p * (3 * a ^ 2 * p * b * r + (2 * a + b)) := by ring
      _ ≤ ε * p * (3 * a ^ 2 * p * b * r + p * (2 * a + b)) := by
          have : 0 ≤ ε * p := by positivity
          have : 2 * a + b ≤ p * (2 * a + b) := by nlinarith
          gcongr
      _ = ε * p ^ 2 * (3 * a ^ 2 * b * r + 2 * a + b) := by ring
      _ ≤ ε * p ^ 2 * (3 * (a + 1) ^ 2 * (b + 1) * (r + 1)) := by
          have : 0 ≤ ε * p ^ 2 := by positivity
          gcongr
      _ = 3 * ε * p ^ 2 * (a + 1) ^ 2 * (r + 1) * (b + 1) := by ring
  rw [riccatiFixedPointOp_def]
  calc ‖ContinuousLinearMap.steinInv L
          ((riccatiOp Atilde Btilde 0 R (P + X) - (P + X)) -
            (riccatiOp A B 0 R (P + X) - (P + X)) -
            riccatiRemainder A B R P X)‖
      ≤ ‖ContinuousLinearMap.steinInv L‖ *
          ‖(riccatiOp Atilde Btilde 0 R (P + X) - (P + X)) -
            (riccatiOp A B 0 R (P + X) - (P + X)) -
            riccatiRemainder A B R P X‖ := (ContinuousLinearMap.steinInv L).le_opNorm _
    _ ≤ Cτ * (‖(riccatiOp Atilde Btilde 0 R (P + X) - (P + X)) -
          (riccatiOp A B 0 R (P + X) - (P + X))‖ + ‖riccatiRemainder A B R P X‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ Cτ * (3 * ε * (‖P‖ + 1) ^ 2 * (‖A‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) * (‖B‖ + 1) +
          ‖L‖ ^ 2 * ‖N‖ * ν ^ 2) := by gcongr
    _ = Cτ * (‖L‖ ^ 2 * ‖N‖ * ν ^ 2 +
          3 * ε * (‖P‖ + 1) ^ 2 * (‖A‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) * (‖B‖ + 1)) := by ring


end NormBounds

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` Sign Counterexample -/

section ConcreteCounterexamples

private lemma diagFinTwo_nonneg'' {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤
      ContinuousLinearMap.diagFinTwo d₀ d₁ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp [ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]; ring
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma adjoint_diagFinTwo'' (d₀ d₁ : ℝ) :
    (ContinuousLinearMap.diagFinTwo d₀ d₁).adjoint = ContinuousLinearMap.diagFinTwo d₀ d₁ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp [ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]; ring

/-- **Counterexample to the sign typo `X = P - Ptilde` in
(`proof_riccati_bound.tex`, line 72):** on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 1)`, explicit operators `(A, Ã, B, B̃, Q, R, P, P̃)` satisfy every
hypothesis of Proposition 11 (`0 ≤ P`, `1 ≤ R`, `riccatiOp A B Q R P = P`,
`gelfandRadius (A + B ∘L riccatiGain A B R P) < 1`, `0 ≤ Q`, `0 ≤ P̃`,
`riccatiOp Ã B̃ Q R P̃ = P̃`, `IsDetectable Ã Q`) and `P - P̃ ∈ riccatiPerturbationSet P`,
yet `riccatiFixedPointOp A Ã B B̃ R P (P - P̃) ≠ P - P̃`. -/
theorem exists_counterexample_riccatiFixedPointOp_sign :
    ∃ (A Atilde : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (B Btilde : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Q P Ptilde : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      0 ≤ P ∧ (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ R ∧
      riccatiOp A B Q R P = P ∧
      gelfandRadius (A + B ∘L riccatiGain A B R P) < 1 ∧
      0 ≤ Q ∧ 0 ≤ Ptilde ∧
      riccatiOp Atilde Btilde Q R Ptilde = Ptilde ∧
      IsDetectable Atilde Q ∧
      P - Ptilde ∈ riccatiPerturbationSet P ∧
      riccatiFixedPointOp A Atilde B Btilde R P (P - Ptilde) ≠ P - Ptilde := by
  let A := ContinuousLinearMap.diagFinTwo 0 0
  let Atilde := ContinuousLinearMap.diagFinTwo (1 / 2 : ℝ) 0
  let B := inclFstFinTwo
  let Btilde : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  let Q := ContinuousLinearMap.diagFinTwo 3 1
  let P := ContinuousLinearMap.diagFinTwo 3 1
  let Ptilde := ContinuousLinearMap.diagFinTwo 4 1
  let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
  refine ⟨A, Atilde, B, Btilde, Q, P, Ptilde, R, ?_⟩
  have hP0 : 0 ≤ P := diagFinTwo_nonneg'' (by norm_num) zero_le_one
  have hQ0 : 0 ≤ Q := diagFinTwo_nonneg'' (by norm_num) zero_le_one
  have hPt0 : 0 ≤ Ptilde := diagFinTwo_nonneg'' (by norm_num) zero_le_one
  have hA0 : A = 0 := by
    ext x i; fin_cases i <;> simp [A, ContinuousLinearMap.diagFinTwo_apply]
  have hdare : riccatiOp A B Q R P = P := by
    rw [hA0]
    ext x i; fin_cases i <;> simp [riccatiOp_apply, Q, P, ContinuousLinearMap.diagFinTwo_apply]
  have hL_zero : A + B ∘L riccatiGain A B R P = 0 := by
    rw [hA0]
    ext x i; fin_cases i <;> simp [riccatiGain_apply]
  have hL : gelfandRadius (A + B ∘L riccatiGain A B R P) < 1 := by
    rw [hL_zero, gelfandRadius_zero]; exact zero_lt_one
  have hPt_dare : riccatiOp Atilde Btilde Q R Ptilde = Ptilde := by
    ext x i; fin_cases i
    · simp [riccatiOp_apply, Btilde, Q, Atilde, Ptilde, adjoint_diagFinTwo'']; ring
    · simp [riccatiOp_apply, Btilde, Q, Atilde, Ptilde, adjoint_diagFinTwo'']
  have hQ_lb :
      (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ Q := by
    have hdiff : Q - (1 : ℝ) • 1 = ContinuousLinearMap.diagFinTwo 2 0 := by
      ext x i; fin_cases i <;> simp [Q, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [← sub_nonneg, hdiff]
    exact diagFinTwo_nonneg'' (by norm_num) le_rfl
  have hDet : IsDetectable Atilde Q := isDetectable_of_smul_one_le Atilde zero_lt_one hQ_lb
  have hmem : P - Ptilde ∈ riccatiPerturbationSet P := by
    refine (mem_riccatiPerturbationSet_iff P (P - Ptilde)).mpr
      ⟨(isSelfAdjoint_of_nonneg' hP0).sub (isSelfAdjoint_of_nonneg' hPt0), ?_⟩
    have hsum : P + (P - Ptilde) = ContinuousLinearMap.diagFinTwo 2 1 := by
      ext x i; fin_cases i <;> simp [P, Ptilde, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [hsum]
    exact diagFinTwo_nonneg'' (by norm_num) zero_le_one
  have hR_mu :
      (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ R := by
    simp [R]
  have hnot : riccatiFixedPointOp A Atilde B Btilde R P (P - Ptilde) ≠ P - Ptilde := by
    intro hfix
    obtain ⟨_, _, huniq⟩ := eq_sub_of_riccatiFixedPointOp_eq_self A Atilde B Btilde Q
      hP0 zero_lt_one hR_mu hdare hL hQ0 hPt0 hPt_dare hDet
    have heq := huniq (P - Ptilde) hmem hfix
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun heq (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)))
    simp only [sub_apply, P, Ptilde, ContinuousLinearMap.diagFinTwo_apply,
      WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero] at hval
    norm_num at hval
  exact ⟨hP0, le_rfl, hdare, hL, hQ0, hPt0, hPt_dare, hDet, hmem, hnot⟩

end ConcreteCounterexamples

end Papers.arxiv_2403_02811.KoopmanLQR
