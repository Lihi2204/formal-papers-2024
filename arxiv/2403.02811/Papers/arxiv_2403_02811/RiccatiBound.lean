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


public import Papers.arxiv_2403_02811.RiccatiPerturbation

import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Contraction and Perturbation Rate for the Discrete-Time Algebraic Riccati Operator

Continuation of `Papers.arxiv_2403_02811.RiccatiPerturbation` formalizing Section 5.3 and
Appendix F (`document.tex` and `proof_riccati_bound.tex`) of
Caldarelli, Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras, and Rosasco, *Linear quadratic
control of nonlinear systems with Koopman operator learning and the Nyström method*
(`arXiv:2403.02811`), on arbitrary complete real Hilbert spaces `H₁` and `U`.

## Main declarations

- `norm_riccatiFixedPointOp_sub_le`: local Lipschitz estimate for the Riccati fixed-point map
  (`Proposition 17`, ).
- `riccatiBallRadius`, `riccatiBallRadius_def`, `riccatiFixedPointOp_mem_ball`: perturbation ball
  radius and self-mapping property (`Lemma 18`, ).
- `contractingWith_riccatiFixedPointOp`: Banach contraction on the complete closed ball
  (`Lemma 19`, ).
- `norm_riccatiOp_sub_le`: Riccati operator perturbation bound
  (`Lemma 7`, ).
- `witness_riccatiOp_sub_le_finTwo`: two-dimensional non-vacuity witness jointly satisfying
  all hypotheses and conclusions.
- `exists_counterexample_riccatiBound_strict_and_constants`: counterexample witnessing the
  strict spectral-radius condition `ρ(L) < ζ`, `‖Ñ‖ ≤ 4‖N‖` under `ε ≤ ‖B‖`, and the
  dropped factor `6` in `proof_riccati_bound.tex`.

## Source correspondence

*  (`proof_riccati_bound.tex`, lines 309–398):
  `Papers.arxiv_2403_02811.KoopmanLQR.norm_riccatiFixedPointOp_sub_le`.
*  (`proof_riccati_bound.tex`, lines 402–454):
  `Papers.arxiv_2403_02811.KoopmanLQR.riccatiBallRadius`,
  `Papers.arxiv_2403_02811.KoopmanLQR.riccatiFixedPointOp_mem_ball`.
*  (`proof_riccati_bound.tex`, lines 455–485):
  `Papers.arxiv_2403_02811.KoopmanLQR.contractingWith_riccatiFixedPointOp`.
*  (`document.tex`, lines 699–717):
  `Papers.arxiv_2403_02811.KoopmanLQR.norm_riccatiOp_sub_le`.

## Formalization notes

1. **Dropped `\tilde{N}` and proof constant `12` vs `32` in
   (`proof_riccati_bound.tex`, lines 313, 358–367, 391, 395)**: line 313 states constant `32`,
   whereas lines 358, 362, and 366 replace `\tilde{N}` by `N` (omitting the factor `4` from
   `‖\tilde{N}‖ ≤ 4 ‖B‖^2 ‖R⁻¹‖` under `ε ≤ ‖B‖`, which yields `30 ≤ 32`) and lines 391 and 395
   conclude with `12` (`exists_counterexample_riccatiBound_strict_and_constants`).
2. **Numerical constant in contraction threshold (`proof_riccati_bound.tex`, lines 459, 469, 483,
   489; `document.tex`, lines 705, 708)**: line 469 omits the factor `6` from `ν = 6 ε ...`
   (line 406) and carries `12` (line 395) instead of `32` (line 313), giving `6 * 32 = 192` in
   the denominator threshold (`1 / 192 ≤ 1 / 12`); line 705 also writes `ρ(L) ≤ ζ < 1`, whereas
   finiteness of `τ(L, ζ)` requires strict `ρ(L) < ζ` (as in `proof_riccati_bound.tex`, line
   190) (`exists_counterexample_riccatiBound_strict_and_constants`).
-/

public section
noncomputable section

namespace Papers.arxiv_2403_02811.KoopmanLQR

open Filter Topology
open scoped NNReal InnerProductSpace RealInnerProductSpace

section ContractionAndRate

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

private lemma norm_riccatiRemainder_sub_le (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P X₁ X₂ : H₁ →L[ℝ] H₁} {μ ν : ℝ}
    (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hX₁ : X₁ ∈ riccatiPerturbationSet P) (hX₁_norm : ‖X₁‖ ≤ ν)
    (hX₂ : X₂ ∈ riccatiPerturbationSet P) (hX₂_norm : ‖X₂‖ ≤ ν)
    (hν_N : ν * ‖controlGram B R‖ ≤ 1) :
    ‖riccatiRemainder A B R P X₁ - riccatiRemainder A B R P X₂‖ ≤
      3 * (‖A + B ∘L riccatiGain A B R P‖ ^ 2 * ν * ‖controlGram B R‖ * ‖X₁ - X₂‖) := by
  obtain ⟨_, hX₁_nn⟩ := (mem_riccatiPerturbationSet_iff P X₁).mp hX₁
  obtain ⟨_, hX₂_nn⟩ := (mem_riccatiPerturbationSet_iff P X₂).mp hX₂
  have hν0 : 0 ≤ ν := (norm_nonneg X₁).trans hX₁_norm
  set L := A + B ∘L riccatiGain A B R P
  set N := controlGram B R
  set W₁ := Ring.inverse (1 + N ∘L (P + X₁))
  set W₂ := Ring.inverse (1 + N ∘L (P + X₂))
  set M₁ := W₁ ∘L N
  set M₂ := W₂ ∘L N
  have hN : 0 ≤ N := nonneg_controlGram B hμ hR
  have h1 : IsUnit (1 + N ∘L (P + X₁)) :=
    ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hN hX₁_nn
  have h2 : IsUnit (1 + N ∘L (P + X₂)) :=
    ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hN hX₂_nn
  have h1' : IsUnit (1 + N * (P + X₁)) := by simpa only [ContinuousLinearMap.mul_def] using h1
  have h2' : IsUnit (1 + N * (P + X₂)) := by simpa only [ContinuousLinearMap.mul_def] using h2
  have hM₁ : ‖M₁‖ ≤ ‖N‖ := ContinuousLinearMap.norm_ringInverse_one_add_comp_comp_le hX₁_nn hN
  have hM₂ : ‖M₂‖ ≤ ‖N‖ := ContinuousLinearMap.norm_ringInverse_one_add_comp_comp_le hX₂_nn hN
  have hM_diff : M₁ - M₂ = M₁ ∘L (X₂ - X₁) ∘L M₂ := by
    have hsub : (1 + N * (P + X₂)) - (1 + N * (P + X₁)) = N * (X₂ - X₁) := by
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_sub]; abel
    have hW₂_rmul : (1 + N * (P + X₂)) * W₂ = 1 := Ring.mul_inverse_cancel _ h2'
    have hW₁_lmul : W₁ * (1 + N * (P + X₁)) = 1 := Ring.inverse_mul_cancel _ h1'
    have hW : W₁ - W₂ = W₁ ∘L N ∘L (X₂ - X₁) ∘L W₂ := by
      calc W₁ - W₂ = W₁ * ((1 + N * (P + X₂)) * W₂) - (W₁ * (1 + N * (P + X₁))) * W₂ := by
            rw [hW₂_rmul, mul_one, hW₁_lmul, one_mul]
        _ = W₁ * ((1 + N * (P + X₂)) - (1 + N * (P + X₁))) * W₂ := by noncomm_ring
        _ = W₁ ∘L N ∘L (X₂ - X₁) ∘L W₂ := by
            rw [hsub]; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    calc M₁ - M₂ = (W₁ - W₂) ∘L N := by simp only [M₁, M₂, ContinuousLinearMap.sub_comp]
      _ = M₁ ∘L (X₂ - X₁) ∘L M₂ := by rw [hW]; simp only [M₁, M₂, ContinuousLinearMap.comp_assoc]
  have hmid : X₁ ∘L M₁ ∘L X₁ - X₂ ∘L M₂ ∘L X₂ =
      (X₁ - X₂) ∘L M₁ ∘L X₁ + X₂ ∘L M₁ ∘L (X₁ - X₂) + X₂ ∘L (M₁ - M₂) ∘L X₂ := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
  have hmid_norm : ‖X₁ ∘L M₁ ∘L X₁ - X₂ ∘L M₂ ∘L X₂‖ ≤ 3 * (ν * ‖N‖ * ‖X₁ - X₂‖) := by
    rw [hmid]
    have ht1 : ‖(X₁ - X₂) ∘L M₁ ∘L X₁‖ ≤ ν * ‖N‖ * ‖X₁ - X₂‖ := by
      calc ‖(X₁ - X₂) ∘L M₁ ∘L X₁‖ ≤ ‖X₁ - X₂‖ * ‖M₁‖ * ‖X₁‖ := opNorm_comp3_le _ _ _
        _ ≤ ‖X₁ - X₂‖ * ‖N‖ * ν := by gcongr
        _ = ν * ‖N‖ * ‖X₁ - X₂‖ := by ring
    have ht2 : ‖X₂ ∘L M₁ ∘L (X₁ - X₂)‖ ≤ ν * ‖N‖ * ‖X₁ - X₂‖ := by
      calc ‖X₂ ∘L M₁ ∘L (X₁ - X₂)‖ ≤ ‖X₂‖ * ‖M₁‖ * ‖X₁ - X₂‖ := opNorm_comp3_le _ _ _
        _ ≤ ν * ‖N‖ * ‖X₁ - X₂‖ := by gcongr
    have ht3 : ‖X₂ ∘L (M₁ - M₂) ∘L X₂‖ ≤ ν * ‖N‖ * ‖X₁ - X₂‖ := by
      rw [hM_diff]
      have h5 : ‖X₂ ∘L (M₁ ∘L (X₂ - X₁) ∘L M₂) ∘L X₂‖ ≤
          ‖X₂‖ * ‖M₁‖ * ‖X₂ - X₁‖ * ‖M₂‖ * ‖X₂‖ := by
        simpa only [ContinuousLinearMap.comp_assoc] using opNorm_comp5_le X₂ M₁ (X₂ - X₁) M₂ X₂
      calc ‖X₂ ∘L (M₁ ∘L (X₂ - X₁) ∘L M₂) ∘L X₂‖
          ≤ ‖X₂‖ * ‖M₁‖ * ‖X₂ - X₁‖ * ‖M₂‖ * ‖X₂‖ := h5
        _ ≤ ν * ‖N‖ * ‖X₁ - X₂‖ * ‖N‖ * ν := by rw [norm_sub_rev]; gcongr
        _ = (ν * ‖N‖) * (ν * ‖N‖ * ‖X₁ - X₂‖) := by ring
        _ ≤ 1 * (ν * ‖N‖ * ‖X₁ - X₂‖) := by
            have : 0 ≤ ν * ‖N‖ * ‖X₁ - X₂‖ := by positivity
            gcongr
        _ = ν * ‖N‖ * ‖X₁ - X₂‖ := one_mul _
    linarith [norm_add_le ((X₁ - X₂) ∘L M₁ ∘L X₁ + X₂ ∘L M₁ ∘L (X₁ - X₂))
      (X₂ ∘L (M₁ - M₂) ∘L X₂), norm_add_le ((X₁ - X₂) ∘L M₁ ∘L X₁) (X₂ ∘L M₁ ∘L (X₁ - X₂))]
  have hrem_eq : riccatiRemainder A B R P X₁ - riccatiRemainder A B R P X₂ =
      L.adjoint ∘L (X₁ ∘L M₁ ∘L X₁ - X₂ ∘L M₂ ∘L X₂) ∘L L := by
    simp only [riccatiRemainder_def, L, N, M₁, M₂, W₁, W₂, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc]
  rw [hrem_eq]
  calc ‖L.adjoint ∘L (X₁ ∘L M₁ ∘L X₁ - X₂ ∘L M₂ ∘L X₂) ∘L L‖
      ≤ ‖L.adjoint‖ * ‖X₁ ∘L M₁ ∘L X₁ - X₂ ∘L M₂ ∘L X₂‖ * ‖L‖ := opNorm_comp3_le _ _ _
    _ = ‖L‖ * ‖X₁ ∘L M₁ ∘L X₁ - X₂ ∘L M₂ ∘L X₂‖ * ‖L‖ := by rw [norm_adjoint_eq]
    _ ≤ ‖L‖ * (3 * (ν * ‖N‖ * ‖X₁ - X₂‖)) * ‖L‖ := by gcongr
    _ = 3 * (‖L‖ ^ 2 * ν * ‖N‖ * ‖X₁ - X₂‖) := by ring

private lemma norm_comp_ringInverse_one_add_comp_sub_le
    {N PX₁ PX₂ : H₁ →L[ℝ] H₁} {C_N C_P : ℝ}
    (hN : 0 ≤ N) (hPX₁ : 0 ≤ PX₁) (hPX₂ : 0 ≤ PX₂)
    (hN_norm : ‖N‖ ≤ C_N) (hPX₂_norm : ‖PX₂‖ ≤ C_P)
    (hW₁_norm : ‖Ring.inverse (1 + N ∘L PX₁)‖ ≤ 2 * C_P) (hCP : 0 ≤ C_P) :
    ‖PX₁ ∘L Ring.inverse (1 + N ∘L PX₁) - PX₂ ∘L Ring.inverse (1 + N ∘L PX₂)‖ ≤
      (2 * C_P + 2 * C_P ^ 2 * C_N) * ‖PX₁ - PX₂‖ := by
  have hCN : 0 ≤ C_N := (norm_nonneg N).trans hN_norm
  set W₁ := Ring.inverse (1 + N ∘L PX₁)
  set W₂ := Ring.inverse (1 + N ∘L PX₂)
  have h1 : IsUnit (1 + N ∘L PX₁) := ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hN hPX₁
  have h2 : IsUnit (1 + N ∘L PX₂) := ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hN hPX₂
  have h1' : IsUnit (1 + N * PX₁) := by simpa only [ContinuousLinearMap.mul_def] using h1
  have h2' : IsUnit (1 + N * PX₂) := by simpa only [ContinuousLinearMap.mul_def] using h2
  have hPX₂W₂ : ‖PX₂ ∘L W₂‖ ≤ C_P :=
    (ContinuousLinearMap.norm_comp_ringInverse_one_add_comp_le hN hPX₂).trans hPX₂_norm
  have hW_diff : W₁ - W₂ = W₂ ∘L N ∘L (PX₂ - PX₁) ∘L W₁ := by
    have hsub : (1 + N * PX₂) - (1 + N * PX₁) = N * (PX₂ - PX₁) := by
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_sub]; abel
    have hW₂_lmul : W₂ * (1 + N * PX₂) = 1 := Ring.inverse_mul_cancel _ h2'
    have hW₁_rmul : (1 + N * PX₁) * W₁ = 1 := Ring.mul_inverse_cancel _ h1'
    calc W₁ - W₂ = (W₂ * (1 + N * PX₂)) * W₁ - W₂ * ((1 + N * PX₁) * W₁) := by
          rw [hW₂_lmul, one_mul, hW₁_rmul, mul_one]
      _ = W₂ * ((1 + N * PX₂) - (1 + N * PX₁)) * W₁ := by noncomm_ring
      _ = W₂ ∘L N ∘L (PX₂ - PX₁) ∘L W₁ := by
          rw [hsub]; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hrew : PX₁ ∘L W₁ - PX₂ ∘L W₂ =
      (PX₁ - PX₂) ∘L W₁ + (PX₂ ∘L W₂) ∘L N ∘L (PX₂ - PX₁) ∘L W₁ := by
    calc PX₁ ∘L W₁ - PX₂ ∘L W₂
        = (PX₁ - PX₂) ∘L W₁ + PX₂ ∘L (W₁ - W₂) := by
          simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
      _ = (PX₁ - PX₂) ∘L W₁ + (PX₂ ∘L W₂) ∘L N ∘L (PX₂ - PX₁) ∘L W₁ := by
          rw [hW_diff]; simp only [ContinuousLinearMap.comp_assoc]
  rw [hrew]
  calc ‖(PX₁ - PX₂) ∘L W₁ + (PX₂ ∘L W₂) ∘L N ∘L (PX₂ - PX₁) ∘L W₁‖
      ≤ ‖(PX₁ - PX₂) ∘L W₁‖ + ‖(PX₂ ∘L W₂) ∘L N ∘L (PX₂ - PX₁) ∘L W₁‖ := norm_add_le _ _
    _ ≤ ‖PX₁ - PX₂‖ * ‖W₁‖ + ‖PX₂ ∘L W₂‖ * ‖N‖ * ‖PX₂ - PX₁‖ * ‖W₁‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (opNorm_comp4_le _ _ _ _)
    _ = ‖PX₁ - PX₂‖ * ‖W₁‖ + ‖PX₂ ∘L W₂‖ * ‖N‖ * ‖PX₁ - PX₂‖ * ‖W₁‖ := by rw [norm_sub_rev]
    _ ≤ ‖PX₁ - PX₂‖ * (2 * C_P) + C_P * C_N * ‖PX₁ - PX₂‖ * (2 * C_P) := by gcongr
    _ = (2 * C_P + 2 * C_P ^ 2 * C_N) * ‖PX₁ - PX₂‖ := by ring

private lemma poly_bound_thirty (a p b r : ℝ)
    (ha : 0 ≤ a) (hp : 1 ≤ p) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    12 * a ^ 2 * p ^ 2 * b * r + 30 * a ^ 2 * p ^ 3 * b ^ 3 * r ^ 2 +
      4 * a * p + 16 * a * p ^ 2 * b ^ 2 * r + 2 * p * b + 8 * p ^ 2 * b ^ 3 * r ≤
      30 * (a + 1) ^ 2 * p ^ 3 * (b + 1) ^ 3 * (r + 1) ^ 2 := by
  have hf1 : a ^ 2 * b * r + a + b ≤ (a + 1) ^ 2 * (b + 1) * (r + 1) := by
    have : 0 ≤ a ^ 2 * b + a ^ 2 * r + a ^ 2 + 2 * a * b * r + 2 * a * b + 2 * a * r +
        a + b * r + r + 1 := by positivity
    linarith [show (a + 1) ^ 2 * (b + 1) * (r + 1) = (a ^ 2 * b * r + a + b) +
      (a ^ 2 * b + a ^ 2 * r + a ^ 2 + 2 * a * b * r + 2 * a * b + 2 * a * r +
        a + b * r + r + 1) by ring]
  have hf2 : 1 + b ^ 2 * r ≤ (b + 1) ^ 2 * (r + 1) := by
    have : 0 ≤ b ^ 2 + 2 * b * r + 2 * b + r := by positivity
    linarith [show (b + 1) ^ 2 * (r + 1) = (1 + b ^ 2 * r) +
      (b ^ 2 + 2 * b * r + 2 * b + r) by ring]
  have hmon : (a ^ 2 * b * r + a + b) * (1 + b ^ 2 * r) ≤
      (a + 1) ^ 2 * (b + 1) ^ 3 * (r + 1) ^ 2 := by
    calc (a ^ 2 * b * r + a + b) * (1 + b ^ 2 * r)
        ≤ ((a + 1) ^ 2 * (b + 1) * (r + 1)) * ((b + 1) ^ 2 * (r + 1)) := by gcongr
      _ = (a + 1) ^ 2 * (b + 1) ^ 3 * (r + 1) ^ 2 := by ring
  have hp0 : 0 ≤ p := by linarith
  have hp2 : p ^ 2 ≤ p ^ 3 := by
    calc p ^ 2 = p ^ 2 * 1 := (mul_one _).symm
      _ ≤ p ^ 2 * p := mul_le_mul_of_nonneg_left hp (sq_nonneg p)
      _ = p ^ 3 := by ring
  have hp1 : p ≤ p ^ 3 := by
    have h1p : 1 ≤ p ^ 2 := one_le_pow₀ hp
    calc p = p * 1 := (mul_one _).symm
      _ ≤ p * p ^ 2 := mul_le_mul_of_nonneg_left h1p hp0
      _ = p ^ 3 := by ring
  have h12p : 12 * p ^ 2 ≤ 30 * p ^ 3 := by linarith [sq_nonneg p]
  have h16p : 16 * p ^ 2 ≤ 30 * p ^ 3 := by linarith [sq_nonneg p]
  have h8p : 8 * p ^ 2 ≤ 30 * p ^ 3 := by linarith [sq_nonneg p]
  have h4p : 4 * p ≤ 30 * p ^ 3 := by linarith
  have h2p : 2 * p ≤ 30 * p ^ 3 := by linarith
  have h1 : 12 * a ^ 2 * p ^ 2 * b * r ≤ 30 * p ^ 3 * (a ^ 2 * b * r) := by
    calc 12 * a ^ 2 * p ^ 2 * b * r = (12 * p ^ 2) * (a ^ 2 * b * r) := by ring
      _ ≤ (30 * p ^ 3) * (a ^ 2 * b * r) := mul_le_mul_of_nonneg_right h12p (by positivity)
      _ = 30 * p ^ 3 * (a ^ 2 * b * r) := by ring
  have h2 : 4 * a * p ≤ 30 * p ^ 3 * a := by
    calc 4 * a * p = (4 * p) * a := by ring
      _ ≤ (30 * p ^ 3) * a := mul_le_mul_of_nonneg_right h4p ha
      _ = 30 * p ^ 3 * a := by ring
  have h3 : 16 * a * p ^ 2 * b ^ 2 * r ≤ 30 * p ^ 3 * (a * b ^ 2 * r) := by
    calc 16 * a * p ^ 2 * b ^ 2 * r = (16 * p ^ 2) * (a * b ^ 2 * r) := by ring
      _ ≤ (30 * p ^ 3) * (a * b ^ 2 * r) := mul_le_mul_of_nonneg_right h16p (by positivity)
      _ = 30 * p ^ 3 * (a * b ^ 2 * r) := by ring
  have h4 : 2 * p * b ≤ 30 * p ^ 3 * b := by
    calc 2 * p * b = (2 * p) * b := by ring
      _ ≤ (30 * p ^ 3) * b := mul_le_mul_of_nonneg_right h2p hb
      _ = 30 * p ^ 3 * b := by ring
  have h5 : 8 * p ^ 2 * b ^ 3 * r ≤ 30 * p ^ 3 * (b ^ 3 * r) := by
    calc 8 * p ^ 2 * b ^ 3 * r = (8 * p ^ 2) * (b ^ 3 * r) := by ring
      _ ≤ (30 * p ^ 3) * (b ^ 3 * r) := mul_le_mul_of_nonneg_right h8p (by positivity)
      _ = 30 * p ^ 3 * (b ^ 3 * r) := by ring
  have hp3 : 0 ≤ 30 * p ^ 3 := by positivity
  have hsum6 : 12 * a ^ 2 * p ^ 2 * b * r + 30 * a ^ 2 * p ^ 3 * b ^ 3 * r ^ 2 +
      4 * a * p + 16 * a * p ^ 2 * b ^ 2 * r + 2 * p * b + 8 * p ^ 2 * b ^ 3 * r ≤
      30 * p ^ 3 * (a ^ 2 * b * r) + 30 * a ^ 2 * p ^ 3 * b ^ 3 * r ^ 2 +
        30 * p ^ 3 * a + 30 * p ^ 3 * (a * b ^ 2 * r) +
        30 * p ^ 3 * b + 30 * p ^ 3 * (b ^ 3 * r) :=
    add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 le_rfl) h2) h3) h4) h5
  calc 12 * a ^ 2 * p ^ 2 * b * r + 30 * a ^ 2 * p ^ 3 * b ^ 3 * r ^ 2 +
          4 * a * p + 16 * a * p ^ 2 * b ^ 2 * r + 2 * p * b + 8 * p ^ 2 * b ^ 3 * r
      ≤ 30 * p ^ 3 * ((a ^ 2 * b * r + a + b) * (1 + b ^ 2 * r)) :=
        hsum6.trans_eq (by ring)
    _ ≤ 30 * p ^ 3 * ((a + 1) ^ 2 * (b + 1) ^ 3 * (r + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hmon hp3
    _ = 30 * (a + 1) ^ 2 * p ^ 3 * (b + 1) ^ 3 * (r + 1) ^ 2 := by ring

private lemma norm_riccatiDiff_sub_sub_le (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P X₁ X₂ : H₁ →L[ℝ] H₁} {μ ν ε : ℝ}
    (hP : (1 : H₁ →L[ℝ] H₁) ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hX₁ : X₁ ∈ riccatiPerturbationSet P) (hX₁_norm : ‖X₁‖ ≤ ν)
    (hX₂ : X₂ ∈ riccatiPerturbationSet P) (hX₂_norm : ‖X₂‖ ≤ ν)
    (hν_half : ν ≤ 1 / 2)
    (hA_err : ‖A - Atilde‖ ≤ ε) (hB_err : ‖B - Btilde‖ ≤ ε) (hε_B : ε ≤ ‖B‖) :
    ‖((riccatiOp Atilde Btilde 0 R (P + X₁) - (P + X₁)) -
        (riccatiOp A B 0 R (P + X₁) - (P + X₁))) -
      ((riccatiOp Atilde Btilde 0 R (P + X₂) - (P + X₂)) -
        (riccatiOp A B 0 R (P + X₂) - (P + X₂)))‖ ≤
      30 * (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 3 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2 *
        ‖X₁ - X₂‖ * ε := by
  obtain ⟨hX₁_sa, hX₁_nn⟩ := (mem_riccatiPerturbationSet_iff P X₁).mp hX₁
  obtain ⟨_, hX₂_nn⟩ := (mem_riccatiPerturbationSet_iff P X₂).mp hX₂
  set PX₁ := P + X₁; set PX₂ := P + X₂
  set N := controlGram B R; set Nt := controlGram Btilde R
  set W₁ := Ring.inverse (1 + N ∘L PX₁); set W₂ := Ring.inverse (1 + N ∘L PX₂)
  set Wt₁ := Ring.inverse (1 + Nt ∘L PX₁); set Wt₂ := Ring.inverse (1 + Nt ∘L PX₂)
  set ΔA := Atilde - A; set ΔN := Nt - N
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hA_err
  have hN : 0 ≤ N := nonneg_controlGram B hμ hR
  have hNt : 0 ≤ Nt := nonneg_controlGram Btilde hμ hR
  have hCP : 0 ≤ ‖P‖ + 1 := by linarith [norm_nonneg P]
  have hPX₁_norm : ‖PX₁‖ ≤ ‖P‖ + 1 := (norm_add_le P X₁).trans (by linarith)
  have hPX₂_norm : ‖PX₂‖ ≤ ‖P‖ + 1 := (norm_add_le P X₂).trans (by linarith)
  have hPX_sub : PX₁ - PX₂ = X₁ - X₂ := by simp only [PX₁, PX₂]; abel
  have hW₁_norm : ‖W₁‖ ≤ 2 * (‖P‖ + 1) :=
    (ContinuousLinearMap.norm_ringInverse_one_add_comp_le_two_mul hN
      (half_smul_one_le_add_of_selfAdjoint hP hX₁_sa (hX₁_norm.trans hν_half))).trans (by linarith)
  have hWt₁_norm : ‖Wt₁‖ ≤ 2 * (‖P‖ + 1) :=
    (ContinuousLinearMap.norm_ringInverse_one_add_comp_le_two_mul hNt
      (half_smul_one_le_add_of_selfAdjoint hP hX₁_sa (hX₁_norm.trans hν_half))).trans (by linarith)
  have hPX₂W₂ : ‖PX₂ ∘L W₂‖ ≤ ‖P‖ + 1 :=
    (ContinuousLinearMap.norm_comp_ringInverse_one_add_comp_le hN hX₂_nn).trans hPX₂_norm
  have hPX₁Wt₁ : ‖PX₁ ∘L Wt₁‖ ≤ ‖P‖ + 1 :=
    (ContinuousLinearMap.norm_comp_ringInverse_one_add_comp_le hNt hX₁_nn).trans hPX₁_norm
  have hBt_norm : ‖Btilde‖ ≤ 2 * ‖B‖ := by
    have hdB : ‖Btilde - B‖ ≤ ε := by rwa [norm_sub_rev]
    calc ‖Btilde‖ = ‖B + (Btilde - B)‖ := by rw [add_sub_cancel]
      _ ≤ ‖B‖ + ‖Btilde - B‖ := norm_add_le _ _
      _ ≤ 2 * ‖B‖ := by linarith
  have hNt_norm : ‖Nt‖ ≤ 4 * ‖B‖ ^ 2 * ‖Ring.inverse R‖ := by
    calc ‖Nt‖ ≤ ‖Btilde‖ ^ 2 * ‖Ring.inverse R‖ := norm_controlGram_le Btilde R
      _ ≤ (2 * ‖B‖) ^ 2 * ‖Ring.inverse R‖ := by gcongr
      _ = 4 * ‖B‖ ^ 2 * ‖Ring.inverse R‖ := by ring
  have hΔN_norm : ‖ΔN‖ ≤ 3 * ε * ‖Ring.inverse R‖ * ‖B‖ :=
    norm_controlGram_sub_le B Btilde R hB_err hε_B
  have hΔA_norm : ‖ΔA‖ ≤ ε := by rwa [norm_sub_rev]
  have hPW_lip : ‖PX₁ ∘L W₁ - PX₂ ∘L W₂‖ ≤
      (2 * (‖P‖ + 1) + 2 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) * ‖X₁ - X₂‖ := by
    have h := norm_comp_ringInverse_one_add_comp_sub_le hN hX₁_nn hX₂_nn
      (norm_controlGram_le B R) hPX₂_norm hW₁_norm hCP
    rw [hPX_sub] at h
    exact h.trans_eq (by ring)
  have hPWt_lip : ‖PX₁ ∘L Wt₁ - PX₂ ∘L Wt₂‖ ≤
      (2 * (‖P‖ + 1) + 8 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) * ‖X₁ - X₂‖ := by
    have h := norm_comp_ringInverse_one_add_comp_sub_le hNt hX₁_nn hX₂_nn
      hNt_norm hPX₂_norm hWt₁_norm hCP
    rw [hPX_sub] at h
    exact h.trans_eq (by ring)
  set Y₁ := PX₁ ∘L Wt₁; set Y₂ := PX₂ ∘L Wt₂; set Z₁ := PX₁ ∘L W₁; set Z₂ := PX₂ ∘L W₂
  set T₁ := A.adjoint ∘L (Z₁ - Z₂) ∘L ΔN ∘L Y₁ ∘L A
  set T₂ := A.adjoint ∘L Z₂ ∘L ΔN ∘L (Y₁ - Y₂) ∘L A
  set T₃ := A.adjoint ∘L (Y₁ - Y₂) ∘L ΔA
  set T₄ := ΔA.adjoint ∘L (Y₁ - Y₂) ∘L A
  set T₅ := ΔA.adjoint ∘L (Y₁ - Y₂) ∘L ΔA
  have hdiff_split : ((riccatiOp Atilde Btilde 0 R PX₁ - PX₁) - (riccatiOp A B 0 R PX₁ - PX₁)) -
      ((riccatiOp Atilde Btilde 0 R PX₂ - PX₂) - (riccatiOp A B 0 R PX₂ - PX₂)) =
      -T₁ - T₂ + T₃ + T₄ + T₅ := by
    rw [riccatiDiff_sub_eq A Atilde B Btilde 0 hμ hR hX₁_nn,
      riccatiDiff_sub_eq A Atilde B Btilde 0 hμ hR hX₂_nn]
    simp only [T₁, T₂, T₃, T₄, T₅, Y₁, Y₂, Z₁, Z₂, ΔA, ΔN, N, Nt, W₁, W₂, Wt₁, Wt₂,
      map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc]; abel
  have hb1a : ‖T₁‖ ≤
      (6 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 2 * ‖B‖ * ‖Ring.inverse R‖ +
        6 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 3 * ‖B‖ ^ 3 * ‖Ring.inverse R‖ ^ 2) * ‖X₁ - X₂‖ * ε := by
    calc ‖T₁‖
        ≤ ‖A.adjoint‖ * ‖Z₁ - Z₂‖ * ‖ΔN‖ * ‖Y₁‖ * ‖A‖ := opNorm_comp5_le _ _ _ _ _
      _ = ‖A‖ * ‖Z₁ - Z₂‖ * ‖ΔN‖ * ‖Y₁‖ * ‖A‖ := by rw [norm_adjoint_eq]
      _ ≤ ‖A‖ * ((2 * (‖P‖ + 1) + 2 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) * ‖X₁ - X₂‖) *
            (3 * ε * ‖Ring.inverse R‖ * ‖B‖) * (‖P‖ + 1) * ‖A‖ := by gcongr
      _ = (6 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 2 * ‖B‖ * ‖Ring.inverse R‖ +
            6 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 3 * ‖B‖ ^ 3 * ‖Ring.inverse R‖ ^ 2) * ‖X₁ - X₂‖ * ε := by
          ring
  have hb1b : ‖T₂‖ ≤
      (6 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 2 * ‖B‖ * ‖Ring.inverse R‖ +
        24 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 3 * ‖B‖ ^ 3 * ‖Ring.inverse R‖ ^ 2) * ‖X₁ - X₂‖ * ε := by
    calc ‖T₂‖
        ≤ ‖A.adjoint‖ * ‖Z₂‖ * ‖ΔN‖ * ‖Y₁ - Y₂‖ * ‖A‖ := opNorm_comp5_le _ _ _ _ _
      _ = ‖A‖ * ‖Z₂‖ * ‖ΔN‖ * ‖Y₁ - Y₂‖ * ‖A‖ := by rw [norm_adjoint_eq]
      _ ≤ ‖A‖ * (‖P‖ + 1) * (3 * ε * ‖Ring.inverse R‖ * ‖B‖) *
            ((2 * (‖P‖ + 1) + 8 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) * ‖X₁ - X₂‖) *
            ‖A‖ := by gcongr
      _ = (6 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 2 * ‖B‖ * ‖Ring.inverse R‖ +
            24 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 3 * ‖B‖ ^ 3 * ‖Ring.inverse R‖ ^ 2) * ‖X₁ - X₂‖ * ε := by
          ring
  have hb2 : ‖T₃‖ ≤
      (2 * ‖A‖ * (‖P‖ + 1) + 8 * ‖A‖ * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) *
        ‖X₁ - X₂‖ * ε := by
    calc ‖T₃‖
        ≤ ‖A.adjoint‖ * ‖Y₁ - Y₂‖ * ‖ΔA‖ := opNorm_comp3_le _ _ _
      _ = ‖A‖ * ‖Y₁ - Y₂‖ * ‖ΔA‖ := by rw [norm_adjoint_eq]
      _ ≤ ‖A‖ * ((2 * (‖P‖ + 1) + 8 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) *
            ‖X₁ - X₂‖) * ε := by gcongr
      _ = (2 * ‖A‖ * (‖P‖ + 1) + 8 * ‖A‖ * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) *
            ‖X₁ - X₂‖ * ε := by ring
  have hb3 : ‖T₄‖ ≤
      (2 * ‖A‖ * (‖P‖ + 1) + 8 * ‖A‖ * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) *
        ‖X₁ - X₂‖ * ε := by
    calc ‖T₄‖
        ≤ ‖ΔA.adjoint‖ * ‖Y₁ - Y₂‖ * ‖A‖ := opNorm_comp3_le _ _ _
      _ = ‖ΔA‖ * ‖Y₁ - Y₂‖ * ‖A‖ := by rw [norm_adjoint_eq]
      _ ≤ ε * ((2 * (‖P‖ + 1) + 8 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) *
            ‖X₁ - X₂‖) * ‖A‖ := by gcongr
      _ = (2 * ‖A‖ * (‖P‖ + 1) + 8 * ‖A‖ * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) *
            ‖X₁ - X₂‖ * ε := by ring
  have hb4 : ‖T₅‖ ≤
      (2 * (‖P‖ + 1) * ‖B‖ + 8 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 3 * ‖Ring.inverse R‖) *
        ‖X₁ - X₂‖ * ε := by
    have hΔA_B : ‖ΔA‖ ≤ ‖B‖ := hΔA_norm.trans hε_B
    calc ‖T₅‖
        ≤ ‖ΔA.adjoint‖ * ‖Y₁ - Y₂‖ * ‖ΔA‖ := opNorm_comp3_le _ _ _
      _ = ‖ΔA‖ * ‖Y₁ - Y₂‖ * ‖ΔA‖ := by rw [norm_adjoint_eq]
      _ ≤ ε * ((2 * (‖P‖ + 1) + 8 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖) *
            ‖X₁ - X₂‖) * ‖B‖ := by gcongr
      _ = (2 * (‖P‖ + 1) * ‖B‖ + 8 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 3 * ‖Ring.inverse R‖) *
            ‖X₁ - X₂‖ * ε := by ring
  have hsum_bound := poly_bound_thirty ‖A‖ (‖P‖ + 1) ‖B‖ ‖Ring.inverse R‖
    (norm_nonneg A) (by linarith [norm_nonneg P])
    (norm_nonneg B) (norm_nonneg (Ring.inverse R))
  rw [hdiff_split]
  have htri : ‖-T₁ - T₂ + T₃ + T₄ + T₅‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ + ‖T₅‖ := by
    have h1 := norm_add_le (-T₁ - T₂ + T₃ + T₄) T₅
    have h2 := norm_add_le (-T₁ - T₂ + T₃) T₄
    have h3 := norm_add_le (-T₁ - T₂) T₃
    have h4 := norm_sub_le (-T₁) T₂
    rw [norm_neg] at h4; linarith
  have hsum5 := add_le_add (add_le_add (add_le_add (add_le_add hb1a hb1b) hb2) hb3) hb4
  calc ‖-T₁ - T₂ + T₃ + T₄ + T₅‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ + ‖T₅‖ := htri
    _ ≤ (12 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 2 * ‖B‖ * ‖Ring.inverse R‖ +
          30 * ‖A‖ ^ 2 * (‖P‖ + 1) ^ 3 * ‖B‖ ^ 3 * ‖Ring.inverse R‖ ^ 2 +
          4 * ‖A‖ * (‖P‖ + 1) + 16 * ‖A‖ * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 2 * ‖Ring.inverse R‖ +
          2 * (‖P‖ + 1) * ‖B‖ + 8 * (‖P‖ + 1) ^ 2 * ‖B‖ ^ 3 * ‖Ring.inverse R‖) *
          ‖X₁ - X₂‖ * ε := hsum5.trans_eq (by ring)
    _ ≤ (30 * (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 3 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2) *
          ‖X₁ - X₂‖ * ε :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsum_bound (norm_nonneg _)) hε0

/-- **Proposition 17:**
For `(1 : H₁ →L[ℝ] H₁) ≤ P`, `0 < μ`, `μ • 1 ≤ R`, `X₁, X₂ ∈ riccatiPerturbationSet P` with
`‖X₁‖ ≤ ν`, `‖X₂‖ ≤ ν`, `ν ≤ 1 / 2`, `ν * ‖controlGram B R‖ ≤ 1`, `‖A - Atilde‖ ≤ ε`,
`‖B - Btilde‖ ≤ ε`, `ε ≤ ‖B‖`, and `gelfandRadius L < ρ < 1`,
`‖Φ X₁ - Φ X₂‖ ≤ 32 * ((L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *`
`((‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 3 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2 * ‖X₁ - X₂‖ * ε +`
`‖L‖ ^ 2 * ν * ‖controlGram B R‖ * ‖X₁ - X₂‖)`. -/
theorem norm_riccatiFixedPointOp_sub_le (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P X₁ X₂ : H₁ →L[ℝ] H₁} {μ ν ε ρ : ℝ}
    (hP : (1 : H₁ →L[ℝ] H₁) ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hX₁ : X₁ ∈ riccatiPerturbationSet P) (hX₁_norm : ‖X₁‖ ≤ ν)
    (hX₂ : X₂ ∈ riccatiPerturbationSet P) (hX₂_norm : ‖X₂‖ ≤ ν)
    (hν_half : ν ≤ 1 / 2) (hν_N : ν * ‖controlGram B R‖ ≤ 1)
    (hA_err : ‖A - Atilde‖ ≤ ε) (hB_err : ‖B - Btilde‖ ≤ ε) (hε_B : ε ≤ ‖B‖)
    (hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ) (hρ1 : ρ < 1) :
    ‖riccatiFixedPointOp A Atilde B Btilde R P X₁ -
        riccatiFixedPointOp A Atilde B Btilde R P X₂‖ ≤
      32 * (((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
        ((‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 3 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2 *
          ‖X₁ - X₂‖ * ε +
          ‖A + B ∘L riccatiGain A B R P‖ ^ 2 * ν * ‖controlGram B R‖ * ‖X₁ - X₂‖) := by
  set L := A + B ∘L riccatiGain A B R P
  set N := controlGram B R
  set Cτ := (L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hA_err
  have hν0 : 0 ≤ ν := (norm_nonneg X₁).trans hX₁_norm
  have hρ0 : 0 < ρ := (gelfandRadius_nonneg L).trans_lt hL_rad
  have hCτ0 : 0 ≤ Cτ := div_nonneg (sq_nonneg _) (by nlinarith)
  have hstein : ‖ContinuousLinearMap.steinInv L‖ ≤ Cτ :=
    ContinuousLinearMap.norm_steinInv_le_of_gelfandRadius_lt hL_rad hρ1
  have hdiff := norm_riccatiDiff_sub_sub_le A Atilde B Btilde hP hμ hR hX₁ hX₁_norm hX₂ hX₂_norm
    hν_half hA_err hB_err hε_B
  have hrem := norm_riccatiRemainder_sub_le A B hμ hR hX₁ hX₁_norm hX₂ hX₂_norm hν_N
  have hlin : riccatiFixedPointOp A Atilde B Btilde R P X₁ -
      riccatiFixedPointOp A Atilde B Btilde R P X₂ =
      ContinuousLinearMap.steinInv L
        (((riccatiOp Atilde Btilde 0 R (P + X₁) - (P + X₁)) -
            (riccatiOp A B 0 R (P + X₁) - (P + X₁))) -
          ((riccatiOp Atilde Btilde 0 R (P + X₂) - (P + X₂)) -
            (riccatiOp A B 0 R (P + X₂) - (P + X₂))) -
          (riccatiRemainder A B R P X₁ - riccatiRemainder A B R P X₂)) := by
    rw [riccatiFixedPointOp_def, riccatiFixedPointOp_def, ← map_sub]; congr 1; abel
  rw [hlin]
  have hT1 : 0 ≤ (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 3 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2 *
      ‖X₁ - X₂‖ * ε := by positivity
  have hT2 : 0 ≤ ‖L‖ ^ 2 * ν * ‖N‖ * ‖X₁ - X₂‖ := by positivity
  calc ‖ContinuousLinearMap.steinInv L _‖
      ≤ ‖ContinuousLinearMap.steinInv L‖ *
          ‖((riccatiOp Atilde Btilde 0 R (P + X₁) - (P + X₁)) -
              (riccatiOp A B 0 R (P + X₁) - (P + X₁))) -
            ((riccatiOp Atilde Btilde 0 R (P + X₂) - (P + X₂)) -
              (riccatiOp A B 0 R (P + X₂) - (P + X₂))) -
            (riccatiRemainder A B R P X₁ - riccatiRemainder A B R P X₂)‖ :=
        (ContinuousLinearMap.steinInv L).le_opNorm _
    _ ≤ Cτ * (‖((riccatiOp Atilde Btilde 0 R (P + X₁) - (P + X₁)) -
            (riccatiOp A B 0 R (P + X₁) - (P + X₁))) -
          ((riccatiOp Atilde Btilde 0 R (P + X₂) - (P + X₂)) -
            (riccatiOp A B 0 R (P + X₂) - (P + X₂)))‖ +
          ‖riccatiRemainder A B R P X₁ - riccatiRemainder A B R P X₂‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ Cτ * (30 * (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 3 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2 *
            ‖X₁ - X₂‖ * ε + 3 * (‖L‖ ^ 2 * ν * ‖N‖ * ‖X₁ - X₂‖)) := by gcongr
    _ ≤ Cτ * (32 * ((‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 3 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2 *
            ‖X₁ - X₂‖ * ε) + 32 * (‖L‖ ^ 2 * ν * ‖N‖ * ‖X₁ - X₂‖)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCτ0 <;> linarith
    _ = 32 * Cτ * ((‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 3 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2 *
          ‖X₁ - X₂‖ * ε + ‖L‖ ^ 2 * ν * ‖N‖ * ‖X₁ - X₂‖) := by ring

end ContractionAndRate

/-! ### Contraction Mapping and Riccati Operator Perturbation Bound (Lemmas 18, 19, and 7) -/

section ContractionBound

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma isSelfAdjoint_riccatiOp (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {Q P : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {μ : ℝ}
    (hQ : IsSelfAdjoint Q) (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) :
    IsSelfAdjoint (riccatiOp A B Q R P) := by
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_of_nonneg' hP
  have hH_sa : IsSelfAdjoint (controlHessian B R P) :=
    isSelfAdjoint_controlHessian B (isSelfAdjoint_of_pos_smul_one_le' hμ.le hR) hP_sa
  have hHinv_sa : IsSelfAdjoint (Ring.inverse (controlHessian B R P)) := by
    rw [IsSelfAdjoint, ← Ring.inverse_star, hH_sa.star_eq]
  rw [riccatiOp_def]
  have h1 : IsSelfAdjoint (A.adjoint ∘L P ∘L A) := hP_sa.adjoint_conj A
  have h2 : IsSelfAdjoint
      (A.adjoint ∘L P ∘L B ∘L Ring.inverse (controlHessian B R P) ∘L B.adjoint ∘L P ∘L A) := by
    have hmid : IsSelfAdjoint (B ∘L Ring.inverse (controlHessian B R P) ∘L B.adjoint) := by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using hHinv_sa.adjoint_conj B.adjoint
    have hmid2 :
        IsSelfAdjoint (P ∘L (B ∘L Ring.inverse (controlHessian B R P) ∘L B.adjoint) ∘L P) := by
      have hp' := hmid.adjoint_conj P
      rwa [hP_sa.adjoint_eq] at hp'
    have hmid3 := hmid2.adjoint_conj A
    simpa only [ContinuousLinearMap.comp_assoc] using hmid3
  exact (hQ.add h1).sub h2

private lemma isSelfAdjoint_riccatiRemainder (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P X : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R) (hX : X ∈ riccatiPerturbationSet P) :
    IsSelfAdjoint (riccatiRemainder A B R P X) := by
  obtain ⟨hX_sa, hX_nn⟩ := (mem_riccatiPerturbationSet_iff P X).mp hX
  set L := A + B ∘L riccatiGain A B R P
  set N := controlGram B R
  have hN : 0 ≤ N := nonneg_controlGram B hμ hR
  have h1NPX : IsUnit (1 + N ∘L (P + X)) :=
    ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hN hX_nn
  have h1PXN : IsUnit (1 + (P + X) ∘L N) :=
    ContinuousLinearMap.isUnit_one_add_comp_of_nonneg hX_nn hN
  have h1NPX' : IsUnit (1 + N * (P + X)) := by simpa only [ContinuousLinearMap.mul_def] using h1NPX
  have h1PXN' : IsUnit (1 + (P + X) * N) := by simpa only [ContinuousLinearMap.mul_def] using h1PXN
  have hcomm : Ring.inverse (1 + N ∘L (P + X)) ∘L N =
      N ∘L Ring.inverse (1 + (P + X) ∘L N) := by
    have hint : N * (1 + (P + X) * N) = (1 + N * (P + X)) * N := by noncomm_ring
    have hr1 : (1 + (P + X) * N) * Ring.inverse (1 + (P + X) ∘L N) = 1 :=
      Ring.mul_inverse_cancel _ h1PXN'
    have hl1 : Ring.inverse (1 + N ∘L (P + X)) * (1 + N * (P + X)) = 1 :=
      Ring.inverse_mul_cancel _ h1NPX'
    calc Ring.inverse (1 + N ∘L (P + X)) ∘L N
        = Ring.inverse (1 + N ∘L (P + X)) * N *
            ((1 + (P + X) * N) * Ring.inverse (1 + (P + X) ∘L N)) := by
          rw [hr1, mul_one]; simp only [ContinuousLinearMap.mul_def]
      _ = Ring.inverse (1 + N ∘L (P + X)) * (N * (1 + (P + X) * N)) *
            Ring.inverse (1 + (P + X) ∘L N) := by noncomm_ring
      _ = (Ring.inverse (1 + N ∘L (P + X)) * (1 + N * (P + X))) * N *
            Ring.inverse (1 + (P + X) ∘L N) := by rw [hint]; noncomm_ring
      _ = N ∘L Ring.inverse (1 + (P + X) ∘L N) := by
          rw [hl1, one_mul]; simp only [ContinuousLinearMap.mul_def]
  have hM_sa : IsSelfAdjoint (Ring.inverse (1 + N ∘L (P + X)) ∘L N) := by
    rw [hcomm]
    exact ContinuousLinearMap.isSelfAdjoint_comp_ringInverse_one_add_comp hX_nn hN
  have hXM_sa : IsSelfAdjoint (X ∘L (Ring.inverse (1 + N ∘L (P + X)) ∘L N) ∘L X) := by
    have h1 := hM_sa.adjoint_conj X
    rwa [hX_sa.adjoint_eq] at h1
  have hfull := hXM_sa.adjoint_conj L
  simpa only [riccatiRemainder_def, L, N, ContinuousLinearMap.comp_assoc] using hfull

/-- The perturbation-ball radius $\nu(\epsilon)$ from Lemma 18.
-/
def riccatiBallRadius (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) (ρ ε : ℝ) : ℝ :=
  min (6 * ε * (((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
        (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1))
    (min (1 / 2) ((‖controlGram B R‖ + 1)⁻¹))

/-- Definitional unfolding of `KoopmanLQR.riccatiBallRadius`. -/
theorem riccatiBallRadius_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) (ρ ε : ℝ) :
    riccatiBallRadius A B R P ρ ε =
      min (6 * ε * (((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
            (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1))
        (min (1 / 2) ((‖controlGram B R‖ + 1)⁻¹)) := by
  rw [riccatiBallRadius]

private lemma riccatiBallRadius_nonneg (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε0 : 0 ≤ ε) :
    0 ≤ riccatiBallRadius A B R P ρ ε := by
  rw [riccatiBallRadius_def]
  have hτ0 := ContinuousLinearMap.stabilityConst_nonneg (A + B ∘L riccatiGain A B R P) hρ0
  have hρsq : 0 < 1 - ρ ^ 2 := by nlinarith
  refine le_min (by positivity) (le_min (by norm_num) ?_)
  exact inv_nonneg.mpr (by linarith [norm_nonneg (controlGram B R)])

private lemma riccatiThreshold_mul_eq_one (L₀ P₁ A₁ B₁ R₁ τ ρ : ℝ)
    (hτ : 0 < τ) (hρ : 0 < 1 - ρ ^ 2)
    (hA : 0 < A₁) (hP : 0 < P₁) (hB : 0 < B₁) (hR : 0 < R₁) :
    ((1 / 192) * (1 / (L₀ ^ 2 + P₁)) * ((1 - ρ ^ 2) ^ 2 / τ ^ 4) *
      A₁⁻¹ ^ 2 * P₁⁻¹ ^ 2 * B₁⁻¹ ^ 3 * R₁⁻¹ ^ 2) *
    (192 * (L₀ ^ 2 + P₁) * (τ ^ 2 / (1 - ρ ^ 2)) ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2) = 1 := by
  have hLP : (L₀ ^ 2 + P₁) ≠ 0 := by positivity
  field_simp [hLP, hτ.ne', hρ.ne', hA.ne', hP.ne', hB.ne', hR.ne']

private lemma riccatiBall_self_map_scalar {ε τ ρ L₀ A₁ P₁ B₁ R₁ N₀ ν φ : ℝ}
    (hε0 : 0 ≤ ε) (hτ1 : 1 ≤ τ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hA₁ : 1 ≤ A₁) (hP₁ : 1 ≤ P₁) (hB₁ : 1 ≤ B₁) (hR₁ : 1 ≤ R₁)
    (hN₀ : 0 ≤ N₀) (hN₀_le : N₀ ≤ B₁ ^ 2 * R₁) (hν0 : 0 ≤ ν)
    (hν_def : ν = min (6 * ε * (τ ^ 2 / (1 - ρ ^ 2)) * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁)
      (min (1 / 2) ((N₀ + 1)⁻¹)))
    (hε_thresh : ε ≤ (1 / 192) * (1 / (L₀ ^ 2 + P₁)) * ((1 - ρ ^ 2) ^ 2 / τ ^ 4) *
      A₁⁻¹ ^ 2 * P₁⁻¹ ^ 2 * B₁⁻¹ ^ 3 * R₁⁻¹ ^ 2)
    (hφ : φ ≤ (τ ^ 2 / (1 - ρ ^ 2)) *
      (L₀ ^ 2 * N₀ * ν ^ 2 + 3 * ε * P₁ ^ 2 * A₁ ^ 2 * R₁ * B₁)) :
    φ ≤ ν := by
  have hρsq : 0 < 1 - ρ ^ 2 := by nlinarith
  set Cτ := τ ^ 2 / (1 - ρ ^ 2)
  have hCτ1 : 1 ≤ Cτ := by rw [le_div_iff₀ hρsq]; nlinarith [sq_pos_of_pos hρ0]
  have hLP₁ : 1 ≤ L₀ ^ 2 + P₁ := by nlinarith [sq_nonneg L₀]
  have hkey : 192 * ε * (L₀ ^ 2 + P₁) * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 ≤ 1 := by
    have hpos : 0 < 192 * (L₀ ^ 2 + P₁) * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hε_thresh hpos.le
    have hcancel := riccatiThreshold_mul_eq_one L₀ P₁ A₁ B₁ R₁ τ ρ
      (by linarith) hρsq (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  set M₀ := 3 * ε * Cτ * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁
  have hν_le_2M : ν ≤ 2 * M₀ := by rw [hν_def]; exact (min_le_left _ _).trans_eq (by ring)
  have hbrack : 12 * ε * Cτ ^ 2 * L₀ ^ 2 * N₀ * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁ ≤ 1 := by
    have h1 : 12 * ε * Cτ ^ 2 * L₀ ^ 2 * N₀ * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁ ≤
        12 * ε * Cτ ^ 2 * L₀ ^ 2 * (B₁ ^ 2 * R₁) * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁ := by
      have ha : 0 ≤ 12 * ε * Cτ ^ 2 * L₀ ^ 2 := by positivity
      have hb : 0 ≤ A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁ := by positivity
      gcongr
    have h2 : 12 * L₀ ^ 2 ≤ 192 * (L₀ ^ 2 + P₁) := by nlinarith [sq_nonneg L₀]
    have hpos_rest : 0 ≤ ε * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 := by positivity
    calc 12 * ε * Cτ ^ 2 * L₀ ^ 2 * N₀ * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁
        ≤ 12 * ε * Cτ ^ 2 * L₀ ^ 2 * (B₁ ^ 2 * R₁) * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁ := h1
      _ = (12 * L₀ ^ 2) * (ε * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2) := by ring
      _ ≤ (192 * (L₀ ^ 2 + P₁)) * (ε * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2) :=
          mul_le_mul_of_nonneg_right h2 hpos_rest
      _ = 192 * ε * (L₀ ^ 2 + P₁) * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 := by ring
      _ ≤ 1 := hkey
  have hφ_le_2M : φ ≤ 2 * M₀ := by
    have hM₀ : 0 ≤ M₀ := by positivity
    have hcoef : 0 ≤ Cτ * L₀ ^ 2 * N₀ := by positivity
    calc φ ≤ Cτ * (L₀ ^ 2 * N₀ * ν ^ 2 + 3 * ε * P₁ ^ 2 * A₁ ^ 2 * R₁ * B₁) := hφ
      _ = Cτ * L₀ ^ 2 * N₀ * ν ^ 2 + M₀ := by ring
      _ ≤ Cτ * L₀ ^ 2 * N₀ * (2 * M₀) ^ 2 + M₀ := by gcongr
      _ = (12 * ε * Cτ ^ 2 * L₀ ^ 2 * N₀ * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁ + 1) * M₀ := by ring
      _ ≤ (1 + 1) * M₀ := by gcongr
      _ = 2 * M₀ := by ring
  have h2M_small : 2 * M₀ * (B₁ ^ 2 * R₁) ≤ 1 / 32 := by
    have hcoeff : 0 ≤ 192 * ε * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 := by positivity
    have hC_sq : Cτ ≤ Cτ ^ 2 := by
      calc Cτ = Cτ * 1 := (mul_one _).symm
        _ ≤ Cτ * Cτ := mul_le_mul_of_nonneg_left hCτ1 (by positivity)
        _ = Cτ ^ 2 := (sq Cτ).symm
    have hstep : 192 * ε * 1 * Cτ * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 ≤
        192 * ε * (L₀ ^ 2 + P₁) * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 := by
      calc 192 * ε * 1 * Cτ * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2
          = (192 * ε * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2) * (1 * Cτ) := by ring
        _ ≤ (192 * ε * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2) * ((L₀ ^ 2 + P₁) * Cτ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hLP₁ hC_sq (by positivity) (by positivity)) hcoeff
        _ = 192 * ε * (L₀ ^ 2 + P₁) * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 := by ring
    have h192 : 192 * ε * Cτ * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 ≤ 1 := by
      calc 192 * ε * Cτ * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2
          = 192 * ε * 1 * Cτ * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 := by ring
        _ ≤ 192 * ε * (L₀ ^ 2 + P₁) * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 := hstep
        _ ≤ 1 := hkey
    calc 2 * M₀ * (B₁ ^ 2 * R₁)
        = (1 / 32) * (192 * ε * Cτ * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2) := by ring
      _ ≤ (1 / 32) * 1 := mul_le_mul_of_nonneg_left h192 (by norm_num)
      _ = 1 / 32 := mul_one _
  have hBR₁ : 1 ≤ B₁ ^ 2 * R₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB₁) hR₁
  have h2M_half : 2 * M₀ ≤ 1 / 2 := by
    have h0 : 0 ≤ 2 * M₀ := by positivity
    calc 2 * M₀ = (2 * M₀) * 1 := (mul_one _).symm
      _ ≤ (2 * M₀) * (B₁ ^ 2 * R₁) := mul_le_mul_of_nonneg_left hBR₁ h0
      _ ≤ 1 / 32 := h2M_small
      _ ≤ 1 / 2 := by norm_num
  have h2M_N : 2 * M₀ ≤ (N₀ + 1)⁻¹ := by
    have hN_pos : 0 < N₀ + 1 := by positivity
    have h1 : 2 * M₀ * (N₀ + 1) ≤ 1 := by
      have h0 : 0 ≤ 2 * M₀ := by positivity
      calc 2 * M₀ * (N₀ + 1) ≤ 2 * M₀ * (32 * (B₁ ^ 2 * R₁)) := by
            gcongr; linarith
        _ = 32 * (2 * M₀ * (B₁ ^ 2 * R₁)) := by ring
        _ ≤ 32 * (1 / 32) := by gcongr
        _ = 1 := by norm_num
    rw [← one_div, le_div_iff₀ hN_pos]
    exact h1
  rw [hν_def]
  exact hφ_le_2M.trans (le_min (le_of_eq (by dsimp only [M₀]; ring)) (le_min h2M_half h2M_N))

private lemma riccatiBall_contract_scalar {ε τ ρ L₀ A₁ P₁ B₁ R₁ N₀ ν d φ : ℝ}
    (hε0 : 0 ≤ ε) (hτ1 : 1 ≤ τ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hA₁ : 1 ≤ A₁) (hP₁ : 1 ≤ P₁) (hB₁ : 1 ≤ B₁) (hR₁ : 1 ≤ R₁)
    (hN₀ : 0 ≤ N₀) (hN₀_le : N₀ ≤ B₁ ^ 2 * R₁) (_hν0 : 0 ≤ ν) (hd0 : 0 ≤ d)
    (hν_le : ν ≤ 6 * ε * (τ ^ 2 / (1 - ρ ^ 2)) * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁)
    (hφ : φ ≤ 32 * (τ ^ 2 / (1 - ρ ^ 2)) *
      (A₁ ^ 2 * P₁ ^ 3 * B₁ ^ 3 * R₁ ^ 2 * d * ε + L₀ ^ 2 * ν * N₀ * d)) :
    φ ≤ (192 * ε * (L₀ ^ 2 + P₁) * (τ ^ 2 / (1 - ρ ^ 2)) ^ 2 *
      A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2) * d := by
  have hρsq : 0 < 1 - ρ ^ 2 := by nlinarith
  set Cτ := τ ^ 2 / (1 - ρ ^ 2)
  have hCτ1 : 1 ≤ Cτ := by rw [le_div_iff₀ hρsq]; nlinarith [sq_pos_of_pos hρ0]
  have ht1 : 32 * Cτ * (A₁ ^ 2 * P₁ ^ 3 * B₁ ^ 3 * R₁ ^ 2 * d * ε) ≤
      32 * ε * P₁ * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d := by
    have hC_sq : Cτ ≤ Cτ ^ 2 := by
      calc Cτ = Cτ * 1 := (mul_one _).symm
        _ ≤ Cτ * Cτ := mul_le_mul_of_nonneg_left hCτ1 (by positivity)
        _ = Cτ ^ 2 := (sq Cτ).symm
    have hcoe : 0 ≤ 32 * ε * P₁ * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d := by positivity
    calc 32 * Cτ * (A₁ ^ 2 * P₁ ^ 3 * B₁ ^ 3 * R₁ ^ 2 * d * ε)
        = (32 * ε * P₁ * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d) * Cτ := by ring
      _ ≤ (32 * ε * P₁ * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d) * Cτ ^ 2 :=
          mul_le_mul_of_nonneg_left hC_sq hcoe
      _ = 32 * ε * P₁ * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d := by ring
  have ht2 : 32 * Cτ * (L₀ ^ 2 * ν * N₀ * d) ≤
      192 * ε * L₀ ^ 2 * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d := by
    have h32 : 0 ≤ 32 * Cτ := by positivity
    have hL2 : 0 ≤ L₀ ^ 2 := sq_nonneg L₀
    have h1 : 32 * Cτ * (L₀ ^ 2 * ν * N₀ * d) ≤
        32 * Cτ * (L₀ ^ 2 * (6 * ε * Cτ * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁) * (B₁ ^ 2 * R₁) * d) := by
      gcongr
    linarith [show 32 * Cτ * (L₀ ^ 2 * (6 * ε * Cτ * A₁ ^ 2 * P₁ ^ 2 * B₁ * R₁) *
      (B₁ ^ 2 * R₁) * d) =
      192 * ε * L₀ ^ 2 * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d by ring]
  have hpos : 0 ≤ ε * P₁ * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d := by positivity
  linarith [show 32 * Cτ * (A₁ ^ 2 * P₁ ^ 3 * B₁ ^ 3 * R₁ ^ 2 * d * ε + L₀ ^ 2 * ν * N₀ * d) =
      32 * Cτ * (A₁ ^ 2 * P₁ ^ 3 * B₁ ^ 3 * R₁ ^ 2 * d * ε) +
        32 * Cτ * (L₀ ^ 2 * ν * N₀ * d) by ring,
    show (192 * ε * (L₀ ^ 2 + P₁) * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2) * d =
      192 * ε * P₁ * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d +
        192 * ε * L₀ ^ 2 * Cτ ^ 2 * A₁ ^ 2 * P₁ ^ 2 * B₁ ^ 3 * R₁ ^ 2 * d by ring]

/-- **Lemma 18:**
For `(1 : H₁ →L[ℝ] H₁) ≤ P`, `0 < μ`, `μ • 1 ≤ R`, `‖A - Atilde‖ ≤ ε`, `‖B - Btilde‖ ≤ ε`,
`ε ≤ ‖B‖`, `gelfandRadius L < ρ < 1`, and `ε` below the smallness threshold, `Φ` maps
`riccatiBall P ν` into itself (`ν = riccatiBallRadius A B R P ρ ε`). -/
theorem riccatiFixedPointOp_mem_ball (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P X : H₁ →L[ℝ] H₁} {μ ε ρ : ℝ}
    (hP : (1 : H₁ →L[ℝ] H₁) ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hA_err : ‖A - Atilde‖ ≤ ε) (hB_err : ‖B - Btilde‖ ≤ ε) (hε_B : ε ≤ ‖B‖)
    (hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ) (hρ1 : ρ < 1)
    (hε_thresh : ε ≤ (1 / 192) *
      (1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1))) *
      ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 4) *
      (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 * (‖Ring.inverse R‖ + 1)⁻¹ ^ 2)
    (hX : X ∈ riccatiBall P (riccatiBallRadius A B R P ρ ε)) :
    riccatiFixedPointOp A Atilde B Btilde R P X ∈
      riccatiBall P (riccatiBallRadius A B R P ρ ε) := by
  set L := A + B ∘L riccatiGain A B R P
  set ν := riccatiBallRadius A B R P ρ ε
  obtain ⟨hX_sa, hX_nn, hX_norm⟩ := (mem_riccatiBall_iff P ν X).mp hX
  have hX_mem : X ∈ riccatiPerturbationSet P :=
    (mem_riccatiPerturbationSet_iff P X).mpr ⟨hX_sa, hX_nn⟩
  have hP0 : 0 ≤ P := nonneg_of_pos_smul_one_le' zero_le_one (by simpa only [one_smul] using hP)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hA_err
  have hρ0 : 0 < ρ := (gelfandRadius_nonneg L).trans_lt hL_rad
  have hν_nonneg : 0 ≤ ν := riccatiBallRadius_nonneg A B R P hρ0.le hρ1 hε0
  have hν_half : ν ≤ 1 / 2 := by
    rw [show ν = _ from riccatiBallRadius_def A B R P ρ ε]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hΦ_sa : IsSelfAdjoint (riccatiFixedPointOp A Atilde B Btilde R P X) := by
    rw [riccatiFixedPointOp_def]
    refine ContinuousLinearMap.isSelfAdjoint_steinInv (hL_rad.trans hρ1) ?_
    have hP_sa : IsSelfAdjoint P := isSelfAdjoint_of_nonneg' hP0
    have h1 := isSelfAdjoint_riccatiOp Atilde Btilde (IsSelfAdjoint.zero _) hX_nn hμ hR
    have h2 := isSelfAdjoint_riccatiOp A B (IsSelfAdjoint.zero _) hX_nn hμ hR
    have h3 := isSelfAdjoint_riccatiRemainder A B hμ hR hX_mem
    exact ((h1.sub (hP_sa.add hX_sa)).sub (h2.sub (hP_sa.add hX_sa))).sub h3
  have hΦ_norm : ‖riccatiFixedPointOp A Atilde B Btilde R P X‖ ≤ ν := by
    rcases subsingleton_or_nontrivial H₁ with hsub | hnt
    · have h0 : riccatiFixedPointOp A Atilde B Btilde R P X = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; exact hν_nonneg
    · have hBdd := ContinuousLinearMap.bddAbove_range_norm_pow_div_pow_of_gelfandRadius_lt L hL_rad
      have hτ1 : 1 ≤ L.stabilityConst ρ := ContinuousLinearMap.one_le_stabilityConst L hBdd
      have hN_le : ‖controlGram B R‖ ≤ (‖B‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) := by
        calc ‖controlGram B R‖ ≤ ‖B‖ ^ 2 * ‖Ring.inverse R‖ := norm_controlGram_le B R
          _ ≤ (‖B‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) := by
              have : 0 ≤ ‖B‖ := norm_nonneg B
              have : 0 ≤ ‖Ring.inverse R‖ := norm_nonneg (Ring.inverse R)
              gcongr <;> linarith
      have h16 := norm_riccatiFixedPointOp_le A Atilde B Btilde hμ hR hX_mem hX_norm
        hν_half hA_err hB_err hε_B hL_rad hρ1
      exact riccatiBall_self_map_scalar hε0 hτ1 hρ0 hρ1
        (by linarith [norm_nonneg A]) (by linarith [norm_nonneg P])
        (by linarith [norm_nonneg B]) (by linarith [norm_nonneg (Ring.inverse R)])
        (norm_nonneg _) hN_le hν_nonneg (riccatiBallRadius_def A B R P ρ ε) hε_thresh h16
  exact (mem_riccatiBall_iff P ν _).mpr
    ⟨hΦ_sa, nonneg_add_of_one_le hP hΦ_sa (hΦ_norm.trans hν_half), hΦ_norm⟩

/-- **Lemma 19:**
Under the hypotheses of Lemma 18 with strict inequality in the smallness threshold, `Φ`
restricts to a strict contraction (`ContractingWith η`) on the complete closed ball
`{X : H₁ →L[ℝ] H₁ // X ∈ riccatiBall P (riccatiBallRadius A B R P ρ ε)}`. -/
theorem contractingWith_riccatiFixedPointOp (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ ε ρ : ℝ}
    (hP : (1 : H₁ →L[ℝ] H₁) ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hA_err : ‖A - Atilde‖ ≤ ε) (hB_err : ‖B - Btilde‖ ≤ ε) (hε_B : ε ≤ ‖B‖)
    (hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ) (hρ1 : ρ < 1)
    (hε_thresh : ε < (1 / 192) *
      (1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1))) *
      ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 4) *
      (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 * (‖Ring.inverse R‖ + 1)⁻¹ ^ 2) :
    ∃ η : ℝ≥0, ContractingWith η
      (fun X : {X : H₁ →L[ℝ] H₁ // X ∈ riccatiBall P (riccatiBallRadius A B R P ρ ε)} ↦
        ⟨riccatiFixedPointOp A Atilde B Btilde R P X.1,
          riccatiFixedPointOp_mem_ball A Atilde B Btilde hP hμ hR hA_err hB_err hε_B hL_rad
            hρ1 hε_thresh.le X.2⟩) := by
  rcases subsingleton_or_nontrivial H₁ with hsub | hnt
  · refine ⟨0, zero_lt_one, lipschitzWith_iff_dist_le_mul.mpr fun X₁ X₂ ↦ ?_⟩
    simp [Subsingleton.elim X₁ X₂]
  · set L := A + B ∘L riccatiGain A B R P
    set ν := riccatiBallRadius A B R P ρ ε
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hA_err
    have hρ0 : 0 < ρ := (gelfandRadius_nonneg L).trans_lt hL_rad
    have hρsq : 0 < 1 - ρ ^ 2 := by nlinarith
    have hBdd := ContinuousLinearMap.bddAbove_range_norm_pow_div_pow_of_gelfandRadius_lt L hL_rad
    have hτ1 : 1 ≤ L.stabilityConst ρ := ContinuousLinearMap.one_le_stabilityConst L hBdd
    have hτ_pos : 0 < L.stabilityConst ρ := zero_lt_one.trans_le hτ1
    set c : ℝ := 192 * ε * (‖L‖ ^ 2 + (‖P‖ + 1)) * ((L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) ^ 2 *
      (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2
    have hA₁ : 1 ≤ ‖A‖ + 1 := by linarith [norm_nonneg A]
    have hP₁ : 1 ≤ ‖P‖ + 1 := by linarith [norm_nonneg P]
    have hB₁ : 1 ≤ ‖B‖ + 1 := by linarith [norm_nonneg B]
    have hR₁ : 1 ≤ ‖Ring.inverse R‖ + 1 := by linarith [norm_nonneg (Ring.inverse R)]
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c < 1 := by
      have hpos : 0 < 192 * (‖L‖ ^ 2 + (‖P‖ + 1)) * ((L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) ^ 2 *
          (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) ^ 3 * (‖Ring.inverse R‖ + 1) ^ 2 := by
        positivity
      have hmul := mul_lt_mul_of_pos_right hε_thresh hpos
      have hcancel := riccatiThreshold_mul_eq_one ‖L‖ (‖P‖ + 1) (‖A‖ + 1) (‖B‖ + 1)
        (‖Ring.inverse R‖ + 1) (L.stabilityConst ρ) ρ hτ_pos hρsq
        (zero_lt_one.trans_le hA₁) (zero_lt_one.trans_le hP₁)
        (zero_lt_one.trans_le hB₁) (zero_lt_one.trans_le hR₁)
      dsimp only [c]
      linarith
    let η : ℝ≥0 := ⟨c, hc0⟩
    have hη_lt : η < 1 := hc1
    refine ⟨η, hη_lt, lipschitzWith_iff_dist_le_mul.mpr fun X₁ X₂ ↦ ?_⟩
    simp only [Subtype.dist_eq, dist_eq_norm]
    obtain ⟨hX₁_sa, hX₁_nn, hX₁_norm⟩ := (mem_riccatiBall_iff P ν X₁.1).mp X₁.2
    obtain ⟨hX₂_sa, hX₂_nn, hX₂_norm⟩ := (mem_riccatiBall_iff P ν X₂.1).mp X₂.2
    have hν0 : 0 ≤ ν := riccatiBallRadius_nonneg A B R P hρ0.le hρ1 hε0
    have hν_half : ν ≤ 1 / 2 := by
      rw [show ν = _ from riccatiBallRadius_def A B R P ρ ε]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hν_le : ν ≤ 6 * ε * ((L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
        (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) := by
      rw [show ν = _ from riccatiBallRadius_def A B R P ρ ε]
      exact min_le_left _ _
    have hν_N : ν * ‖controlGram B R‖ ≤ 1 := by
      have h1 : ν ≤ (‖controlGram B R‖ + 1)⁻¹ := by
        rw [show ν = _ from riccatiBallRadius_def A B R P ρ ε]
        exact (min_le_right _ _).trans (min_le_right _ _)
      calc ν * ‖controlGram B R‖ ≤ (‖controlGram B R‖ + 1)⁻¹ * (‖controlGram B R‖ + 1) := by
            gcongr; linarith
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hN_le : ‖controlGram B R‖ ≤ (‖B‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) := by
      calc ‖controlGram B R‖ ≤ ‖B‖ ^ 2 * ‖Ring.inverse R‖ := norm_controlGram_le B R
        _ ≤ (‖B‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) := by
            have : 0 ≤ ‖B‖ := norm_nonneg B
            have : 0 ≤ ‖Ring.inverse R‖ := norm_nonneg (Ring.inverse R)
            gcongr <;> linarith
    have h17 := norm_riccatiFixedPointOp_sub_le A Atilde B Btilde hP hμ hR
      ((mem_riccatiPerturbationSet_iff P X₁.1).mpr ⟨hX₁_sa, hX₁_nn⟩) hX₁_norm
      ((mem_riccatiPerturbationSet_iff P X₂.1).mpr ⟨hX₂_sa, hX₂_nn⟩) hX₂_norm hν_half hν_N
      hA_err hB_err hε_B hL_rad hρ1
    exact riccatiBall_contract_scalar hε0 hτ1 hρ0 hρ1 hA₁ hP₁ hB₁ hR₁
      (norm_nonneg _) hN_le hν0 (norm_nonneg _) hν_le h17

/-- **Lemma 7:**
Let `P` (`1 ≤ P`) solve `riccatiOp A B Q R P = P` with `gelfandRadius (A + B K) < ρ < 1` and
`μ • 1 ≤ R` (`0 < μ`), with `0 ≤ Q` and `IsDetectable Atilde Q`, and let `Ptilde` (`0 ≤ Ptilde`)
solve `riccatiOp Atilde Btilde Q R Ptilde = Ptilde`. If `‖A - Atilde‖ ≤ ε`, `‖B - Btilde‖ ≤ ε`, and
`ε` satisfies the smallness condition with denominator constant `192` (`6 * 32` from Proposition 17
and Lemma 18, and `‖L‖ ^ 2 + (‖P‖ + 1)`), then
`‖P - Ptilde‖ ≤ 6 * ε * ((L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *`
`(‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1)`. -/
theorem norm_riccatiOp_sub_le (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) {R : U →L[ℝ] U} {P Ptilde : H₁ →L[ℝ] H₁} {μ ε ρ : ℝ}
    (hP : (1 : H₁ →L[ℝ] H₁) ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hdare : riccatiOp A B Q R P = P)
    (hQ : 0 ≤ Q) (hPtilde_nonneg : 0 ≤ Ptilde)
    (hPtilde_dare : riccatiOp Atilde Btilde Q R Ptilde = Ptilde)
    (hDet : IsDetectable Atilde Q)
    (hA_err : ‖A - Atilde‖ ≤ ε) (hB_err : ‖B - Btilde‖ ≤ ε)
    (hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ) (hρ1 : ρ < 1)
    (hε_thresh : ε < min ‖B‖
      ((1 / 192) * (1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1))) *
        ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 4) *
        (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 * (‖Ring.inverse R‖ + 1)⁻¹ ^ 2)) :
    ‖P - Ptilde‖ ≤
      6 * ε * (((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
        (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) := by
  set ν := riccatiBallRadius A B R P ρ ε
  have hP0 : 0 ≤ P := nonneg_of_pos_smul_one_le' zero_le_one (by simpa only [one_smul] using hP)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hA_err
  have hρ0 : 0 < ρ := (gelfandRadius_nonneg _).trans_lt hL_rad
  have hε_B : ε ≤ ‖B‖ := (lt_min_iff.mp hε_thresh).1.le
  have hε_small : ε < (1 / 192) *
      (1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1))) *
      ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 4) *
      (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 * (‖Ring.inverse R‖ + 1)⁻¹ ^ 2 :=
    (lt_min_iff.mp hε_thresh).2
  have : CompleteSpace {X : H₁ →L[ℝ] H₁ // X ∈ riccatiBall P ν} :=
    (isClosed_riccatiBall P ν).completeSpace_coe
  have hzero_mem : (0 : H₁ →L[ℝ] H₁) ∈ riccatiBall P ν :=
    (mem_riccatiBall_iff P ν 0).mpr ⟨IsSelfAdjoint.zero _, by simpa only [add_zero] using hP0, by
      rw [norm_zero]
      exact riccatiBallRadius_nonneg A B R P hρ0.le hρ1 hε0⟩
  obtain ⟨η, hcontract⟩ := contractingWith_riccatiFixedPointOp A Atilde B Btilde hP hμ hR
    hA_err hB_err hε_B hL_rad hρ1 hε_small
  obtain ⟨⟨Xstar, hXstar_mem⟩, hfix, _, _⟩ :=
    hcontract.exists_fixedPoint ⟨0, hzero_mem⟩ (edist_ne_top _ _)
  obtain ⟨hXstar_sa, hXstar_nn, hXstar_norm⟩ := (mem_riccatiBall_iff P ν Xstar).mp hXstar_mem
  have hfix' : riccatiFixedPointOp A Atilde B Btilde R P Xstar = Xstar :=
    congrArg Subtype.val hfix
  obtain ⟨_, _, huniq⟩ := eq_sub_of_riccatiFixedPointOp_eq_self A Atilde B Btilde Q hP0 hμ hR
    hdare (hL_rad.trans hρ1) hQ hPtilde_nonneg hPtilde_dare hDet
  have hXstar_eq : Xstar = Ptilde - P :=
    huniq Xstar ((mem_riccatiPerturbationSet_iff P Xstar).mpr ⟨hXstar_sa, hXstar_nn⟩) hfix'
  rw [norm_sub_rev, ← hXstar_eq]
  exact hXstar_norm.trans
    (by rw [show ν = _ from riccatiBallRadius_def A B R P ρ ε]; exact min_le_left _ _)

end ContractionBound

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` Non-Vacuity Witness -/

section ConcreteWitnesses

private lemma adjoint_inclFstFinTwo' : inclFstFinTwo.adjoint = projFstFinTwo := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

private lemma opNorm_inclFstFinTwo' : ‖inclFstFinTwo‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_) ?_
  · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]; simp
  · have h1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp
    have h2 : ‖inclFstFinTwo (WithLp.toLp 2 (![1] : Fin 1 → ℝ))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    simpa only [h1, mul_one, h2] using inclFstFinTwo.le_opNorm (WithLp.toLp 2 (![1] : Fin 1 → ℝ))

private lemma diagFinTwo_nonneg' {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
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

private lemma one_le_diagFinTwo {d₀ d₁ : ℝ} (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁) :
    (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤
      ContinuousLinearMap.diagFinTwo d₀ d₁ := by
  have hdiff : ContinuousLinearMap.diagFinTwo d₀ d₁ - 1 =
      ContinuousLinearMap.diagFinTwo (d₀ - 1) (d₁ - 1) := by
    ext x i; fin_cases i <;> simp [ContinuousLinearMap.diagFinTwo_apply] <;> ring
  rw [← sub_nonneg, hdiff]
  exact diagFinTwo_nonneg' (by linarith) (by linarith)

private lemma opNorm_diagFinTwo_eq_max' {d₀ d₁ : ℝ} :
    ‖ContinuousLinearMap.diagFinTwo d₀ d₁‖ = max |d₀| |d₁| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_)
    (max_le ?_ ?_)
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg x)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ContinuousLinearMap.diagFinTwo_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    have h0 : d₀ ^ 2 ≤ (max |d₀| |d₁|) ^ 2 := by
      nlinarith [le_max_left |d₀| |d₁|, abs_nonneg d₀, sq_abs d₀]
    have h1 : d₁ ^ 2 ≤ (max |d₀| |d₁|) ^ 2 := by
      nlinarith [le_max_right |d₀| |d₁|, abs_nonneg d₁, sq_abs d₁]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · have h1 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have h2 : ‖ContinuousLinearMap.diagFinTwo d₀ d₁ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))‖ =
        |d₀| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ContinuousLinearMap.diagFinTwo_apply]
    simpa only [h1, mul_one, h2] using
      (ContinuousLinearMap.diagFinTwo d₀ d₁).le_opNorm (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
  · have h1 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have h2 : ‖ContinuousLinearMap.diagFinTwo d₀ d₁ (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))‖ =
        |d₁| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ContinuousLinearMap.diagFinTwo_apply]
    simpa only [h1, mul_one, h2] using
      (ContinuousLinearMap.diagFinTwo d₀ d₁).le_opNorm (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))

private lemma adjoint_diagFinTwo' (d₀ d₁ : ℝ) :
    (ContinuousLinearMap.diagFinTwo d₀ d₁).adjoint = ContinuousLinearMap.diagFinTwo d₀ d₁ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp [ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]; ring

private lemma diagFinTwo_inclFst_dare' (a q p : ℝ) (hp1 : 1 + p ≠ 0)
    (hdare : q + a ^ 2 * p - (a * p) ^ 2 / (1 + p) = p) :
    let A := ContinuousLinearMap.diagFinTwo a 0
    let Q := ContinuousLinearMap.diagFinTwo q 1
    let P := ContinuousLinearMap.diagFinTwo p 1
    let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    riccatiOp A inclFstFinTwo Q R P = P ∧
      riccatiGain A inclFstFinTwo R P = (-(p * a / (1 + p))) • projFstFinTwo ∧
      A + inclFstFinTwo ∘L riccatiGain A inclFstFinTwo R P =
        ContinuousLinearMap.diagFinTwo (a / (1 + p)) 0 := by
  intro A Q P R
  have hH : controlHessian inclFstFinTwo R P = (1 + p : ℝ) • 1 := by
    ext u i; fin_cases i
    simp [R, P, controlHessian_apply, adjoint_inclFstFinTwo',
      ContinuousLinearMap.diagFinTwo_apply]
    ring
  have hinv : Ring.inverse (controlHessian inclFstFinTwo R P) = ((1 + p)⁻¹ : ℝ) • 1 := by
    set I₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    have hu : IsUnit ((1 + p : ℝ) • I₁) :=
      ⟨⟨(1 + p : ℝ) • I₁, (1 + p)⁻¹ • I₁,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hp1, one_smul, mul_one],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hp1, one_smul, mul_one]⟩, rfl⟩
    rw [hH]
    calc Ring.inverse ((1 + p : ℝ) • I₁)
        = (Ring.inverse ((1 + p : ℝ) • I₁) * ((1 + p : ℝ) • I₁)) * ((1 + p)⁻¹ • I₁) := by
          rw [mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ hp1, one_smul, mul_one, mul_one]
      _ = (1 + p)⁻¹ • I₁ := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
  have hP_dare : riccatiOp A inclFstFinTwo Q R P = P := by
    ext x i; fin_cases i
    · simp only [riccatiOp_apply, Q, A, P, ContinuousLinearMap.diagFinTwo_apply,
        adjoint_diagFinTwo', adjoint_inclFstFinTwo', hinv, smul_apply,
        one_apply_eq_self, inclFstFinTwo_apply, projFstFinTwo_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_add, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
        Fin.isValue]
      have hval : q * x 0 + a * (p * (a * x 0)) - a * (p * ((1 + p)⁻¹ * (p * (a * x 0)))) =
          (q + a ^ 2 * p - (a * p) ^ 2 / (1 + p)) * x 0 := by ring
      linear_combination hval + congrArg (· * x 0) hdare
    · simp [riccatiOp_apply, Q, A, P, adjoint_diagFinTwo']
  have hK : riccatiGain A inclFstFinTwo R P = (-(p * a / (1 + p))) • projFstFinTwo := by
    ext x i; fin_cases i
    simp [riccatiGain_apply, hinv, adjoint_inclFstFinTwo', A, P,
      ContinuousLinearMap.diagFinTwo_apply]; ring
  have hL : A + inclFstFinTwo ∘L riccatiGain A inclFstFinTwo R P =
      ContinuousLinearMap.diagFinTwo (a / (1 + p)) 0 := by
    ext x i; fin_cases i
    · simp [A, hK, ContinuousLinearMap.diagFinTwo_apply]; field_simp [hp1]; ring
    · simp [A, hK, ContinuousLinearMap.diagFinTwo_apply]
  exact ⟨hP_dare, hK, hL⟩

/-- **Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 1)`:** exhibits explicit operators `(A, B, Ã, B̃, Q, R, P, P̃)` satisfying
`1 ≤ P`, `1 ≤ P̃`, `1 ≤ R`, `0 ≤ Q`, `IsDetectable Ã Q`, `riccatiOp A B Q R P = P`,
`riccatiOp Ã B̃ Q R P̃ = P̃`, `gelfandRadius L < 1 / 2 = ρ`, `‖A - Ã‖ ≤ ε`, `‖B - B̃‖ ≤ ε`,
`ε` strictly below the contraction threshold, and `0 < ‖P - P̃‖ ≤ 6 * ε * ...`. -/
theorem witness_riccatiOp_sub_le_finTwo :
    let A := ContinuousLinearMap.diagFinTwo (1 / 2 : ℝ) 0
    let ptilde : ℝ := 1000001 / 1000000
    let atilde : ℝ := Real.sqrt ((ptilde - 7 / 8) * (1 + ptilde) / ptilde)
    let Atilde := ContinuousLinearMap.diagFinTwo atilde 0
    let B := inclFstFinTwo
    let Btilde := inclFstFinTwo
    let Q := ContinuousLinearMap.diagFinTwo (7 / 8 : ℝ) 1
    let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    let P := ContinuousLinearMap.diagFinTwo 1 1
    let Ptilde := ContinuousLinearMap.diagFinTwo ptilde 1
    let ρ : ℝ := 1 / 2
    let ε : ℝ := 1 / 400000
    (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ P ∧
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ Ptilde ∧
      (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ R ∧
      0 ≤ Q ∧ IsDetectable Atilde Q ∧
      riccatiOp A B Q R P = P ∧ riccatiOp Atilde Btilde Q R Ptilde = Ptilde ∧
      gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ ∧ ρ < 1 ∧
      ‖A - Atilde‖ ≤ ε ∧ ‖B - Btilde‖ ≤ ε ∧
      ε < min ‖B‖
        ((1 / 192) * (1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1))) *
          ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 4) *
          (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 * (‖Ring.inverse R‖ + 1)⁻¹ ^ 2) ∧
      0 < ‖P - Ptilde‖ ∧
      ‖P - Ptilde‖ ≤
        6 * ε * (((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
          (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) := by
  intro A ptilde atilde Atilde B Btilde Q R P Ptilde ρ ε
  have hat_sq : atilde ^ 2 = (ptilde - 7 / 8) * (1 + ptilde) / ptilde :=
    Real.sq_sqrt (by norm_num [ptilde])
  have hdare_tilde :
      7 / 8 + atilde ^ 2 * ptilde - (atilde * ptilde) ^ 2 / (1 + ptilde) = ptilde := by
    rw [mul_pow, hat_sq]; norm_num [ptilde]
  obtain ⟨hP_dare, _, hL_eq⟩ := diagFinTwo_inclFst_dare' (1 / 2) (7 / 8) 1
    (by norm_num) (by norm_num)
  obtain ⟨hPtilde_dare, _, _⟩ := diagFinTwo_inclFst_dare' atilde (7 / 8) ptilde
    (by norm_num [ptilde]) hdare_tilde
  have hQ_nn : 0 ≤ Q := diagFinTwo_nonneg' (by norm_num) zero_le_one
  have hQ_lb :
      (7 / 8 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ Q := by
    have hdiff : Q - (7 / 8 : ℝ) • 1 = ContinuousLinearMap.diagFinTwo 0 (1 / 8) := by
      ext x i; fin_cases i <;> simp [Q, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [← sub_nonneg, hdiff]
    exact diagFinTwo_nonneg' le_rfl (by norm_num)
  have hDet : IsDetectable Atilde Q :=
    isDetectable_of_smul_one_le Atilde (by norm_num : (0 : ℝ) < 7 / 8) hQ_lb
  have hL_norm : ‖A + B ∘L riccatiGain A B R P‖ = 1 / 4 := by
    rw [hL_eq, opNorm_diagFinTwo_eq_max']; norm_num
  have hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ :=
    (gelfandRadius_le_norm _).trans_lt (by rw [hL_norm]; norm_num [ρ])
  have hτ_eq : (A + B ∘L riccatiGain A B R P).stabilityConst ρ = 1 :=
    ContinuousLinearMap.stabilityConst_eq_one_of_norm_le _ (by norm_num [ρ])
      (by rw [hL_norm]; norm_num [ρ])
  have hA_norm : ‖A‖ = 1 / 2 := by rw [opNorm_diagFinTwo_eq_max']; norm_num
  have hP_norm : ‖P‖ = 1 := by rw [opNorm_diagFinTwo_eq_max']; norm_num
  have hR_inv : ‖Ring.inverse R‖ = 1 := by
    dsimp only [R]; rw [Ring.inverse_one, norm_one]
  have hat_nn : 0 ≤ atilde := Real.sqrt_nonneg _
  have hat_diff : |1 / 2 - atilde| ≤ ε := by
    rw [abs_le]
    have hlo : (1 / 2 - ε) ^ 2 ≤ atilde ^ 2 := by rw [hat_sq]; norm_num [ptilde, ε]
    have hhi : atilde ^ 2 ≤ (1 / 2 + ε) ^ 2 := by rw [hat_sq]; norm_num [ptilde, ε]
    have h1 : 1 / 2 - ε ≤ atilde :=
      (sq_le_sq₀ (by norm_num [ε]) hat_nn).mp hlo
    have h2 : atilde ≤ 1 / 2 + ε :=
      (sq_le_sq₀ hat_nn (by norm_num [ε])).mp hhi
    constructor <;> linarith
  have hA_err : ‖A - Atilde‖ ≤ ε := by
    have hdiff : A - Atilde = ContinuousLinearMap.diagFinTwo (1 / 2 - atilde) 0 := by
      ext x i; fin_cases i <;> simp [A, Atilde, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [hdiff, opNorm_diagFinTwo_eq_max', abs_zero, max_eq_left (abs_nonneg (1 / 2 - atilde))]
    exact hat_diff
  have hB_err : ‖B - Btilde‖ ≤ ε := by simp [B, Btilde, ε]
  have hthresh : ε < min ‖B‖
      ((1 / 192) * (1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1))) *
        ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 4) *
        (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 * (‖Ring.inverse R‖ + 1)⁻¹ ^ 2) := by
    rw [opNorm_inclFstFinTwo', hL_norm, hP_norm, hτ_eq, hA_norm, hR_inv]
    norm_num [ρ, ε]
  have hP_diff_norm : ‖P - Ptilde‖ = 1 / 1000000 := by
    have hdiff : P - Ptilde = ContinuousLinearMap.diagFinTwo (1 - ptilde) 0 := by
      ext x i; fin_cases i <;> simp [P, Ptilde, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [hdiff, opNorm_diagFinTwo_eq_max']
    norm_num [ptilde]
  have hP_ge : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ P :=
    one_le_diagFinTwo le_rfl le_rfl
  have hPtilde_ge : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ Ptilde :=
    one_le_diagFinTwo (by norm_num [ptilde]) le_rfl
  have hPtilde_nn : 0 ≤ Ptilde := diagFinTwo_nonneg' (by norm_num [ptilde]) zero_le_one
  have hbound : ‖P - Ptilde‖ ≤
      6 * ε * (((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
        (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) :=
    norm_riccatiOp_sub_le A Atilde B Btilde Q hP_ge zero_lt_one (by simp [R]) hP_dare
      hQ_nn hPtilde_nn hPtilde_dare hDet hA_err hB_err hL_rad (by norm_num [ρ]) hthresh
  exact ⟨hP_ge, hPtilde_ge, le_rfl, hQ_nn, hDet, hP_dare, hPtilde_dare, hL_rad,
    by norm_num [ρ], hA_err, hB_err, hthresh, by rw [hP_diff_norm]; norm_num, hbound⟩

private lemma jordanHalfFinTwo_pow_e1' (k : ℕ) :
    (ContinuousLinearMap.jordanHalfFinTwo ^ k) (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)) =
      WithLp.toLp 2 ![(k : ℝ) * (1 / 2 : ℝ) ^ (k - 1), (1 / 2 : ℝ) ^ k] := by
  induction k with
  | zero =>
    ext i; fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih,
      ContinuousLinearMap.jordanHalfFinTwo_apply]
    ext i; fin_cases i
    · cases k with
      | zero => simp
      | succ m =>
        dsimp
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    · dsimp; ring

/-- **Counterexamples for `RiccatiBound` spectral-radius strictness and constants
(`document.tex`, line 705; `proof_riccati_bound.tex`, lines 311, 358–366, 412, 457, 469):**
1. `ContinuousLinearMap.jordanHalfFinTwo` satisfies `gelfandRadius L = 1 / 2 < 1`, yet
   `k ↦ ‖L ^ k‖ / (1 / 2) ^ k` is unbounded above (`≥ 2 * k`), refuting `ρ(L) ≤ ζ < 1`.
2. On `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`, `B = inclFstFinTwo`,
   `B̃ = 2 • inclFstFinTwo`, `R = 1`, `ε = ‖B‖ = 1` satisfy `‖B - B̃‖ ≤ ε` and `ε ≤ ‖B‖`, yet
   `‖controlGram B̃ R‖ = 4 * ‖controlGram B R‖ > ‖controlGram B R‖`, refuting `‖Ñ‖ ≤ ‖N‖`;
   moreover, for nontrivial `(A, B, R, P, L, ρ, ε)` with `L ≠ 0`, `controlGram B R ≠ 0`, `ε > 0`,
   the dropped-factor-`6` formula at `proof_riccati_bound.tex:469` is strictly smaller than the
   true `6`-scaled expression. -/
theorem exists_counterexample_riccatiBound_strict_and_constants :
    (gelfandRadius ContinuousLinearMap.jordanHalfFinTwo = 1 / 2 ∧
      (1 / 2 : ℝ) < 1 ∧
      ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖ContinuousLinearMap.jordanHalfFinTwo ^ k‖ / (1 / 2 : ℝ) ^ k)) ∧
    ∃ (B Btilde : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (εB : ℝ)
      (A Q P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (ρ ε : ℝ),
      let L := A + B ∘L riccatiGain A B R P
      let Cτ := (L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)
      ‖B - Btilde‖ ≤ εB ∧ εB ≤ ‖B‖ ∧
      ‖controlGram Btilde R‖ = 4 * ‖controlGram B R‖ ∧
      ‖controlGram B R‖ < ‖controlGram Btilde R‖ ∧
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ P ∧
      (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ R ∧
      0 ≤ Q ∧ riccatiOp A B Q R P = P ∧ gelfandRadius L < ρ ∧ ρ < 1 ∧
      L ≠ 0 ∧ controlGram B R ≠ 0 ∧ 0 < ε ∧
      12 * Cτ * ((‖P‖ + 1) * (‖B‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) +
          Cτ * ‖L‖ ^ 2 * ‖controlGram B R‖) *
          (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) * ε <
        12 * Cτ * ((‖P‖ + 1) * (‖B‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) +
            6 * Cτ * ‖L‖ ^ 2 * ‖controlGram B R‖) *
            (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) * ε ∧
      12 * Cτ * ((‖P‖ + 1) * (‖B‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) +
          Cτ * ‖L‖ ^ 2 * ‖controlGram B R‖) *
          (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) * ε <
        32 * Cτ * ((‖P‖ + 1) * (‖B‖ + 1) ^ 2 * (‖Ring.inverse R‖ + 1) +
            6 * Cτ * ‖L‖ ^ 2 * ‖controlGram B R‖) *
            (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) * ε := by
  have hj_rad : gelfandRadius ContinuousLinearMap.jordanHalfFinTwo = 1 / 2 :=
    ContinuousLinearMap.witness_jordan_steinOp_finTwo.2.1
  have hj_unbdd :
      ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖ContinuousLinearMap.jordanHalfFinTwo ^ k‖ / (1 / 2 : ℝ) ^ k) := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (M / 2)
    let k : ℕ := n + 1
    have he1 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have hpow_lb :
        ((k : ℝ) * (1 / 2 : ℝ) ^ n) ≤
          ‖ContinuousLinearMap.jordanHalfFinTwo ^ k‖ := by
      have hcoord : ((k : ℝ) * (1 / 2 : ℝ) ^ n) ^ 2 ≤
          ‖(ContinuousLinearMap.jordanHalfFinTwo ^ k)
            (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))‖ ^ 2 := by
        rw [jordanHalfFinTwo_pow_e1', EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [k, Nat.add_sub_cancel, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, le_add_iff_nonneg_right]
        positivity
      have hvec : (k : ℝ) * (1 / 2 : ℝ) ^ n ≤
          ‖(ContinuousLinearMap.jordanHalfFinTwo ^ k)
            (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))‖ :=
        (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hcoord
      have hop := (ContinuousLinearMap.jordanHalfFinTwo ^ k).le_opNorm
        (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))
      rw [he1, mul_one] at hop
      exact hvec.trans hop
    have hdiv_lb : 2 * (k : ℝ) ≤
        ‖ContinuousLinearMap.jordanHalfFinTwo ^ k‖ / (1 / 2 : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * (k : ℝ) * (1 / 2 : ℝ) ^ k
          = (k : ℝ) * (1 / 2 : ℝ) ^ n := by
            simp only [k, pow_succ]; ring
        _ ≤ ‖ContinuousLinearMap.jordanHalfFinTwo ^ k‖ := hpow_lb
    have hmem : ‖ContinuousLinearMap.jordanHalfFinTwo ^ k‖ / (1 / 2 : ℝ) ^ k ≤ M :=
      hM ⟨k, rfl⟩
    have hkn : (n : ℝ) < (k : ℝ) := by simp [k]
    linarith
  refine ⟨⟨hj_rad, by norm_num, hj_unbdd⟩, ?_⟩
  let B := inclFstFinTwo
  let Btilde := (2 : ℝ) • inclFstFinTwo
  let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
  let εB : ℝ := ‖B‖
  let A := ContinuousLinearMap.diagFinTwo 1 0
  let Q := ContinuousLinearMap.diagFinTwo (1 / 2 : ℝ) 1
  let P := ContinuousLinearMap.diagFinTwo 1 1
  refine ⟨B, Btilde, R, εB, A, Q, P, 3 / 4, 1, ?_⟩
  dsimp only
  have hB_norm : ‖B‖ = 1 := opNorm_inclFstFinTwo'
  have hB_err : ‖B - Btilde‖ ≤ εB := by
    have hsub : B - Btilde = -B := by
      ext u i; fin_cases i <;> simp [B, Btilde]; ring
    rw [hsub, norm_neg]
  have hN_eq : controlGram B R = ContinuousLinearMap.diagFinTwo 1 0 := by
    ext x i; fin_cases i <;>
      simp [controlGram_apply, B, R, adjoint_inclFstFinTwo', ContinuousLinearMap.diagFinTwo_apply]
  have hNt_eq : controlGram Btilde R = ContinuousLinearMap.diagFinTwo 4 0 := by
    have hadj : Btilde.adjoint = (2 : ℝ) • projFstFinTwo := by
      simp [Btilde, map_smul, adjoint_inclFstFinTwo']
    ext x i; fin_cases i
    · simp [controlGram_apply, Btilde, R, hadj, ContinuousLinearMap.diagFinTwo_apply]; ring
    · simp [controlGram_apply, Btilde, R, hadj, ContinuousLinearMap.diagFinTwo_apply]
  have hN_norm : ‖controlGram B R‖ = 1 := by
    rw [hN_eq, opNorm_diagFinTwo_eq_max']; norm_num
  have hNt_norm : ‖controlGram Btilde R‖ = 4 := by
    rw [hNt_eq, opNorm_diagFinTwo_eq_max']; norm_num
  have hNt_mul : ‖controlGram Btilde R‖ = 4 * ‖controlGram B R‖ := by
    rw [hNt_norm, hN_norm]; norm_num
  have hNt_gt : ‖controlGram B R‖ < ‖controlGram Btilde R‖ := by
    rw [hN_norm, hNt_norm]; norm_num
  obtain ⟨hP_dare, _, hL_eq⟩ := diagFinTwo_inclFst_dare' 1 (1 / 2) 1 (by norm_num) (by norm_num)
  have hP_ge : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ P :=
    one_le_diagFinTwo le_rfl le_rfl
  have hQ_nn : 0 ≤ Q := diagFinTwo_nonneg' (by norm_num) zero_le_one
  have hL_norm : ‖A + B ∘L riccatiGain A B R P‖ = 1 / 2 := by
    rw [hL_eq, opNorm_diagFinTwo_eq_max']; norm_num
  have hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < 3 / 4 :=
    (gelfandRadius_le_norm _).trans_lt (by rw [hL_norm]; norm_num)
  have hL_ne : A + B ∘L riccatiGain A B R P ≠ 0 := fun h ↦ by
    have := hL_norm; rw [h, norm_zero] at this; norm_num at this
  have hN_ne : controlGram B R ≠ 0 := fun h ↦ by
    have := hN_norm; rw [h, norm_zero] at this; norm_num at this
  have hτ_eq : (A + B ∘L riccatiGain A B R P).stabilityConst (3 / 4) = 1 :=
    ContinuousLinearMap.stabilityConst_eq_one_of_norm_le _ (by norm_num)
      (by rw [hL_norm]; norm_num)
  have hA_norm : ‖A‖ = 1 := by rw [opNorm_diagFinTwo_eq_max']; norm_num
  have hP_norm : ‖P‖ = 1 := by rw [opNorm_diagFinTwo_eq_max']; norm_num
  have hR_inv : ‖Ring.inverse R‖ = 1 := by
    dsimp only [R]; rw [Ring.inverse_one, norm_one]
  refine ⟨hB_err, le_rfl, hNt_mul, hNt_gt, hP_ge, le_rfl, hQ_nn, hP_dare, hL_rad, by norm_num,
    hL_ne, hN_ne, zero_lt_one, ?_, ?_⟩ <;>
  · rw [hτ_eq, hA_norm, hP_norm, hB_norm, hR_inv, hL_norm, hN_norm]
    norm_num

end ConcreteWitnesses

end Papers.arxiv_2403_02811.KoopmanLQR
