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

public import Papers.arxiv_2403_02811.KoopmanSystem

import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Nyström Tikhonov Variational Optimality

Formalizes the variational optimality and uniqueness of the regularized Nyström Koopman transition
operator (, `document.tex`,
lines 411–422) of Caldarelli, Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras, and Rosasco,
*Linear quadratic control of nonlinear systems with Koopman operator learning and the Nyström
method* (`arXiv:2403.02811`), on arbitrary complete real Hilbert spaces `H₁` and `U`.

## Main declarations

- `nystromTikhonovObjective`, `nystromTikhonovObjective_def`: Nyström Tikhonov-regularized
  regression objective `ℛ(Π_{out,x} W Π_in) + γ ‖W‖_{HS}^2`.
- `isHilbertSchmidt_nystromTransitionOp`, `outStateProj_comp_nystromTransitionOp`,
  `nystromTransitionOp_comp_inCompoundProj`: Hilbert–Schmidt and projection invariance properties of
  `nystromTransitionOp`.
- `nystromTikhonovObjective_eq_add`, `isMinOn_nystromTikhonovObjective`,
  `eq_nystromTransitionOp_of_nystromTikhonovObjective_le`: completing-the-square identity, global
  minimizer property, and uniqueness over all Hilbert–Schmidt operators.

## Source correspondence

*  (`document.tex`, lines 417–421):
  `Papers.arxiv_2403_02811.NystromVector.nystromTikhonovObjective`,
  `Papers.arxiv_2403_02811.NystromVector.isMinOn_nystromTikhonovObjective`,
  `Papers.arxiv_2403_02811.NystromVector.eq_nystromTransitionOp_of_nystromTikhonovObjective_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_02811.NystromVector

open ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace
open Papers.arxiv_2403_02811.KoopmanSystem

/-! ### Nyström Tikhonov Variational Optimality -/

section NystromTikhonov

private lemma one_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    (1 : F →L[ℝ] F) ∘L T = T := by
  ext x; rfl

private lemma hilbertSchmidtEnergy_eq_proj_add_compl {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : F →L[ℝ] F} (hPsa : IsSelfAdjoint P) (hPid : P ∘L P = P)
    (T : E →L[ℝ] F) (b : HilbertBasis ι ℝ E) :
    T.hilbertSchmidtEnergy b =
      (P ∘L T).hilbertSchmidtEnergy b + ((1 - P) ∘L T).hilbertSchmidtEnergy b := by
  have hPadj : P.adjoint = P := by rw [← star_eq_adjoint, hPsa.star_eq]
  rw [hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_def, ← tsum_add]
  refine tsum_congr fun i ↦ ?_
  set v := T (b i)
  have horth : ⟪P v, (1 - P) v⟫_ℝ = 0 := by
    have hPPv : P (P v) = P v := DFunLike.congr_fun hPid v
    have hinner : ⟪P v, P v⟫_ℝ = ⟪P v, v⟫_ℝ := by
      calc ⟪P v, P v⟫_ℝ = ⟪v, P.adjoint (P v)⟫_ℝ := (adjoint_inner_right P v (P v)).symm
        _ = ⟪P v, v⟫_ℝ := by rw [hPadj, hPPv, real_inner_comm]
    rw [sub_apply, one_apply_eq_self, inner_sub_right, hinner, sub_self]
  have hpyth : ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2 := by
    have hv : v = P v + (1 - P) v := by simp [sub_apply]
    conv_lhs => rw [hv]
    rw [norm_add_sq_real, horth]; ring
  have he (x : F) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm]
  rw [comp_apply, comp_apply, he v, he (P v), he ((1 - P) v), hpyth,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

private lemma sq_hilbertSchmidtNorm_eq_proj_add_compl {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : F →L[ℝ] F} (hPsa : IsSelfAdjoint P) (hPid : P ∘L P = P)
    {T : E →L[ℝ] F} (hT : T.IsHilbertSchmidt) :
    T.hilbertSchmidtNorm ^ 2 =
      (P ∘L T).hilbertSchmidtNorm ^ 2 + ((1 - P) ∘L T).hilbertSchmidtNorm ^ 2 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ E
  have he := hilbertSchmidtEnergy_eq_proj_add_compl hPsa hPid T b
  have h1 := (hT.comp_left P).hilbertSchmidtEnergy_ne_top b
  have h2 := (hT.comp_left (1 - P)).hilbertSchmidtEnergy_ne_top b
  rw [sq_hilbertSchmidtNorm T b, sq_hilbertSchmidtNorm (P ∘L T) b,
    sq_hilbertSchmidtNorm ((1 - P) ∘L T) b, he, ENNReal.toReal_add h1 h2]

private lemma sq_hilbertSchmidtNorm_eq_biProj_add_compl {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : F →L[ℝ] F} {Q : E →L[ℝ] E} (hPsa : IsSelfAdjoint P) (hPid : P ∘L P = P)
    (hQsa : IsSelfAdjoint Q) (hQid : Q ∘L Q = Q) {W : E →L[ℝ] F} (hW : W.IsHilbertSchmidt) :
    W.hilbertSchmidtNorm ^ 2 =
      (P ∘L W ∘L Q).hilbertSchmidtNorm ^ 2 + (W - P ∘L W ∘L Q).hilbertSchmidtNorm ^ 2 := by
  have hQadj : Q.adjoint = Q := by rw [← star_eq_adjoint, hQsa.star_eq]
  have hPW := hW.comp_left P
  have hPWQ : (P ∘L W ∘L Q).IsHilbertSchmidt := by
    rw [← comp_assoc]; exact hPW.comp_right Q
  have hstep1 := sq_hilbertSchmidtNorm_eq_proj_add_compl hPsa hPid hW
  have hstep2 := sq_hilbertSchmidtNorm_eq_proj_add_compl hQsa hQid hPW.adjoint
  have hadj1 : (Q ∘L (P ∘L W).adjoint).hilbertSchmidtNorm = (P ∘L W ∘L Q).hilbertSchmidtNorm := by
    rw [← hilbertSchmidtNorm_adjoint (P ∘L W ∘L Q), ← comp_assoc P W Q, adjoint_comp (P ∘L W) Q,
      hQadj]
  have hadj2 : ((1 - Q) ∘L (P ∘L W).adjoint).hilbertSchmidtNorm =
      (P ∘L W ∘L (1 - Q)).hilbertSchmidtNorm := by
    rw [← hilbertSchmidtNorm_adjoint (P ∘L W ∘L (1 - Q)), ← comp_assoc P W (1 - Q),
      adjoint_comp (P ∘L W) (1 - Q), map_sub ContinuousLinearMap.adjoint, adjoint_one, hQadj]
  rw [hilbertSchmidtNorm_adjoint, hadj1, hadj2] at hstep2
  have hstep3 := sq_hilbertSchmidtNorm_eq_proj_add_compl hPsa hPid (hW.sub hPWQ)
  have hPP (y : F) : P (P y) = P y := by
    simpa only [comp_apply] using DFunLike.congr_fun hPid y
  have hp1 : P ∘L (W - P ∘L W ∘L Q) = P ∘L W ∘L (1 - Q) := by
    ext x; simp [sub_apply, comp_apply, hPP]
  have hp2 : (1 - P) ∘L (W - P ∘L W ∘L Q) = (1 - P) ∘L W := by
    ext x; simp [sub_apply, comp_apply, hPP]
  rw [hp1, hp2] at hstep3; linarith

private lemma hs_tikhonov_eq_add {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {Z₀ : F →L[ℝ] G} (hZ₀ : Z₀.IsHilbertSchmidt) (S₀ : E →L[ℝ] G) {γ : ℝ} (hγ : 0 < γ)
    {U₀ G₀ : E →L[ℝ] F} (hU₀ : U₀.IsHilbertSchmidt) (hG₀_hs : G₀.IsHilbertSchmidt)
    (hG₀ : G₀ = Z₀.adjoint ∘L Ring.inverse (S₀ ∘L S₀.adjoint + γ • 1) ∘L S₀) :
    (Z₀ - S₀ ∘L U₀.adjoint).hilbertSchmidtNorm ^ 2 + γ * U₀.hilbertSchmidtNorm ^ 2 =
      ((Z₀ - S₀ ∘L G₀.adjoint).hilbertSchmidtNorm ^ 2 + γ * G₀.hilbertSchmidtNorm ^ 2) +
        ((S₀ ∘L (U₀ - G₀).adjoint).hilbertSchmidtNorm ^ 2 +
          γ * (U₀ - G₀).hilbertSchmidtNorm ^ 2) := by
  have hu := isUnit_adjoint_comp_add_smul S₀ hγ
  have hinv_sa : IsSelfAdjoint (Ring.inverse (S₀.adjoint ∘L S₀ + γ • 1)) := by
    simpa only [adjoint_adjoint] using isSelfAdjoint_ringInverse_comp_adjoint_add_smul S₀.adjoint hγ
  have hG₀_adj : G₀.adjoint = Ring.inverse (S₀.adjoint ∘L S₀ + γ • 1) ∘L S₀.adjoint ∘L Z₀ := by
    have hr : G₀ = Z₀.adjoint ∘L (S₀ ∘L Ring.inverse (S₀.adjoint ∘L S₀ + γ • 1)) := by
      rw [hG₀, ringInverse_comp_adjoint_add_smul_comp S₀ hγ]
    rw [hr, adjoint_comp, adjoint_comp, comp_assoc, ← star_eq_adjoint, hinv_sa.star_eq,
      adjoint_adjoint]
  have hnormal (y : F) : S₀.adjoint (Z₀ y - S₀ (G₀.adjoint y)) = γ • G₀.adjoint y := by
    have hmul : (S₀.adjoint ∘L S₀ + γ • 1) (G₀.adjoint y) = S₀.adjoint (Z₀ y) := by
      rw [hG₀_adj, ← comp_apply (S₀.adjoint ∘L S₀ + γ • 1), ← comp_assoc,
        ← ContinuousLinearMap.mul_def (S₀.adjoint ∘L S₀ + γ • 1),
        Ring.mul_inverse_cancel _ hu, one_comp_clm, comp_apply]
    simp only [add_apply, comp_apply, smul_apply, one_apply_eq_self] at hmul
    rw [map_sub, sub_eq_iff_eq_add, add_comm]; exact hmul.symm
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ F
  have hpoint (j : ι) :
      ‖(Z₀ - S₀ ∘L U₀.adjoint) (b j)‖ ^ 2 + γ * ‖U₀.adjoint (b j)‖ ^ 2 =
        (‖(Z₀ - S₀ ∘L G₀.adjoint) (b j)‖ ^ 2 + γ * ‖G₀.adjoint (b j)‖ ^ 2) +
          (‖(S₀ ∘L (U₀ - G₀).adjoint) (b j)‖ ^ 2 + γ * ‖(U₀ - G₀).adjoint (b j)‖ ^ 2) := by
    set r := (Z₀ - S₀ ∘L G₀.adjoint) (b j); set g := G₀.adjoint (b j)
    set δ := (U₀ - G₀).adjoint (b j)
    have hs1 : (Z₀ - S₀ ∘L U₀.adjoint) (b j) = r - S₀ δ := by
      simp only [r, δ, sub_apply, comp_apply, map_sub ContinuousLinearMap.adjoint, map_sub]; abel
    have hs2 : U₀.adjoint (b j) = g + δ := by
      simp only [g, δ, map_sub ContinuousLinearMap.adjoint, sub_apply, add_sub_cancel]
    have hcross : ⟪r, S₀ δ⟫_ℝ = γ * ⟪g, δ⟫_ℝ := by
      rw [← adjoint_inner_left]; have hn := hnormal (b j)
      simp only [r, g, sub_apply, comp_apply] at hn ⊢
      rw [hn, inner_smul_left, RCLike.conj_to_real]
    rw [hs1, hs2, norm_sub_sq_real, norm_add_sq_real, hcross,
      show (S₀ ∘L (U₀ - G₀).adjoint) (b j) = S₀ δ from rfl]; ring
  have hUG := hU₀.sub hG₀_hs
  have hrU := hZ₀.sub (hU₀.adjoint.comp_left S₀)
  have hrG := hZ₀.sub (hG₀_hs.adjoint.comp_left S₀)
  have hSδ := hUG.adjoint.comp_left S₀
  rw [← hilbertSchmidtNorm_adjoint U₀, ← hilbertSchmidtNorm_adjoint G₀,
    ← hilbertSchmidtNorm_adjoint (U₀ - G₀),
    ← hrU.tsum_norm_sq_apply b, ← hU₀.adjoint.tsum_norm_sq_apply b,
    ← hrG.tsum_norm_sq_apply b, ← hG₀_hs.adjoint.tsum_norm_sq_apply b,
    ← hSδ.tsum_norm_sq_apply b, ← hUG.adjoint.tsum_norm_sq_apply b,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← (hrU.summable_norm_sq_apply b).tsum_add
      ((hU₀.adjoint.summable_norm_sq_apply b).mul_left γ),
    ← (hrG.summable_norm_sq_apply b).tsum_add
      ((hG₀_hs.adjoint.summable_norm_sq_apply b).mul_left γ),
    ← (hSδ.summable_norm_sq_apply b).tsum_add
      ((hUG.adjoint.summable_norm_sq_apply b).mul_left γ),
    ← ((hrG.summable_norm_sq_apply b).add
      ((hG₀_hs.adjoint.summable_norm_sq_apply b).mul_left γ)).tsum_add
      ((hSδ.summable_norm_sq_apply b).add ((hUG.adjoint.summable_norm_sq_apply b).mul_left γ))]
  exact tsum_congr hpoint

variable (H₁ : Type*) {X U : Type*} {n m : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Nyström Tikhonov-regularized regression objective
`ℛ(Π_{out,x} W Π_in) + γ ‖W‖_{HS}^2` (, `document.tex:417`). -/
def nystromTikhonovObjective (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) : ℝ :=
  empiricalRisk H₁ xIn xOut uIn
      (outStateProj H₁ xLdmOut ∘L W ∘L inCompoundProj H₁ xLdmIn) +
    γ * W.hilbertSchmidtNorm ^ 2

theorem nystromTikhonovObjective_def (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) :
    nystromTikhonovObjective H₁ xIn xOut uIn xLdmIn xLdmOut γ W =
      empiricalRisk H₁ xIn xOut uIn
          (outStateProj H₁ xLdmOut ∘L W ∘L inCompoundProj H₁ xLdmIn) +
        γ * W.hilbertSchmidtNorm ^ 2 := by
  rw [nystromTikhonovObjective]

/-- The Nyström transition operator `G̃` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_nystromTransitionOp (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ).IsHilbertSchmidt := by
  rw [nystromTransitionOp_def]
  set A : EuclideanSpace ℝ (Fin n) →L[ℝ] H₁ :=
    outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
      Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
        (compoundSampleOp H₁ xIn uIn).adjoint + γ • 1)
  have heq :
      outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
        Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
          (compoundSampleOp H₁ xIn uIn).adjoint + γ • 1) ∘L
        compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn =
      (A ∘L compoundSampleOp H₁ xIn uIn) ∘L inCompoundProj H₁ xLdmIn := by
    refine ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  exact ((isHilbertSchmidt_of_finiteDimensional A).comp_right _).comp_right _

theorem outStateProj_comp_nystromTransitionOp (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    outStateProj H₁ xLdmOut ∘L nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [nystromTransitionOp_def]
  simpa only [comp_apply] using DFunLike.congr_fun (outStateProj_comp_self H₁ xLdmOut) _

theorem nystromTransitionOp_comp_inCompoundProj (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ ∘L inCompoundProj H₁ xLdmIn =
      nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hQQ := DFunLike.congr_fun (inCompoundProj_comp_self H₁ (U := U) xLdmIn) w
  simp only [comp_apply] at hQQ ⊢
  rw [nystromTransitionOp_def]; simp only [comp_apply, hQQ]

private lemma empiricalRisk_eq_projected_add_compl (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (T : WithLp 2 (H₁ × U) →L[ℝ] H₁)
    (hT_out : outStateProj H₁ xLdmOut ∘L T = T) (hT_in : T ∘L inCompoundProj H₁ xLdmIn = T) :
    empiricalRisk H₁ xIn xOut uIn T =
      ((stateOutputSampleOp H₁ xOut ∘L outStateProj H₁ xLdmOut) -
        (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn) ∘L
          T.adjoint).hilbertSchmidtNorm ^ 2 +
        ((1 - outStateProj H₁ xLdmOut) ∘L
          (stateOutputSampleOp H₁ xOut).adjoint).hilbertSchmidtNorm ^ 2 := by
  have hPout_sa := isSelfAdjoint_outStateProj H₁ xLdmOut
  have hPout_adj : (outStateProj H₁ xLdmOut).adjoint = outStateProj H₁ xLdmOut := by
    rw [← star_eq_adjoint, hPout_sa.star_eq]
  have hPin_adj : (inCompoundProj H₁ (U := U) xLdmIn).adjoint = inCompoundProj H₁ xLdmIn := by
    rw [← star_eq_adjoint, (isSelfAdjoint_inCompoundProj H₁ (U := U) xLdmIn).star_eq]
  rw [empiricalRisk_eq_sq_hilbertSchmidtNorm, ← hilbertSchmidtNorm_adjoint,
    map_sub ContinuousLinearMap.adjoint, adjoint_comp, adjoint_adjoint,
    sq_hilbertSchmidtNorm_eq_proj_add_compl hPout_sa (outStateProj_comp_self H₁ xLdmOut)
      (isHilbertSchmidt_of_finiteDimensional _)]
  have hp1 :
      outStateProj H₁ xLdmOut ∘L
        ((stateOutputSampleOp H₁ xOut).adjoint - T ∘L (compoundSampleOp H₁ xIn uIn).adjoint) =
      ((stateOutputSampleOp H₁ xOut ∘L outStateProj H₁ xLdmOut) -
        (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn) ∘L T.adjoint).adjoint := by
    rw [show outStateProj H₁ xLdmOut ∘L
        ((stateOutputSampleOp H₁ xOut).adjoint - T ∘L (compoundSampleOp H₁ xIn uIn).adjoint) =
        outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint -
          (outStateProj H₁ xLdmOut ∘L T) ∘L (compoundSampleOp H₁ xIn uIn).adjoint from
      ContinuousLinearMap.ext fun _ ↦ by simp [sub_apply, comp_apply]]
    rw [hT_out, map_sub ContinuousLinearMap.adjoint, adjoint_comp, hPout_adj, adjoint_comp,
      adjoint_adjoint, adjoint_comp, hPin_adj, ← comp_assoc T (inCompoundProj H₁ xLdmIn), hT_in]
  have hp2 :
      (1 - outStateProj H₁ xLdmOut) ∘L
        ((stateOutputSampleOp H₁ xOut).adjoint - T ∘L (compoundSampleOp H₁ xIn uIn).adjoint) =
      (1 - outStateProj H₁ xLdmOut) ∘L (stateOutputSampleOp H₁ xOut).adjoint := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hPT := DFunLike.congr_fun hT_out ((compoundSampleOp H₁ xIn uIn).adjoint v)
    simp only [comp_apply] at hPT; simp [sub_apply, comp_apply, hPT]
  rw [hp1, hp2, hilbertSchmidtNorm_adjoint]

/-- **Completing-the-square identity for the Nyström Tikhonov objective:** for every
Hilbert–Schmidt operator `W` and `0 < γ`,
`𝒥_Nys(W) = 𝒥_Nys(G̃) + ‖S Π_in (Π_{out,x} W Π_in - G̃)^*‖_{HS}^2 + γ ‖W - G̃‖_{HS}^2`. -/
theorem nystromTikhonovObjective_eq_add (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) {γ : ℝ} (hγ : 0 < γ)
    {W : WithLp 2 (H₁ × U) →L[ℝ] H₁} (hW : W.IsHilbertSchmidt) :
    let Wp := outStateProj H₁ xLdmOut ∘L W ∘L inCompoundProj H₁ xLdmIn
    let Gnys := nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
    nystromTikhonovObjective H₁ xIn xOut uIn xLdmIn xLdmOut γ W =
      nystromTikhonovObjective H₁ xIn xOut uIn xLdmIn xLdmOut γ Gnys +
        ((compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn) ∘L
          (Wp - Gnys).adjoint).hilbertSchmidtNorm ^ 2 +
        γ * (W - Gnys).hilbertSchmidtNorm ^ 2 := by
  intro Wp Gnys
  have hPout_sa := isSelfAdjoint_outStateProj H₁ xLdmOut
  have hPout_id := outStateProj_comp_self H₁ xLdmOut
  have hPin_sa := isSelfAdjoint_inCompoundProj H₁ (U := U) xLdmIn
  have hPin_id := inCompoundProj_comp_self H₁ (U := U) xLdmIn
  have hG := isHilbertSchmidt_nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
  have hWp : Wp.IsHilbertSchmidt := by
    dsimp only [Wp]; rw [← comp_assoc]
    exact (hW.comp_left (outStateProj H₁ xLdmOut)).comp_right (inCompoundProj H₁ xLdmIn)
  have hG_out := outStateProj_comp_nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
  have hG_in := nystromTransitionOp_comp_inCompoundProj H₁ xIn xOut uIn xLdmIn xLdmOut γ
  have hG_proj : outStateProj H₁ xLdmOut ∘L Gnys ∘L inCompoundProj H₁ xLdmIn = Gnys := by
    dsimp only [Gnys]; rw [hG_in, hG_out]
  have hWp_out : outStateProj H₁ xLdmOut ∘L Wp = Wp := by
    dsimp only [Wp]; rw [← comp_assoc, hPout_id]
  have hWp_in : Wp ∘L inCompoundProj H₁ xLdmIn = Wp := by
    dsimp only [Wp]; rw [comp_assoc, comp_assoc, hPin_id]
  have hZπ_hs : (stateOutputSampleOp H₁ xOut ∘L outStateProj H₁ xLdmOut).IsHilbertSchmidt := by
    rw [← adjoint_adjoint (stateOutputSampleOp H₁ xOut ∘L outStateProj H₁ xLdmOut)]
    exact (isHilbertSchmidt_of_finiteDimensional _).adjoint
  have hG_form :
      Gnys = (stateOutputSampleOp H₁ xOut ∘L outStateProj H₁ xLdmOut).adjoint ∘L
        Ring.inverse ((compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn) ∘L
          (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn).adjoint + γ • 1) ∘L
        (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn) := by
    have hPout_adj : (outStateProj H₁ xLdmOut).adjoint = outStateProj H₁ xLdmOut := by
      rw [← star_eq_adjoint, hPout_sa.star_eq]
    dsimp only [Gnys]
    rw [nystromTransitionOp_def, sampleOp_comp_inCompoundProj_comp_adjoint,
      adjoint_comp (stateOutputSampleOp H₁ xOut) (outStateProj H₁ xLdmOut), hPout_adj]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hcore := hs_tikhonov_eq_add hZπ_hs
    (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn) hγ hWp hG hG_form
  have hW_split := sq_hilbertSchmidtNorm_eq_biProj_add_compl hPout_sa hPout_id hPin_sa hPin_id hW
  have hWG_split :=
    sq_hilbertSchmidtNorm_eq_biProj_add_compl hPout_sa hPout_id hPin_sa hPin_id (hW.sub hG)
  have hWG_p : outStateProj H₁ xLdmOut ∘L (W - Gnys) ∘L inCompoundProj H₁ xLdmIn = Wp - Gnys := by
    rw [show outStateProj H₁ xLdmOut ∘L (W - Gnys) ∘L inCompoundProj H₁ xLdmIn =
        Wp - outStateProj H₁ xLdmOut ∘L Gnys ∘L inCompoundProj H₁ xLdmIn from
      ContinuousLinearMap.ext fun _ ↦ by simp [Wp, sub_apply, comp_apply], hG_proj]
  rw [hWG_p, show (W - Gnys) - (Wp - Gnys) = W - Wp by abel] at hWG_split
  have hrW := empiricalRisk_eq_projected_add_compl H₁ xIn xOut uIn xLdmIn xLdmOut Wp hWp_out hWp_in
  have hrG := empiricalRisk_eq_projected_add_compl H₁ xIn xOut uIn xLdmIn xLdmOut Gnys hG_out hG_in
  change nystromTikhonovObjective H₁ xIn xOut uIn xLdmIn xLdmOut γ W = _
  rw [nystromTikhonovObjective_def H₁ xIn xOut uIn xLdmIn xLdmOut γ W,
    nystromTikhonovObjective_def H₁ xIn xOut uIn xLdmIn xLdmOut γ Gnys, hG_proj]
  change W.hilbertSchmidtNorm ^ 2 =
      Wp.hilbertSchmidtNorm ^ 2 + (W - Wp).hilbertSchmidtNorm ^ 2 at hW_split
  change empiricalRisk H₁ xIn xOut uIn Wp + γ * W.hilbertSchmidtNorm ^ 2 =
    (empiricalRisk H₁ xIn xOut uIn Gnys + γ * Gnys.hilbertSchmidtNorm ^ 2) + _ + _
  rw [hrW, hrG, hW_split, hWG_split]; linear_combination hcore

/-- **Global variational optimality of `G̃` (,
`document.tex:417`):** for `0 < γ`, `nystromTransitionOp` minimizes `nystromTikhonovObjective`
over all Hilbert–Schmidt operators `W : WithLp 2 (H₁ × U) →L[ℝ] H₁`. -/
theorem isMinOn_nystromTikhonovObjective (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) {γ : ℝ} (hγ : 0 < γ) :
    IsMinOn (nystromTikhonovObjective H₁ xIn xOut uIn xLdmIn xLdmOut γ)
      {W : WithLp 2 (H₁ × U) →L[ℝ] H₁ | W.IsHilbertSchmidt}
      (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ) := by
  intro W hW; rw [Set.mem_ofPred_eq] at hW
  change nystromTikhonovObjective H₁ xIn xOut uIn xLdmIn xLdmOut γ
      (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ) ≤
    nystromTikhonovObjective H₁ xIn xOut uIn xLdmIn xLdmOut γ W
  rw [nystromTikhonovObjective_eq_add H₁ xIn xOut uIn xLdmIn xLdmOut hγ hW]
  set Wp := outStateProj H₁ xLdmOut ∘L W ∘L inCompoundProj H₁ xLdmIn
  set Gnys := nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
  have h1 : 0 ≤ ((compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn) ∘L
      (Wp - Gnys).adjoint).hilbertSchmidtNorm ^ 2 := sq_nonneg _
  have h2 : 0 ≤ γ * (W - Gnys).hilbertSchmidtNorm ^ 2 := by positivity
  linarith

/-- **Uniqueness of the global minimizer (,
`document.tex:417`):** for `0 < γ`, any Hilbert–Schmidt operator `W` whose Nyström Tikhonov
objective is at most that of `G̃` equals `G̃`. -/
theorem eq_nystromTransitionOp_of_nystromTikhonovObjective_le
    (xIn xOut : Fin n → X) (uIn : Fin n → U) (xLdmIn xLdmOut : Fin m → X)
    {γ : ℝ} (hγ : 0 < γ) {W : WithLp 2 (H₁ × U) →L[ℝ] H₁} (hW : W.IsHilbertSchmidt)
    (hle : nystromTikhonovObjective H₁ xIn xOut uIn xLdmIn xLdmOut γ W ≤
      nystromTikhonovObjective H₁ xIn xOut uIn xLdmIn xLdmOut γ
        (nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)) :
    W = nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ := by
  rw [nystromTikhonovObjective_eq_add H₁ xIn xOut uIn xLdmIn xLdmOut hγ hW] at hle
  set Wp := outStateProj H₁ xLdmOut ∘L W ∘L inCompoundProj H₁ xLdmIn
  set Gnys := nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
  have h1 : 0 ≤ ((compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn) ∘L
      (Wp - Gnys).adjoint).hilbertSchmidtNorm ^ 2 := sq_nonneg _
  have h2 : 0 ≤ γ * (W - Gnys).hilbertSchmidtNorm ^ 2 := by positivity
  have hzero : (W - Gnys).hilbertSchmidtNorm = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : γ * (W - Gnys).hilbertSchmidtNorm ^ 2 = 0)
      ).resolve_left hγ.ne')
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H₁
  have hne := (hW.sub
    (isHilbertSchmidt_nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ)
      ).adjoint.hilbertSchmidtEnergy_ne_top b
  have hzero2 : ((W - Gnys).adjoint.hilbertSchmidtEnergy b).toReal = 0 := by
    rw [← sq_hilbertSchmidtNorm, hilbertSchmidtNorm_adjoint, hzero, zero_pow two_ne_zero]
  have henergy0 : (W - Gnys).adjoint.hilbertSchmidtEnergy b = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hzero2).resolve_right hne
  rw [hilbertSchmidtEnergy_def, tsum_eq_zero_iff] at henergy0
  have hall (j : ι) : (W - Gnys).adjoint (b j) = 0 := by
    simpa only [pow_eq_zero_iff two_ne_zero, eNorm_eq_zero] using henergy0 j
  refine sub_eq_zero.mp (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [zero_apply]; refine b.repr.injective ?_; ext j
  rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, ← adjoint_inner_left,
    hall j, inner_zero_left]

end NystromTikhonov

end Papers.arxiv_2403_02811.NystromVector
