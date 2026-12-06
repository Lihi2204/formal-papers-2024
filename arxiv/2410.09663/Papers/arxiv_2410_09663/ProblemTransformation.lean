module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_09663.VirtualSystemBayes

/-!
# Problem Transformation: Control–Inference Equivalence (Theorem 1)

This module formalizes the control–inference equivalence of Section IV-A (`Problem Transformation`)
of Ali Vaziri and Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks*
(`arXiv:2410.09663v1`), building directly on the multi-step joint probability space, Markov
property, observation likelihood factorization, and Bayes' rule derived in
[`VirtualSystem.lean`](Papers/arxiv_2410_09663/VirtualSystem.lean):

1. **Derived Bayesian log-posterior and trajectory log-posterior (`virtualActiveLogPosterior`,
   `virtualFullLogPosterior`, `virtualBayesTrajectoryPosteriorPDF`)**: links the true Bayes
   posterior density `log p(W | Ȳ_{0:H})` (normalized by `p(Ȳ_{0:H}) > 0`) to
   `virtualActiveRolloutLogPosterior` and `virtualFullRolloutLogPosterior` modulo an explicit
   `w`-independent constant (`Real.log (virtualObsMarginalPDF ...)` plus `log p(ΔU_k)`).
2. **Kronecker covariance matching and Theorem 1 (`control_inference_equivalence`,
   `control_inference_equivalence_active`, `control_inference_equivalence_trajectory`,
   `control_inference_equivalence_special_case`,
   `canonicalVirtualSystem_control_inference_equivalence`)**: proves on any joint probability
   space `(Ω, P)` carrying mutually independent noises `W_s`, `V_{X,t}`, `V_{U,t}` (and
   instantiates on `CanonicalVirtualNoiseSpace`) both the Bayes posterior `condDistrib` identity
   and the strict equivalence (`IsMaxOn ↔ IsMinOn`) between maximizing `log p(X̄_{0:H} | Ȳ_{0:H})`
   and minimizing the CNN MPC cost under column-stacking Kronecker covariance matching
   `Ψ ⊗ₖ Σ = I_m ⊗ₖ W`.
3. **Counterexamples to literal reversed Kronecker order
   (`literalKroneckerCondition_trace_counterexample`,
   `literalTheorem1_control_inference_equivalence_counterexample`)**: verifies for `n = l = m = 2`
   that the literal reversed Kronecker order fails even on a concrete steady-state
   `SpatiotemporalConvNet`.

## Source correspondence

From `ArXiv_OIC_CNN.tex` (`arXiv:2410.09663v1`):

- Section IV-A (Eq. (6), Theorem 1, and special-case remark):
  `virtualActiveLogPosterior`, `virtualFullLogPosterior`, `virtualActiveRolloutLogPosterior`,
  `virtualFullRolloutLogPosterior`,
  `log_virtualBayesPosteriorPDF_eq_virtualActiveRolloutLogPosterior_sub`,
  `control_inference_equivalence_active`, `control_inference_equivalence`,
  `control_inference_equivalence_trajectory`, `control_inference_equivalence_special_case`,
  `canonicalVirtualSystem_control_inference_equivalence`,
  `literalKroneckerCondition_trace_counterexample`,
  `literalTheorem1_control_inference_equivalence_counterexample`.
-/

public section

namespace Papers.arxiv_2410_09663

open MeasureTheory NeuralNetwork PaperLib.NeuralNetwork ProbabilityTheory Real TauCeti.Probability
open scoped Kronecker Matrix Papers.arxiv_2410_09663

/-! ### MAP Estimation Objective and Control–Inference Equivalence (Theorem 1) -/

section ControlInferenceEquivalence

/-- Active-increment trajectory log-posterior objective (Eq. (6) and first log-likelihood display in
Section IV-A): sums `log p(X^{ref} | X_t) + log p(U^{ref} | U_t)` over `t = 0, …, H` and
`log p(ΔU_{s+1})` over active horizon steps `s = 0, …, H - 1`. -/
noncomputable def virtualActiveLogPosterior {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  (∑ t : Fin (H + 1),
    (Real.log (matrixNormalPDFReal (X t) SigmaVX PsiVX Xref) +
      Real.log (matrixNormalPDFReal (U t) SigmaVU PsiVU Uref))) +
    ∑ s : Fin H, Real.log (matrixNormalPDFReal 0 SigmaW PsiW (dU s.succ))

lemma virtualActiveLogPosterior_def {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    virtualActiveLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW X U dU =
      (∑ t : Fin (H + 1),
        (Real.log (matrixNormalPDFReal (X t) SigmaVX PsiVX Xref) +
          Real.log (matrixNormalPDFReal (U t) SigmaVU PsiVU Uref))) +
        ∑ s : Fin H, Real.log (matrixNormalPDFReal 0 SigmaW PsiW (dU s.succ)) := by rfl

/-- Full-horizon trajectory log-posterior objective summing `log p(X^{ref} | X_t)`,
`log p(U^{ref} | U_t)`, and `log p(ΔU_t)` over all `t : Fin (H + 1)`. -/
noncomputable def virtualFullLogPosterior {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin (H + 1),
    (Real.log (matrixNormalPDFReal (X t) SigmaVX PsiVX Xref) +
      Real.log (matrixNormalPDFReal (U t) SigmaVU PsiVU Uref) +
      Real.log (matrixNormalPDFReal 0 SigmaW PsiW (dU t)))

lemma virtualFullLogPosterior_def {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    virtualFullLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW X U dU =
      ∑ t : Fin (H + 1),
        (Real.log (matrixNormalPDFReal (X t) SigmaVX PsiVX Xref) +
          Real.log (matrixNormalPDFReal (U t) SigmaVU PsiVU Uref) +
          Real.log (matrixNormalPDFReal 0 SigmaW PsiW (dU t))) := by rfl

/-- Active-increment MAP rollout objective evaluated on `w : Fin H → Matrix (Fin l) (Fin m) ℝ`. -/
noncomputable def virtualActiveRolloutLogPosterior {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  virtualActiveLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
    (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w)

lemma virtualActiveRolloutLogPosterior_def {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualActiveRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        X₀ U₀ dU₀ w =
      virtualActiveLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w) := by rfl

/-- Full-horizon MAP rollout objective evaluated on `w : Fin H → Matrix (Fin l) (Fin m) ℝ`. -/
noncomputable def virtualFullRolloutLogPosterior {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  virtualFullLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
    (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w)

lemma virtualFullRolloutLogPosterior_def {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualFullRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW X₀ U₀ dU₀ w =
      virtualFullLogPosterior Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w) := by rfl

/-- Trajectory-level Bayes posterior density `p(X_{0:H}, U_{0:H}, ΔU_{0:H} | Ȳ_{0:H})` evaluated
on a state-control-increment trajectory triple `(X, U, dU)` by extracting active increments
`w_s = ΔU_{s+1}` and dividing the Markov joint density by `virtualObsMarginalPDF`. -/
noncomputable def virtualBayesTrajectoryPosteriorPDF {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (traj : (Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ))
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) : ℝ :=
  (virtualPriorPDF SigmaW PsiW (fun s : Fin H ↦ traj.2.2 s.succ) *
    ∏ t : Fin (H + 1), virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU
      (traj.1 t) (traj.2.1 t) (y t)) /
    virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y

theorem virtualBayesTrajectoryPosteriorPDF_eq_of_isFeasible {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    {traj : (Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)}
    (htraj : IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ traj.1 traj.2.1 traj.2.2)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    virtualBayesTrajectoryPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        traj y =
      virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        (fun s ↦ traj.2.2 s.succ) y := by
  rcases htraj.eq_rollout with ⟨hX, hU, _⟩
  simp only [virtualBayesTrajectoryPosteriorPDF, virtualBayesPosteriorPDF_def,
    virtualJointPDF_def, virtualObsLikelihood_def, hX, hU]

/-- **Derived Bayesian log-posterior identity**: the logarithm of the derived Markov Bayes
posterior density `virtualBayesPosteriorPDF` evaluated at the constant reference observation
`Ȳ_t = [X^{ref}; U^{ref}]` equals `virtualActiveRolloutLogPosterior` minus the evidence
log-normalizer `Real.log (virtualObsMarginalPDF ...)`. -/
theorem log_virtualBayesPosteriorPDF_eq_virtualActiveRolloutLogPosterior_sub {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    Real.log (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        w (fun _ ↦ packVirtualObs Xref Uref)) =
      virtualActiveRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
          X₀ U₀ dU₀ w -
        Real.log (virtualObsMarginalPDF (H := H) Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
          (fun _ ↦ packVirtualObs Xref Uref)) := by
  let yref : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ :=
    fun _ ↦ packVirtualObs Xref Uref
  have hpos_marg : 0 < virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
      SigmaW PsiW yref :=
    virtualObsMarginalPDF_pos Θ hact X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW yref
  have hpos_joint : 0 < virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
      SigmaW PsiW w yref :=
    virtualJointPDF_pos Θ X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW w yref
  have hpos_pr : 0 < virtualPriorPDF SigmaW PsiW w := virtualPriorPDF_pos hSigmaW hPsiW w
  have hpos_lik : 0 < virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w yref :=
    virtualObsLikelihood_pos Θ X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU w yref
  rw [virtualBayesPosteriorPDF_def, Real.log_div hpos_joint.ne' hpos_marg.ne']
  rw [virtualJointPDF_def, Real.log_mul hpos_pr.ne' hpos_lik.ne']
  have hlog_pr : Real.log (virtualPriorPDF SigmaW PsiW w) =
      ∑ s : Fin H, Real.log (matrixNormalPDFReal 0 SigmaW PsiW (w s)) := by
    rw [virtualPriorPDF_def, Real.log_prod]
    intro s _; exact (matrixNormalPDFReal_pos _ _ hSigmaW hPsiW).ne'
  have hlog_lik : Real.log (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w yref) =
      ∑ t : Fin (H + 1),
        (Real.log (matrixNormalPDFReal (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX Xref) +
          Real.log (matrixNormalPDFReal (rolloutControl U₀ w t) SigmaVU PsiVU Uref)) := by
    rw [virtualObsLikelihood_def, Real.log_prod]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hX_inl : (yref t).submatrix Sum.inl id = Xref := by
        ext i j; simp [yref, packVirtualObs_def]
      have hU_inr : (yref t).submatrix Sum.inr id = Uref := by
        ext i j; simp [yref, packVirtualObs_def]
      simp only [virtualObsSingleDensity_def, hX_inl, hU_inr]
      exact Real.log_mul (matrixNormalPDFReal_pos _ _ hSigmaVX hPsiVX).ne'
        (matrixNormalPDFReal_pos _ _ hSigmaVU hPsiVU).ne'
    · intro t _
      exact (virtualObsSingleDensity_pos hSigmaVX hPsiVX hSigmaVU hPsiVU _ _ _).ne'
  rw [hlog_pr, hlog_lik]
  simp only [virtualActiveRolloutLogPosterior_def, virtualActiveLogPosterior_def,
    rolloutIncrement_succ]
  ring

private lemma trace_transpose_mul_inv_mul_eq_vec_transpose {p m : ℕ}
    (W : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin p) (Fin m) ℝ) :
    (Eᵀ * W⁻¹ * E).trace =
      Eᵀ.vec ⬝ᵥ ((W ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ Eᵀ.vec) := by
  rw [Matrix.inv_kronecker, inv_one, Matrix.kronecker_mulVec_vec, Matrix.vec_dotProduct_vec,
    Matrix.trace_mul_comm Eᵀᵀ]
  simp only [Matrix.transpose_transpose, Matrix.one_mul, Matrix.mul_assoc]
  rw [← Matrix.trace_transpose (Eᵀ * (W⁻¹ * E))]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Kronecker covariance matching identity**: under column-stacking vectorization (`Matrix.vec`),
for positive-definite column covariance `Ψ` and matrices `Σ, W`, whenever
`Ψ ⊗ₖ Σ = I_m ⊗ₖ W`, the matrix-normal Mahalanobis trace `tr(Σ⁻¹ E Ψ⁻¹ Eᵀ)` equals the MPC
quadratic trace `tr(Eᵀ W⁻¹ E)` for every `E` (whereas row-stacking `Eᵀ.vec` uses `Σ ⊗ₖ Ψ = W ⊗ₖ I_m`
below). -/
theorem trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq {p m : ℕ}
    {Sigma W : Matrix (Fin p) (Fin p) ℝ} {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hPsi : Psi.PosDef)
    (hkron : Psi ⊗ₖ Sigma = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ W)
    (E : Matrix (Fin p) (Fin m) ℝ) :
    (Sigma⁻¹ * E * Psi⁻¹ * Eᵀ).trace = (Eᵀ * W⁻¹ * E).trace := by
  have h1 := trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec (U := Sigma) 0 E hPsi
  simp only [sub_zero] at h1
  have h2 : E.vec ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ W)⁻¹ *ᵥ E.vec) =
      (Eᵀ * W⁻¹ * E).trace := by
    rw [Matrix.inv_kronecker, inv_one, Matrix.kronecker_mulVec_vec, Matrix.vec_dotProduct_vec,
      Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, hkron, h2]

/-- Companion Kronecker covariance matching identity in the swapped Kronecker factor order
`Σ ⊗ₖ Ψ = W ⊗ₖ I_m` under positive-definite `Σ`. -/
theorem trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_symm_eq {p m : ℕ}
    {Sigma W : Matrix (Fin p) (Fin p) ℝ} {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hSigma : Sigma.PosDef)
    (hkron : Sigma ⊗ₖ Psi = W ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))
    (E : Matrix (Fin p) (Fin m) ℝ) :
    (Sigma⁻¹ * E * Psi⁻¹ * Eᵀ).trace = (Eᵀ * W⁻¹ * E).trace := by
  have h1 := trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec_transpose (V := Psi) 0 E hSigma
  simp only [sub_zero] at h1
  rw [h1, hkron, ← trace_transpose_mul_inv_mul_eq_vec_transpose]

private lemma log_matrixNormalPDFReal_fin_sub_eq {p m : ℕ}
    (M X : Matrix (Fin p) (Fin m) ℝ)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hSigma : Sigma.PosDef) (hPsi : Psi.PosDef) :
    Real.log (matrixNormalPDFReal M Sigma Psi X) =
      Real.log (matrixNormalPDFReal 0 Sigma Psi 0) -
        (Sigma⁻¹ * (X - M) * Psi⁻¹ * (X - M)ᵀ).trace / 2 := by
  rw [log_matrixNormalPDFReal_of_posDef M X hSigma hPsi,
    log_matrixNormalPDFReal_of_posDef 0 0 hSigma hPsi]
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, zero_div, sub_zero]

private lemma trace_sub_symm {p m : ℕ}
    (W : Matrix (Fin p) (Fin p) ℝ) (A B : Matrix (Fin p) (Fin m) ℝ) :
    ((B - A)ᵀ * W * (B - A)).trace = ((A - B)ᵀ * W * (A - B)).trace := by
  have h : B - A = -(A - B) := (neg_sub A B).symm
  rw [h, Matrix.transpose_neg]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- **Exact affine relation between `virtualActiveRolloutLogPosterior` and
`mpcActiveRolloutCost`** (Theorem 1, active-increment formulation): under positive-definite
covariances and Kronecker covariance matching, the MAP log-posterior equals
`-(1 / 2) * mpcActiveRolloutCost` plus an explicit `w`-independent normalizing constant. -/
theorem virtualActiveRolloutLogPosterior_eq_neg_half_add_const {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualActiveRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        X₀ U₀ dU₀ w =
      -(1 / 2 : ℝ) * mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀ w +
        (((H + 1 : ℕ) : ℝ) *
            (Real.log (matrixNormalPDFReal 0 SigmaVX PsiVX 0) +
              Real.log (matrixNormalPDFReal 0 SigmaVU PsiVU 0)) +
          (H : ℝ) * Real.log (matrixNormalPDFReal 0 SigmaW PsiW 0)) := by
  simp only [virtualActiveRolloutLogPosterior_def, virtualActiveLogPosterior_def,
    mpcActiveRolloutCost_def, rolloutIncrement_succ]
  have hX (t : Fin (H + 1)) :
      Real.log (matrixNormalPDFReal (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX Xref) =
        Real.log (matrixNormalPDFReal 0 SigmaVX PsiVX 0) -
          ((rolloutState Θ X₀ U₀ w t - Xref)ᵀ * R⁻¹ *
            (rolloutState Θ X₀ U₀ w t - Xref)).trace / 2 := by
    rw [log_matrixNormalPDFReal_fin_sub_eq _ _ hSigmaVX hPsiVX,
      trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq hPsiVX hkronX,
      trace_sub_symm]
  have hU (t : Fin (H + 1)) :
      Real.log (matrixNormalPDFReal (rolloutControl U₀ w t) SigmaVU PsiVU Uref) =
        Real.log (matrixNormalPDFReal 0 SigmaVU PsiVU 0) -
          ((rolloutControl U₀ w t - Uref)ᵀ * QU⁻¹ *
            (rolloutControl U₀ w t - Uref)).trace / 2 := by
    rw [log_matrixNormalPDFReal_fin_sub_eq _ _ hSigmaVU hPsiVU,
      trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq hPsiVU hkronU,
      trace_sub_symm]
  have hW (s : Fin H) :
      Real.log (matrixNormalPDFReal 0 SigmaW PsiW (w s)) =
        Real.log (matrixNormalPDFReal 0 SigmaW PsiW 0) - ((w s)ᵀ * QdU⁻¹ * w s).trace / 2 := by
    rw [log_matrixNormalPDFReal_fin_sub_eq _ _ hSigmaW hPsiW,
      trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq hPsiW hkronW]
    simp only [sub_zero]
  simp_rw [hX, hU, hW, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  ring

/-- **Exact affine relation between `virtualFullRolloutLogPosterior` and `mpcRolloutCost`**
(Theorem 1, full-horizon formulation): `virtualFullRolloutLogPosterior` equals
`-(1 / 2) * mpcRolloutCost` plus an explicit `w`-independent normalizing constant. -/
theorem virtualFullRolloutLogPosterior_eq_neg_half_add_const {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualFullRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
        X₀ U₀ dU₀ w =
      -(1 / 2 : ℝ) * mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w +
        (((H + 1 : ℕ) : ℝ) *
          (Real.log (matrixNormalPDFReal 0 SigmaVX PsiVX 0) +
            Real.log (matrixNormalPDFReal 0 SigmaVU PsiVU 0) +
            Real.log (matrixNormalPDFReal 0 SigmaW PsiW 0))) := by
  have hact := virtualActiveRolloutLogPosterior_eq_neg_half_add_const Θ Xref Uref
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW X₀ U₀ dU₀ w
  have hfull_eq :
      virtualFullRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
          X₀ U₀ dU₀ w =
        virtualActiveRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
          X₀ U₀ dU₀ w + Real.log (matrixNormalPDFReal 0 SigmaW PsiW dU₀) := by
    simp only [virtualFullRolloutLogPosterior_def, virtualFullLogPosterior_def,
      virtualActiveRolloutLogPosterior_def, virtualActiveLogPosterior_def, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ
      (fun t : Fin (H + 1) ↦
        Real.log (matrixNormalPDFReal 0 SigmaW PsiW (rolloutIncrement dU₀ w t))),
      rolloutIncrement_zero]
    simp only [rolloutIncrement_succ]
    ring
  rw [hfull_eq, hact, mpcRolloutCost_eq_active_add_const,
    log_matrixNormalPDFReal_fin_sub_eq 0 dU₀ hSigmaW hPsiW,
    trace_inv_mul_sub_mul_inv_mul_transpose_eq_of_kronecker_eq hPsiW hkronW]
  simp only [sub_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- **Theorem 1 (Section IV-A, control–inference equivalence, active-increment formulation)**:
on any joint probability space `(Ω, P)` carrying mutually independent noises `W_s`, `V_{X,t}`,
`V_{U,t}` with matching Kronecker covariances, (1) the regular conditional posterior of `W` given
`Ȳ_{0:H}` equals `virtualBayesPosteriorKernel` derived via Markov Bayes' rule, and (2) maximizing
its log-posterior density `log p(W | Ȳ_{0:H} = yref)` over any decision set `S` is equivalent to
minimizing `mpcActiveRolloutCost` over `S`. -/
theorem control_inference_equivalence_active {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ)
    (VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)} {wStar : Fin H → Matrix (Fin l) (Fin m) ℝ} :
    (condDistrib W (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P =ᵐ[
        P.map (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU)]
        virtualBayesPosteriorKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW) ∧
      (IsMaxOn (fun w ↦ Real.log (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
          SigmaW PsiW w (fun _ ↦ packVirtualObs Xref Uref))) S wStar ↔
        IsMinOn (mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀) S wStar) := by
  refine ⟨condDistrib_virtualNoise_given_obs_eq Θ hact X₀ U₀ dU₀
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hW hVX hVU hind, ?_⟩
  simp only [IsMaxOn, IsMaxFilter, IsMinOn, IsMinFilter, Filter.eventually_principal]
  have hlog (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :=
    log_virtualBayesPosteriorPDF_eq_virtualActiveRolloutLogPosterior_sub Θ hact Xref Uref
      hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW X₀ U₀ dU₀ w
  have haff (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :=
    virtualActiveRolloutLogPosterior_eq_neg_half_add_const Θ Xref Uref
      hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW X₀ U₀ dU₀ w
  refine forall₂_congr fun w _ ↦ ?_
  rw [hlog w, hlog wStar, haff w, haff wStar]
  constructor <;> intro h <;> linarith

/-- **Theorem 1 (Section IV-A, control–inference equivalence, full-horizon rollout formulation)**:
on any joint probability space `(Ω, P)` carrying mutually independent noises `W_s`, `V_{X,t}`,
`V_{U,t}` with matching Kronecker covariances, (1) the regular conditional posterior of the
full virtual state trajectory `X̄_{0:H}` given `Ȳ_{0:H}` equals the pushforward of
`virtualBayesPosteriorKernel` along `rolloutVirtualTrajectory`, and (2) maximizing its derived
Bayesian log-posterior density over any decision set `S` is strictly equivalent to minimizing
`mpcRolloutCost` over `S`. -/
theorem control_inference_equivalence {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ)
    (VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)} {wStar : Fin H → Matrix (Fin l) (Fin m) ℝ} :
    (condDistrib (virtualStateProcess Θ X₀ U₀ dU₀ W)
        (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P =ᵐ[
        P.map (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU)]
        (virtualBayesPosteriorKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW).map
          (rolloutVirtualTrajectory Θ X₀ U₀ dU₀)) ∧
      (IsMaxOn (fun w ↦ Real.log (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
          SigmaW PsiW w (fun _ ↦ packVirtualObs Xref Uref))) S wStar ↔
        IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) S wStar) := by
  have hact_eq := control_inference_equivalence_active Θ hact Xref Uref
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW X₀ U₀ dU₀
    W VX VU hW hVX hVU hind (S := S) (wStar := wStar)
  refine ⟨condDistrib_virtualStateProcess_given_obs_eq Θ hact X₀ U₀ dU₀
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hW hVX hVU hind, ?_⟩
  rw [hact_eq.2, isMinOn_mpcRolloutCost_iff]

/-- **Trajectory-space equivalence for Theorem 1**: over any set `S` of feasible CNN MPC
trajectories (`IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀`), maximizing the derived Bayesian trajectory
log-posterior `log p(X_{0:H}, U_{0:H}, ΔU_{0:H} | Ȳ_{0:H} = yref)` is strictly equivalent to
minimizing `mpcHorizonCost`. -/
theorem control_inference_equivalence_trajectory {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ)
    (VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P)
    {S : Set ((Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ))}
    (hS : ∀ traj ∈ S, IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ traj.1 traj.2.1 traj.2.2)
    {trajStar : (Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)}
    (hStar : IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ trajStar.1 trajStar.2.1 trajStar.2.2) :
    (condDistrib (virtualStateProcess Θ X₀ U₀ dU₀ W)
        (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P =ᵐ[
        P.map (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU)]
        (virtualBayesPosteriorKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW).map
          (rolloutVirtualTrajectory Θ X₀ U₀ dU₀)) ∧
      (IsMaxOn (fun traj ↦ Real.log (virtualBayesTrajectoryPosteriorPDF Θ X₀ U₀
          SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW traj (fun _ ↦ packVirtualObs Xref Uref)))
          S trajStar ↔
        IsMinOn (fun traj ↦ mpcHorizonCost Xref Uref R QU QdU traj.1 traj.2.1 traj.2.2)
          S trajStar) := by
  refine ⟨condDistrib_virtualStateProcess_given_obs_eq Θ hact X₀ U₀ dU₀
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hW hVX hVU hind, ?_⟩
  rcases hStar.eq_rollout with ⟨hXStar, hUStar, hdUStar⟩
  simp only [IsMaxOn, IsMaxFilter, IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall₂_congr fun traj htraj ↦ ?_
  have hfeas := hS traj htraj
  rcases hfeas.eq_rollout with ⟨hX, hU, hdU⟩
  rw [virtualBayesTrajectoryPosteriorPDF_eq_of_isFeasible Θ X₀ U₀ dU₀ _ _ _ _ _ _ hfeas,
    virtualBayesTrajectoryPosteriorPDF_eq_of_isFeasible Θ X₀ U₀ dU₀ _ _ _ _ _ _ hStar,
    log_virtualBayesPosteriorPDF_eq_virtualActiveRolloutLogPosterior_sub Θ hact Xref Uref
      hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW X₀ U₀ dU₀,
    log_virtualBayesPosteriorPDF_eq_virtualActiveRolloutLogPosterior_sub Θ hact Xref Uref
      hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW X₀ U₀ dU₀]
  have h1 := virtualFullRolloutLogPosterior_eq_neg_half_add_const Θ Xref Uref
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW X₀ U₀ dU₀
    (fun s ↦ traj.2.2 s.succ)
  have h2 := virtualFullRolloutLogPosterior_eq_neg_half_add_const Θ Xref Uref
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hkronX hkronU hkronW X₀ U₀ dU₀
    (fun s ↦ trajStar.2.2 s.succ)
  have hdiff (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
      virtualActiveRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
          X₀ U₀ dU₀ w =
        virtualFullRolloutLogPosterior Θ Xref Uref SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
          X₀ U₀ dU₀ w - Real.log (matrixNormalPDFReal 0 SigmaW PsiW dU₀) := by
    simp only [virtualFullRolloutLogPosterior_def, virtualFullLogPosterior_def,
      virtualActiveRolloutLogPosterior_def, virtualActiveLogPosterior_def, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ
      (fun t : Fin (H + 1) ↦
        Real.log (matrixNormalPDFReal 0 SigmaW PsiW (rolloutIncrement dU₀ w t))),
      rolloutIncrement_zero]
    simp only [rolloutIncrement_succ]
    ring
  rw [hdiff, hdiff, h1, h2]
  simp only [mpcRolloutCost_def]
  rw [← hX, ← hU, ← hdU, ← hXStar, ← hUStar, ← hdUStar]
  constructor <;> intro h <;> linarith

/-- **Special-case corollary of Theorem 1 (Section IV-A remark)**: setting the row covariances to
`Σ_{V_X} = R`, `Σ_{V_U} = Q_U`, `Σ_W = Q_{ΔU}` and the column covariances to `Ψ_{V_X} = I_m`,
`Ψ_{V_U} = I_m`, `Ψ_W = I_m` yields exact Bayesian posterior factorization and MAP/MPC
equivalence. -/
theorem control_inference_equivalence_special_case {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ)
    (VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s)
      (matrixNormalMeasure 0 QdU (1 : Matrix (Fin m) (Fin m) ℝ)) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t)
      (matrixNormalMeasure 0 R (1 : Matrix (Fin m) (Fin m) ℝ)) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t)
      (matrixNormalMeasure 0 QU (1 : Matrix (Fin m) (Fin m) ℝ)) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)} {wStar : Fin H → Matrix (Fin l) (Fin m) ℝ} :
    (condDistrib (virtualStateProcess Θ X₀ U₀ dU₀ W)
        (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P =ᵐ[
        P.map (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU)]
        (virtualBayesPosteriorKernel Θ X₀ U₀
          R (1 : Matrix (Fin m) (Fin m) ℝ)
          QU (1 : Matrix (Fin m) (Fin m) ℝ)
          QdU (1 : Matrix (Fin m) (Fin m) ℝ)).map
          (rolloutVirtualTrajectory Θ X₀ U₀ dU₀)) ∧
      (IsMaxOn (fun w ↦ Real.log (virtualBayesPosteriorPDF Θ X₀ U₀
          R (1 : Matrix (Fin m) (Fin m) ℝ)
          QU (1 : Matrix (Fin m) (Fin m) ℝ)
          QdU (1 : Matrix (Fin m) (Fin m) ℝ) w (fun _ ↦ packVirtualObs Xref Uref))) S wStar ↔
        IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) S wStar) :=
  control_inference_equivalence Θ hact Xref Uref hR Matrix.PosDef.one hQU Matrix.PosDef.one
    hQdU Matrix.PosDef.one rfl rfl rfl X₀ U₀ dU₀ W VX VU hW hVX hVU hind

/-- **Unconditional canonical joint probability space instantiation of Theorem 1**: for any
`SpatiotemporalConvNet` with measurable activation and positive-definite Kronecker-matched
covariances, `CanonicalVirtualNoiseSpace` with `canonicalVirtualNoiseMeasure` realizes the
multi-step Markov Bayes posterior and MAP/MPC equivalence without external probability hypotheses.
-/
theorem canonicalVirtualSystem_control_inference_equivalence {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hkronX : PsiVX ⊗ₖ SigmaVX = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)
    (hkronU : PsiVU ⊗ₖ SigmaVU = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)
    (hkronW : PsiW ⊗ₖ SigmaW = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)} {wStar : Fin H → Matrix (Fin l) (Fin m) ℝ} :
    (condDistrib (virtualStateProcess Θ X₀ U₀ dU₀ (canonicalW (H := H)))
        (virtualObsProcess Θ X₀ U₀ dU₀ (canonicalW (H := H)) canonicalVX canonicalVU)
        (canonicalVirtualNoiseMeasure (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU) =ᵐ[
        (canonicalVirtualNoiseMeasure (H := H) SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU).map
          (virtualObsProcess Θ X₀ U₀ dU₀ (canonicalW (H := H)) canonicalVX canonicalVU)]
        (virtualBayesPosteriorKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW).map
          (rolloutVirtualTrajectory Θ X₀ U₀ dU₀)) ∧
      (IsMaxOn (fun w ↦ Real.log (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
          SigmaW PsiW w (fun _ ↦ packVirtualObs Xref Uref))) S wStar ↔
        IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) S wStar) :=
  control_inference_equivalence Θ hact Xref Uref hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW
    hkronX hkronU hkronW X₀ U₀ dU₀ canonicalW canonicalVX canonicalVU
    (hasLaw_canonicalW SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU)
    (hasLaw_canonicalVX SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU)
    (hasLaw_canonicalVU SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU)
    (iIndepFun_canonicalVirtualNoise SigmaW PsiW SigmaVX PsiVX SigmaVU PsiVU)

private def passSecondBlockLayer2 : StridedConv2DLayer 2 1 2 2 1 1 0 0 1 1 2 2 where
  weight _ c := Matrix.of fun _ _ ↦ if c.1 = 1 then 1 else 0
  bias := 0

private def passSecondBlockConvNet2 : SpatiotemporalConvNet 2 2 2 :=
  SpatiotemporalConvNet.ofChannelNet (C_x := 1) (C_u := 1) (H_g := 2)
    (Conv2DNet.mk (Conv2DChain.single passSecondBlockLayer2)) id

private lemma eval_passSecondBlockConvNet2 (X U : Matrix (Fin 2) (Fin 2) ℝ) :
    passSecondBlockConvNet2.eval X U = U := by
  rw [passSecondBlockConvNet2, SpatiotemporalConvNet.eval_ofChannelNet,
    Conv2DNet.evalMatrixPair_def]
  ext i j
  rw [feature2DMatrixEquiv_apply, Conv2DNet.realize_mk, Conv2DChain.realize_single,
    StridedConv2DLayer.eval_apply]
  simp only [passSecondBlockLayer2, Pi.zero_apply, add_zero, Matrix.of_apply, Nat.cast_one,
    one_mul, Fin.sum_univ_one]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_ne_one, ↓reduceIte, zero_mul, Fin.val_one, one_mul, zero_add]
  have hi : finProdFinEquiv.symm i = (0, i.cast (by decide)) := by
    fin_cases i <;> rfl
  simp only [concatChannels2D_def, hi, Fin.addCases]
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
      lt_self_iff_false, ↓reduceDIte, Nat.reduceMul, Fin.cast_eq_self, Fin.reduceSubNat,
      Fin.zero_eta, Nat.zero_mod, CharP.cast_eq_zero, add_zero, sub_self, Nat.cast_one,
      sub_zero, Fin.mk_one] <;>
    (rw [intZeroPad2D_of_inBounds _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      feature2DMatrixEquiv_symm_apply]; rfl)

/-- **Counterexample to the literal trace condition in Theorem 1
(`ArXiv_OIC_CNN.tex:294, 318–325`)**: even for square `n = m = 2` with positive-definite matrices
satisfying `Σ ⊗ₖ Ψ = I_2 ⊗ₖ R` and `Σ = I_2, Ψ = R`, the Mahalanobis trace `tr(Σ⁻¹ E Ψ⁻¹ Eᵀ)`
strictly differs from the MPC quadratic trace `tr(Eᵀ R⁻¹ E)` (`1 ≠ 1 / 2`). -/
theorem literalKroneckerCondition_trace_counterexample :
    ∃ (R Sigma Psi E : Matrix (Fin 2) (Fin 2) ℝ),
      R.PosDef ∧ Sigma.PosDef ∧ Psi.PosDef ∧
        Sigma ⊗ₖ Psi = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ R ∧
        Psi = R ∧ Sigma = 1 ∧
        (Sigma⁻¹ * E * Psi⁻¹ * Eᵀ).trace ≠ (Eᵀ * R⁻¹ * E).trace := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Psi : Matrix (Fin 2) (Fin 2) ℝ := R
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hR : R.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hInv : R⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [R])
  refine ⟨R, Sigma, Psi, E, hR, Matrix.PosDef.one, hR, ?_, rfl, rfl, ?_⟩
  · simp [Sigma, Psi]
  · simp only [Sigma, Psi, inv_one, Matrix.one_mul, hInv, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, E]
    norm_num

/-- **Counterexample to literal Theorem 1 (`ArXiv_OIC_CNN.tex:294, 325`)**: for `n = l = m = 2`
on a concrete steady-state `SpatiotemporalConvNet`, positive-definite weights and noise covariances
satisfying the literal Kronecker conditions `Σ ⊗ₖ Ψ = I ⊗ₖ W` and special-case remark
`Ψ_{V_X} = R, Σ = I`, the unique MPC global minimizer `wStar` fails to maximize the derived
Bayesian MAP log-posterior. -/
theorem literalTheorem1_control_inference_equivalence_counterexample :
    ∃ (Θ : SpatiotemporalConvNet 2 2 2)
      (Xref : Matrix (Fin 2) (Fin 2) ℝ) (Uref : Matrix (Fin 2) (Fin 2) ℝ)
      (R : Matrix (Fin 2) (Fin 2) ℝ) (QU QdU : Matrix (Fin 2) (Fin 2) ℝ)
      (SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW : Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (U₀ dU₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (wStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      Θ.IsSteadyState Xref Uref ∧
        R.PosDef ∧ QU.PosDef ∧ QdU.PosDef ∧
        SigmaVX.PosDef ∧ PsiVX.PosDef ∧
        SigmaVU.PosDef ∧ PsiVU.PosDef ∧
        SigmaW.PosDef ∧ PsiW.PosDef ∧
        SigmaVX ⊗ₖ PsiVX = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ R ∧
        SigmaVU ⊗ₖ PsiVU = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ QU ∧
        SigmaW ⊗ₖ PsiW = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ QdU ∧
        PsiVX = R ∧ PsiVU = QU ∧ PsiW = QdU ∧
        SigmaVX = 1 ∧ SigmaVU = 1 ∧ SigmaW = 1 ∧
        IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) Set.univ wStar ∧
        ¬ IsMaxOn (fun w ↦ Real.log (virtualBayesPosteriorPDF Θ X₀ U₀
            SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w (fun _ ↦ packVirtualObs Xref Uref)))
            Set.univ wStar := by
  let ref : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let wMPC : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![0, 0; (2 / 3 : ℝ), 0], !![0, 0; (1 / 6 : ℝ), 0]]
  let wMAP : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![0, 0; (5 / 7 : ℝ), 0], !![0, 0; (1 / 7 : ℝ), 0]]
  have hR : R.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hRinv : R⁻¹ = Matrix.diagonal ![1, (2 : ℝ)⁻¹] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [R])
  have hss : passSecondBlockConvNet2.IsSteadyState ref ref := by
    rw [SpatiotemporalConvNet.isSteadyState_iff, eval_passSecondBlockConvNet2]
  have hU (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
      rolloutControl (0 : Matrix (Fin 2) (Fin 2) ℝ) w 0 = 0 ∧
        rolloutControl (0 : Matrix (Fin 2) (Fin 2) ℝ) w 1 = w 0 ∧
        rolloutControl (0 : Matrix (Fin 2) (Fin 2) ℝ) w 2 = w 0 + w 1 := by
    have h1 : rolloutControl (0 : Matrix (Fin 2) (Fin 2) ℝ) w 1 = w 0 := by
      rw [show (1 : Fin 3) = Fin.succ 0 from rfl, rolloutControl_succ, Fin.castSucc_zero,
        rolloutControl_zero, zero_add]
    refine ⟨rolloutControl_zero _ _, h1, ?_⟩
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, rolloutControl_succ,
      show (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 from rfl, h1]
  have hX (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
      rolloutState passSecondBlockConvNet2 0 0 w 0 = 0 ∧
        rolloutState passSecondBlockConvNet2 0 0 w 1 = 0 ∧
        rolloutState passSecondBlockConvNet2 0 0 w 2 = w 0 := by
    have h1 : rolloutState passSecondBlockConvNet2 0 0 w 1 = 0 := by
      rw [show (1 : Fin 3) = Fin.succ 0 from rfl, rolloutState_succ, Fin.castSucc_zero,
        rolloutState_zero, rolloutControl_zero, eval_passSecondBlockConvNet2]
    refine ⟨rolloutState_zero _ _ _ _, h1, ?_⟩
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, rolloutState_succ,
      show (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 from rfl, h1, (hU w).2.1,
      eval_passSecondBlockConvNet2]
  have hdU (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
      rolloutIncrement (0 : Matrix (Fin 2) (Fin 2) ℝ) w 0 = 0 ∧
        rolloutIncrement (0 : Matrix (Fin 2) (Fin 2) ℝ) w 1 = w 0 ∧
        rolloutIncrement (0 : Matrix (Fin 2) (Fin 2) ℝ) w 2 = w 1 :=
    ⟨rolloutIncrement_zero _ _, rolloutIncrement_succ _ _ 0, rolloutIncrement_succ _ _ 1⟩
  have hcost (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
      mpcRolloutCost passSecondBlockConvNet2 ref ref R 1 1 0 0 0 w =
        2 * (w 0 0 0) ^ 2 + 2 * (w 0 0 1) ^ 2 + (w 0 1 1) ^ 2 / 2 + (w 0 1 1) ^ 2 +
        ((w 0 0 0 + w 1 0 0) ^ 2 + (w 0 0 1 + w 1 0 1) ^ 2 + (w 0 1 1 + w 1 1 1) ^ 2) +
        ((w 0 0 0) ^ 2 + (w 0 0 1) ^ 2 + (w 0 1 1) ^ 2) +
        ((w 1 0 0) ^ 2 + (w 1 0 1) ^ 2 + (w 1 1 1) ^ 2) +
        ((3 / 2 : ℝ) * (w 0 1 0 - 1) ^ 2 + (w 0 1 0 + w 1 1 0 - 1) ^ 2 +
          (w 0 1 0) ^ 2 + (w 1 1 0) ^ 2 + 2) := by
    obtain ⟨hx0, hx1, hx2⟩ := hX w
    obtain ⟨hu0, hu1, hu2⟩ := hU w
    obtain ⟨hd0, hd1, hd2⟩ := hdU w
    rw [mpcRolloutCost_def, mpcHorizonCost_def, Fin.sum_univ_three]
    simp only [mpcStageCost_def, mpcStageMatrix_def, hx0, hx1, hx2, hu0, hu1, hu2,
      hd0, hd1, hd2, hRinv, inv_one, Matrix.mul_one,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
      Matrix.diagonal_apply, ref]
    norm_num
    ring
  refine ⟨passSecondBlockConvNet2, ref, ref, R, 1, 1, 1, R, 1, 1, 1, 1, 0, 0, 0, wMPC,
    hss, hR, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, hR,
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro w _
    change mpcRolloutCost passSecondBlockConvNet2 ref ref R 1 1 0 0 0 wMPC ≤
      mpcRolloutCost passSecondBlockConvNet2 ref ref R 1 1 0 0 0 w
    rw [hcost w, hcost wMPC]
    have hm : wMPC 0 0 0 = 0 ∧ wMPC 0 0 1 = 0 ∧ wMPC 0 1 0 = 2 / 3 ∧ wMPC 0 1 1 = 0 ∧
        wMPC 1 0 0 = 0 ∧ wMPC 1 0 1 = 0 ∧ wMPC 1 1 0 = 1 / 6 ∧ wMPC 1 1 1 = 0 := by
      simp [wMPC]
    rcases hm with ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩
    rw [h000, h001, h010, h011, h100, h101, h110, h111]
    have hsplit : (3 / 2 : ℝ) * (w 0 1 0 - 1) ^ 2 + (w 0 1 0 + w 1 1 0 - 1) ^ 2 +
        (w 0 1 0) ^ 2 + (w 1 1 0) ^ 2 -
        ((3 / 2 : ℝ) * (2 / 3 - 1) ^ 2 + (2 / 3 + 1 / 6 - 1) ^ 2 +
          (2 / 3 : ℝ) ^ 2 + (1 / 6 : ℝ) ^ 2) =
        (3 / 2 : ℝ) * (w 0 1 0 - 2 / 3) ^ 2 + (w 0 1 0 + w 1 1 0 - 5 / 6) ^ 2 +
          (w 0 1 0 - 2 / 3) ^ 2 + (w 1 1 0 - 1 / 6) ^ 2 := by ring
    nlinarith [sq_nonneg (w 0 0 0), sq_nonneg (w 0 0 1), sq_nonneg (w 0 1 1),
      sq_nonneg (w 0 0 0 + w 1 0 0), sq_nonneg (w 0 0 1 + w 1 0 1),
      sq_nonneg (w 0 1 1 + w 1 1 1), sq_nonneg (w 1 0 0), sq_nonneg (w 1 0 1),
      sq_nonneg (w 1 1 1), sq_nonneg (w 0 1 0 - 2 / 3),
      sq_nonneg (w 0 1 0 + w 1 1 0 - 5 / 6), sq_nonneg (w 1 1 0 - 1 / 6)]
  · intro hmax
    have hle :
        Real.log (virtualBayesPosteriorPDF passSecondBlockConvNet2 0 0 1 R 1 1 1 1 wMAP
            (fun _ ↦ packVirtualObs ref ref)) ≤
          Real.log (virtualBayesPosteriorPDF passSecondBlockConvNet2 0 0 1 R 1 1 1 1 wMPC
            (fun _ ↦ packVirtualObs ref ref)) := hmax (Set.mem_univ wMAP)
    have hact_id : Measurable passSecondBlockConvNet2.act := by
      rw [passSecondBlockConvNet2, SpatiotemporalConvNet.act_ofChannelNet]
      exact measurable_id
    have hbayes (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :=
      log_virtualBayesPosteriorPDF_eq_virtualActiveRolloutLogPosterior_sub
        passSecondBlockConvNet2 hact_id ref ref Matrix.PosDef.one hR Matrix.PosDef.one
        Matrix.PosDef.one Matrix.PosDef.one Matrix.PosDef.one 0 0 0 w
    rw [hbayes wMAP, hbayes wMPC] at hle
    have hle' :
        virtualActiveRolloutLogPosterior passSecondBlockConvNet2 ref ref 1 R 1 1 1 1 0 0 0 wMAP ≤
          virtualActiveRolloutLogPosterior passSecondBlockConvNet2 ref ref 1 R 1 1 1 1
            0 0 0 wMPC := by linarith
    have hlog (w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
        virtualActiveRolloutLogPosterior passSecondBlockConvNet2 ref ref 1 R 1 1 1 1 0 0 0 w =
          3 * (Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 R 0) +
            Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0)) +
          2 * Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ)
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) -
          ((∑ t : Fin 3,
            (((ref - rolloutState passSecondBlockConvNet2 0 0 w t) * R⁻¹ *
                (ref - rolloutState passSecondBlockConvNet2 0 0 w t)ᵀ).trace +
              ((ref - rolloutControl 0 w t) * (ref - rolloutControl 0 w t)ᵀ).trace)) +
            ∑ s : Fin 2, ((w s) * (w s)ᵀ).trace) / 2 := by
      simp only [virtualActiveRolloutLogPosterior_def, virtualActiveLogPosterior_def,
        Finset.sum_add_distrib, rolloutIncrement_succ]
      have hXlog (t : Fin 3) :
          Real.log (matrixNormalPDFReal (rolloutState passSecondBlockConvNet2 0 0 w t) 1 R ref) =
            Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 R 0) -
              ((ref - rolloutState passSecondBlockConvNet2 0 0 w t) * R⁻¹ *
                (ref - rolloutState passSecondBlockConvNet2 0 0 w t)ᵀ).trace / 2 := by
        rw [log_matrixNormalPDFReal_fin_sub_eq _ _ Matrix.PosDef.one hR, inv_one, Matrix.one_mul]
      have hUlog (t : Fin 3) :
          Real.log (matrixNormalPDFReal (rolloutControl 0 w t) 1 1 ref) =
            Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) -
              ((ref - rolloutControl 0 w t) * (ref - rolloutControl 0 w t)ᵀ).trace / 2 := by
        rw [log_matrixNormalPDFReal_fin_sub_eq _ _ Matrix.PosDef.one Matrix.PosDef.one,
          inv_one, Matrix.one_mul, Matrix.mul_one]
      have hWlog (s : Fin 2) :
          Real.log (matrixNormalPDFReal 0 1 1 (w s)) =
            Real.log (matrixNormalPDFReal (0 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) - ((w s) * (w s)ᵀ).trace / 2 := by
        rw [log_matrixNormalPDFReal_fin_sub_eq _ _ Matrix.PosDef.one Matrix.PosDef.one,
          sub_zero, inv_one, Matrix.one_mul, Matrix.mul_one]
      simp_rw [hXlog, hUlog, hWlog, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
      norm_num
      ring
    rw [hlog wMAP, hlog wMPC] at hle'
    obtain ⟨hx0a, hx1a, hx2a⟩ := hX wMAP
    obtain ⟨hu0a, hu1a, hu2a⟩ := hU wMAP
    obtain ⟨hx0b, hx1b, hx2b⟩ := hX wMPC
    obtain ⟨hu0b, hu1b, hu2b⟩ := hU wMPC
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, hx0a, hx1a, hx2a, hu0a, hu1a, hu2a,
      hx0b, hx1b, hx2b, hu0b, hu1b, hu2b, hRinv, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.diagonal_apply,
      ref, wMAP, wMPC] at hle'
    norm_num at hle'
    linarith

end ControlInferenceEquivalence

end Papers.arxiv_2410_09663
