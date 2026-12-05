module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03827.StabilityLyapunov
public import Papers.arxiv_2403_03827.MatrixContraction

/-!
# Contractive Similarity Transformation (Lemma 1)

This module proves **Lemma 1** (Section 2.3 and Appendix A.1), which justifies that the
spectral-norm contraction constraint $\|A\|_2^2 < 1$ in **Eq. (8)** is without loss of
generality for asymptotically stable linear systems, from Alberto Bemporad,
*"An L-BFGS-B approach for linear and nonlinear system identification under $\ell_1$ and
group-Lasso regularization"* (`arXiv:2403.03827v3`), combining
`Papers.arxiv_2403_03827.StabilityLyapunov` and `Papers.arxiv_2403_03827.MatrixContraction`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2403_03827`:

- `lemma_stability`: **Lemma 1** (Section 2.3 and Appendix A.1), showing that every asymptotically
  stable linear system admits a similar realization satisfying the strict contraction bound
  $\|\bar A\|_2 < 1$ and the squared spectral-norm constraint $\|\bar A\|_2^2 < 1$ of **Eq. (8)**.
-/

public section

open Matrix

namespace Papers.arxiv_2403_03827

section ContractiveSimilarity

open scoped Matrix.Norms.L2Operator

/-- **Lemma 1** (Section 2.3 and Appendix A.1), justifying the spectral-norm contraction constraint
$\|A\|_2^2 < 1$ in **Eq. (8)**: Let $\Sigma \eqdef (A, B, C, D)$ be an asymptotically stable
discrete-time linear system. Then there exists an invertible similarity transformation
$T \in \mathbb{R}^{n_x \times n_x}$ (constructed via spectral square-root factorization
$T = \mathrm{diag}(\sqrt{\lambda_i}) U^\top$ with $T^\top T = P$) such that the equivalent
transformed system $\bar{\Sigma} \eqdef (\bar A, \bar B, \bar C, \bar D)$ with
$\bar A = T A T^{-1}$, $\bar B = T B$, $\bar C = C T^{-1}$, $\bar D = D$ satisfies the strict
spectral-norm contraction bounds $\|\bar A\|_2 < 1$ and $\|\bar A\|_2^2 < 1$ while preserving
all output trajectories. -/
theorem lemma_stability {nx nu ny : ℕ} {L : LinearStateSpaceModel nx nu ny}
    (hL : L.IsAsymptoticallyStable) :
    ∃ T : Matrix (Fin nx) (Fin nx) ℝ,
      IsUnit T ∧
        ‖(L.transform T).A‖ < 1 ∧
        ‖(L.transform T).A‖ ^ 2 < 1 ∧
        ∀ (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ),
          (L.transform T).toResidualModel.outputTrajectory (T *ᵥ x₀) u =
            L.toResidualModel.outputTrajectory x₀ u := by
  obtain ⟨P, Q, hP, hQ, hLyap⟩ :=
    (LinearStateSpaceModel.isAsymptoticallyStable_iff_exists_posDef_stein L).mp hL
  obtain ⟨T, hT_unit, hnorm_lt⟩ := schur_contraction_of_posDef_stein hP hQ hLyap
  have hnorm' : ‖(L.transform T).A‖ < 1 := by
    simpa only [LinearStateSpaceModel.transform_A] using hnorm_lt
  have hsq_lt : ‖(L.transform T).A‖ ^ 2 < 1 := by
    have h0 : 0 ≤ ‖(L.transform T).A‖ := norm_nonneg _
    nlinarith
  exact ⟨T, hT_unit, hnorm', hsq_lt, fun x₀ u ↦
    LinearStateSpaceModel.outputTrajectory_transform hT_unit x₀ u⟩

end ContractiveSimilarity

end Papers.arxiv_2403_03827
