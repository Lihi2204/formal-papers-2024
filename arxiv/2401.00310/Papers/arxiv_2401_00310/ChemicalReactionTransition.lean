module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v1), https://arxiv.org/abs/2401.00310v1, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00310.ChemicalReaction

/-!
# Autonomous Fundamental Matrix Bridge to LTV State Transition

This module bridges the autonomous fundamental matrix $\Phi_{x^{(0)}}(t) = e^{t(A + g'(0))}$
from `Papers.arxiv_2401_00310.ChemicalReaction` with the constant-generator specialization of
`ltvStateTransition` (`ltvStateTransition_const_add_eq_autonomousFundamentalMatrix`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_00310

/-- The LTV state-transition matrix `ltvStateTransition` with constant generator $A + G_0$
coincides with `autonomousFundamentalMatrix A G₀ t = e^{t(A + G_0)}`. -/
theorem ltvStateTransition_const_add_eq_autonomousFundamentalMatrix {n : ℕ}
    (A G₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    ltvStateTransition (fun _ ↦ A + G₀) t 0 = autonomousFundamentalMatrix A G₀ t := by
  rw [ltvStateTransition_const, sub_zero, autonomousFundamentalMatrix_def, matExp_def]

end Papers.arxiv_2401_00310
