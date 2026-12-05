module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Kjellqvist, Anders Rantzer, "Output
   Feedback Minimax Adaptive Control", arXiv:2409.04115 (v1), https://arxiv.org/abs/2409.04115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04115.OutputFeedbackRiccati

/-!
# Past-Trajectory Value Characterization and Output-Feedback Reductions

Characterization of the worst-case past-trajectory value `W_M^N` via forward Riccati recursions and
`H_∞` observer dynamics, sharp unboundedness under failure of positive semidefiniteness of
`S_t - Q`, and exact reductions of both known-dynamics and finite-model adaptive output-feedback
minimax control to the principal known-dynamics problem for `arXiv:2409.04115v1` under standard Lean
axioms.

## Main declarations

- `hinfObserverStep_eq_linear`, `openLoopCost_le_of_isFeasiblePast`,
  `exists_isFeasiblePast_openLoopCost_eq`, `worstPastValue_eq`,
  `outputFeedbackWorstCost_eq_top_of_not_posSemidef`,
  `outputFeedbackValue_eq_top_of_not_posSemidef`.
- `IsRiccatiFixedPoint`, `IsStabilizingRiccatiFixedPoint`,
  `isStabilizingRiccatiFixedPoint_zero_state`, `reconstructStateHist`, `reduceCausalPolicy`,
  `liftOutputFeedbackPolicy`.
- `knownDynamicsPrincipalProblem`, `knownDynamics_principalWorstCost_eq`,
  `knownDynamics_outputFeedbackValue_eq`, `knownDynamics_stabilizing_reduction`.
- `adaptiveAhat`, `adaptiveBhat`, `adaptiveGhat`, `stackedModelHessian`,
  `quadForm₃_stackedModelHessian`, `isAdmissibleHessian_stackedModelHessian`,
  `isSchurStable_adaptiveAhat`, `adaptivePrincipalProblem`, `adaptive_principalWorstCost_eq`,
  `adaptive_outputFeedbackValue_eq`, `adaptive_stabilizing_reduction`.

## Source correspondence

Corresponds to `tex/output_feedback.tex` (`arXiv:2409.04115v1`):
- `\label{lemma:prel:output_feedback:W}` and `\eqref{eq:certain:output_feedback:W^N}`
  (`worstPastValue_eq`, `outputFeedbackWorstCost_eq_top_of_not_posSemidef`,
  `outputFeedbackValue_eq_top_of_not_posSemidef`).
- `\label{assumption:output_feedback:fixed_point}` (`IsRiccatiFixedPoint`,
  `IsStabilizingRiccatiFixedPoint`).
- `\label{thm:certain:output_feedback:reduction}` (`knownDynamicsPrincipalProblem`,
  `knownDynamics_principalWorstCost_eq`, `knownDynamics_outputFeedbackValue_eq`,
  `knownDynamics_stabilizing_reduction`).
- `\eqref{eq:output_feedback:reduction}`, `\eqref{eq:output_feedback:hat_Q}`, and
  `\label{thm:output_feedback:reduction}` (`adaptiveAhat`, `adaptiveBhat`, `adaptiveGhat`,
  `stackedModelHessian`, `adaptivePrincipalProblem`, `adaptive_principalWorstCost_eq`,
  `adaptive_outputFeedbackValue_eq`, `adaptive_stabilizing_reduction`).

## Formalization Notes

1. In `tex/output_feedback.tex` lines 28–35, `arXiv:2409.04115v1` transposes "column rank"
   and "row rank": `[A  G]` and `D` require full row rank (`IsRegularOutputFeedbackModel`).
2. In `tex/output_feedback.tex` line 92, `arXiv:2409.04115v1` writes that if `S_t \nsucc Q` for
   any `t ≥ 0`, then the minimax value `\eqref{eq:output_feedback:objective}` is unbounded. At the
   semidefinite boundary `S_t - Q ⪰ 0` with `S_t - Q \nsucc 0` (such as `S_0 = Q`), the value can
   remain finite; unboundedness (`outputFeedbackWorstCost = ⊤` for every policy and
   `outputFeedbackValue = ⊤`) holds under the sharp failure of positive semidefiniteness
   `¬ (S_t - Q).PosSemidef` at the first time step where positive definiteness fails.
-/

@[expose] public section

open Filter Matrix
open scoped MatrixOrder Topology

namespace Papers.arxiv_2409_04115

/-! ## Observer Linear Form and One-Step Bellman Completion of Squares -/

section OneStepBellman

private lemma mul_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : P * P⁻¹ = 1 :=
  mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP.isUnit)

private lemma inv_mul_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : P⁻¹ * P = 1 :=
  nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hP.isUnit)

private lemma dotProduct_symm_mulVec {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (a b : ι → ℝ) :
    a ⬝ᵥ (H *ᵥ b) = (H *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq]

private lemma vecQuadForm_sub_vec {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (a b : ι → ℝ) :
    vecQuadForm H (a - b) = vecQuadForm H a - 2 * (a ⬝ᵥ (H *ᵥ b)) + vecQuadForm H b := by
  have hba : b ⬝ᵥ (H *ᵥ a) = a ⬝ᵥ (H *ᵥ b) := by
    rw [dotProduct_symm_mulVec hH, dotProduct_comm]
  rw [vecQuadForm_def, vecQuadForm_def, vecQuadForm_def, mulVec_sub, dotProduct_sub,
    sub_dotProduct, sub_dotProduct, hba]
  ring

private lemma vecQuadForm_add_vec {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (a b : ι → ℝ) :
    vecQuadForm H (a + b) = vecQuadForm H a + 2 * (a ⬝ᵥ (H *ᵥ b)) + vecQuadForm H b := by
  have hba : b ⬝ᵥ (H *ᵥ a) = a ⬝ᵥ (H *ᵥ b) := by
    rw [dotProduct_symm_mulVec hH, dotProduct_comm]
  rw [vecQuadForm_def, vecQuadForm_def, vecQuadForm_def, mulVec_add, dotProduct_add,
    add_dotProduct, add_dotProduct, hba]
  ring

/-- Linear state-input-output transition identity rewriting the `H_∞` observer update as
`(A X⁻¹ S) x̂ + B u + L y`. -/
theorem hinfObserverStep_eq_linear {ιX ιU ιW ιY ιV : Type*}
    [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q S : Matrix ιX ιX ℝ} {γ : ℝ}
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef)
    (xhat : ιX → ℝ) (u : ιU → ℝ) (y : ιY → ℝ) :
    M.A *ᵥ xhat + M.B *ᵥ u + riccatiL M Q γ S *ᵥ (y - M.C *ᵥ xhat) +
      M.A *ᵥ ((riccatiX M Q γ S)⁻¹ *ᵥ (Q *ᵥ xhat)) =
    (M.A * (riccatiX M Q γ S)⁻¹ * S) *ᵥ xhat + M.B *ᵥ u + riccatiL M Q γ S *ᵥ y := by
  let X := riccatiX M Q γ S
  have hX : X.PosDef := posDef_riccatiX hM hSQ
  have hS_eq : S = X - γ ^ 2 • (M.Cᵀ * (M.D * M.Dᵀ)⁻¹ * M.C) + Q := by
    dsimp only [X]; rw [riccatiX_def]; abel
  have hmat : M.A * X⁻¹ * S = M.A - riccatiL M Q γ S * M.C + M.A * X⁻¹ * Q := by
    conv_lhs => rw [hS_eq]
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc M.A X⁻¹ X, inv_mul_of_posDef hX,
      Matrix.mul_one, riccatiL_def]
    dsimp only [X]
    congr 2
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
  change M.A *ᵥ xhat + M.B *ᵥ u + riccatiL M Q γ S *ᵥ (y - M.C *ᵥ xhat) +
      M.A *ᵥ (X⁻¹ *ᵥ (Q *ᵥ xhat)) =
    (M.A * X⁻¹ * S) *ᵥ xhat + M.B *ᵥ u + riccatiL M Q γ S *ᵥ y
  rw [hmat, add_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec xhat (riccatiL M Q γ S) M.C,
    mulVec_mulVec (Q *ᵥ xhat) M.A X⁻¹, mulVec_mulVec xhat (M.A * X⁻¹) Q]
  abel

private lemma oneStep_state_completion {ιX ιU ιW ιY ιV : Type*}
    [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {γ : ℝ} {S : Matrix ιX ιX ℝ}
    (hQ : Q.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef)
    (xhat : ιX → ℝ) (u : ιU → ℝ) (y : ιY → ℝ) (xt : ιX → ℝ) :
    let X := riccatiX M Q γ S
    let DD := M.D * M.Dᵀ
    let xbar := X⁻¹ *ᵥ (S *ᵥ xhat + γ ^ 2 • ((M.Cᵀ * DD⁻¹) *ᵥ y))
    M.A *ᵥ xbar + M.B *ᵥ u = hinfObserverStep M Q γ S xhat u y ∧
      -vecQuadForm S (xt - xhat) + vecQuadForm Q xt + vecQuadForm R u -
          γ ^ 2 * vecQuadForm DD⁻¹ (y - M.C *ᵥ xt) =
        -vecQuadForm X (xt - xbar) +
          quadForm₃ (outputFeedbackStageHessian M Q R γ S) xhat u y := by
  intro X DD xbar
  have hS : S.IsSymm := isHermitian_iff_isSymm.mp (posDef_of_sub_posDef hQ hSQ).isHermitian
  have hX : X.PosDef := posDef_riccatiX hM hSQ
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hXinv_symm : (X⁻¹).IsSymm := isHermitian_iff_isSymm.mp hX.inv.isHermitian
  have hDDinv_symm : (DD⁻¹).IsSymm := isHermitian_iff_isSymm.mp hM.2.inv.isHermitian
  refine ⟨?_, ?_⟩
  · rw [hinfObserverStep_def, hinfObserverStep_eq_linear hM hSQ xhat u y]
    dsimp only [xbar, X, DD]
    rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul,
      mulVec_mulVec (S *ᵥ xhat) M.A (riccatiX M Q γ S)⁻¹,
      mulVec_mulVec xhat (M.A * (riccatiX M Q γ S)⁻¹) S,
      mulVec_mulVec ((M.Cᵀ * (M.D * M.Dᵀ)⁻¹) *ᵥ y) M.A (riccatiX M Q γ S)⁻¹,
      mulVec_mulVec y (M.A * (riccatiX M Q γ S)⁻¹) (M.Cᵀ * (M.D * M.Dᵀ)⁻¹),
      ← smul_mulVec, riccatiL_def]
    have hassoc : M.A * (riccatiX M Q γ S)⁻¹ * (M.Cᵀ * (M.D * M.Dᵀ)⁻¹) =
        M.A * (riccatiX M Q γ S)⁻¹ * M.Cᵀ * (M.D * M.Dᵀ)⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    abel
  · let b := S *ᵥ xhat + γ ^ 2 • ((M.Cᵀ * DD⁻¹) *ᵥ y)
    have hxbar_mul : X *ᵥ xbar = b := by
      dsimp only [xbar]; rw [mulVec_mulVec, mul_inv_of_posDef hX, one_mulVec]
    have hqS := vecQuadForm_sub_vec hS xt xhat
    have hqDD : vecQuadForm DD⁻¹ (y - M.C *ᵥ xt) =
        vecQuadForm DD⁻¹ y - 2 * (xt ⬝ᵥ ((M.Cᵀ * DD⁻¹) *ᵥ y)) +
          vecQuadForm (M.Cᵀ * DD⁻¹ * M.C) xt := by
      rw [vecQuadForm_sub_vec hDDinv_symm y (M.C *ᵥ xt), vecQuadForm_transpose_mul_mul]
      congr 2
      rw [dotProduct_symm_mulVec hDDinv_symm y (M.C *ᵥ xt), dotProduct_mulVec (DD⁻¹ *ᵥ y) M.C xt,
        ← mulVec_transpose M.C (DD⁻¹ *ᵥ y), mulVec_mulVec y M.Cᵀ DD⁻¹, dotProduct_comm]
    have hqX : vecQuadForm X (xt - xbar) =
        vecQuadForm X xt - 2 * (xt ⬝ᵥ b) + b ⬝ᵥ (X⁻¹ *ᵥ b) := by
      rw [vecQuadForm_sub_vec hX_symm xt xbar, hxbar_mul]
      congr 1
      rw [vecQuadForm_def, hxbar_mul, dotProduct_comm]
    have hX_quad : vecQuadForm X xt =
        vecQuadForm S xt + γ ^ 2 * vecQuadForm (M.Cᵀ * DD⁻¹ * M.C) xt - vecQuadForm Q xt := by
      dsimp only [X]; rw [riccatiX_def, vecQuadForm_sub_mat, vecQuadForm_add_mat,
        vecQuadForm_smul_mat]
    have hxt_lin : xt ⬝ᵥ b = xt ⬝ᵥ (S *ᵥ xhat) + γ ^ 2 * (xt ⬝ᵥ ((M.Cᵀ * DD⁻¹) *ᵥ y)) := by
      dsimp only [b]; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hb_quad : b ⬝ᵥ (X⁻¹ *ᵥ b) =
        vecQuadForm (S * X⁻¹ * S) xhat +
          2 * (xhat ⬝ᵥ ((γ ^ 2 • (S * X⁻¹ * M.Cᵀ * DD⁻¹)) *ᵥ y)) +
          γ ^ 4 * vecQuadForm (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹) y := by
      dsimp only [b]
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have hb1 : (S *ᵥ xhat) ⬝ᵥ (X⁻¹ *ᵥ (S *ᵥ xhat)) = vecQuadForm (S * X⁻¹ * S) xhat := by
        have h := vecQuadForm_transpose_mul_mul S X⁻¹ xhat
        rw [hS.eq, vecQuadForm_def (X⁻¹)] at h
        exact h.symm
      have hb2 : (S *ᵥ xhat) ⬝ᵥ (X⁻¹ *ᵥ (γ ^ 2 • ((M.Cᵀ * DD⁻¹) *ᵥ y))) =
          xhat ⬝ᵥ ((γ ^ 2 • (S * X⁻¹ * M.Cᵀ * DD⁻¹)) *ᵥ y) := by
        rw [mulVec_smul, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        congr 1
        rw [← dotProduct_symm_mulVec hS xhat, mulVec_mulVec y X⁻¹ (M.Cᵀ * DD⁻¹),
          mulVec_mulVec y S (X⁻¹ * (M.Cᵀ * DD⁻¹))]
        simp only [Matrix.mul_assoc]
      have hb3 : (γ ^ 2 • ((M.Cᵀ * DD⁻¹) *ᵥ y)) ⬝ᵥ (X⁻¹ *ᵥ (S *ᵥ xhat)) =
          (S *ᵥ xhat) ⬝ᵥ (X⁻¹ *ᵥ (γ ^ 2 • ((M.Cᵀ * DD⁻¹) *ᵥ y))) := by
        rw [dotProduct_symm_mulVec hXinv_symm, dotProduct_comm]
      have hb4 : (γ ^ 2 • ((M.Cᵀ * DD⁻¹) *ᵥ y)) ⬝ᵥ
          (X⁻¹ *ᵥ (γ ^ 2 • ((M.Cᵀ * DD⁻¹) *ᵥ y))) =
          γ ^ 4 * vecQuadForm (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹) y := by
        rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have htr : (M.Cᵀ * DD⁻¹)ᵀ * X⁻¹ * (M.Cᵀ * DD⁻¹) =
            DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹ := by
          rw [transpose_mul, hDDinv_symm.eq, transpose_transpose]
          simp only [Matrix.mul_assoc]
        have hqf := vecQuadForm_transpose_mul_mul (M.Cᵀ * DD⁻¹) X⁻¹ y
        rw [htr, vecQuadForm_def X⁻¹] at hqf
        rw [← hqf]
        ring
      rw [hb1, hb3, hb2, hb4]
      ring
    have hQhat : quadForm₃ (outputFeedbackStageHessian M Q R γ S) xhat u y =
        vecQuadForm (S * X⁻¹ * S - S) xhat + vecQuadForm R u +
          2 * (xhat ⬝ᵥ ((γ ^ 2 • (S * X⁻¹ * M.Cᵀ * DD⁻¹)) *ᵥ y)) -
          vecQuadForm (γ ^ 2 • DD⁻¹ - γ ^ 4 • (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹)) y := by
      rw [quadForm₃_eq_fromBlocks, outputFeedbackStageHessian_def]
      dsimp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      let Qxy := γ ^ 2 • (S * X⁻¹ * M.Cᵀ * DD⁻¹)
      change Sum.elim xhat u ⬝ᵥ (fromBlocks (S * X⁻¹ * S - S) 0 0 R *ᵥ Sum.elim xhat u) +
          Sum.elim xhat u ⬝ᵥ (fromRows Qxy 0 *ᵥ y) +
          y ⬝ᵥ (fromCols Qxyᵀ 0 *ᵥ Sum.elim xhat u) +
          y ⬝ᵥ (-((γ ^ 2)⁻¹ • DD + M.C * (S - Q)⁻¹ * M.Cᵀ)⁻¹ *ᵥ y) = _
      have hd1 : Sum.elim xhat u ⬝ᵥ (fromBlocks (S * X⁻¹ * S - S) 0 0 R *ᵥ Sum.elim xhat u) =
          vecQuadForm (S * X⁻¹ * S - S) xhat + vecQuadForm R u := by
        simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, vecQuadForm_def]
      have hd2 : Sum.elim xhat u ⬝ᵥ (fromRows Qxy 0 *ᵥ y) = xhat ⬝ᵥ (Qxy *ᵥ y) := by
        simp [fromRows_mulVec, dotProduct, Fintype.sum_sum_type]
      have hd3 : y ⬝ᵥ (fromCols Qxyᵀ 0 *ᵥ Sum.elim xhat u) = xhat ⬝ᵥ (Qxy *ᵥ y) := by
        rw [fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero, dotProduct_mulVec,
          ← mulVec_transpose, transpose_transpose, dotProduct_comm]
      have hd4 : y ⬝ᵥ (-((γ ^ 2)⁻¹ • DD + M.C * (S - Q)⁻¹ * M.Cᵀ)⁻¹ *ᵥ y) =
          -vecQuadForm (γ ^ 2 • DD⁻¹ - γ ^ 4 • (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹)) y := by
        rw [neg_mulVec, dotProduct_neg, ← vecQuadForm_def, woodbury_output_inv hγ hM hSQ]
      rw [hd1, hd2, hd3, hd4]
      dsimp only [Qxy]
      ring
    rw [hqS, hqDD, hqX, hX_quad, hxt_lin, hb_quad, hQhat, vecQuadForm_sub_mat, vecQuadForm_sub_mat,
      vecQuadForm_smul_mat, vecQuadForm_smul_mat]
    ring

private lemma oneStep_constrained_max {ιX ιU ιW ιY ιV : Type*}
    [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q S : Matrix ιX ιX ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef) (δ : ιX → ℝ) :
    let X := riccatiX M Q γ S
    let SNext := riccatiNextS M Q γ S
    let xtildeStar := X⁻¹ *ᵥ (M.Aᵀ *ᵥ (SNext *ᵥ δ))
    let wStar := (γ ^ 2)⁻¹ • (M.Gᵀ *ᵥ (SNext *ᵥ δ))
    (M.A *ᵥ xtildeStar + M.G *ᵥ wStar = δ ∧
      -vecQuadForm X xtildeStar - γ ^ 2 * (wStar ⬝ᵥ wStar) = -vecQuadForm SNext δ) ∧
    ∀ (xtilde : ιX → ℝ) (w : ιW → ℝ), M.A *ᵥ xtilde + M.G *ᵥ w = δ →
      -vecQuadForm X xtilde - γ ^ 2 * (w ⬝ᵥ w) ≤ -vecQuadForm SNext δ := by
  intro X SNext xtildeStar wStar
  let P := M.A * X⁻¹ * M.Aᵀ + (γ ^ 2)⁻¹ • (M.G * M.Gᵀ)
  have hX : X.PosDef := posDef_riccatiX hM hSQ
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hSNext : SNext.PosDef := posDef_riccatiNextS hγ hM hSQ
  have hP_eq : SNext = P⁻¹ := by dsimp only [SNext, P]; rw [riccatiNextS_def]
  have hP : P.PosDef := by
    rw [← posDef_inv_iff]
    exact hP_eq ▸ hSNext
  have hγ2_ne : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
  let q := SNext *ᵥ δ
  have hPq : P *ᵥ q = δ := by
    dsimp only [q]
    rw [hP_eq, mulVec_mulVec, mul_inv_of_posDef hP, one_mulVec]
  have hfeas : M.A *ᵥ xtildeStar + M.G *ᵥ wStar = δ := by
    dsimp only [xtildeStar, wStar]
    have h1 : M.A *ᵥ (X⁻¹ *ᵥ (M.Aᵀ *ᵥ q)) = (M.A * X⁻¹ * M.Aᵀ) *ᵥ q := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have h2 : M.G *ᵥ ((γ ^ 2)⁻¹ • (M.Gᵀ *ᵥ q)) = ((γ ^ 2)⁻¹ • (M.G * M.Gᵀ)) *ᵥ q := by
      rw [mulVec_smul, mulVec_mulVec, smul_mulVec]
    rw [h1, h2, ← add_mulVec]
    exact hPq
  have hval : -vecQuadForm X xtildeStar - γ ^ 2 * (wStar ⬝ᵥ wStar) = -vecQuadForm SNext δ := by
    have hv1 : vecQuadForm X xtildeStar = q ⬝ᵥ ((M.A * X⁻¹ * M.Aᵀ) *ᵥ q) := by
      change (X⁻¹ *ᵥ (M.Aᵀ *ᵥ q)) ⬝ᵥ (X *ᵥ (X⁻¹ *ᵥ (M.Aᵀ *ᵥ q))) = _
      rw [mulVec_mulVec (M.Aᵀ *ᵥ q) X X⁻¹, mul_inv_of_posDef hX, one_mulVec,
        Matrix.mul_assoc, ← mulVec_mulVec q M.A (X⁻¹ * M.Aᵀ),
        ← mulVec_mulVec q X⁻¹ M.Aᵀ, dotProduct_mulVec q M.A, ← mulVec_transpose,
        dotProduct_comm]
    have hv2 : γ ^ 2 * (wStar ⬝ᵥ wStar) = q ⬝ᵥ (((γ ^ 2)⁻¹ • (M.G * M.Gᵀ)) *ᵥ q) := by
      dsimp only [wStar]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_mulVec,
        dotProduct_smul, smul_eq_mul, ← mulVec_mulVec q M.G M.Gᵀ, dotProduct_mulVec q M.G,
        ← mulVec_transpose]
      have hsc : γ ^ 2 * ((γ ^ 2)⁻¹ * ((γ ^ 2)⁻¹ * ((M.Gᵀ *ᵥ q) ⬝ᵥ (M.Gᵀ *ᵥ q)))) =
          (γ ^ 2)⁻¹ * ((M.Gᵀ *ᵥ q) ⬝ᵥ (M.Gᵀ *ᵥ q)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hγ2_ne, one_mul]
      exact hsc
    rw [hv1, hv2]
    have hsum : -(q ⬝ᵥ ((M.A * X⁻¹ * M.Aᵀ) *ᵥ q)) -
        q ⬝ᵥ (((γ ^ 2)⁻¹ • (M.G * M.Gᵀ)) *ᵥ q) = -(q ⬝ᵥ (P *ᵥ q)) := by
      dsimp only [P]; rw [add_mulVec, dotProduct_add]; linarith
    rw [hsum, hPq]
    dsimp only [q]
    rw [dotProduct_comm, vecQuadForm_def]
  refine ⟨⟨hfeas, hval⟩, fun xtilde w hlin ↦ ?_⟩
  let dx := xtilde - xtildeStar
  let dw := w - wStar
  have hzero : M.A *ᵥ dx + M.G *ᵥ dw = 0 := by
    dsimp only [dx, dw]
    rw [mulVec_sub, mulVec_sub]
    calc M.A *ᵥ xtilde - M.A *ᵥ xtildeStar + (M.G *ᵥ w - M.G *ᵥ wStar)
        = (M.A *ᵥ xtilde + M.G *ᵥ w) - (M.A *ᵥ xtildeStar + M.G *ᵥ wStar) := by abel
      _ = δ - δ := by rw [hlin, hfeas]
      _ = 0 := sub_self δ
  have hx_split : xtilde = xtildeStar + dx := (add_sub_cancel xtildeStar xtilde).symm
  have hw_split : w = wStar + dw := (add_sub_cancel wStar w).symm
  have hcross : xtildeStar ⬝ᵥ (X *ᵥ dx) + γ ^ 2 * (wStar ⬝ᵥ dw) = 0 := by
    have hc1 : xtildeStar ⬝ᵥ (X *ᵥ dx) = (M.A *ᵥ dx) ⬝ᵥ q := by
      rw [dotProduct_symm_mulVec hX_symm xtildeStar dx]
      change (X *ᵥ (X⁻¹ *ᵥ (M.Aᵀ *ᵥ q))) ⬝ᵥ dx = _
      rw [mulVec_mulVec (M.Aᵀ *ᵥ q) X X⁻¹, mul_inv_of_posDef hX, one_mulVec, dotProduct_comm,
        dotProduct_mulVec dx M.Aᵀ, ← mulVec_transpose M.Aᵀ, transpose_transpose]
    have hc2 : γ ^ 2 * (wStar ⬝ᵥ dw) = (M.G *ᵥ dw) ⬝ᵥ q := by
      dsimp only [wStar]
      rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hγ2_ne, one_mul,
        dotProduct_comm, dotProduct_mulVec dw M.Gᵀ, ← mulVec_transpose M.Gᵀ, transpose_transpose]
    rw [hc1, hc2, ← add_dotProduct, hzero, zero_dotProduct]
  have hdx_nn : 0 ≤ vecQuadForm X dx := vecQuadForm_nonneg_of_posSemidef hX.posSemidef dx
  have hdw_nn : 0 ≤ γ ^ 2 * (dw ⬝ᵥ dw) :=
    mul_nonneg (sq_nonneg γ) (dotProduct_self_star_nonneg dw)
  have hexp : -vecQuadForm X xtilde - γ ^ 2 * (w ⬝ᵥ w) =
      (-vecQuadForm X xtildeStar - γ ^ 2 * (wStar ⬝ᵥ wStar)) -
        2 * (xtildeStar ⬝ᵥ (X *ᵥ dx) + γ ^ 2 * (wStar ⬝ᵥ dw)) -
        vecQuadForm X dx - γ ^ 2 * (dw ⬝ᵥ dw) := by
    conv_lhs => rw [hx_split, hw_split]
    rw [vecQuadForm_add_vec hX_symm, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm dw wStar]
    ring
  rw [hexp, hval, hcross]
  linarith

end OneStepBellman

/-! ## Past-Trajectory Value Formula and Sharp Unboundedness -/

section PastValueCharacterization

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY] [Fintype ιV]
  [DecidableEq ιX] [DecidableEq ιY]

/-- Finite-horizon upper bound on `openLoopCost` over all feasible past trajectories when
`S_t - Q ≻ 0` for all `t < N`. -/
theorem openLoopCost_le_of_isFeasiblePast
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {γ : ℝ}
    (hQ : Q.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M)
    (S₀ : Matrix ιX ιX ℝ) (xhat₀ : ιX → ℝ)
    {N : ℕ} (hPos : ∀ t < N, (riccatiSeq M Q γ S₀ t - Q).PosDef)
    {x : ιX → ℝ} {u : ℕ → ιU → ℝ} {y : ℕ → ιY → ℝ}
    {x₀ : ιX → ℝ} {w : ℕ → ιW → ℝ} {v : ℕ → ιV → ℝ}
    (hfeas : IsFeasiblePast M N x u y x₀ w v) :
    openLoopCost M Q R γ S₀ xhat₀ N u x₀ w v ≤
      -vecQuadForm (riccatiSeq M Q γ S₀ N)
          (x - hinfObserverState M Q γ S₀ xhat₀ u y N) +
        ∑ t ∈ Finset.range N,
          quadForm₃ (outputFeedbackStageHessian M Q R γ (riccatiSeq M Q γ S₀ t))
            (hinfObserverState M Q γ S₀ xhat₀ u y t) (u t) (y t) := by
  induction N generalizing x with
  | zero =>
    have hx : x₀ = x := hfeas.1
    subst hx
    simp
  | succ N ih =>
    let xN := openLoopState M x₀ u w N
    have hPos_N : ∀ t < N, (riccatiSeq M Q γ S₀ t - Q).PosDef :=
      fun t ht ↦ hPos t (Nat.lt_succ_of_lt ht)
    have hSQ : (riccatiSeq M Q γ S₀ N - Q).PosDef := hPos N (Nat.lt_succ_self N)
    have hfeas_N : IsFeasiblePast M N xN u y x₀ w v :=
      ⟨rfl, fun t ht ↦ hfeas.2 t (Nat.lt_succ_of_lt ht)⟩
    have hprev := ih hPos_N hfeas_N
    have hvN_eq : M.C *ᵥ xN + M.D *ᵥ v N = y N := hfeas.2 N (Nat.lt_succ_self N)
    have hvN := dotProduct_outputNoise_decomp hM.2 hvN_eq
    have hvN_le : -(γ ^ 2 * (v N ⬝ᵥ v N)) ≤
        -(γ ^ 2 * vecQuadForm (M.D * M.Dᵀ)⁻¹ (y N - M.C *ᵥ xN)) := by
      rw [hvN]
      have hdv_nn : 0 ≤ (v N - minNormOutputNoise M xN (y N)) ⬝ᵥ
          (v N - minNormOutputNoise M xN (y N)) := dotProduct_self_star_nonneg _
      have hγ_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
      nlinarith
    let SN := riccatiSeq M Q γ S₀ N
    let xhatN := hinfObserverState M Q γ S₀ xhat₀ u y N
    let XN := riccatiX M Q γ SN
    let xbar := XN⁻¹ *ᵥ (SN *ᵥ xhatN + γ ^ 2 • ((M.Cᵀ * (M.D * M.Dᵀ)⁻¹) *ᵥ y N))
    obtain ⟨hxbar_obs, hcomp⟩ :=
      oneStep_state_completion (R := R) hQ hγ hM hSQ xhatN (u N) (y N) xN
    have hlin_delta : M.A *ᵥ (xN - xbar) + M.G *ᵥ w N =
        x - hinfObserverState M Q γ S₀ xhat₀ u y (N + 1) := by
      have hx_succ : M.A *ᵥ xN + M.B *ᵥ u N + M.G *ᵥ w N = x := hfeas.1
      rw [hinfObserverState_succ]
      change M.A *ᵥ (xN - xbar) + M.G *ᵥ w N = x - hinfObserverStep M Q γ SN xhatN (u N) (y N)
      rw [← hxbar_obs, mulVec_sub]
      calc M.A *ᵥ xN - M.A *ᵥ xbar + M.G *ᵥ w N
          = (M.A *ᵥ xN + M.B *ᵥ u N + M.G *ᵥ w N) - (M.A *ᵥ xbar + M.B *ᵥ u N) := by abel
        _ = x - (M.A *ᵥ xbar + M.B *ᵥ u N) := by rw [hx_succ]
    have hcmax := (oneStep_constrained_max hγ hM hSQ
      (x - hinfObserverState M Q γ S₀ xhat₀ u y (N + 1))).2 (xN - xbar) (w N) hlin_delta
    rw [openLoopCost_succ, Finset.sum_range_succ, riccatiSeq_succ]
    change openLoopCost M Q R γ S₀ xhat₀ N u x₀ w v +
        (vecQuadForm Q xN + vecQuadForm R (u N) - γ ^ 2 * (w N ⬝ᵥ w N + v N ⬝ᵥ v N)) ≤
      -vecQuadForm (riccatiNextS M Q γ SN) (x - hinfObserverState M Q γ S₀ xhat₀ u y (N + 1)) +
        ((∑ t ∈ Finset.range N,
            quadForm₃ (outputFeedbackStageHessian M Q R γ (riccatiSeq M Q γ S₀ t))
              (hinfObserverState M Q γ S₀ xhat₀ u y t) (u t) (y t)) +
          quadForm₃ (outputFeedbackStageHessian M Q R γ SN) xhatN (u N) (y N))
    linarith

/-- Exact attainment of the worst-case past-trajectory objective by a feasible `(x₀, w, v)` when
`S_t - Q ≻ 0` for all `t < N`. -/
theorem exists_isFeasiblePast_openLoopCost_eq
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {γ : ℝ}
    (hQ : Q.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M)
    (S₀ : Matrix ιX ιX ℝ) (xhat₀ : ιX → ℝ)
    {N : ℕ} (hPos : ∀ t < N, (riccatiSeq M Q γ S₀ t - Q).PosDef)
    (x : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) :
    ∃ (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ),
      IsFeasiblePast M N x u y x₀ w v ∧
        openLoopCost M Q R γ S₀ xhat₀ N u x₀ w v =
          -vecQuadForm (riccatiSeq M Q γ S₀ N)
              (x - hinfObserverState M Q γ S₀ xhat₀ u y N) +
            ∑ t ∈ Finset.range N,
              quadForm₃ (outputFeedbackStageHessian M Q R γ (riccatiSeq M Q γ S₀ t))
                (hinfObserverState M Q γ S₀ xhat₀ u y t) (u t) (y t) := by
  classical
  induction N generalizing x with
  | zero =>
    refine ⟨x, 0, 0, ⟨openLoopState_zero M x u 0, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩, ?_⟩
    simp
  | succ N ih =>
    have hPos_N : ∀ t < N, (riccatiSeq M Q γ S₀ t - Q).PosDef :=
      fun t ht ↦ hPos t (Nat.lt_succ_of_lt ht)
    have hSQ : (riccatiSeq M Q γ S₀ N - Q).PosDef := hPos N (Nat.lt_succ_self N)
    let SN := riccatiSeq M Q γ S₀ N
    let xhatN := hinfObserverState M Q γ S₀ xhat₀ u y N
    let XN := riccatiX M Q γ SN
    let SNext := riccatiNextS M Q γ SN
    let δ := x - hinfObserverState M Q γ S₀ xhat₀ u y (N + 1)
    let xbar := XN⁻¹ *ᵥ (SN *ᵥ xhatN + γ ^ 2 • ((M.Cᵀ * (M.D * M.Dᵀ)⁻¹) *ᵥ y N))
    let xtildeStar := XN⁻¹ *ᵥ (M.Aᵀ *ᵥ (SNext *ᵥ δ))
    let wStar := (γ ^ 2)⁻¹ • (M.Gᵀ *ᵥ (SNext *ᵥ δ))
    let xN := xbar + xtildeStar
    let vStar := minNormOutputNoise M xN (y N)
    obtain ⟨⟨hδ_eq, hδ_val⟩, -⟩ := oneStep_constrained_max hγ hM hSQ δ
    obtain ⟨hxbar_obs, hcomp⟩ :=
      oneStep_state_completion (R := R) hQ hγ hM hSQ xhatN (u N) (y N) xN
    obtain ⟨x₀, w', v', hfeas', hcost'⟩ := ih hPos_N xN
    let w : ℕ → ιW → ℝ := fun s ↦ if s = N then wStar else w' s
    let v : ℕ → ιV → ℝ := fun s ↦ if s = N then vStar else v' s
    have hstate_eq : ∀ s ≤ N, openLoopState M x₀ u w s = openLoopState M x₀ u w' s := fun s hs ↦
      openLoopState_congr M x₀ (fun _ _ ↦ rfl)
        (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hk hs).ne)
    have hxN_eq : openLoopState M x₀ u w N = xN := (hstate_eq N le_rfl).trans hfeas'.1
    have hx_succ : openLoopState M x₀ u w (N + 1) = x := by
      rw [openLoopState_succ, hxN_eq, show w N = wStar by simp [w]]
      dsimp only [xN]; rw [mulVec_add]
      calc M.A *ᵥ xbar + M.A *ᵥ xtildeStar + M.B *ᵥ u N + M.G *ᵥ wStar
          = (M.A *ᵥ xbar + M.B *ᵥ u N) + (M.A *ᵥ xtildeStar + M.G *ᵥ wStar) := by abel
        _ = hinfObserverState M Q γ S₀ xhat₀ u y (N + 1) + δ := by
            rw [hxbar_obs, hδ_eq, hinfObserverState_succ]
        _ = x := add_sub_cancel _ x
    have hv_feas : ∀ s < N + 1, M.C *ᵥ openLoopState M x₀ u w s + M.D *ᵥ v s = y s := by
      intro s hs; rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hse
      · rw [hstate_eq s hlt.le, show v s = v' s by simp [v, hlt.ne]]; exact hfeas'.2 s hlt
      · rw [hse, hxN_eq, show v N = vStar by simp [v]]
        exact output_eq_of_minNormOutputNoise hM.2 xN (y N)
    refine ⟨x₀, w, v, ⟨hx_succ, hv_feas⟩, ?_⟩
    have hprefix_cost : openLoopCost M Q R γ S₀ xhat₀ N u x₀ w v =
        openLoopCost M Q R γ S₀ xhat₀ N u x₀ w' v' := by
      rw [openLoopCost_def, openLoopCost_def]; congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hlt := Finset.mem_range.mp hs
      rw [hstate_eq s hlt.le, show w s = w' s by simp [w, hlt.ne],
        show v s = v' s by simp [v, hlt.ne]]
    have hvStar_norm : vStar ⬝ᵥ vStar = vecQuadForm (M.D * M.Dᵀ)⁻¹ (y N - M.C *ᵥ xN) := by
      have := dotProduct_outputNoise_decomp hM.2 (output_eq_of_minNormOutputNoise hM.2 xN (y N))
      simpa only [vStar, sub_self, dotProduct_zero, add_zero] using this
    have hxN_sub : xN - xbar = xtildeStar := add_sub_cancel_left xbar xtildeStar
    rw [openLoopCost_succ, hprefix_cost, hcost', hxN_eq, show w N = wStar by simp [w],
      show v N = vStar by simp [v], hvStar_norm, Finset.sum_range_succ, riccatiSeq_succ]
    rw [hxN_sub] at hcomp
    change (-vecQuadForm SN (xN - xhatN) +
          ∑ t ∈ Finset.range N,
            quadForm₃ (outputFeedbackStageHessian M Q R γ (riccatiSeq M Q γ S₀ t))
              (hinfObserverState M Q γ S₀ xhat₀ u y t) (u t) (y t)) +
        (vecQuadForm Q xN + vecQuadForm R (u N) -
          γ ^ 2 * (wStar ⬝ᵥ wStar + vecQuadForm (M.D * M.Dᵀ)⁻¹ (y N - M.C *ᵥ xN))) =
      -vecQuadForm SNext δ +
        ((∑ t ∈ Finset.range N,
            quadForm₃ (outputFeedbackStageHessian M Q R γ (riccatiSeq M Q γ S₀ t))
              (hinfObserverState M Q γ S₀ xhat₀ u y t) (u t) (y t)) +
          quadForm₃ (outputFeedbackStageHessian M Q R γ SN) xhatN (u N) (y N))
    linarith

/-- Exact formula for `worstPastValue` (`W_M^N(x, u_0^{N-1}, y_0^{N-1})`) in terms of the forward
Riccati matrix `S_N`, `H_∞` observer state `x̂_N`, and cumulative stage quadratic form `r_N` when
`S_t - Q ≻ 0` for all `t < N`. -/
theorem worstPastValue_eq
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {γ : ℝ}
    (hQ : Q.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M)
    (S₀ : Matrix ιX ιX ℝ) (xhat₀ : ιX → ℝ)
    {N : ℕ} (hPos : ∀ t < N, (riccatiSeq M Q γ S₀ t - Q).PosDef)
    (x : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) :
    worstPastValue M Q R γ S₀ xhat₀ N x u y =
      ((-vecQuadForm (riccatiSeq M Q γ S₀ N)
            (x - hinfObserverState M Q γ S₀ xhat₀ u y N) +
          ∑ t ∈ Finset.range N,
            quadForm₃ (outputFeedbackStageHessian M Q R γ (riccatiSeq M Q γ S₀ t))
              (hinfObserverState M Q γ S₀ xhat₀ u y t) (u t) (y t) : ℝ) : EReal) := by
  rw [worstPastValue_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x₀ ↦ iSup_le fun w ↦ iSup_le fun v ↦ iSup_le fun hfeas ↦ ?_
    exact EReal.coe_le_coe_iff.mpr
      (openLoopCost_le_of_isFeasiblePast hQ hγ hM S₀ xhat₀ hPos hfeas)
  · obtain ⟨x₀, w, v, hfeas, hcost⟩ :=
      exists_isFeasiblePast_openLoopCost_eq (R := R) hQ hγ hM S₀ xhat₀ hPos x u y
    rw [← hcost]
    exact le_iSup_of_le x₀ (le_iSup_of_le w (le_iSup_of_le v (le_iSup_of_le hfeas le_rfl)))

end PastValueCharacterization

section SharpUnboundedness

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY] [Fintype ιV]
  [DecidableEq ιX] [DecidableEq ιY]

/-- If at the first failure step `t` of positive definiteness of `S_s - Q` the matrix `S_t - Q` is
not positive semidefinite, then every causal output-feedback policy `μ` incurs infinite worst-case
cost `outputFeedbackWorstCost P xhat₀ μ = ⊤`. -/
theorem outputFeedbackWorstCost_eq_top_of_not_posSemidef
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV) (xhat₀ : P.M → ιX → ℝ)
    {m : P.M} (hM : IsRegularOutputFeedbackModel m.1)
    {t : ℕ} (hprev : ∀ s < t, (riccatiSeq m.1 P.Q P.γ (P.S₀ m) s - P.Q).PosDef)
    (hfail : ¬ (riccatiSeq m.1 P.Q P.γ (P.S₀ m) t - P.Q).PosSemidef)
    (μ : OutputFeedbackPolicy ιY ιU) :
    outputFeedbackWorstCost P xhat₀ μ = ⊤ := by
  classical
  let St := riccatiSeq m.1 P.Q P.γ (P.S₀ m) t
  have hSt_symm : St.IsSymm := by
    dsimp only [St]; cases t with
    | zero => exact isHermitian_iff_isSymm.mp (P.hS₀ m).isHermitian
    | succ k =>
      rw [riccatiSeq_succ]
      exact isHermitian_iff_isSymm.mp
        (posDef_riccatiNextS P.hγ hM (hprev k (Nat.lt_succ_self k))).isHermitian
  have hQ_symm : P.Q.IsSymm := isHermitian_iff_isSymm.mp P.hQ.isHermitian
  have hDiff_herm : (St - P.Q).IsHermitian := isHermitian_iff_isSymm.mpr (hSt_symm.sub hQ_symm)
  have hex_neg : ∃ ξ : ιX → ℝ, ξ ⬝ᵥ ((St - P.Q) *ᵥ ξ) < 0 := by
    by_contra hall; push Not at hall; apply hfail; rw [posSemidef_iff_dotProduct_mulVec]
    exact ⟨hDiff_herm, fun ξ ↦ by simpa only [star_trivial] using hall ξ⟩
  obtain ⟨ξ, hξ⟩ := hex_neg
  have ha_pos : 0 < vecQuadForm (P.Q - St) ξ := by
    rw [vecQuadForm_sub_mat, vecQuadForm_def, vecQuadForm_def]
    rw [sub_mulVec, dotProduct_sub] at hξ; linarith
  let yZero : ℕ → ιY → ℝ := 0
  let u := policyControl μ yZero
  let xhat_t := hinfObserverState m.1 P.Q P.γ (P.S₀ m) (xhat₀ m) u yZero t
  let rt := ∑ s ∈ Finset.range t,
    quadForm₃ (outputFeedbackStageHessian m.1 P.Q P.R P.γ (riccatiSeq m.1 P.Q P.γ (P.S₀ m) s))
      (hinfObserverState m.1 P.Q P.γ (P.S₀ m) (xhat₀ m) u yZero s) (u s) (yZero s)
  let a := vecQuadForm (P.Q - St) ξ
  let b := 2 * (ξ ⬝ᵥ (St *ᵥ xhat_t))
  let c₀ := -vecQuadForm St xhat_t + rt + vecQuadForm P.R (u t)
  rw [EReal.eq_top_iff_forall_lt]; intro B
  let α := max 1 (max ((|b| + 1) / a) (B - c₀ + 1))
  let xt := α • ξ
  obtain ⟨x₀, w', v', hfeas', hcost'⟩ :=
    exists_isFeasiblePast_openLoopCost_eq (R := P.R) P.hQ P.hγ hM (P.S₀ m) (xhat₀ m)
      hprev xt u yZero
  let w : ℕ → ιW → ℝ := fun s ↦ if s = t then 0 else w' s
  let v : ℕ → ιV → ℝ := fun s ↦ if s = t then 0 else v' s
  have hstate_eq : ∀ s ≤ t, openLoopState m.1 x₀ u w s = openLoopState m.1 x₀ u w' s := fun s hs ↦
    openLoopState_congr m.1 x₀ (fun _ _ ↦ rfl)
      (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hk hs).ne)
  have hfeas_t : IsFeasiblePast m.1 t xt u yZero x₀ w v := by
    refine ⟨(hstate_eq t le_rfl).trans hfeas'.1, fun s hs ↦ ?_⟩
    rw [hstate_eq s hs.le, show v s = v' s by simp [v, hs.ne]]; exact hfeas'.2 s hs
  obtain ⟨-, hu_cl, -⟩ := closedLoop_eq_openLoop_of_isFeasiblePast m.1 μ hfeas_t
  have hcost_cl : outputFeedbackCost P xhat₀ μ m (t + 1) x₀ w v = a * α ^ 2 + b * α + c₀ := by
    rw [outputFeedbackCost_eq_openLoopCost]
    have hopen_eq : openLoopCost m.1 P.Q P.R P.γ (P.S₀ m) (xhat₀ m) (t + 1)
        (outputFeedbackControl m.1 μ x₀ w v) x₀ w v =
        openLoopCost m.1 P.Q P.R P.γ (P.S₀ m) (xhat₀ m) (t + 1) u x₀ w v := by
      rw [openLoopCost_def, openLoopCost_def]; congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hle : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hst := openLoopState_congr m.1 x₀ (w₁ := w)
        (fun k hk ↦ hu_cl k (lt_of_lt_of_le hk hle).le) (fun _ _ ↦ rfl)
      rw [hst, hu_cl s hle]
    rw [hopen_eq, openLoopCost_succ]
    have hpref : openLoopCost m.1 P.Q P.R P.γ (P.S₀ m) (xhat₀ m) t u x₀ w v =
        openLoopCost m.1 P.Q P.R P.γ (P.S₀ m) (xhat₀ m) t u x₀ w' v' := by
      rw [openLoopCost_def, openLoopCost_def]; congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hlt := Finset.mem_range.mp hs
      rw [hstate_eq s hlt.le, show w s = w' s by simp [w, hlt.ne],
        show v s = v' s by simp [v, hlt.ne]]
    rw [hpref, hcost', hfeas_t.1, show w t = 0 by simp [w], show v t = 0 by simp [v]]
    dsimp only [xt, a, b, c₀, St, xhat_t, rt]
    have hq1 : vecQuadForm St (α • ξ - xhat_t) =
        α ^ 2 * vecQuadForm St ξ - 2 * α * (ξ ⬝ᵥ (St *ᵥ xhat_t)) + vecQuadForm St xhat_t := by
      rw [vecQuadForm_sub_vec hSt_symm (α • ξ) xhat_t]
      simp only [vecQuadForm_def, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    have hq2 : vecQuadForm P.Q (α • ξ) = α ^ 2 * vecQuadForm P.Q ξ := by
      simp only [vecQuadForm_def, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hq1, hq2, vecQuadForm_sub_mat]
    simp only [zero_dotProduct, add_zero, mul_zero, sub_zero]; ring
  have hB_lt : B < a * α ^ 2 + b * α + c₀ := by
    have hα_ge1 : 1 ≤ α := le_max_left _ _
    have hα_nonneg : 0 ≤ α := by linarith
    have hα_ge_div : (|b| + 1) / a ≤ α := le_trans (le_max_left _ _) (le_max_right _ _)
    have hα_ge_B : B - c₀ + 1 ≤ α := le_trans (le_max_right _ _) (le_max_right _ _)
    have haα : |b| + 1 ≤ α * a := (div_le_iff₀ ha_pos).mp hα_ge_div
    have hnb : -|b| ≤ b := neg_abs_le b
    have hlin1 : 1 ≤ a * α + b := by linarith
    have hquad : α ≤ α * (a * α + b) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlin1 hα_nonneg
    nlinarith
  calc (B : EReal)
      < ((a * α ^ 2 + b * α + c₀ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hB_lt
    _ = (outputFeedbackCost P xhat₀ μ m (t + 1) x₀ w v : EReal) := by rw [hcost_cl]
    _ ≤ outputFeedbackWorstCost P xhat₀ μ := by
        rw [outputFeedbackWorstCost_def]
        exact le_iSup_of_le m (le_iSup_of_le (t + 1) (le_iSup_of_le x₀
          (le_iSup_of_le w (le_iSup_of_le v le_rfl))))

/-- Sharp unboundedness of the minimax value `outputFeedbackValue P xhat₀ = ⊤` when at the first
non-positive-definite step `t` of `S_s - Q`, positive semidefiniteness `S_t - Q ⪰ 0` fails. -/
theorem outputFeedbackValue_eq_top_of_not_posSemidef
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV) (xhat₀ : P.M → ιX → ℝ)
    {m : P.M} (hM : IsRegularOutputFeedbackModel m.1)
    {t : ℕ} (hprev : ∀ s < t, (riccatiSeq m.1 P.Q P.γ (P.S₀ m) s - P.Q).PosDef)
    (hfail : ¬ (riccatiSeq m.1 P.Q P.γ (P.S₀ m) t - P.Q).PosSemidef) :
    outputFeedbackValue P xhat₀ = ⊤ := by
  rw [outputFeedbackValue_def]
  have hall : ∀ μ : OutputFeedbackPolicy ιY ιU, outputFeedbackWorstCost P xhat₀ μ = ⊤ :=
    outputFeedbackWorstCost_eq_top_of_not_posSemidef P xhat₀ hM hprev hfail
  simp [hall]

end SharpUnboundedness

/-! ## Riccati Fixed Points and Causal Policy Reduction / Lift -/

section RiccatiFixedPoint

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV]
  [DecidableEq ιX] [DecidableEq ιY]

/-- Symmetric positive-definite-margin fixed point `S` of the forward Riccati recursion:
`S.IsSymm`, `(S - Q).PosDef`, and `riccatiNextS M Q γ S = S`. -/
def IsRiccatiFixedPoint (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) : Prop :=
  S.IsSymm ∧ (S - Q).PosDef ∧ riccatiNextS M Q γ S = S

theorem isRiccatiFixedPoint_iff (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) :
    IsRiccatiFixedPoint M Q γ S ↔
      S.IsSymm ∧ (S - Q).PosDef ∧ riccatiNextS M Q γ S = S := Iff.rfl

/-- Stabilizing symmetric fixed point `S` of the forward Riccati recursion: `IsRiccatiFixedPoint`
together with Schur stability of the observer state transition matrix `A X⁻¹ S`. -/
def IsStabilizingRiccatiFixedPoint (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) : Prop :=
  IsRiccatiFixedPoint M Q γ S ∧ (M.A * (riccatiX M Q γ S)⁻¹ * S).IsSchurStable

theorem isStabilizingRiccatiFixedPoint_iff (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) :
    IsStabilizingRiccatiFixedPoint M Q γ S ↔
      IsRiccatiFixedPoint M Q γ S ∧ (M.A * (riccatiX M Q γ S)⁻¹ * S).IsSchurStable := Iff.rfl

/-- Stationarity of `riccatiSeq` when initialized at a Riccati fixed point `S`. -/
@[simp] theorem riccatiSeq_eq_of_isRiccatiFixedPoint
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV} {Q S : Matrix ιX ιX ℝ} {γ : ℝ}
    (hFP : IsRiccatiFixedPoint M Q γ S) (t : ℕ) :
    riccatiSeq M Q γ S t = S := by
  induction t with
  | zero => rfl
  | succ t ih => rw [riccatiSeq_succ, ih, hFP.2.2]

/-- Stationary linear recursion for `hinfObserverState` initialized at a Riccati fixed point `S`. -/
theorem hinfObserverState_succ_of_isRiccatiFixedPoint [Fintype ιU]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV} {Q S : Matrix ιX ιX ℝ} {γ : ℝ}
    (hM : IsRegularOutputFeedbackModel M) (hFP : IsRiccatiFixedPoint M Q γ S)
    (xhat₀ : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) (t : ℕ) :
    hinfObserverState M Q γ S xhat₀ u y (t + 1) =
      (M.A * (riccatiX M Q γ S)⁻¹ * S) *ᵥ hinfObserverState M Q γ S xhat₀ u y t +
        M.B *ᵥ u t + riccatiL M Q γ S *ᵥ y t := by
  rw [hinfObserverState_succ, riccatiSeq_eq_of_isRiccatiFixedPoint hFP, hinfObserverStep_def,
    hinfObserverStep_eq_linear hM hFP.2.1]

/-- Exact maximization of `worstPastValue` over the terminal state `x` at a Riccati fixed point `S`,
attained at `x = x̂_N`. -/
theorem iSup_worstPastValue_terminal_eq [Fintype ιU]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {γ : ℝ} {S : Matrix ιX ιX ℝ}
    (hQ : Q.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hFP : IsRiccatiFixedPoint M Q γ S)
    (xhat₀ : ιX → ℝ) (N : ℕ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) :
    (⨆ x : ιX → ℝ, worstPastValue M Q R γ S xhat₀ N x u y) =
      ((∑ t ∈ Finset.range N,
          quadForm₃ (outputFeedbackStageHessian M Q R γ S)
            (hinfObserverState M Q γ S xhat₀ u y t) (u t) (y t) : ℝ) : EReal) := by
  have hPos : ∀ t < N, (riccatiSeq M Q γ S t - Q).PosDef := fun t _ ↦ by
    rw [riccatiSeq_eq_of_isRiccatiFixedPoint hFP]; exact hFP.2.1
  have hS : S.PosDef := posDef_of_sub_posDef hQ hFP.2.1
  let xhatN := hinfObserverState M Q γ S xhat₀ u y N
  let rN := ∑ t ∈ Finset.range N,
    quadForm₃ (outputFeedbackStageHessian M Q R γ S)
      (hinfObserverState M Q γ S xhat₀ u y t) (u t) (y t)
  have hr_eq : (∑ t ∈ Finset.range N,
      quadForm₃ (outputFeedbackStageHessian M Q R γ (riccatiSeq M Q γ S t))
        (hinfObserverState M Q γ S xhat₀ u y t) (u t) (y t)) = rN :=
    Finset.sum_congr rfl fun t _ ↦ by rw [riccatiSeq_eq_of_isRiccatiFixedPoint hFP]
  have hterm : ∀ x : ιX → ℝ, worstPastValue M Q R γ S xhat₀ N x u y =
      ((-vecQuadForm S (x - xhatN) + rN : ℝ) : EReal) := fun x ↦ by
    rw [worstPastValue_eq hQ hγ hM S xhat₀ hPos x u y,
      riccatiSeq_eq_of_isRiccatiFixedPoint hFP, hr_eq]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ ?_
    rw [hterm x]
    have hnn := vecQuadForm_nonneg_of_posSemidef hS.posSemidef (x - xhatN)
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  · have hat : ((-vecQuadForm S (xhatN - xhatN) + rN : ℝ) : EReal) = (rN : EReal) := by simp
    rw [← hat, ← hterm xhatN]
    exact le_iSup (fun x ↦ worstPastValue M Q R γ S xhat₀ N x u y) xhatN

end RiccatiFixedPoint

/-- Explicit arbitrary-dimension family witnessing joint non-vacuity of
`IsRegularOutputFeedbackModel` and `IsStabilizingRiccatiFixedPoint` for any `(B, C)` and `1 < γ`. -/
theorem isStabilizingRiccatiFixedPoint_zero_state {ιX ιU ιY : Type*}
    [Fintype ιX] [Fintype ιY] [DecidableEq ιX] [DecidableEq ιY]
    (B : Matrix ιX ιU ℝ) (C : Matrix ιY ιX ℝ) {γ : ℝ} (hγ : 1 < γ) :
    let M : OutputFeedbackModel ιX ιU ιX ιY ιY := ⟨0, B, 1, C, 1⟩
    IsRegularOutputFeedbackModel M ∧ IsStabilizingRiccatiFixedPoint M 1 γ (γ ^ 2 • 1) := by
  intro M
  have hγ0 : 0 < γ := by linarith
  have hreg : IsRegularOutputFeedbackModel M := by
    rw [isRegularOutputFeedbackModel_iff]
    simp only [M, Matrix.zero_mul, zero_add, transpose_one, Matrix.mul_one]
    exact ⟨PosDef.one, PosDef.one⟩
  refine ⟨hreg, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rw [IsSymm, transpose_smul, transpose_one]
  · rw [show γ ^ 2 • (1 : Matrix ιX ιX ℝ) - 1 = (γ ^ 2 - 1) • 1 by rw [sub_smul, one_smul]]
    exact PosDef.one.smul (by nlinarith)
  · rw [riccatiNextS_def]
    simp only [M, Matrix.zero_mul, zero_add, transpose_one, Matrix.mul_one]
    let P : Matrix ιX ιX ℝ := (γ ^ 2)⁻¹ • 1
    have hP : P.PosDef := PosDef.one.smul (inv_pos.mpr (pow_pos hγ0 2))
    have hmul : P * (γ ^ 2 • (1 : Matrix ιX ιX ℝ)) = 1 := by
      dsimp only [P]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 hγ0.ne'), one_smul]
    calc P⁻¹ = P⁻¹ * (P * (γ ^ 2 • 1)) := by rw [hmul, Matrix.mul_one]
      _ = (P⁻¹ * P) * (γ ^ 2 • 1) := by rw [Matrix.mul_assoc]
      _ = γ ^ 2 • 1 := by rw [inv_mul_of_posDef hP, Matrix.one_mul]
  · simp only [M, Matrix.zero_mul, isSchurStable_zero]

section PolicyReduction

variable {ιZ ιU ιY : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιY]

/-- Deterministic reconstruction of the observer/state prefix `z_0^t` from `z₀` and finite
control-output histories `(u_0^{t-1}, y_0^{t-1})` under `z_{s+1} = Â z_s + B̂ u_s + Ĝ y_s`. -/
def reconstructStateHist (Ahat : Matrix ιZ ιZ ℝ) (Bhat : Matrix ιZ ιU ℝ)
    (Ghat : Matrix ιZ ιY ℝ) (z₀ : ιZ → ℝ) :
    ∀ t : ℕ, (Fin t → ιU → ℝ) → (Fin t → ιY → ℝ) → (Fin (t + 1) → ιZ → ℝ)
  | 0, _, _ => fun _ ↦ z₀
  | t + 1, uHist, yHist =>
    let prev := reconstructStateHist Ahat Bhat Ghat z₀ t
      (fun i ↦ uHist i.castSucc) (fun i ↦ yHist i.castSucc)
    Fin.snoc prev
      (Ahat *ᵥ prev (Fin.last t) + Bhat *ᵥ uHist (Fin.last t) + Ghat *ᵥ yHist (Fin.last t))

private lemma reconstructStateHist_eq (Ahat : Matrix ιZ ιZ ℝ) (Bhat : Matrix ιZ ιU ℝ)
    (Ghat : Matrix ιZ ιY ℝ) (z₀ : ιZ → ℝ)
    {z : ℕ → ιZ → ℝ} {u : ℕ → ιU → ℝ} {y : ℕ → ιY → ℝ}
    (hz₀ : z 0 = z₀) (hstep : ∀ s, z (s + 1) = Ahat *ᵥ z s + Bhat *ᵥ u s + Ghat *ᵥ y s)
    (t : ℕ) :
    reconstructStateHist Ahat Bhat Ghat z₀ t (fun i ↦ u i.1) (fun i ↦ y i.1) =
      fun i ↦ z i.1 := by
  induction t with
  | zero =>
    ext i k; obtain rfl : i = 0 := Fin.eq_zero i; exact congrFun hz₀.symm k
  | succ t ih =>
    dsimp only [reconstructStateHist, Fin.val_castSucc, Fin.val_last]
    rw [ih]; dsimp only [Fin.val_last]; rw [← hstep t]
    ext j k; refine Fin.lastCases (by simp) (fun _ ↦ by simp) j

/-- Policy reduction mapping a causal policy `μ̂(z_0^t, u_0^{t-1}, y_0^{t-1})` for a known-dynamics
principal problem `P_red` to an output-feedback policy `μ(y_0^{t-1}, u_0^{t-1})` via deterministic
state reconstruction from `z₀`. -/
def reduceCausalPolicy [DecidableEq ιY] (P_red : PrincipalProblem ιZ ιU ιY) (z₀ : ιZ → ℝ)
    (μhat : CausalPolicy ιZ ιU ιY) : OutputFeedbackPolicy ιY ιU :=
  fun t yHist uHist ↦
    μhat t (reconstructStateHist P_red.Ahat P_red.Bhat P_red.Ghat z₀ t uHist yHist) uHist yHist

theorem reduceCausalPolicy_def [DecidableEq ιY] (P_red : PrincipalProblem ιZ ιU ιY) (z₀ : ιZ → ℝ)
    (μhat : CausalPolicy ιZ ιU ιY) :
    reduceCausalPolicy P_red z₀ μhat =
      fun t yHist uHist ↦
        μhat t (reconstructStateHist P_red.Ahat P_red.Bhat P_red.Ghat z₀ t uHist yHist)
          uHist yHist := rfl

/-- Pointwise evaluation of `reduceCausalPolicy` on finite output and control histories. -/
@[simp] theorem reduceCausalPolicy_apply [DecidableEq ιY]
    (P_red : PrincipalProblem ιZ ιU ιY) (z₀ : ιZ → ℝ)
    (μhat : CausalPolicy ιZ ιU ιY) (t : ℕ)
    (yHist : Fin t → ιY → ℝ) (uHist : Fin t → ιU → ℝ) :
    reduceCausalPolicy P_red z₀ μhat t yHist uHist =
      μhat t (reconstructStateHist P_red.Ahat P_red.Bhat P_red.Ghat z₀ t uHist yHist)
        uHist yHist := rfl

/-- Policy lift embedding an output-feedback policy `μ(y_0^{t-1}, u_0^{t-1})` as a causal policy
for any known-dynamics principal problem by ignoring `z_0^t`. -/
def liftOutputFeedbackPolicy (ιZ : Type*) (μ : OutputFeedbackPolicy ιY ιU) :
    CausalPolicy ιZ ιU ιY :=
  fun t _ uHist yHist ↦ μ t yHist uHist

@[simp] theorem reduceCausalPolicy_liftOutputFeedbackPolicy [DecidableEq ιY]
    (P_red : PrincipalProblem ιZ ιU ιY) (z₀ : ιZ → ℝ) (μ : OutputFeedbackPolicy ιY ιU) :
    reduceCausalPolicy P_red z₀ (liftOutputFeedbackPolicy ιZ μ) = μ := rfl

/-- Along any output sequence `y`, the control rollout of `reduceCausalPolicy P_red z₀ μhat`
coincides with `principalControl P_red μhat z₀ y`. -/
theorem policyControl_reduceCausalPolicy_eq [DecidableEq ιY]
    (P_red : PrincipalProblem ιZ ιU ιY) (z₀ : ιZ → ℝ)
    (μhat : CausalPolicy ιZ ιU ιY) (y : ℕ → ιY → ℝ) :
    policyControl (reduceCausalPolicy P_red z₀ μhat) y =
      principalControl P_red μhat z₀ y := by
  have hall : ∀ t s, s ≤ t →
      policyControl (reduceCausalPolicy P_red z₀ μhat) y s =
        principalControl P_red μhat z₀ y s := by
    intro t; induction t with
    | zero =>
      intro s hs
      obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
      rw [policyControl_eq, principalControl_eq, reduceCausalPolicy_apply]
      have hz : reconstructStateHist P_red.Ahat P_red.Bhat P_red.Ghat z₀ 0
          (fun i ↦ policyControl (reduceCausalPolicy P_red z₀ μhat) y i.1) (fun i ↦ y i.1) =
          fun i ↦ principalState P_red μhat z₀ y i.1 := by
        ext i k; obtain rfl : i = 0 := Fin.eq_zero i; rfl
      rw [hz]
      congr 1; ext i; exact Fin.elim0 i
    | succ t ih =>
      intro s hs
      rcases Nat.of_le_succ hs with h | rfl
      · exact ih s h
      · rw [policyControl_eq, principalControl_eq, reduceCausalPolicy_apply]
        have hu_pref : (fun i : Fin (t + 1) ↦
            policyControl (reduceCausalPolicy P_red z₀ μhat) y i.1) =
            fun i : Fin (t + 1) ↦ principalControl P_red μhat z₀ y i.1 := by
          ext i k; exact congrFun (ih i.1 (Nat.le_of_lt_succ i.2)) k
        rw [hu_pref, reconstructStateHist_eq P_red.Ahat P_red.Bhat P_red.Ghat z₀
          (principalState_zero P_red μhat z₀ y) (principalState_succ P_red μhat z₀ y) (t + 1)]
  exact funext fun t ↦ hall t t le_rfl

/-- General minimax value equality whenever `reduceCausalPolicy P_red z₀` preserves worst-case cost
for every causal policy `μhat`. -/
private lemma outputFeedbackValue_eq_principalValue_of_worstCost_eq
    {ιX ιW ιV : Type*} [Fintype ιX] [Fintype ιW] [Fintype ιV] [DecidableEq ιY]
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV) (xhat₀ : P.M → ιX → ℝ)
    (P_red : PrincipalProblem ιZ ιU ιY) (z₀ : ιZ → ℝ)
    (hworst : ∀ μhat : CausalPolicy ιZ ιU ιY,
      principalWorstCost P_red μhat z₀ =
        outputFeedbackWorstCost P xhat₀ (reduceCausalPolicy P_red z₀ μhat)) :
    outputFeedbackValue P xhat₀ = principalValue P_red z₀ := by
  rw [outputFeedbackValue_def, principalValue_def]
  refine le_antisymm (le_iInf fun μhat ↦ ?_) (le_iInf fun μ ↦ ?_)
  · rw [hworst μhat]
    exact iInf_le (fun μ ↦ outputFeedbackWorstCost P xhat₀ μ) (reduceCausalPolicy P_red z₀ μhat)
  · have h := hworst (liftOutputFeedbackPolicy ιZ μ)
    rw [reduceCausalPolicy_liftOutputFeedbackPolicy] at h
    rw [← h]
    exact iInf_le (fun μhat ↦ principalWorstCost P_red μhat z₀) (liftOutputFeedbackPolicy ιZ μ)

end PolicyReduction

/-! ## Known-Dynamics Output-Feedback Reduction -/

section KnownDynamicsReduction

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY] [Fintype ιV]
  [DecidableEq ιX] [DecidableEq ιY]

/-- Reduced principal problem with known dynamics `Â = A X⁻¹ S`, `B̂ = B`, `Ĝ = L` and singleton
stage-cost Hessian set `{outputFeedbackStageHessian M₀ Q R γ S}`. -/
noncomputable def knownDynamicsPrincipalProblem
    (M₀ : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hγ : 0 < γ)
    (hReg : IsRegularOutputFeedbackModel M₀) (hSQ : (S - Q).PosDef) :
    PrincipalProblem ιX ιU ιY where
  Ahat := M₀.A * (riccatiX M₀ Q γ S)⁻¹ * S
  Bhat := M₀.B
  Ghat := riccatiL M₀ Q γ S
  M := {outputFeedbackStageHessian M₀ Q R γ S}
  nonempty_M := Set.singleton_nonempty _
  compact_M := isCompact_singleton
  admissible_M := by
    rintro H rfl
    exact isAdmissibleHessian_outputFeedbackStageHessian hQ hR hγ hReg hSQ

/-- Policy-level worst-case cost equivalence between `knownDynamicsPrincipalProblem` and the
singleton-model output-feedback problem under a Riccati fixed point `S`. -/
theorem knownDynamics_principalWorstCost_eq
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV) (xhat₀ : P.M → ιX → ℝ)
    {M₀ : OutputFeedbackModel ιX ιU ιW ιY ιV} {S : Matrix ιX ιX ℝ}
    (hM_eq : P.M = {M₀}) (hReg : IsRegularOutputFeedbackModel M₀)
    (hFP : IsRiccatiFixedPoint M₀ P.Q P.γ S)
    (hS₀ : ∀ m : P.M, P.S₀ m = S)
    (μhat : CausalPolicy ιX ιU ιY) :
    let m₀ : P.M := ⟨M₀, hM_eq ▸ Set.mem_singleton M₀⟩
    let z₀ := xhat₀ m₀
    let P_red := knownDynamicsPrincipalProblem M₀ P.Q P.R P.γ S P.hQ P.hR P.hγ hReg hFP.2.1
    principalWorstCost P_red μhat z₀ =
      outputFeedbackWorstCost P xhat₀ (reduceCausalPolicy P_red z₀ μhat) := by
  intro m₀ z₀ P_red
  let μ := reduceCausalPolicy P_red z₀ μhat
  let Qhat := outputFeedbackStageHessian M₀ P.Q P.R P.γ S
  let H₀ : P_red.M := ⟨Qhat, Set.mem_singleton Qhat⟩
  have hm_eq : ∀ m : P.M, m = m₀ :=
    fun m ↦ Subtype.ext (Set.mem_singleton_iff.mp (hM_eq ▸ m.2))
  have hH_eq : ∀ H : P_red.M, H = H₀ :=
    fun H ↦ Subtype.ext (Set.mem_singleton_iff.mp H.2)
  have hstate_obs : ∀ y : ℕ → ιY → ℝ,
      principalState P_red μhat z₀ y =
        hinfObserverState M₀ P.Q P.γ S z₀ (policyControl μ y) y := fun y ↦ by
    have hu := policyControl_reduceCausalPolicy_eq P_red z₀ μhat y
    funext t; induction t with
    | zero => rfl
    | succ t ih =>
      rw [principalState_succ, hinfObserverState_succ_of_isRiccatiFixedPoint hReg hFP, ih, hu]
      rfl
  have hcost_eq : ∀ (y : ℕ → ιY → ℝ) (N : ℕ),
      (principalCost P_red μhat z₀ Qhat y N : EReal) =
        ⨆ x : ιX → ℝ, worstPastValue M₀ P.Q P.R P.γ S z₀ N x (policyControl μ y) y := by
    intro y N
    rw [iSup_worstPastValue_terminal_eq P.hQ P.hγ hReg hFP z₀ N (policyControl μ y) y,
      principalCost_def, hstate_obs y, ← policyControl_reduceCausalPolicy_eq P_red z₀ μhat y]
  rw [principalWorstCost_def, outputFeedbackWorstCost_eq_iSup_worstPastValue]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun H ↦ iSup_le fun y ↦ iSup_le fun N ↦ ?_
    rw [hH_eq H, hcost_eq y N]
    have hS0 : P.S₀ m₀ = S := hS₀ m₀
    refine iSup_le fun x ↦ ?_
    have heq : worstPastValue M₀ P.Q P.R P.γ S z₀ N x (policyControl μ y) y =
        worstPastValue m₀.1 P.Q P.R P.γ (P.S₀ m₀) (xhat₀ m₀) N x (policyControl μ y) y := by
      rw [hS0]
    rw [heq]
    exact le_iSup_of_le m₀ (le_iSup_of_le N (le_iSup_of_le y (le_iSup_of_le x le_rfl)))
  · refine iSup_le fun m ↦ iSup_le fun N ↦ iSup_le fun y ↦ ?_
    rw [hm_eq m]
    have hS0 : P.S₀ m₀ = S := hS₀ m₀
    have heq : (⨆ x : ιX → ℝ,
        worstPastValue m₀.1 P.Q P.R P.γ (P.S₀ m₀) (xhat₀ m₀) N x (policyControl μ y) y) =
        (principalCost P_red μhat z₀ H₀.1 y N : EReal) := by
      rw [hS0, ← hcost_eq y N]
    rw [heq]
    exact le_iSup_of_le H₀ (le_iSup_of_le y (le_iSup_of_le N le_rfl))

/-- Optimal minimax value equality between the singleton-model output-feedback problem and
`knownDynamicsPrincipalProblem` under a Riccati fixed point `S`. -/
theorem knownDynamics_outputFeedbackValue_eq
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV) (xhat₀ : P.M → ιX → ℝ)
    {M₀ : OutputFeedbackModel ιX ιU ιW ιY ιV} {S : Matrix ιX ιX ℝ}
    (hM_eq : P.M = {M₀}) (hReg : IsRegularOutputFeedbackModel M₀)
    (hFP : IsRiccatiFixedPoint M₀ P.Q P.γ S)
    (hS₀ : ∀ m : P.M, P.S₀ m = S) :
    let m₀ : P.M := ⟨M₀, hM_eq ▸ Set.mem_singleton M₀⟩
    let z₀ := xhat₀ m₀
    let P_red := knownDynamicsPrincipalProblem M₀ P.Q P.R P.γ S P.hQ P.hR P.hγ hReg hFP.2.1
    outputFeedbackValue P xhat₀ = principalValue P_red z₀ := by
  intro m₀ z₀ P_red
  exact outputFeedbackValue_eq_principalValue_of_worstCost_eq P xhat₀ P_red z₀
    (knownDynamics_principalWorstCost_eq P xhat₀ hM_eq hReg hFP hS₀)

/-- Known-dynamics reduction under `IsStabilizingRiccatiFixedPoint`, recording Schur stability of
the reduced observer transition matrix together with policy-level and optimal-value equivalence. -/
theorem knownDynamics_stabilizing_reduction
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV) (xhat₀ : P.M → ιX → ℝ)
    {M₀ : OutputFeedbackModel ιX ιU ιW ιY ιV} {S : Matrix ιX ιX ℝ}
    (hM_eq : P.M = {M₀}) (hReg : IsRegularOutputFeedbackModel M₀)
    (hSFP : IsStabilizingRiccatiFixedPoint M₀ P.Q P.γ S)
    (hS₀ : ∀ m : P.M, P.S₀ m = S) :
    let m₀ : P.M := ⟨M₀, hM_eq ▸ Set.mem_singleton M₀⟩
    let z₀ := xhat₀ m₀
    let P_red := knownDynamicsPrincipalProblem M₀ P.Q P.R P.γ S P.hQ P.hR P.hγ hReg hSFP.1.2.1
    P_red.Ahat.IsSchurStable ∧
      (∀ μhat : CausalPolicy ιX ιU ιY,
        principalWorstCost P_red μhat z₀ =
          outputFeedbackWorstCost P xhat₀ (reduceCausalPolicy P_red z₀ μhat)) ∧
      outputFeedbackValue P xhat₀ = principalValue P_red z₀ :=
  ⟨hSFP.2,
    knownDynamics_principalWorstCost_eq P xhat₀ hM_eq hReg hSFP.1 hS₀,
    knownDynamics_outputFeedbackValue_eq P xhat₀ hM_eq hReg hSFP.1 hS₀⟩

end KnownDynamicsReduction

/-! ## Finite-Model Adaptive Output-Feedback Reduction -/

section AdaptiveDefs

variable {ιM ιX ιU ιW ιY ιV : Type*}

/-- Block-diagonal stacked observer transition matrix `Â = bdiag_i (A_i X_i⁻¹ S_i)` on `ιM × ιX`. -/
noncomputable def adaptiveAhat [DecidableEq ιM] [Fintype ιX] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : ιM → Matrix ιX ιX ℝ) :
    Matrix (ιM × ιX) (ιM × ιX) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      ((models p.1).A * (riccatiX (models p.1) Q γ (S p.1))⁻¹ * S p.1) p.2 q.2
    else 0

theorem adaptiveAhat_def [DecidableEq ιM] [Fintype ιX] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : ιM → Matrix ιX ιX ℝ) :
    adaptiveAhat models Q γ S =
      Matrix.of fun p q ↦
        if p.1 = q.1 then
          ((models p.1).A * (riccatiX (models p.1) Q γ (S p.1))⁻¹ * S p.1) p.2 q.2
        else 0 := rfl

/-- Stacked control input matrix `B̂` on `(ιM × ιX) × ιU`. -/
def adaptiveBhat (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV) :
    Matrix (ιM × ιX) ιU ℝ :=
  Matrix.of fun p u ↦ (models p.1).B p.2 u

theorem adaptiveBhat_def (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV) :
    adaptiveBhat models = Matrix.of fun p u ↦ (models p.1).B p.2 u := rfl

/-- Stacked observer output-injection matrix `Ĝ` on `(ιM × ιX) × ιY`. -/
noncomputable def adaptiveGhat [Fintype ιX] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : ιM → Matrix ιX ιX ℝ) :
    Matrix (ιM × ιX) ιY ℝ :=
  Matrix.of fun p y ↦ riccatiL (models p.1) Q γ (S p.1) p.2 y

theorem adaptiveGhat_def [Fintype ιX] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : ιM → Matrix ιX ιX ℝ) :
    adaptiveGhat models Q γ S =
      Matrix.of fun p y ↦ riccatiL (models p.1) Q γ (S p.1) p.2 y := rfl

/-- Stacked stage-cost Hessian `H_i` on `(((ιM × ιX) ⊕ ιU) ⊕ ιY)` placing model `i`'s observer
quadratic blocks in the `i`-th state block and zeros in all other model state blocks. -/
noncomputable def stackedModelHessian [DecidableEq ιM] [Fintype ιX] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ) (S : ιM → Matrix ιX ιX ℝ) (i : ιM) :
    Matrix (((ιM × ιX) ⊕ ιU) ⊕ ιY) (((ιM × ιX) ⊕ ιU) ⊕ ιY) ℝ :=
  let Mi := models i
  let Si := S i
  let Xi := riccatiX Mi Q γ Si
  let DDi := Mi.D * Mi.Dᵀ
  let Qxx := Si * Xi⁻¹ * Si - Si
  let Qxy := γ ^ 2 • (Si * Xi⁻¹ * Mi.Cᵀ * DDi⁻¹)
  let zz : Matrix (ιM × ιX) (ιM × ιX) ℝ :=
    Matrix.of fun p q ↦ if p.1 = i ∧ q.1 = i then Qxx p.2 q.2 else 0
  let zy : Matrix (ιM × ιX) ιY ℝ :=
    Matrix.of fun p y ↦ if p.1 = i then Qxy p.2 y else 0
  fromBlocks (fromBlocks zz 0 0 R) (fromRows zy 0) (fromCols zyᵀ 0)
    (-((γ ^ 2)⁻¹ • DDi + Mi.C * (Si - Q)⁻¹ * Mi.Cᵀ)⁻¹)

theorem stackedModelHessian_def [DecidableEq ιM] [Fintype ιX] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ) (S : ιM → Matrix ιX ιX ℝ) (i : ιM) :
    stackedModelHessian models Q R γ S i =
      let Mi := models i
      let Si := S i
      let Xi := riccatiX Mi Q γ Si
      let DDi := Mi.D * Mi.Dᵀ
      let Qxx := Si * Xi⁻¹ * Si - Si
      let Qxy := γ ^ 2 • (Si * Xi⁻¹ * Mi.Cᵀ * DDi⁻¹)
      let zz : Matrix (ιM × ιX) (ιM × ιX) ℝ :=
        Matrix.of fun p q ↦ if p.1 = i ∧ q.1 = i then Qxx p.2 q.2 else 0
      let zy : Matrix (ιM × ιX) ιY ℝ :=
        Matrix.of fun p y ↦ if p.1 = i then Qxy p.2 y else 0
      fromBlocks (fromBlocks zz 0 0 R) (fromRows zy 0) (fromCols zyᵀ 0)
        (-((γ ^ 2)⁻¹ • DDi + Mi.C * (Si - Q)⁻¹ * Mi.Cᵀ)⁻¹) := rfl

end AdaptiveDefs

section AdaptiveProperties

variable {ιM ιX ιU ιW ιY ιV : Type*}

/-- Evaluating `quadForm₃ (stackedModelHessian models Q R γ S i)` on a stacked state `z` recovers
`quadForm₃ (outputFeedbackStageHessian (models i) Q R γ (S i))` on the `i`-th observer slice
`fun x ↦ z (i, x)`. -/
theorem quadForm₃_stackedModelHessian [Fintype ιM] [DecidableEq ιM]
    [Fintype ιX] [Fintype ιU] [Fintype ιY] [Fintype ιV] [DecidableEq ιX] [DecidableEq ιY]
    (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ) (S : ιM → Matrix ιX ιX ℝ) (i : ιM)
    (z : ιM × ιX → ℝ) (u : ιU → ℝ) (y : ιY → ℝ) :
    quadForm₃ (stackedModelHessian models Q R γ S i) z u y =
      quadForm₃ (outputFeedbackStageHessian (models i) Q R γ (S i)) (fun x ↦ z (i, x)) u y := by
  let Mi := models i
  let Si := S i
  let Xi := riccatiX Mi Q γ Si
  let DDi := Mi.D * Mi.Dᵀ
  let Qxx := Si * Xi⁻¹ * Si - Si
  let Qxy := γ ^ 2 • (Si * Xi⁻¹ * Mi.Cᵀ * DDi⁻¹)
  let zz : Matrix (ιM × ιX) (ιM × ιX) ℝ :=
    Matrix.of fun p q ↦ if p.1 = i ∧ q.1 = i then Qxx p.2 q.2 else 0
  let zy : Matrix (ιM × ιX) ιY ℝ :=
    Matrix.of fun p y' ↦ if p.1 = i then Qxy p.2 y' else 0
  have hzz : z ⬝ᵥ (zz *ᵥ z) = (fun x ↦ z (i, x)) ⬝ᵥ (Qxx *ᵥ fun x ↦ z (i, x)) := by
    simp only [dotProduct, mulVec, zz, of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hzy : z ⬝ᵥ (zy *ᵥ y) = (fun x ↦ z (i, x)) ⬝ᵥ (Qxy *ᵥ y) := by
    simp only [dotProduct, mulVec, zy, of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hyz : y ⬝ᵥ (zyᵀ *ᵥ z) = y ⬝ᵥ (Qxyᵀ *ᵥ fun x ↦ z (i, x)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm, hzy,
      dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [quadForm₃_eq_fromBlocks, quadForm₃_eq_fromBlocks, stackedModelHessian_def,
    outputFeedbackStageHessian_def]
  change Sum.elim z u ⬝ᵥ (fromBlocks zz 0 0 R *ᵥ Sum.elim z u) +
      Sum.elim z u ⬝ᵥ (fromRows zy 0 *ᵥ y) + y ⬝ᵥ (fromCols zyᵀ 0 *ᵥ Sum.elim z u) +
      y ⬝ᵥ (-((γ ^ 2)⁻¹ • DDi + Mi.C * (Si - Q)⁻¹ * Mi.Cᵀ)⁻¹ *ᵥ y) =
    Sum.elim (fun x ↦ z (i, x)) u ⬝ᵥ (fromBlocks Qxx 0 0 R *ᵥ Sum.elim (fun x ↦ z (i, x)) u) +
      Sum.elim (fun x ↦ z (i, x)) u ⬝ᵥ (fromRows Qxy 0 *ᵥ y) +
      y ⬝ᵥ (fromCols Qxyᵀ 0 *ᵥ Sum.elim (fun x ↦ z (i, x)) u) +
      y ⬝ᵥ (-((γ ^ 2)⁻¹ • DDi + Mi.C * (Si - Q)⁻¹ * Mi.Cᵀ)⁻¹ *ᵥ y)
  have hb1 : Sum.elim z u ⬝ᵥ (fromBlocks zz 0 0 R *ᵥ Sum.elim z u) =
      z ⬝ᵥ (zz *ᵥ z) + u ⬝ᵥ (R *ᵥ u) := by
    simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  have hb1' : Sum.elim (fun x ↦ z (i, x)) u ⬝ᵥ
      (fromBlocks Qxx 0 0 R *ᵥ Sum.elim (fun x ↦ z (i, x)) u) =
      (fun x ↦ z (i, x)) ⬝ᵥ (Qxx *ᵥ fun x ↦ z (i, x)) + u ⬝ᵥ (R *ᵥ u) := by
    simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  have hb2 : Sum.elim z u ⬝ᵥ (fromRows zy 0 *ᵥ y) = z ⬝ᵥ (zy *ᵥ y) := by
    simp [fromRows_mulVec, dotProduct, Fintype.sum_sum_type]
  have hb2' : Sum.elim (fun x ↦ z (i, x)) u ⬝ᵥ (fromRows Qxy 0 *ᵥ y) =
      (fun x ↦ z (i, x)) ⬝ᵥ (Qxy *ᵥ y) := by
    simp [fromRows_mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [hb1, hb1', hb2, hb2', fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero,
    hzz, hzy, hyz]

/-- Admissibility of `stackedModelHessian models Q R γ S i` when `models i` is regular and
`S i - Q ≻ 0`. -/
theorem isAdmissibleHessian_stackedModelHessian
    [Finite ιM] [DecidableEq ιM] [Fintype ιX] [Finite ιU] [Fintype ιW] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    {models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {γ : ℝ} {S : ιM → Matrix ιX ιX ℝ} {i : ιM}
    (hQ : Q.PosDef) (hR : R.PosDef) (hγ : 0 < γ)
    (hReg : IsRegularOutputFeedbackModel (models i)) (hSQ : (S i - Q).PosDef) :
    IsAdmissibleHessian (stackedModelHessian models Q R γ S i) := by
  cases nonempty_fintype ιM; cases nonempty_fintype ιU
  have hadm_i := isAdmissibleHessian_outputFeedbackStageHessian (R := R) hQ hR hγ hReg hSQ
  let Hi := stackedModelHessian models Q R γ S i
  let Qi := outputFeedbackStageHessian (models i) Q R γ (S i)
  have hS_symm : (S i).IsSymm :=
    isHermitian_iff_isSymm.mp (posDef_of_sub_posDef hQ hSQ).isHermitian
  have hXinv_symm : ((riccatiX (models i) Q γ (S i))⁻¹).IsSymm :=
    isHermitian_iff_isSymm.mp (posDef_riccatiX hReg hSQ).inv.isHermitian
  have hQxx_symm : (S i * (riccatiX (models i) Q γ (S i))⁻¹ * S i - S i).IsSymm := by
    refine IsSymm.sub ?_ hS_symm
    rw [IsSymm, transpose_mul, transpose_mul, hS_symm.eq, hXinv_symm.eq, Matrix.mul_assoc]
  have hzz_symm : (Matrix.of fun p q : ιM × ιX ↦
      if p.1 = i ∧ q.1 = i then
        (S i * (riccatiX (models i) Q γ (S i))⁻¹ * S i - S i) p.2 q.2
      else 0).IsSymm := by
    ext p q; simp only [transpose_apply, of_apply]
    by_cases hpq : p.1 = i ∧ q.1 = i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpq.2, hpq.1⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hpq h]
      exact hQxx_symm.apply p.2 q.2
    · have hqp : ¬ (q.1 = i ∧ p.1 = i) := fun h ↦ hpq ⟨h.2, h.1⟩
      simp [hpq, hqp]
  have hR_symm : R.IsSymm := isHermitian_iff_isSymm.mp hR.isHermitian
  have hHi_22_eq : Hi.toBlocks₂₂ = Qi.toBlocks₂₂ := by
    dsimp only [Hi, Qi]; rw [stackedModelHessian_def, outputFeedbackStageHessian_def]; rfl
  have hdd : (-Hi.toBlocks₂₂).PosDef := hHi_22_eq ▸ hadm_i.dd_negDef
  have h22_symm : Hi.toBlocks₂₂.IsSymm := by
    simpa only [IsSymm, transpose_neg, neg_inj] using isHermitian_iff_isSymm.mp hdd.isHermitian
  have hHi_symm : Hi.IsSymm := by
    change (stackedModelHessian models Q R γ S i)ᵀ = stackedModelHessian models Q R γ S i
    have h22_raw : (-((γ ^ 2)⁻¹ • ((models i).D * (models i).Dᵀ) +
        (models i).C * (S i - Q)⁻¹ * (models i).Cᵀ)⁻¹)ᵀ =
        -((γ ^ 2)⁻¹ • ((models i).D * (models i).Dᵀ) +
          (models i).C * (S i - Q)⁻¹ * (models i).Cᵀ)⁻¹ := h22_symm.eq
    rw [stackedModelHessian_def]; dsimp only
    simp only [fromBlocks_transpose, transpose_fromRows, transpose_fromCols, transpose_transpose,
      transpose_zero, hzz_symm.eq, hR_symm.eq, h22_raw]
  have hschur_symm : (schurComplementDD Hi).IsSymm := by
    rw [schurComplementDD_def]
    have h11 : Hi.toBlocks₁₁.IsSymm :=
      funext fun a ↦ funext fun b ↦ hHi_symm.apply (.inl a) (.inl b)
    have h12 : Hi.toBlocks₁₂ = Hi.toBlocks₂₁ᵀ :=
      funext fun a ↦ funext fun b ↦ (hHi_symm.apply (.inl a) (.inr b)).symm
    have h22inv : (Hi.toBlocks₂₂⁻¹).IsSymm := by
      have hu : IsUnit Hi.toBlocks₂₂ := by simpa using hdd.isUnit.neg
      have hdet : IsUnit Hi.toBlocks₂₂.det := (isUnit_iff_isUnit_det _).mp hu
      have hmul : (-Hi.toBlocks₂₂) * (-Hi.toBlocks₂₂⁻¹) = 1 := by
        rw [neg_mul_neg]; exact mul_nonsing_inv _ hdet
      have hneg_inv : (-Hi.toBlocks₂₂)⁻¹ = -Hi.toBlocks₂₂⁻¹ := by
        calc (-Hi.toBlocks₂₂)⁻¹
            = (-Hi.toBlocks₂₂)⁻¹ * ((-Hi.toBlocks₂₂) * (-Hi.toBlocks₂₂⁻¹)) := by
              rw [hmul, Matrix.mul_one]
          _ = ((-Hi.toBlocks₂₂)⁻¹ * (-Hi.toBlocks₂₂)) * (-Hi.toBlocks₂₂⁻¹) := by
              rw [Matrix.mul_assoc]
          _ = -Hi.toBlocks₂₂⁻¹ := by rw [inv_mul_of_posDef hdd, Matrix.one_mul]
      have hsym_neg := isHermitian_iff_isSymm.mp hdd.inv.isHermitian
      rw [hneg_inv] at hsym_neg
      simpa only [IsSymm, transpose_neg, neg_inj] using hsym_neg
    refine h11.sub ?_
    rw [h12, IsSymm, transpose_mul, transpose_mul, transpose_transpose, h22inv.eq,
      Matrix.mul_assoc]
  have hschur_psd : (schurComplementDD Hi).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hschur_symm, fun v ↦ ?_⟩
    simp only [star_trivial, ← vecQuadForm_def]
    let z : ιM × ιX → ℝ := v ∘ Sum.inl
    let u : ιU → ℝ := v ∘ Sum.inr
    rw [(Sum.elim_comp_inl_inr v).symm]
    let dQi := -(Qi.toBlocks₂₂⁻¹ *ᵥ (Qi.toBlocks₂₁ *ᵥ Sum.elim (fun x ↦ z (i, x)) u))
    have hcomp := quadForm₃_completion hHi_symm hdd z u dQi
    have hnn_res := vecQuadForm_nonneg_of_posSemidef hdd.posSemidef
      (dQi - -(Hi.toBlocks₂₂⁻¹ *ᵥ (Hi.toBlocks₂₁ *ᵥ Sum.elim z u)))
    have hQi_val : quadForm₃ Hi z u dQi =
        vecQuadForm (schurComplementDD Qi) (Sum.elim (fun x ↦ z (i, x)) u) := by
      dsimp only [Hi, Qi, dQi]
      rw [quadForm₃_stackedModelHessian, quadForm₃_at_argmaxD hadm_i]
    have hQi_nn : 0 ≤ quadForm₃ Hi z u dQi := by
      rw [hQi_val]; exact vecQuadForm_nonneg_of_posSemidef hadm_i.schur_posSemidef _
    linarith
  have hschur_uu : (schurComplementDD Hi).toBlocks₂₂.PosDef := by
    have hblk : (schurComplementDD Hi).toBlocks₂₂ = R := by
      dsimp only [Hi]; rw [schurComplementDD_def, stackedModelHessian_def]
      dsimp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      rw [fromRows_mul, Matrix.zero_mul, fromRows_mul_fromCols]
      simp only [Matrix.mul_zero, Matrix.zero_mul]
      ext u₁ u₂; exact sub_zero (R u₁ u₂)
    exact hblk ▸ hR
  exact ⟨hHi_symm, hdd, hschur_psd, hschur_uu⟩

private lemma blockDiagProd_pow [Fintype ιM] [DecidableEq ιM] [Fintype ιX] [DecidableEq ιX]
    (A_fam : ιM → Matrix ιX ιX ℝ) (k : ℕ) (p q : ιM × ιX) :
    ((Matrix.of fun r s : ιM × ιX ↦
        if r.1 = s.1 then A_fam r.1 r.2 s.2 else 0) ^ k) p q =
      if p.1 = q.1 then ((A_fam p.1) ^ k) p.2 q.2 else 0 := by
  let B : Matrix (ιM × ιX) (ιM × ιX) ℝ :=
    Matrix.of fun r s ↦ if r.1 = s.1 then A_fam r.1 r.2 s.2 else 0
  change (B ^ k) p q = _
  induction k generalizing p q with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : p.1 = q.1 <;> simp [h1]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]; simp_rw [ih]; dsimp only [B, of_apply]
    rw [Finset.sum_eq_single p.1]
    · by_cases hpq : p.1 = q.1 <;> simp [hpq, pow_succ, Matrix.mul_apply]
    · intro j _ hjp; simp [Ne.symm hjp]
    · intro hp; exact absurd (Finset.mem_univ p.1) hp

/-- Schur stability of `adaptiveAhat models Q γ S` whenever every model has a stabilizing Riccati
fixed point `S i`. -/
theorem isSchurStable_adaptiveAhat [Fintype ιM] [DecidableEq ιM]
    [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV] [DecidableEq ιX] [DecidableEq ιY]
    {models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {γ : ℝ} {S : ιM → Matrix ιX ιX ℝ}
    (hStab : ∀ i : ιM, IsStabilizingRiccatiFixedPoint (models i) Q γ (S i)) :
    (adaptiveAhat models Q γ S).IsSchurStable := by
  rw [isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  have hpow : (fun k : ℕ ↦ (adaptiveAhat models Q γ S ^ k) p q) =
      fun k : ℕ ↦
        if p.1 = q.1 then
          (((models p.1).A * (riccatiX (models p.1) Q γ (S p.1))⁻¹ * S p.1) ^ k) p.2 q.2
        else 0 := by
    funext k; rw [adaptiveAhat_def]
    exact blockDiagProd_pow (fun i ↦ (models i).A * (riccatiX (models i) Q γ (S i))⁻¹ * S i) k p q
  rw [hpow]
  by_cases hpq : p.1 = q.1
  · simp only [hpq, ↓reduceIte, Matrix.zero_apply]
    have hA := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSchurStable_iff.mp (hStab q.1).2) p.2) q.2
    simpa only [Matrix.zero_apply] using hA
  · simp only [hpq, ↓reduceIte, Matrix.zero_apply]; exact tendsto_const_nhds

end AdaptiveProperties

section AdaptiveReduction

variable {ιM ιX ιU ιW ιY ιV : Type*}
  [Fintype ιM] [DecidableEq ιM] [Nonempty ιM]
  [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY] [Fintype ιV]
  [DecidableEq ιX] [DecidableEq ιY]

/-- Reduced principal problem on stacked observer state space `ιM × ιX` for finite-model adaptive
output-feedback control. -/
noncomputable def adaptivePrincipalProblem
    (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ) (S : ιM → Matrix ιX ιX ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hγ : 0 < γ)
    (hReg : ∀ i, IsRegularOutputFeedbackModel (models i))
    (hSQ : ∀ i, (S i - Q).PosDef) :
    PrincipalProblem (ιM × ιX) ιU ιY where
  Ahat := adaptiveAhat models Q γ S
  Bhat := adaptiveBhat models
  Ghat := adaptiveGhat models Q γ S
  M := Set.range (stackedModelHessian models Q R γ S)
  nonempty_M := Set.range_nonempty _
  compact_M := (Set.finite_range _).isCompact
  admissible_M := by
    rintro H ⟨i, rfl⟩
    exact isAdmissibleHessian_stackedModelHessian hQ hR hγ (hReg i) (hSQ i)

private lemma adaptivePrincipalState_slice
    (models : ιM → OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ) (S : ιM → Matrix ιX ιX ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hγ : 0 < γ)
    (hReg : ∀ i, IsRegularOutputFeedbackModel (models i))
    (hFP : ∀ i, IsRiccatiFixedPoint (models i) Q γ (S i))
    (μhat : CausalPolicy (ιM × ιX) ιU ιY) (z₀ : ιM × ιX → ℝ) (y : ℕ → ιY → ℝ)
    (i : ιM) (t : ℕ) :
    let P_red := adaptivePrincipalProblem models Q R γ S hQ hR hγ hReg (fun j ↦ (hFP j).2.1)
    (fun x ↦ principalState P_red μhat z₀ y t (i, x)) =
      hinfObserverState (models i) Q γ (S i) (fun x ↦ z₀ (i, x))
        (principalControl P_red μhat z₀ y) y t := by
  intro P_red; induction t with
  | zero => rfl
  | succ t ih =>
    rw [hinfObserverState_succ_of_isRiccatiFixedPoint (hReg i) (hFP i)]
    ext x; rw [congrFun (principalState_succ P_red μhat z₀ y t) (i, x)]; simp only [Pi.add_apply]
    have hA : (P_red.Ahat *ᵥ principalState P_red μhat z₀ y t) (i, x) =
        (((models i).A * (riccatiX (models i) Q γ (S i))⁻¹ * S i) *ᵥ
          hinfObserverState (models i) Q γ (S i) (fun x' ↦ z₀ (i, x'))
            (principalControl P_red μhat z₀ y) y t) x := by
      change (adaptiveAhat models Q γ S *ᵥ principalState P_red μhat z₀ y t) (i, x) = _
      rw [adaptiveAhat_def, mulVec, dotProduct, Fintype.sum_prod_type]; simp only [of_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        change (((models i).A * (riccatiX (models i) Q γ (S i))⁻¹ * S i) *ᵥ
          fun x' ↦ principalState P_red μhat z₀ y t (i, x')) x = _
        rw [ih]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hB : (P_red.Bhat *ᵥ principalControl P_red μhat z₀ y t) (i, x) =
        ((models i).B *ᵥ principalControl P_red μhat z₀ y t) x := rfl
    have hG : (P_red.Ghat *ᵥ y t) (i, x) = (riccatiL (models i) Q γ (S i) *ᵥ y t) x := rfl
    rw [hA, hB, hG]

/-- Policy-level worst-case cost equivalence between `adaptivePrincipalProblem` and the
finite-model adaptive output-feedback problem under model-wise Riccati fixed points. -/
theorem adaptive_principalWorstCost_eq
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV) (xhat₀ : P.M → ιX → ℝ)
    (models : ιM → P.M) (hsurj : Function.Surjective models)
    (hReg : ∀ m : P.M, IsRegularOutputFeedbackModel m.1)
    (hFP : ∀ m : P.M, IsRiccatiFixedPoint m.1 P.Q P.γ (P.S₀ m))
    (μhat : CausalPolicy (ιM × ιX) ιU ιY) :
    let z₀ : ιM × ιX → ℝ := fun p ↦ xhat₀ (models p.1) p.2
    let P_red := adaptivePrincipalProblem (fun i ↦ (models i).1) P.Q P.R P.γ
      (fun i ↦ P.S₀ (models i)) P.hQ P.hR P.hγ
      (fun i ↦ hReg (models i)) (fun i ↦ (hFP (models i)).2.1)
    principalWorstCost P_red μhat z₀ =
      outputFeedbackWorstCost P xhat₀ (reduceCausalPolicy P_red z₀ μhat) := by
  intro z₀ P_red
  let μ := reduceCausalPolicy P_red z₀ μhat
  let H_fam : ιM → P_red.M := fun i ↦
    ⟨stackedModelHessian (fun j ↦ (models j).1) P.Q P.R P.γ (fun j ↦ P.S₀ (models j)) i,
      ⟨i, rfl⟩⟩
  have hmodel_cost : ∀ (i : ιM) (y : ℕ → ιY → ℝ) (N : ℕ),
      (principalCost P_red μhat z₀ (H_fam i).1 y N : EReal) =
        ⨆ x : ιX → ℝ,
          worstPastValue (models i).1 P.Q P.R P.γ (P.S₀ (models i)) (xhat₀ (models i)) N x
            (policyControl μ y) y := by
    intro i y N
    have hterm := iSup_worstPastValue_terminal_eq (R := P.R) P.hQ P.hγ
      (hReg (models i)) (hFP (models i)) (xhat₀ (models i)) N (policyControl μ y) y
    rw [hterm, principalCost_def]
    refine congrArg (fun r : ℝ ↦ (r : EReal)) (Finset.sum_congr rfl fun t _ ↦ ?_)
    have hslice := adaptivePrincipalState_slice (fun j ↦ (models j).1) P.Q P.R P.γ
      (fun j ↦ P.S₀ (models j)) P.hQ P.hR P.hγ (fun j ↦ hReg (models j))
      (fun j ↦ hFP (models j)) μhat z₀ y i t
    dsimp only [H_fam]
    rw [quadForm₃_stackedModelHessian, hslice,
      ← policyControl_reduceCausalPolicy_eq P_red z₀ μhat y]
  rw [principalWorstCost_def, outputFeedbackWorstCost_eq_iSup_worstPastValue]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun H ↦ iSup_le fun y ↦ iSup_le fun N ↦ ?_
    obtain ⟨i, hi⟩ := H.2
    rw [show H = H_fam i from Subtype.ext hi.symm, hmodel_cost i y N]
    refine iSup_le fun x ↦ ?_
    exact le_iSup_of_le (models i) (le_iSup_of_le N (le_iSup_of_le y (le_iSup_of_le x le_rfl)))
  · refine iSup_le fun m ↦ iSup_le fun N ↦ iSup_le fun y ↦ ?_
    obtain ⟨i, rfl⟩ := hsurj m
    rw [← hmodel_cost i y N]
    exact le_iSup_of_le (H_fam i) (le_iSup_of_le y (le_iSup_of_le N le_rfl))

/-- Optimal minimax value equality between the finite-model adaptive output-feedback problem and
`adaptivePrincipalProblem` under model-wise Riccati fixed points. -/
theorem adaptive_outputFeedbackValue_eq
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV) (xhat₀ : P.M → ιX → ℝ)
    (models : ιM → P.M) (hsurj : Function.Surjective models)
    (hReg : ∀ m : P.M, IsRegularOutputFeedbackModel m.1)
    (hFP : ∀ m : P.M, IsRiccatiFixedPoint m.1 P.Q P.γ (P.S₀ m)) :
    let z₀ : ιM × ιX → ℝ := fun p ↦ xhat₀ (models p.1) p.2
    let P_red := adaptivePrincipalProblem (fun i ↦ (models i).1) P.Q P.R P.γ
      (fun i ↦ P.S₀ (models i)) P.hQ P.hR P.hγ
      (fun i ↦ hReg (models i)) (fun i ↦ (hFP (models i)).2.1)
    outputFeedbackValue P xhat₀ = principalValue P_red z₀ := by
  intro z₀ P_red
  exact outputFeedbackValue_eq_principalValue_of_worstCost_eq P xhat₀ P_red z₀
    (adaptive_principalWorstCost_eq P xhat₀ models hsurj hReg hFP)

/-- Finite-model adaptive output-feedback reduction under `IsStabilizingRiccatiFixedPoint` for each
model, establishing Schur stability of the stacked observer dynamics `Â` alongside policy-level and
optimal-value equivalence. -/
theorem adaptive_stabilizing_reduction
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV) (xhat₀ : P.M → ιX → ℝ)
    (models : ιM → P.M) (hsurj : Function.Surjective models)
    (hReg : ∀ m : P.M, IsRegularOutputFeedbackModel m.1)
    (hSFP : ∀ m : P.M, IsStabilizingRiccatiFixedPoint m.1 P.Q P.γ (P.S₀ m)) :
    let z₀ : ιM × ιX → ℝ := fun p ↦ xhat₀ (models p.1) p.2
    let P_red := adaptivePrincipalProblem (fun i ↦ (models i).1) P.Q P.R P.γ
      (fun i ↦ P.S₀ (models i)) P.hQ P.hR P.hγ
      (fun i ↦ hReg (models i)) (fun i ↦ (hSFP (models i)).1.2.1)
    P_red.Ahat.IsSchurStable ∧
      (∀ μhat : CausalPolicy (ιM × ιX) ιU ιY,
        principalWorstCost P_red μhat z₀ =
          outputFeedbackWorstCost P xhat₀ (reduceCausalPolicy P_red z₀ μhat)) ∧
      outputFeedbackValue P xhat₀ = principalValue P_red z₀ := by
  intro z₀ P_red
  refine ⟨?_, fun μhat ↦ ?_, ?_⟩
  · change (adaptiveAhat (fun i ↦ (models i).1) P.Q P.γ (fun i ↦ P.S₀ (models i))).IsSchurStable
    exact isSchurStable_adaptiveAhat (fun i ↦ hSFP (models i))
  · exact adaptive_principalWorstCost_eq P xhat₀ models hsurj hReg (fun m ↦ (hSFP m).1) μhat
  · exact adaptive_outputFeedbackValue_eq P xhat₀ models hsurj hReg (fun m ↦ (hSFP m).1)

end AdaptiveReduction

end Papers.arxiv_2409_04115
