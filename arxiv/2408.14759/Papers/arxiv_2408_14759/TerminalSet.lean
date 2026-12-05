module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, "Model Predictive Control for
   T-S Fuzzy Markovian Jump Systems Using Dynamic Prediction Optimization", arXiv:2408.14759
   (v1), https://arxiv.org/abs/2408.14759. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2408_14759.Model

/-!
# Terminal Cost Decrease Condition (Sections 3.1–3.2)

This module formalizes Sections 3.1–3.2 of the paper: the perturbation-free mode-dependent
state-feedback control law in the terminal constraint set $\Sigma_{x, \imath}$, the terminal
Lyapunov function $V_{s+\ell|s}(x) = x^T P_{\imath\theta} x$ and its expected one-step difference,
the slack-variable matrix bound, and Lemma 1 (terminal cost decrease LMI condition, both the
repaired congruence-consistent form and the literal printed form together with a counterexample).
Section 3.3 (stochastic terminal trajectory, Lemma 2, and **OP2**) is formalized in
`TerminalConstraints.lean`.

## Main declarations

* `terminalLyapunov`: Mode- and fuzzy-dependent terminal Lyapunov function
  $V_{s+\ell|s}(x) = x^T P_{\imath\theta} x$.
* `expectedTerminalLyapunovDiff`, `terminalDiffMatrix`,
  `expectedTerminalLyapunovDiff_eq_quadNormSq`: Expected one-step Lyapunov difference
  $\mathbb{E}\{\Delta V_{s+\ell|s}\}$ along the closed-loop terminal dynamics and its quadratic-form
  representation.
* `SatisfiesTerminalCostCondition`, `satisfiesTerminalCostCondition_of_posSemidef`,
  `satisfiesTerminalCostCondition_of_posDef`: Terminal cost decrease inequality
  $\mathbb{E}\{\Delta V_{s+\ell|s}\} \le -(\|x_{s+\ell|s}\|_S^2 + \|u^*_{s+\ell|s}\|_R^2)$
  and its sufficient matrix definiteness condition.
* `posSemidef_sub_inv_transpose_mul_self`, `posSemidef_sub_matrixG`,
  `posSemidef_inv_sub_congruence_matrixG`: Slack-variable quadratic inequality
  $G_{\imath, \upsilon}^T + G_{\imath, \upsilon} - W_{\imath, \hbar} \le
  G_{\imath, \upsilon}^T W_{\imath, \hbar}^{-1} G_{\imath, \upsilon}$ and its congruent form
  $(G_{\imath, \upsilon}^{-1})^T \mathbb{G}_{\imath, \hbar\upsilon} G_{\imath, \upsilon}^{-1} \le
  W_{\imath, \hbar}^{-1}$.
* `TerminalLMITailIdx`, `terminalLMIDiagBlock`, `lemma1RepairedBottomLeft`,
  `lemma1LiteralBottomLeft`, `lemma1TransformedBottomLeft`, `lemma1RepairedLMI`,
  `lemma1LiteralLMI`, `matrixZ`: Block LMI carriers for Lemma 1.
* `matrixZ_neg_posDef_of_lemma1RepairedLMI`, `lemma1_terminal_cost_condition`,
  `lemma1_terminal_cost_condition_of_G_eq_one`, `lemma1_literal_lmi_counterexample`:
  Proof of Lemma 1, equivalence under $G_{\imath, \upsilon} = I$, and $1 \times 1$ counterexample to
  the literal printed block $S$ when $G_{\imath, \upsilon} \ne I$.

## Source correspondence

* Section 3.1 & 3.2, equations (12)–(25) (`\label{eq:3-1}`–`\label{eq:3-18}`) and Lemma 1:
  `terminalLyapunov`, `expectedTerminalLyapunovDiff`, `terminalDiffMatrix`,
  `expectedTerminalLyapunovDiff_eq_quadNormSq`, `SatisfiesTerminalCostCondition`,
  `posSemidef_sub_matrixG`, `posSemidef_inv_sub_congruence_matrixG`, `lemma1RepairedLMI`,
  `lemma1LiteralLMI`, `matrixZ`, `lemma1_terminal_cost_condition`.

## Formalization notes

* In Lemma 1, equation (17), the $(N+2, 1)$ block entry is printed as $S$, while
  the proof step pre- and post-multiplying equation (17) by
  $\mathrm{diag}\{G_{\imath, \upsilon}^{-T}, I_{n_x}, \dots, I_{n_x}, I_{n_x}, I_{n_u}\}$ and its
  transpose to obtain $\mathbb{Z}_{\imath, \hbar\upsilon\lambda} < 0$ in equation (21) requires
  the $(N+2, 1)$ block of equation (17) to be
  $S G_{\imath, \upsilon}$ so that $(S G_{\imath, \upsilon}) G_{\imath, \upsilon}^{-1} = S$.
  Both `lemma1RepairedLMI` (with $S G_{\imath, \upsilon}$) and `lemma1LiteralLMI` (with $S$) are
  formalized, together with `lemma1_literal_lmi_counterexample` showing that the literal matrix
  inequality does not imply equation (16) when $G_{\imath, \upsilon} = 2 I$.
-/

@[expose] public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators

/-! ### 1. Terminal Lyapunov Function and Expected One-Step Difference -/

/-- Terminal Lyapunov-like function $V_{s+\ell|s}(x) = x^T P_{\imath\theta} x$ in Markov mode
$\imath$ under fuzzy membership weights $\theta$. -/
def terminalLyapunov {N t n_x : ℕ} (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (i : Fin N) (θ : Fin t → ℝ) (x : Fin n_x → ℝ) : ℝ :=
  quadNormSq (blendedP P i θ) x

theorem terminalLyapunov_def {N t n_x : ℕ} (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (i : Fin N) (θ : Fin t → ℝ) (x : Fin n_x → ℝ) :
    terminalLyapunov P i θ x = quadNormSq (blendedP P i θ) x :=
  rfl

@[simp]
theorem terminalLyapunov_zero {N t n_x : ℕ} (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (i : Fin N) (θ : Fin t → ℝ) :
    terminalLyapunov P i θ 0 = 0 :=
  quadNormSq_zero _

theorem terminalLyapunov_nonneg {N t n_x : ℕ}
    {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {i : Fin N} {θ : Fin t → ℝ} (hθ : IsMembershipWeight θ)
    (hP : ∀ ħ : Fin t, (P i ħ).PosSemidef) (x : Fin n_x → ℝ) :
    0 ≤ terminalLyapunov P i θ x :=
  quadNormSq_nonneg (blendedP_posSemidef hθ hP) x

theorem terminalLyapunov_pos {N t n_x : ℕ}
    {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {i : Fin N} {θ : Fin t → ℝ} (hθ : IsMembershipWeight θ)
    (hP : ∀ ħ : Fin t, (P i ħ).PosDef) {x : Fin n_x → ℝ} (hx : x ≠ 0) :
    0 < terminalLyapunov P i θ x :=
  quadNormSq_pos (blendedP_posDef hθ hP) hx

/-- Membership in the terminal constraint set $\Sigma_{x, \imath}$ is equivalent to the bound
$V_{s+\ell|s}(x) \le \sigma$. -/
theorem mem_terminalConstraintSet_iff_terminalLyapunov_le {N t n_x : ℕ}
    {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {σ : ℝ} {i : Fin N} {θ : Fin t → ℝ} {x : Fin n_x → ℝ} :
    x ∈ terminalConstraintSet P σ i θ ↔ terminalLyapunov P i θ x ≤ σ :=
  Iff.rfl

/-- Expected one-step difference $\mathbb{E}\{\Delta V_{s+\ell|s}\}$ of the terminal Lyapunov
function along the closed-loop system under the perturbation-free terminal control law
$u^*_{s+\ell|s} = K_{\imath\vartheta} x_{s+\ell|s}$. -/
def expectedTerminalLyapunovDiff {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (θ θ_next : Fin t → ℝ) (ϑ : Fin v → ℝ) (x : Fin n_x → ℝ) : ℝ :=
  (∑ j : Fin N,
    sys.P i j *
      terminalLyapunov P j θ_next (sys.stepState i θ x (terminalControlInput K i ϑ x))) -
    terminalLyapunov P i θ x

theorem expectedTerminalLyapunovDiff_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (θ θ_next : Fin t → ℝ) (ϑ : Fin v → ℝ) (x : Fin n_x → ℝ) :
    expectedTerminalLyapunovDiff sys P K i θ θ_next ϑ x =
      (∑ j : Fin N,
        sys.P i j *
          terminalLyapunov P j θ_next (sys.stepState i θ x (terminalControlInput K i ϑ x))) -
        terminalLyapunov P i θ x :=
  rfl

/-- Quadratic form matrix governing the expected one-step Lyapunov difference:
$\sum_{\jmath=1}^N p_{\imath\jmath} \tilde{A}_{\imath\theta\vartheta}^T P_{\jmath\theta_+}
\tilde{A}_{\imath\theta\vartheta} - P_{\imath\theta}$. -/
def terminalDiffMatrix {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (θ θ_next : Fin t → ℝ) (ϑ : Fin v → ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  (∑ j : Fin N,
    sys.P i j • ((sys.blendedTildeA K i θ ϑ)ᵀ * blendedP P j θ_next * sys.blendedTildeA K i θ ϑ)) -
    blendedP P i θ

theorem terminalDiffMatrix_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (θ θ_next : Fin t → ℝ) (ϑ : Fin v → ℝ) :
    terminalDiffMatrix sys P K i θ θ_next ϑ =
      (∑ j : Fin N,
        sys.P i j •
          ((sys.blendedTildeA K i θ ϑ)ᵀ * blendedP P j θ_next * sys.blendedTildeA K i θ ϑ)) -
        blendedP P i θ :=
  rfl

/-- The expected one-step terminal Lyapunov difference equals the quadratic form of
`terminalDiffMatrix` at $x_{s+\ell|s}$:
$\mathbb{E}\{\Delta V_{s+\ell|s}\} = x_{s+\ell|s}^T
\left\{\sum_{\jmath=1}^N p_{\imath\jmath}
[\tilde{A}_{\imath\theta\vartheta}^T P_{\jmath\theta_+} \tilde{A}_{\imath\theta\vartheta}] -
P_{\imath\theta}\right\} x_{s+\ell|s}$. -/
theorem expectedTerminalLyapunovDiff_eq_quadNormSq {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (θ θ_next : Fin t → ℝ) {ϑ : Fin v → ℝ}
    (hϑ : IsMembershipWeight ϑ) (x : Fin n_x → ℝ) :
    expectedTerminalLyapunovDiff sys P K i θ θ_next ϑ x =
      quadNormSq (terminalDiffMatrix sys P K i θ θ_next ϑ) x := by
  simp only [expectedTerminalLyapunovDiff, terminalDiffMatrix, terminalLyapunov,
    sys.stepState_terminalControlInput K i hϑ, quadNormSq_sub_matrix, quadNormSq_sum_matrix,
    quadNormSq_smul_matrix, quadNormSq_mulVec]

/-- Terminal cost decrease condition in the terminal constraint set:
$\mathbb{E}\{\Delta V_{s+\ell|s}\} \le -(\|x_{s+\ell|s}\|_S^2 + \|u^*_{s+\ell|s}\|_R^2)$
for all $x_{s+\ell|s} \in \mathbb{R}^{n_x}$. -/
def SatisfiesTerminalCostCondition {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (θ θ_next : Fin t → ℝ) (ϑ : Fin v → ℝ) : Prop :=
  ∀ x : Fin n_x → ℝ,
    expectedTerminalLyapunovDiff sys P K i θ θ_next ϑ x ≤
      -stageCost S R x (terminalControlInput K i ϑ x)

@[simp, grind =]
theorem satisfiesTerminalCostCondition_iff {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {S : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {i : Fin N} {θ θ_next : Fin t → ℝ} {ϑ : Fin v → ℝ} :
    SatisfiesTerminalCostCondition sys P K S R i θ θ_next ϑ ↔
      ∀ x : Fin n_x → ℝ,
        expectedTerminalLyapunovDiff sys P K i θ θ_next ϑ x ≤
          -stageCost S R x (terminalControlInput K i ϑ x) :=
  Iff.rfl

/-- Negative semidefiniteness of
$-P_{\imath\theta} + \sum_{\jmath=1}^N p_{\imath\jmath}
\tilde{A}_{\imath\theta\vartheta}^T P_{\jmath\theta_+} \tilde{A}_{\imath\theta\vartheta} +
S + K_{\imath\vartheta}^T R K_{\imath\vartheta}$ implies the terminal cost decrease condition. -/
theorem satisfiesTerminalCostCondition_of_posSemidef {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {S : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {i : Fin N} {θ θ_next : Fin t → ℝ} {ϑ : Fin v → ℝ} (hϑ : IsMembershipWeight ϑ)
    (h_mat :
      (-(terminalDiffMatrix sys P K i θ θ_next ϑ + S +
        (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ))).PosSemidef) :
    SatisfiesTerminalCostCondition sys P K S R i θ θ_next ϑ := by
  intro x
  have h_nonneg := quadNormSq_nonneg h_mat x
  have h_id :
      quadNormSq
        (-(terminalDiffMatrix sys P K i θ θ_next ϑ + S +
          (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ))) x =
      -(expectedTerminalLyapunovDiff sys P K i θ θ_next ϑ x +
        stageCost S R x (terminalControlInput K i ϑ x)) := by
    rw [expectedTerminalLyapunovDiff_eq_quadNormSq sys P K i θ θ_next hϑ x,
      stageCost_def, terminalControlInput_def, quadNormSq_mulVec]
    rw [← neg_one_smul ℝ (terminalDiffMatrix sys P K i θ θ_next ϑ + S +
      (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ)),
      quadNormSq_smul_matrix, quadNormSq_add_matrix, quadNormSq_add_matrix]
    ring
  linarith

/-- Negative definiteness of
$-P_{\imath\theta} + \sum_{\jmath=1}^N p_{\imath\jmath}
\tilde{A}_{\imath\theta\vartheta}^T P_{\jmath\theta_+} \tilde{A}_{\imath\theta\vartheta} +
S + K_{\imath\vartheta}^T R K_{\imath\vartheta}$ implies the terminal cost decrease condition. -/
theorem satisfiesTerminalCostCondition_of_posDef {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {S : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {i : Fin N} {θ θ_next : Fin t → ℝ} {ϑ : Fin v → ℝ} (hϑ : IsMembershipWeight ϑ)
    (h_mat :
      (-(terminalDiffMatrix sys P K i θ θ_next ϑ + S +
        (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ))).PosDef) :
    SatisfiesTerminalCostCondition sys P K S R i θ θ_next ϑ :=
  satisfiesTerminalCostCondition_of_posSemidef hϑ h_mat.posSemidef

/-! ### 2. Slack-Variable Matrix Bounds -/

/-- For any positive definite matrix $W > 0$ and any square matrix $G$, the quadratic product
$(G - W^{-1})^T W (G - W^{-1})$ is positive semidefinite. -/
theorem posSemidef_sub_inv_transpose_mul_self {n_x : ℕ}
    {W : Matrix (Fin n_x) (Fin n_x) ℝ} (hW : W.PosDef) (G : Matrix (Fin n_x) (Fin n_x) ℝ) :
    ((G - W⁻¹)ᵀ * W * (G - W⁻¹)).PosSemidef := by
  simpa using hW.posSemidef.conjTranspose_mul_mul_same (G - W⁻¹)

/-- Algebraic expansion $(G - W)^T W^{-1} (G - W) = G^T W^{-1} G - (G^T + G - W)$ for any
positive definite matrix $W > 0$. -/
theorem sub_transpose_mul_inv_mul_sub_eq_sub_matrixG {n_x : ℕ}
    {W : Matrix (Fin n_x) (Fin n_x) ℝ} (hW : W.PosDef) (G : Matrix (Fin n_x) (Fin n_x) ℝ) :
    (G - W)ᵀ * W⁻¹ * (G - W) = Gᵀ * W⁻¹ * G - matrixG G W := by
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hW.isUnit
  have hW_symm : Wᵀ = W := by simpa using hW.isHermitian.eq
  have h_inv_W : W⁻¹ * W = 1 := nonsing_inv_mul W hW_det
  have h_W_inv : W * W⁻¹ = 1 := mul_nonsing_inv W hW_det
  calc
    (G - W)ᵀ * W⁻¹ * (G - W)
      = (Gᵀ - W) * W⁻¹ * (G - W) := by rw [transpose_sub, hW_symm]
    _ = (Gᵀ * W⁻¹ - W * W⁻¹) * (G - W) := by rw [sub_mul]
    _ = (Gᵀ * W⁻¹ - 1) * (G - W) := by rw [h_W_inv]
    _ = Gᵀ * W⁻¹ * G - 1 * G - Gᵀ * W⁻¹ * W + 1 * W := by
          rw [mul_sub, sub_mul, sub_mul]; abel
    _ = Gᵀ * W⁻¹ * G - G - Gᵀ + W := by
          rw [one_mul, one_mul, Matrix.mul_assoc Gᵀ W⁻¹ W, h_inv_W, mul_one]
    _ = Gᵀ * W⁻¹ * G - matrixG G W := by
          simp only [matrixG_def]; abel

/-- Slack-variable inequality $G^T + G - W \le G^T W^{-1} G$, stated as positive semidefiniteness
of $G^T W^{-1} G - \mathbb{G}$. -/
theorem posSemidef_sub_matrixG {n_x : ℕ}
    {W : Matrix (Fin n_x) (Fin n_x) ℝ} (hW : W.PosDef) (G : Matrix (Fin n_x) (Fin n_x) ℝ) :
    (Gᵀ * W⁻¹ * G - matrixG G W).PosSemidef := by
  rw [← sub_transpose_mul_inv_mul_sub_eq_sub_matrixG hW G]
  simpa using hW.inv.posSemidef.conjTranspose_mul_mul_same (G - W)

/-- Congruent form of the slack-variable inequality: when $G$ is invertible and $W > 0$,
$W^{-1} - (G^{-1})^T \mathbb{G} G^{-1}$ is positive semidefinite. -/
theorem posSemidef_inv_sub_congruence_matrixG {n_x : ℕ}
    {W : Matrix (Fin n_x) (Fin n_x) ℝ} (hW : W.PosDef)
    {G : Matrix (Fin n_x) (Fin n_x) ℝ} (hG : IsUnit G.det) :
    (W⁻¹ - (G⁻¹)ᵀ * matrixG G W * G⁻¹).PosSemidef := by
  have h_base := (posSemidef_sub_matrixG hW G).conjTranspose_mul_mul_same G⁻¹
  have hG_inv_G : G * G⁻¹ = 1 := mul_nonsing_inv G hG
  have h_id : (G⁻¹)ᴴ * (Gᵀ * W⁻¹ * G - matrixG G W) * G⁻¹ =
      W⁻¹ - (G⁻¹)ᵀ * matrixG G W * G⁻¹ := by
    change (G⁻¹)ᵀ * (Gᵀ * W⁻¹ * G - matrixG G W) * G⁻¹ =
      W⁻¹ - (G⁻¹)ᵀ * matrixG G W * G⁻¹
    rw [mul_sub, sub_mul]
    congr 1
    have h_tr : (G⁻¹)ᵀ * Gᵀ = 1 := by rw [← transpose_mul, hG_inv_G, transpose_one]
    calc
      (G⁻¹)ᵀ * (Gᵀ * W⁻¹ * G) * G⁻¹
        = ((G⁻¹)ᵀ * Gᵀ) * W⁻¹ * (G * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = W⁻¹ := by rw [h_tr, hG_inv_G, one_mul, mul_one]
  rwa [h_id] at h_base

/-! ### 3. Block Quadratic Form Helpers and Lemma 1 -/

private theorem posDef_smul_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  rw [posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by rw [IsHermitian, conjTranspose_smul, star_trivial, hM.1.eq], fun x hx => ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (hM.2 hx)

private theorem posDef_one_real {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one, fun x hx => ?_⟩
  rw [one_mulVec]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))

private theorem sum_matrix_mulVec {ι m n : Type*} [Fintype ι] [Fintype n]
    (M : ι → Matrix m n ℝ) (x : n → ℝ) :
    (∑ i : ι, M i) *ᵥ x = ∑ i : ι, M i *ᵥ x := by
  simpa using sum_smul_matrix_mulVec (fun _ : ι => (1 : ℝ)) M x

/-- Quadratic form expansion of a negated $2 \times 2$ symmetric block matrix
$-\begin{bmatrix} -A & B^T \\ B & -D \end{bmatrix}$ evaluated at `Sum.elim x y`. -/
theorem dotProduct_neg_fromBlocks_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix n m ℝ) (D : Matrix n n ℝ) (x : m → ℝ) (y : n → ℝ) :
    Sum.elim x y ⬝ᵥ ((-Matrix.fromBlocks (-A) Bᵀ B (-D)) *ᵥ Sum.elim x y) =
      x ⬝ᵥ (A *ᵥ x) - 2 * (y ⬝ᵥ (B *ᵥ x)) + y ⬝ᵥ (D *ᵥ y) := by
  have h_neg : -Matrix.fromBlocks (-A) Bᵀ B (-D) = Matrix.fromBlocks A (-Bᵀ) (-B) D := by
    ext (i | i) (j | j) <;> simp
  have h_cross : x ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [h_neg, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_add,
    dotProduct_neg, h_cross]
  ring

/-- Tail index type $( \mathcal{I}_N \times \mathcal{I}_{n_x} ) \oplus \mathcal{I}_{n_x} \oplus
\mathcal{I}_{n_u}$ for the bottom-right diagonal blocks of the terminal LMI in Lemma 1. -/
abbrev TerminalLMITailIdx (N n_x n_u : ℕ) : Type :=
  (Fin N × Fin n_x) ⊕ Fin n_x ⊕ Fin n_u

/-- Mode-indexed block-diagonal matrix $\mathrm{diag}(W_{1, \lambda}, \dots, W_{N, \lambda})$ on
$\mathcal{I}_N \times \mathcal{I}_{n_x}$. -/
def modeDiagBlock {N t n_x : ℕ}
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ) (lam : Fin t) :
    Matrix (Fin N × Fin n_x) (Fin N × Fin n_x) ℝ :=
  fun (j₁, r) (j₂, c) => if j₁ = j₂ then W j₁ lam r c else 0

theorem modeDiagBlock_apply {N t n_x : ℕ}
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ) (lam : Fin t)
    (p q : Fin N × Fin n_x) :
    modeDiagBlock W lam p q = if p.1 = q.1 then W p.1 lam p.2 q.2 else 0 :=
  rfl

/-- Bottom-right block-diagonal matrix
$\mathrm{diag}(W_{1, \lambda}, \dots, W_{N, \lambda}, \sigma S, \sigma R)$ in Lemma 1. -/
def terminalLMIDiagBlock {N t n_x n_u : ℕ}
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (σ : ℝ) (lam : Fin t) :
    Matrix (TerminalLMITailIdx N n_x n_u) (TerminalLMITailIdx N n_x n_u) ℝ :=
  Matrix.fromBlocks (modeDiagBlock W lam) 0 0 (Matrix.fromBlocks (σ • S) 0 0 (σ • R))

theorem terminalLMIDiagBlock_def {N t n_x n_u : ℕ}
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (σ : ℝ) (lam : Fin t) :
    terminalLMIDiagBlock W S R σ lam =
      Matrix.fromBlocks (modeDiagBlock W lam) 0 0 (Matrix.fromBlocks (σ • S) 0 0 (σ • R)) :=
  rfl

/-- Quadratic form expansion of `terminalLMIDiagBlock` on a split tail vector
`Sum.elim y₁ (Sum.elim y₂ y₃)`. -/
theorem dotProduct_terminalLMIDiagBlock_mulVec {N t n_x n_u : ℕ}
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (σ : ℝ) (lam : Fin t)
    (y₁ : Fin N × Fin n_x → ℝ) (y₂ : Fin n_x → ℝ) (y₃ : Fin n_u → ℝ) :
    Sum.elim y₁ (Sum.elim y₂ y₃) ⬝ᵥ
        (terminalLMIDiagBlock W S R σ lam *ᵥ Sum.elim y₁ (Sum.elim y₂ y₃)) =
      (∑ j : Fin N, (fun r => y₁ (j, r)) ⬝ᵥ (W j lam *ᵥ fun r => y₁ (j, r))) +
        σ * (y₂ ⬝ᵥ (S *ᵥ y₂)) + σ * (y₃ ⬝ᵥ (R *ᵥ y₃)) := by
  rw [terminalLMIDiagBlock, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add]
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← add_assoc]
  congr 2
  simp only [modeDiagBlock, dotProduct, mulVec, Fintype.sum_prod_type]
  congr 1; ext j₁
  congr 1; ext r
  congr 1
  rw [Finset.sum_eq_single j₁]
  · simp
  · intro j₂ _ hj₂
    have hne : j₁ ≠ j₂ := Ne.symm hj₂
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ j₁)).elim

/-- Repaired bottom-left column block of the Lemma 1 LMI with rows
$\sqrt{p_{\imath\jmath}} \Pi_{\imath, \hbar\upsilon}$, $S G_{\imath, \upsilon}$, and
$R \tilde{K}_{\imath, \upsilon}$. -/
noncomputable def lemma1RepairedBottomLeft {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) :
    Matrix (TerminalLMITailIdx N n_x n_u) (Fin n_x) ℝ
  | Sum.inl (j, r), c => (Real.sqrt (sys.P i j) • sys.matrixPi G K_tilde i ħ υ) r c
  | Sum.inr (Sum.inl r), c => (S * G i υ) r c
  | Sum.inr (Sum.inr e), c => (R * K_tilde i υ) e c

theorem lemma1RepairedBottomLeft_apply_inl {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (j : Fin N) (r c : Fin n_x) :
    lemma1RepairedBottomLeft sys G K_tilde S R i ħ υ (Sum.inl (j, r)) c =
      (Real.sqrt (sys.P i j) • sys.matrixPi G K_tilde i ħ υ) r c :=
  rfl

theorem lemma1RepairedBottomLeft_apply_inr_inl {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (r c : Fin n_x) :
    lemma1RepairedBottomLeft sys G K_tilde S R i ħ υ (Sum.inr (Sum.inl r)) c =
      (S * G i υ) r c :=
  rfl

theorem lemma1RepairedBottomLeft_apply_inr_inr {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (e : Fin n_u) (c : Fin n_x) :
    lemma1RepairedBottomLeft sys G K_tilde S R i ħ υ (Sum.inr (Sum.inr e)) c =
      (R * K_tilde i υ) e c :=
  rfl

/-- Literal printed bottom-left column block of the Lemma 1 LMI with rows
$\sqrt{p_{\imath\jmath}} \Pi_{\imath, \hbar\upsilon}$, $S$, and
$R \tilde{K}_{\imath, \upsilon}$. -/
noncomputable def lemma1LiteralBottomLeft {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) :
    Matrix (TerminalLMITailIdx N n_x n_u) (Fin n_x) ℝ
  | Sum.inl (j, r), c => (Real.sqrt (sys.P i j) • sys.matrixPi G K_tilde i ħ υ) r c
  | Sum.inr (Sum.inl r), c => S r c
  | Sum.inr (Sum.inr e), c => (R * K_tilde i υ) e c

/-- Congruence-transformed bottom-left column block of $\mathbb{Z}_{\imath, \hbar\upsilon\lambda}$
with rows $\sqrt{p_{\imath\jmath}} \tilde{\Pi}_{\imath, \hbar\upsilon}$, $S$, and
$R K_{\imath, \upsilon}$. -/
noncomputable def lemma1TransformedBottomLeft {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) :
    Matrix (TerminalLMITailIdx N n_x n_u) (Fin n_x) ℝ
  | Sum.inl (j, r), c => (Real.sqrt (sys.P i j) • sys.tildePi K i ħ υ) r c
  | Sum.inr (Sum.inl r), c => S r c
  | Sum.inr (Sum.inr e), c => (R * K i υ) e c

/-- Post-multiplying `lemma1RepairedBottomLeft` by $G_{\imath, \upsilon}^{-1}$ yields
`lemma1TransformedBottomLeft` with recovered gain
$K_{\imath, \upsilon} = \tilde{K}_{\imath, \upsilon} G_{\imath, \upsilon}^{-1}$. -/
theorem lemma1RepairedBottomLeft_mul_inv {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (hG : IsUnit (G i υ).det) :
    lemma1RepairedBottomLeft sys G K_tilde S R i ħ υ * (G i υ)⁻¹ =
      lemma1TransformedBottomLeft sys (recoveredGain K_tilde G) S R i ħ υ := by
  ext idx c
  rcases idx with ⟨j, r⟩ | (r | e)
  · change ((Real.sqrt (sys.P i j) • sys.matrixPi G K_tilde i ħ υ) * (G i υ)⁻¹) r c = _
    rw [smul_mul, sys.matrixPi_mul_inv_eq_tildePi G K_tilde i ħ υ hG]
    rfl
  · change ((S * G i υ) * (G i υ)⁻¹) r c = S r c
    rw [Matrix.mul_assoc, mul_nonsing_inv (G i υ) hG, mul_one]
  · change ((R * K_tilde i υ) * (G i υ)⁻¹) e c = _
    rw [Matrix.mul_assoc]
    rfl

/-- Action of `lemma1TransformedBottomLeft` on a state vector $x \in \mathbb{R}^{n_x}$ split across
the three tail components. -/
theorem lemma1TransformedBottomLeft_mulVec {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (x : Fin n_x → ℝ) :
    lemma1TransformedBottomLeft sys K S R i ħ υ *ᵥ x =
      Sum.elim
        (fun (j, r) => Real.sqrt (sys.P i j) * (sys.tildePi K i ħ υ *ᵥ x) r)
        (Sum.elim (S *ᵥ x) ((R * K i υ) *ᵥ x)) := by
  ext idx
  rcases idx with ⟨j, r⟩ | (r | e)
  · change ((Real.sqrt (sys.P i j) • sys.tildePi K i ħ υ) *ᵥ x) r = _
    simp [smul_mulVec]
  · rfl
  · rfl

/-- Action of `lemma1LiteralBottomLeft` on a state vector $x \in \mathbb{R}^{n_x}$ split across
the three tail components. -/
theorem lemma1LiteralBottomLeft_mulVec {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (x : Fin n_x → ℝ) :
    lemma1LiteralBottomLeft sys G K_tilde S R i ħ υ *ᵥ x =
      Sum.elim
        (fun (j, r) => Real.sqrt (sys.P i j) * (sys.matrixPi G K_tilde i ħ υ *ᵥ x) r)
        (Sum.elim (S *ᵥ x) ((R * K_tilde i υ) *ᵥ x)) := by
  ext idx
  rcases idx with ⟨j, r⟩ | (r | e)
  · change ((Real.sqrt (sys.P i j) • sys.matrixPi G K_tilde i ħ υ) *ᵥ x) r = _
    simp [smul_mulVec]
  · rfl
  · rfl

/-- Repaired block LMI matrix of Lemma 1 (with $S G_{\imath, \upsilon}$ in the $(N+2, 1)$ block). -/
noncomputable def lemma1RepairedLMI {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ) (σ : ℝ)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (lam : Fin t) :
    Matrix (Fin n_x ⊕ TerminalLMITailIdx N n_x n_u)
      (Fin n_x ⊕ TerminalLMITailIdx N n_x n_u) ℝ :=
  let B := lemma1RepairedBottomLeft sys G K_tilde S R i ħ υ
  Matrix.fromBlocks (-matrixG (G i υ) (W i ħ)) Bᵀ B (-terminalLMIDiagBlock W S R σ lam)

theorem lemma1RepairedLMI_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ) (σ : ℝ)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (lam : Fin t) :
    lemma1RepairedLMI sys W S R σ G K_tilde i ħ υ lam =
      let B := lemma1RepairedBottomLeft sys G K_tilde S R i ħ υ
      Matrix.fromBlocks (-matrixG (G i υ) (W i ħ)) Bᵀ B (-terminalLMIDiagBlock W S R σ lam) :=
  rfl

/-- Literal printed block LMI matrix of Lemma 1 (with $S$ in the $(N+2, 1)$ block). -/
noncomputable def lemma1LiteralLMI {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ) (σ : ℝ)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (lam : Fin t) :
    Matrix (Fin n_x ⊕ TerminalLMITailIdx N n_x n_u)
      (Fin n_x ⊕ TerminalLMITailIdx N n_x n_u) ℝ :=
  let B := lemma1LiteralBottomLeft sys G K_tilde S R i ħ υ
  Matrix.fromBlocks (-matrixG (G i υ) (W i ħ)) Bᵀ B (-terminalLMIDiagBlock W S R σ lam)

/-- Transformed block LMI matrix $\mathbb{Z}_{\imath, \hbar\upsilon\lambda}$ in the proof of
Lemma 1. -/
noncomputable def matrixZ {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ) (σ : ℝ)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (lam : Fin t) :
    Matrix (Fin n_x ⊕ TerminalLMITailIdx N n_x n_u)
      (Fin n_x ⊕ TerminalLMITailIdx N n_x n_u) ℝ :=
  let B := lemma1TransformedBottomLeft sys K S R i ħ υ
  Matrix.fromBlocks (-(W i ħ)⁻¹) Bᵀ B (-terminalLMIDiagBlock W S R σ lam)

/-- When $G_{\imath, \upsilon} = I_{n_x}$, the literal and repaired Lemma 1 LMI matrices
coincide. -/
theorem lemma1LiteralLMI_eq_lemma1RepairedLMI_of_G_eq_one {N t v n_x n_u : ℕ}
    (sys : FMJS N t n_x n_u) (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ) (σ : ℝ)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) (lam : Fin t) (hG1 : G i υ = 1) :
    lemma1LiteralLMI sys W S R σ G K_tilde i ħ υ lam =
      lemma1RepairedLMI sys W S R σ G K_tilde i ħ υ lam := by
  have hB :
      lemma1LiteralBottomLeft sys G K_tilde S R i ħ υ =
        lemma1RepairedBottomLeft sys G K_tilde S R i ħ υ := by
    ext idx c
    rcases idx with ⟨j, r⟩ | (r | e)
    · rfl
    · change S r c = (S * G i υ) r c
      rw [hG1, mul_one]
    · rfl
  simp only [lemma1LiteralLMI, lemma1RepairedLMI, hB]

/-- Congruence step in the proof of Lemma 1: if `(-lemma1RepairedLMI ...).PosDef` holds, then
`(-matrixZ ...).PosDef` holds with $K_{\imath, \upsilon} =
\tilde{K}_{\imath, \upsilon} G_{\imath, \upsilon}^{-1}$. -/
theorem matrixZ_neg_posDef_of_lemma1RepairedLMI {N t v n_x n_u : ℕ}
    (sys : FMJS N t n_x n_u) {W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {S : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ} {σ : ℝ}
    {G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {i : Fin N} {ħ : Fin t} {υ : Fin v} {lam : Fin t}
    (hW : (W i ħ).PosDef) (hG : IsUnit (G i υ).det)
    (hLMI : (-lemma1RepairedLMI sys W S R σ G K_tilde i ħ υ lam).PosDef) :
    (-matrixZ sys W S R σ (recoveredGain K_tilde G) i ħ υ lam).PosDef := by
  have h_herm : (-matrixZ sys W S R σ (recoveredGain K_tilde G) i ħ υ lam).IsHermitian := by
    have hLMI_herm := hLMI.isHermitian
    rw [isHermitian_neg_iff] at hLMI_herm ⊢
    rw [lemma1RepairedLMI, isHermitian_fromBlocks_iff] at hLMI_herm
    rw [matrixZ, isHermitian_fromBlocks_iff]
    refine ⟨hW.inv.isHermitian.neg, ?_, ?_, hLMI_herm.2.2.2⟩
    · simp [conjTranspose_eq_transpose_of_trivial]
    · simp [conjTranspose_eq_transpose_of_trivial]
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun z hz => ?_⟩
  let x : Fin n_x → ℝ := z ∘ Sum.inl
  let y : TerminalLMITailIdx N n_x n_u → ℝ := z ∘ Sum.inr
  have hz_eq : Sum.elim x y = z := Sum.elim_comp_inl_inr z
  let x' : Fin n_x → ℝ := (G i υ)⁻¹ *ᵥ x
  let z' : Fin n_x ⊕ TerminalLMITailIdx N n_x n_u → ℝ := Sum.elim x' y
  have hz' : z' ≠ 0 := by
    intro h0
    apply hz
    rw [← hz_eq]
    ext (r | idx)
    · have hx' : x' = 0 := by ext k; exact congr_fun h0 (Sum.inl k)
      have hx0 : x = G i υ *ᵥ x' := by simp [x', mulVec_mulVec, mul_nonsing_inv (G i υ) hG]
      rw [hx', mulVec_zero] at hx0
      exact congr_fun hx0 r
    · exact congr_fun h0 (Sum.inr idx)
  have h_pos' : 0 < z' ⬝ᵥ ((-lemma1RepairedLMI sys W S R σ G K_tilde i ħ υ lam) *ᵥ z') := by
    simpa using (posDef_iff_dotProduct_mulVec.mp hLMI).2 hz'
  change 0 < z ⬝ᵥ ((-matrixZ sys W S R σ (recoveredGain K_tilde G) i ħ υ lam) *ᵥ z)
  rw [← hz_eq]
  simp only [z', matrixZ, lemma1RepairedLMI] at h_pos' ⊢
  rw [dotProduct_neg_fromBlocks_mulVec] at h_pos' ⊢
  have hB_mulVec :
      lemma1RepairedBottomLeft sys G K_tilde S R i ħ υ *ᵥ x' =
        lemma1TransformedBottomLeft sys (recoveredGain K_tilde G) S R i ħ υ *ᵥ x := by
    change lemma1RepairedBottomLeft sys G K_tilde S R i ħ υ *ᵥ ((G i υ)⁻¹ *ᵥ x) = _
    rw [mulVec_mulVec, lemma1RepairedBottomLeft_mul_inv sys G K_tilde S R i ħ υ hG]
  rw [hB_mulVec] at h_pos'
  have h_slack := quadNormSq_nonneg (posSemidef_inv_sub_congruence_matrixG hW hG) x
  rw [quadNormSq_sub_matrix, ← quadNormSq_mulVec] at h_slack
  change 0 ≤ x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x) - x' ⬝ᵥ (matrixG (G i υ) (W i ħ) *ᵥ x') at h_slack
  linarith

/-- **Lemma 1**: If $S > 0$, $R > 0$, $\sigma > 0$, $W_{\imath, \hbar} > 0$,
$G_{\imath, \upsilon}$ is invertible, and `(-lemma1RepairedLMI ...).PosDef` holds for all
$\imath \in \mathcal{I}_N$, $\hbar, \lambda \in \mathcal{I}_t$, $\upsilon \in \mathcal{I}_v$, then
with $K_{\imath, \upsilon} = \tilde{K}_{\imath, \upsilon} G_{\imath, \upsilon}^{-1}$ and
$P_{\imath, \hbar} = \sigma W_{\imath, \hbar}^{-1}$, the closed-loop Lyapunov difference matrix
inequality and the terminal cost decrease condition hold for all modes $\imath$ and all fuzzy
membership weight distributions $\theta, \theta_+, \vartheta$. -/
theorem lemma1_terminal_cost_condition {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    {W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {S : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ} {σ : ℝ}
    {G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    (hS : S.PosDef) (hR : R.PosDef) (hσ : 0 < σ)
    (hW : ∀ i ħ, (W i ħ).PosDef) (hG : ∀ i υ, IsUnit (G i υ).det)
    (hLMI : ∀ i ħ υ lam, (-lemma1RepairedLMI sys W S R σ G K_tilde i ħ υ lam).PosDef)
    (i : Fin N) {θ θ_next : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hθ_next : IsMembershipWeight θ_next)
    (hϑ : IsMembershipWeight ϑ) :
    let K := recoveredGain K_tilde G
    let P_mat := fun j ħ => σ • (W j ħ)⁻¹
    (-(terminalDiffMatrix sys P_mat K i θ θ_next ϑ + S +
        (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ))).PosDef ∧
      SatisfiesTerminalCostCondition sys P_mat K S R i θ θ_next ϑ := by
  intro K P_mat
  suffices h_posDef :
      (-(terminalDiffMatrix sys P_mat K i θ θ_next ϑ + S +
          (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ))).PosDef by
    exact ⟨h_posDef, satisfiesTerminalCostCondition_of_posDef hϑ h_posDef⟩
  have hP_posDef : ∀ j ħ, (P_mat j ħ).PosDef :=
    fun j ħ => posDef_smul_real (hW j ħ).inv hσ
  have h_herm :
      (-(terminalDiffMatrix sys P_mat K i θ θ_next ϑ + S +
          (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ))).IsHermitian := by
    rw [isHermitian_neg_iff]
    refine IsHermitian.add (IsHermitian.add ?_ hS.isHermitian) ?_
    · unfold terminalDiffMatrix
      refine IsHermitian.sub ?_ (blendedP_posDef hθ (hP_posDef i)).isHermitian
      rw [IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_smul, star_trivial]
      have hPj := (blendedP_posDef hθ_next (hP_posDef j)).isHermitian
      exact congr_arg (sys.P i j • ·)
        (isHermitian_conjTranspose_mul_mul (sys.blendedTildeA K i θ ϑ) hPj).eq
    · exact isHermitian_conjTranspose_mul_mul (∑ υ : Fin v, ϑ υ • K i υ) hR.isHermitian
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun x hx => ?_⟩
  change 0 < quadNormSq
    (-(terminalDiffMatrix sys P_mat K i θ θ_next ϑ + S +
        (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ))) x
  let A_cl : Fin n_x → ℝ := sys.blendedTildeA K i θ ϑ *ᵥ x
  let u_cl : Fin n_u → ℝ := (∑ υ : Fin v, ϑ υ • K i υ) *ᵥ x
  have h_per_lam : ∀ lam : Fin t,
      0 < (∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) -
        (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
        σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) -
        σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)) := by
    intro lam
    let y₁ : Fin N × Fin n_x → ℝ :=
      fun (j, r) => Real.sqrt (sys.P i j) * ((W j lam)⁻¹ *ᵥ A_cl) r
    let y₂ : Fin n_x → ℝ := σ⁻¹ • x
    let y₃ : Fin n_u → ℝ := σ⁻¹ • u_cl
    let y : TerminalLMITailIdx N n_x n_u → ℝ := Sum.elim y₁ (Sum.elim y₂ y₃)
    let z : Fin n_x ⊕ TerminalLMITailIdx N n_x n_u → ℝ := Sum.elim x y
    have hz : z ≠ 0 := by
      intro h0; apply hx; ext r; exact congr_fun h0 (Sum.inl r)
    have hZ_pos : ∀ ħ υ,
        0 < z ⬝ᵥ ((-matrixZ sys W S R σ K i ħ υ lam) *ᵥ z) := by
      intro ħ υ
      have hZ := matrixZ_neg_posDef_of_lemma1RepairedLMI sys (hW i ħ) (hG i υ) (hLMI i ħ υ lam)
      simpa using (posDef_iff_dotProduct_mulVec.mp hZ).2 hz
    rcases hθ.exists_pos with ⟨ħ₀, hħ₀⟩
    rcases hϑ.exists_pos with ⟨υ₀, hυ₀⟩
    have h_sum_pos :
        0 < ∑ ħ : Fin t, ∑ υ : Fin v,
          (θ ħ * ϑ υ) * (z ⬝ᵥ ((-matrixZ sys W S R σ K i ħ υ lam) *ᵥ z)) := by
      have h_inner_nonneg : ∀ ħ : Fin t,
          0 ≤ ∑ υ : Fin v,
            (θ ħ * ϑ υ) * (z ⬝ᵥ ((-matrixZ sys W S R σ K i ħ υ lam) *ᵥ z)) :=
        fun ħ => Finset.sum_nonneg fun υ _ =>
          mul_nonneg (mul_nonneg (hθ.nonneg ħ) (hϑ.nonneg υ)) (le_of_lt (hZ_pos ħ υ))
      have h_term_pos :
          0 < (θ ħ₀ * ϑ υ₀) * (z ⬝ᵥ ((-matrixZ sys W S R σ K i ħ₀ υ₀ lam) *ᵥ z)) :=
        mul_pos (mul_pos hħ₀ hυ₀) (hZ_pos ħ₀ υ₀)
      have h_ħ₀_pos :
          0 < ∑ υ : Fin v,
            (θ ħ₀ * ϑ υ) * (z ⬝ᵥ ((-matrixZ sys W S R σ K i ħ₀ υ lam) *ᵥ z)) :=
        lt_of_lt_of_le h_term_pos
          (Finset.single_le_sum
            (fun υ _ => mul_nonneg (mul_nonneg (hθ.nonneg ħ₀) (hϑ.nonneg υ))
              (le_of_lt (hZ_pos ħ₀ υ)))
            (Finset.mem_univ υ₀))
      exact lt_of_lt_of_le h_ħ₀_pos
        (Finset.single_le_sum (fun ħ _ => h_inner_nonneg ħ) (Finset.mem_univ ħ₀))
    have hD_eval :
        y ⬝ᵥ (terminalLMIDiagBlock W S R σ lam *ᵥ y) =
          (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) +
            σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) + σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)) := by
      simp only [y]
      rw [dotProduct_terminalLMIDiagBlock_mulVec]
      congr 1
      · congr 1
        · congr 1; ext j
          have hWj_det : IsUnit (W j lam).det :=
            (isUnit_iff_isUnit_det (W j lam)).mp (hW j lam).isUnit
          have h_vec : (fun r => y₁ (j, r)) = Real.sqrt (sys.P i j) • ((W j lam)⁻¹ *ᵥ A_cl) := rfl
          have hW_cancel : W j lam *ᵥ ((W j lam)⁻¹ *ᵥ A_cl) = A_cl := by
            rw [mulVec_mulVec A_cl (W j lam) (W j lam)⁻¹, mul_nonsing_inv (W j lam) hWj_det,
              one_mulVec]
          rw [h_vec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            hW_cancel, dotProduct_comm]
          rw [← mul_assoc, Real.mul_self_sqrt (sys.entry_nonneg i j)]
        · simp only [y₂, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          have hσ0 : σ ≠ 0 := ne_of_gt hσ
          field_simp
      · simp only [y₃, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hσ0 : σ ≠ 0 := ne_of_gt hσ
        field_simp
    have hB_eval :
        (∑ ħ : Fin t, ∑ υ : Fin v,
          (θ ħ * ϑ υ) * (y ⬝ᵥ (lemma1TransformedBottomLeft sys K S R i ħ υ *ᵥ x))) =
        (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) +
          σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) + σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)) := by
      have h_each : ∀ ħ υ,
          y ⬝ᵥ (lemma1TransformedBottomLeft sys K S R i ħ υ *ᵥ x) =
            (∑ j : Fin N, sys.P i j * (((W j lam)⁻¹ *ᵥ A_cl) ⬝ᵥ (sys.tildePi K i ħ υ *ᵥ x))) +
              σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) +
              σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ (K i υ *ᵥ x))) := by
        intro ħ υ
        simp only [y, lemma1TransformedBottomLeft_mulVec, sumElim_dotProduct_sumElim]
        rw [← add_assoc]
        congr 1
        · congr 1
          · simp only [y₁, dotProduct, Fintype.sum_prod_type]
            congr 1; ext j
            calc
              ∑ r : Fin n_x,
                  (Real.sqrt (sys.P i j) * ((W j lam)⁻¹ *ᵥ A_cl) r) *
                    (Real.sqrt (sys.P i j) * (sys.tildePi K i ħ υ *ᵥ x) r)
                = ∑ r : Fin n_x,
                    (Real.sqrt (sys.P i j) * Real.sqrt (sys.P i j)) *
                      (((W j lam)⁻¹ *ᵥ A_cl) r * (sys.tildePi K i ħ υ *ᵥ x) r) := by
                  congr 1; ext r; ring
              _ = sys.P i j * ∑ r : Fin n_x,
                    ((W j lam)⁻¹ *ᵥ A_cl) r * (sys.tildePi K i ħ υ *ᵥ x) r := by
                  rw [← Finset.mul_sum, Real.mul_self_sqrt (sys.entry_nonneg i j)]
          · simp [y₂, smul_dotProduct]
        · simp [y₃, smul_dotProduct, mulVec_mulVec]
      simp_rw [h_each, mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · have hA_cl_sum :
              A_cl = ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) • (sys.tildePi K i ħ υ *ᵥ x) := by
            simp only [A_cl, FMJS.blendedTildeA_def, sum_matrix_mulVec, smul_mulVec]
          calc
            ∑ ħ : Fin t, ∑ υ : Fin v,
                (θ ħ * ϑ υ) *
                  ∑ j : Fin N, sys.P i j * (((W j lam)⁻¹ *ᵥ A_cl) ⬝ᵥ (sys.tildePi K i ħ υ *ᵥ x))
              = ∑ ħ : Fin t, ∑ j : Fin N, ∑ υ : Fin v,
                  sys.P i j *
                    (((W j lam)⁻¹ *ᵥ A_cl) ⬝ᵥ ((θ ħ * ϑ υ) • (sys.tildePi K i ħ υ *ᵥ x))) := by
                refine Finset.sum_congr rfl fun ħ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun υ _ => ?_
                rw [dotProduct_smul, smul_eq_mul]
                ring
            _ = ∑ j : Fin N, ∑ ħ : Fin t, ∑ υ : Fin v,
                  sys.P i j *
                    (((W j lam)⁻¹ *ᵥ A_cl) ⬝ᵥ ((θ ħ * ϑ υ) • (sys.tildePi K i ħ υ *ᵥ x))) := by
                rw [Finset.sum_comm]
            _ = ∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp_rw [← Finset.mul_sum, ← dotProduct_sum]
                rw [← hA_cl_sum, dotProduct_comm]
        · simp_rw [← Finset.sum_mul]
          rw [hθ.sum_mul_eq_one hϑ, one_mul]
      · have hu_cl_sum : u_cl = ∑ υ : Fin v, ϑ υ • (K i υ *ᵥ x) := by
          simp only [u_cl, sum_smul_matrix_mulVec]
        calc
          ∑ ħ : Fin t, ∑ υ : Fin v,
              (θ ħ * ϑ υ) * (σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ (K i υ *ᵥ x))))
            = (∑ ħ : Fin t, θ ħ) *
                (σ⁻¹ * ∑ υ : Fin v, (u_cl ⬝ᵥ (R *ᵥ (ϑ υ • (K i υ *ᵥ x))))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ħ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun υ _ => ?_
              rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
              ring
          _ = σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)) := by
              rw [hθ.sum_eq_one, one_mul, ← dotProduct_sum, ← mulVec_sum, ← hu_cl_sum]
    have h_total :
        (∑ ħ : Fin t, ∑ υ : Fin v,
          (θ ħ * ϑ υ) * (z ⬝ᵥ ((-matrixZ sys W S R σ K i ħ υ lam) *ᵥ z))) =
        (∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) -
          (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
          σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) -
          σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)) := by
      simp_rw [z, matrixZ, dotProduct_neg_fromBlocks_mulVec, sub_add_eq_add_sub, mul_sub, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 :
          (∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) =
            ∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x)) := by
        refine Finset.sum_congr rfl fun ħ _ => ?_
        have : (∑ υ : Fin v, (θ ħ * ϑ υ) * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) =
            (∑ υ : Fin v, ϑ υ) * (θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun υ _ => by ring
        rw [this, hϑ.sum_eq_one, one_mul]
      have h2 :
          (∑ ħ : Fin t, ∑ υ : Fin v,
            (θ ħ * ϑ υ) * (2 * (y ⬝ᵥ (lemma1TransformedBottomLeft sys K S R i ħ υ *ᵥ x)))) =
          2 * (∑ ħ : Fin t, ∑ υ : Fin v,
            (θ ħ * ϑ υ) * (y ⬝ᵥ (lemma1TransformedBottomLeft sys K S R i ħ υ *ᵥ x))) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ħ _ => Finset.sum_congr rfl fun υ _ => by ring
      have h3 :
          (∑ ħ : Fin t, ∑ υ : Fin v,
            (θ ħ * ϑ υ) * (y ⬝ᵥ (terminalLMIDiagBlock W S R σ lam *ᵥ y))) =
          y ⬝ᵥ (terminalLMIDiagBlock W S R σ lam *ᵥ y) := by
        simp_rw [← Finset.sum_mul]
        rw [hθ.sum_mul_eq_one hϑ, one_mul]
      rw [h1, h2, h3, hB_eval, hD_eval]
      ring
    linarith
  rcases hθ_next.exists_pos with ⟨lam₀, hlam₀⟩
  have h_weighted_lam :
      0 < ∑ lam : Fin t, θ_next lam *
        (σ * ((∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) -
          (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
          σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) -
          σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)))) := by
    have h_term_pos :
        0 < θ_next lam₀ *
          (σ * ((∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) -
            (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam₀)⁻¹ *ᵥ A_cl))) -
            σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) -
            σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)))) :=
      mul_pos hlam₀ (mul_pos hσ (h_per_lam lam₀))
    exact lt_of_lt_of_le h_term_pos
      (Finset.single_le_sum
        (fun lam _ => mul_nonneg (hθ_next.nonneg lam) (mul_nonneg (le_of_lt hσ)
          (le_of_lt (h_per_lam lam))))
        (Finset.mem_univ lam₀))
  have h_target_eq :
      quadNormSq
        (-(terminalDiffMatrix sys P_mat K i θ θ_next ϑ + S +
            (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ))) x =
      ∑ lam : Fin t, θ_next lam *
        (σ * ((∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) -
          (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
          σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) -
          σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)))) := by
    rw [← neg_one_smul ℝ (terminalDiffMatrix sys P_mat K i θ θ_next ϑ + S +
      (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ)),
      quadNormSq_smul_matrix, quadNormSq_add_matrix, quadNormSq_add_matrix]
    rw [terminalDiffMatrix, quadNormSq_sub_matrix, quadNormSq_sum_matrix]
    simp_rw [quadNormSq_smul_matrix, ← quadNormSq_mulVec]
    have h_blended_i :
        quadNormSq (blendedP P_mat i θ) x =
          ∑ ħ : Fin t, θ ħ * (σ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) := by
      rw [quadNormSq_blendedP]
      refine Finset.sum_congr rfl fun ħ _ => ?_
      change θ ħ * quadNormSq (σ • (W i ħ)⁻¹) x = _
      rw [quadNormSq_smul_matrix, quadNormSq_def]
    have h_blended_j : ∀ j : Fin N,
        quadNormSq (blendedP P_mat j θ_next) (sys.blendedTildeA K i θ ϑ *ᵥ x) =
          ∑ lam : Fin t, θ_next lam * (σ * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) := by
      intro j
      rw [quadNormSq_blendedP]
      refine Finset.sum_congr rfl fun lam _ => ?_
      change θ_next lam * quadNormSq (σ • (W j lam)⁻¹) A_cl = _
      rw [quadNormSq_smul_matrix, quadNormSq_def]
    have h_u_cl : quadNormSq R ((∑ υ : Fin v, ϑ υ • K i υ) *ᵥ x) = u_cl ⬝ᵥ (R *ᵥ u_cl) := rfl
    have h_S_x : quadNormSq S x = x ⬝ᵥ (S *ᵥ x) := rfl
    simp_rw [h_blended_j, h_blended_i, h_u_cl, h_S_x]
    have hσ0 : σ ≠ 0 := ne_of_gt hσ
    calc
      (-1 : ℝ) * (((∑ j : Fin N, sys.P i j *
          ∑ lam : Fin t, θ_next lam * (σ * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl)))) -
        ∑ ħ : Fin t, θ ħ * (σ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x)))) +
        x ⬝ᵥ (S *ᵥ x) + u_cl ⬝ᵥ (R *ᵥ u_cl))
        = (∑ ħ : Fin t, θ ħ * (σ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x)))) -
            (∑ lam : Fin t, θ_next lam *
              (σ * ∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl)))) -
            x ⬝ᵥ (S *ᵥ x) - u_cl ⬝ᵥ (R *ᵥ u_cl) := by
          have h_swap :
              (∑ j : Fin N, sys.P i j *
                ∑ lam : Fin t, θ_next lam * (σ * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl)))) =
              ∑ lam : Fin t, θ_next lam *
                (σ * ∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam _ =>
              Finset.sum_congr rfl fun j _ => by ring
          rw [h_swap]
          ring
      _ = ∑ lam : Fin t, θ_next lam *
            (σ * ((∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) -
              (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
              σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) -
              σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)))) := by
          have h_each_lam : ∀ lam : Fin t,
              θ_next lam *
                (σ * ((∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) -
                  (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
                  σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) -
                  σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)))) =
              θ_next lam * (∑ ħ : Fin t, θ ħ * (σ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x)))) -
                θ_next lam * (σ * ∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
                θ_next lam * (x ⬝ᵥ (S *ᵥ x)) -
                θ_next lam * (u_cl ⬝ᵥ (R *ᵥ u_cl)) := by
            intro lam
            have h_sum_σ :
                σ * (∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) =
                  ∑ ħ : Fin t, θ ħ * (σ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ħ _ => by ring
            have h_S_σ : σ * (σ⁻¹ * (x ⬝ᵥ (S *ᵥ x))) = x ⬝ᵥ (S *ᵥ x) :=
              mul_inv_cancel_left₀ hσ0 _
            have h_R_σ : σ * (σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl))) = u_cl ⬝ᵥ (R *ᵥ u_cl) :=
              mul_inv_cancel_left₀ hσ0 _
            calc
              θ_next lam *
                  (σ * ((∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) -
                    (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
                    σ⁻¹ * (x ⬝ᵥ (S *ᵥ x)) -
                    σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl))))
                = θ_next lam *
                    (σ * (∑ ħ : Fin t, θ ħ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x))) -
                      σ * (∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
                      σ * (σ⁻¹ * (x ⬝ᵥ (S *ᵥ x))) -
                      σ * (σ⁻¹ * (u_cl ⬝ᵥ (R *ᵥ u_cl)))) := by ring
              _ = θ_next lam * (∑ ħ : Fin t, θ ħ * (σ * (x ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x)))) -
                    θ_next lam * (σ * ∑ j : Fin N, sys.P i j * (A_cl ⬝ᵥ ((W j lam)⁻¹ *ᵥ A_cl))) -
                    θ_next lam * (x ⬝ᵥ (S *ᵥ x)) -
                    θ_next lam * (u_cl ⬝ᵥ (R *ᵥ u_cl)) := by
                  rw [h_sum_σ, h_S_σ, h_R_σ]; ring
          simp_rw [h_each_lam, Finset.sum_sub_distrib, ← Finset.sum_mul, hθ_next.sum_eq_one,
            one_mul]
  linarith

/-- Corollary of Lemma 1 for $G_{\imath, \upsilon} = I_{n_x}$: the literal printed LMI matrix
`lemma1LiteralLMI` coincides with `lemma1RepairedLMI` and guarantees the terminal cost decrease
condition. -/
theorem lemma1_terminal_cost_condition_of_G_eq_one {N t v n_x n_u : ℕ}
    (sys : FMJS N t n_x n_u) {W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {S : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ} {σ : ℝ}
    {G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    (hS : S.PosDef) (hR : R.PosDef) (hσ : 0 < σ)
    (hW : ∀ i ħ, (W i ħ).PosDef) (hG1 : ∀ i υ, G i υ = 1)
    (hLMI : ∀ i ħ υ lam, (-lemma1LiteralLMI sys W S R σ G K_tilde i ħ υ lam).PosDef)
    (i : Fin N) {θ θ_next : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hθ_next : IsMembershipWeight θ_next)
    (hϑ : IsMembershipWeight ϑ) :
    let K := recoveredGain K_tilde G
    let P := fun j ħ => σ • (W j ħ)⁻¹
    (-(terminalDiffMatrix sys P K i θ θ_next ϑ + S +
        (∑ υ : Fin v, ϑ υ • K i υ)ᵀ * R * (∑ υ : Fin v, ϑ υ • K i υ))).PosDef ∧
      SatisfiesTerminalCostCondition sys P K S R i θ θ_next ϑ := by
  have hG_det : ∀ i υ, IsUnit (G i υ).det := by
    intro i' υ'; rw [hG1 i' υ', det_one]; exact isUnit_one
  have hLMI_rep : ∀ i ħ υ lam, (-lemma1RepairedLMI sys W S R σ G K_tilde i ħ υ lam).PosDef := by
    intro i' ħ' υ' lam'
    rw [← lemma1LiteralLMI_eq_lemma1RepairedLMI_of_G_eq_one sys W S R σ G K_tilde
      i' ħ' υ' lam' (hG1 i' υ')]
    exact hLMI i' ħ' υ' lam'
  exact lemma1_terminal_cost_condition sys hS hR hσ hW hG_det hLMI_rep i hθ hθ_next hϑ

/-- Counterexample showing that when $G_{\imath, \upsilon} = 2 I \ne I$, the literal printed LMI
`(-lemma1LiteralLMI ...).PosDef` (with $S$ instead of $S G_{\imath, \upsilon}$ in the $(N+2, 1)$
block) can be satisfied together with all other hypotheses of Lemma 1 while the terminal cost
decrease condition fails. -/
theorem lemma1_literal_lmi_counterexample :
    let sys : FMJS 1 1 1 1 :=
      { A := fun _ _ => 0
        B := fun _ _ => 0
        P := fun _ _ => 1
        isTransition := Matrix.mem_rowStochastic_iff_sum.2
          ⟨fun _ _ => zero_le_one, fun _ => by simp⟩ }
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let σ : ℝ := 1
    let W : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (2 : ℝ) • 1
    let G : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (2 : ℝ) • 1
    let K_tilde : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 0
    let θ : Fin 1 → ℝ := fun _ => 1
    S.PosDef ∧ R.PosDef ∧ 0 < σ ∧
      (∀ i ħ, (W i ħ).PosDef) ∧
      (∀ i υ, IsUnit (G i υ).det) ∧
      IsMembershipWeight θ ∧
      (∀ i ħ υ lam, (-lemma1LiteralLMI sys W S R σ G K_tilde i ħ υ lam).PosDef) ∧
      ¬SatisfiesTerminalCostCondition sys (fun i ħ => σ • (W i ħ)⁻¹)
        (recoveredGain K_tilde G) S R 0 θ θ θ := by
  intro sys S R σ W G K_tilde θ
  refine ⟨posDef_one_real, posDef_one_real, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ħ
    exact posDef_smul_real posDef_one_real two_pos
  · intro i υ
    simp [G, isUnit_iff_ne_zero]
  · refine ⟨fun i => by simp [θ], by simp [θ]⟩
  · intro i ħ υ lam
    fin_cases i; fin_cases ħ; fin_cases υ; fin_cases lam
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z hz => ?_⟩
    · rw [isHermitian_neg_iff, lemma1LiteralLMI, isHermitian_fromBlocks_iff]
      refine ⟨(matrixG_isHermitian _ (posDef_smul_real posDef_one_real two_pos).isHermitian).neg,
        by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], ?_⟩
      ext (⟨j₁, r₁⟩ | (r₁ | e₁)) (⟨j₂, r₂⟩ | (r₂ | e₂)) <;>
        first
        | rfl
        | (rw [Subsingleton.elim j₁ j₂, Subsingleton.elim r₁ r₂]; rfl)
        | (rw [Subsingleton.elim r₁ r₂]; rfl)
        | (rw [Subsingleton.elim e₁ e₂]; rfl)
    · let z₀ : ℝ := z (Sum.inl 0)
      let z₁ : ℝ := z (Sum.inr (Sum.inl (0, 0)))
      let z₂ : ℝ := z (Sum.inr (Sum.inr (Sum.inl 0)))
      let z₃ : ℝ := z (Sum.inr (Sum.inr (Sum.inr 0)))
      have hz_ne : z₀ ≠ 0 ∨ z₁ ≠ 0 ∨ z₂ ≠ 0 ∨ z₃ ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply hz
        ext (r | (⟨j, r⟩ | (r | e)))
        · fin_cases r; exact h_all.1
        · fin_cases j; fin_cases r; exact h_all.2.1
        · fin_cases r; exact h_all.2.2.1
        · fin_cases e; exact h_all.2.2.2
      let x : Fin 1 → ℝ := z ∘ Sum.inl
      let y₁ : Fin 1 × Fin 1 → ℝ := z ∘ Sum.inr ∘ Sum.inl
      let y₂ : Fin 1 → ℝ := z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
      let y₃ : Fin 1 → ℝ := z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
      let y : TerminalLMITailIdx 1 1 1 → ℝ := Sum.elim y₁ (Sum.elim y₂ y₃)
      have hz_eq : Sum.elim x y = z := by ext (r | (p | (r | e))) <;> rfl
      change 0 < z ⬝ᵥ ((-lemma1LiteralLMI sys W S R σ G K_tilde 0 0 0 0) *ᵥ z)
      rw [← hz_eq, lemma1LiteralLMI, dotProduct_neg_fromBlocks_mulVec]
      have hx_term : x ⬝ᵥ (matrixG (G 0 0) (W 0 0) *ᵥ x) = 2 * z₀ ^ 2 := by
        simp [x, z₀, matrixG_def, G, W, dotProduct, mulVec]; ring
      have hB_term : y ⬝ᵥ (lemma1LiteralBottomLeft sys G K_tilde S R 0 0 0 *ᵥ x) = z₂ * z₀ := by
        simp only [y, lemma1LiteralBottomLeft_mulVec, sumElim_dotProduct_sumElim]
        simp [x, y₁, y₂, y₃, z₀, z₂, FMJS.matrixPi_def, sys, S, R, K_tilde, dotProduct, mulVec]
      have hD_term :
          y ⬝ᵥ (terminalLMIDiagBlock W S R σ 0 *ᵥ y) = 2 * z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 := by
        simp only [y]
        rw [dotProduct_terminalLMIDiagBlock_mulVec]
        simp [y₁, y₂, y₃, z₁, z₂, z₃, W, S, R, σ, dotProduct, mulVec]; ring
      rw [hx_term, hB_term, hD_term]
      have h_sq :
          2 * z₀ ^ 2 - 2 * (z₂ * z₀) + (2 * z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2) =
            z₀ ^ 2 + (z₀ - z₂) ^ 2 + 2 * z₁ ^ 2 + z₃ ^ 2 := by ring
      rw [h_sq]
      rcases hz_ne with h0 | h1 | h2 | h3
      · have : 0 < z₀ ^ 2 := sq_pos_of_ne_zero h0; positivity
      · have : 0 < z₁ ^ 2 := sq_pos_of_ne_zero h1; positivity
      · by_cases h0 : z₀ = 0
        · have : 0 < (z₀ - z₂) ^ 2 := by
            rw [h0, zero_sub, neg_sq]; exact sq_pos_of_ne_zero h2
          positivity
        · have : 0 < z₀ ^ 2 := sq_pos_of_ne_zero h0; positivity
      · have : 0 < z₃ ^ 2 := sq_pos_of_ne_zero h3; positivity
  · intro h_cond
    have h_at_one := h_cond (fun _ => 1)
    have h_diff :
        expectedTerminalLyapunovDiff sys (fun i ħ => σ • (W i ħ)⁻¹)
          (recoveredGain K_tilde G) 0 θ θ θ (fun _ => 1) = -2⁻¹ := by
      simp [expectedTerminalLyapunovDiff, terminalLyapunov, blendedP_def,
        FMJS.stepState_def, FMJS.blendedA_def, FMJS.blendedB_def, terminalControlInput_def,
        recoveredGain_def, sys, K_tilde, W, θ, σ, quadNormSq_def, dotProduct, mulVec]
    have h_cost :
        stageCost S R (fun _ => 1)
          (terminalControlInput (recoveredGain K_tilde G) 0 θ (fun _ => 1)) = 1 := by
      simp [stageCost_def, terminalControlInput_def, recoveredGain_def, K_tilde, S, R, θ,
        quadNormSq_def, dotProduct, mulVec]
    linarith

end Papers.arxiv_2408_14759
