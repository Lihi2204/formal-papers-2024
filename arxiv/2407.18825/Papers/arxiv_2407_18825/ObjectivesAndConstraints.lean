module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Anders Hilmar Damm
   Christensen, Steen Hørsholt, John Bagterp Jørgensen, "Numerical Discrete-Time Implementation
   of Continuous-Time Linear-Quadratic Model Predictive Control", arXiv:2407.18825,
   https://arxiv.org/abs/2407.18825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Anders Hilmar Damm
   Christensen, Steen Hørsholt, John Bagterp Jørgensen, "Numerical Discrete-Time
   Implementation of Continuous-Time Linear-Quadratic Model Predictive Control",
   arXiv:2407.18825, https://arxiv.org/abs/2407.18825. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv_2407_18825/README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2407_18825.ContinuousModel

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Condensed QP Reformulation of CT-LMPC Objectives and Soft Constraint Penalties

Formalization of Sections 2.2, 2.3, and 2.4 of Zhanhao Zhang, Anders Hilmar Damm Christensen,
Steen Hørsholt, and John Bagterp Jørgensen, *"Numerical Discrete-Time Implementation of
Continuous-Time Linear-Quadratic Model Predictive Control"* (`arXiv:2407.18825`), under standard
Lean axioms:

1. **Joint output and input reference tracking (`Section 2.2`)**: block-diagonal continuous
   tracking weight `diagTrackingWeight`, augmented output matrices `augTrackingOutputMat` and
   `augTrackingFeedthroughMat`, exact ZOH discretization `integral_trackingObj_zoh_eq_sum`,
   stochastic certainty-equivalence variance decomposition `expected_quadError_ns_decomposition`,
   horizon control selectors `horizonInputSelector`, affine rollout representation
   `controlTrajectory_eq_rolloutFreeResponse_add_rolloutInputMap` ($x_k = b_k + \Gamma_k u$),
   condensed QP matrices `trackingQPHessian` ($H_{\tilde z}$) and `trackingQPGradient`
   ($g_{\tilde z}$), exact quadratic equivalence `sum_trackingStageCost_eq_qpObj`, and positive
   semidefiniteness `posSemidef_trackingQPHessian`.
2. **Input rate-of-movement (ROM) and economic objectives (`Section 2.3`)**: ZOH step weight
   `romStepWeight` ($\bar Q_{\Delta u}$), stage cost `romEcoStageCost`, condensed QP matrices
   `romEcoQPHessian` ($H_{\tilde u}$) and `romEcoQPGradient` ($g_{\tilde u}$), exact quadratic
   equivalence `sum_romEcoStageCost_eq_qpObj`, positive semidefiniteness
   `posSemidef_romEcoQPHessian`, and strict positive definiteness
   `posDef_romEcoQPHessian_of_posDef`.
3. **Soft output constraint quadratic and linear penalties (`Section 2.4`)**: stage penalty
   `softSlackPenaltyStageCost`, block-diagonal QP matrices `softSlackQPHessian` ($H_{\tilde s}$)
   and `softSlackQPGradient` ($g_{\tilde s}$), exact quadratic equivalence
   `sum_softSlackPenalty_eq_qpObj`, and positive (semi)definiteness.

## Main declarations

- `Papers.arxiv_2407_18825.diagTrackingWeight`,
  `Papers.arxiv_2407_18825.integral_trackingObj_zoh_eq_sum`,
  `Papers.arxiv_2407_18825.expected_quadError_ns_decomposition`,
  `Papers.arxiv_2407_18825.horizonInputSelector`,
  `Papers.arxiv_2407_18825.rolloutFreeResponse`, `Papers.arxiv_2407_18825.rolloutInputMap`,
  `Papers.arxiv_2407_18825.controlTrajectory_eq_rolloutFreeResponse_add_rolloutInputMap`,
  `Papers.arxiv_2407_18825.trackingQPHessian`, `Papers.arxiv_2407_18825.trackingQPGradient`,
  `Papers.arxiv_2407_18825.sum_trackingStageCost_eq_qpObj`,
  `Papers.arxiv_2407_18825.posSemidef_trackingQPHessian`.
- `Papers.arxiv_2407_18825.romStepWeight`, `Papers.arxiv_2407_18825.romEcoStageCost`,
  `Papers.arxiv_2407_18825.romEcoQPHessian`, `Papers.arxiv_2407_18825.romEcoQPGradient`,
  `Papers.arxiv_2407_18825.sum_romEcoStageCost_eq_qpObj`,
  `Papers.arxiv_2407_18825.posSemidef_romEcoQPHessian`,
  `Papers.arxiv_2407_18825.posDef_romEcoQPHessian_of_posDef`.
- `Papers.arxiv_2407_18825.softSlackPenaltyStageCost`,
  `Papers.arxiv_2407_18825.softSlackQPHessian`, `Papers.arxiv_2407_18825.softSlackQPGradient`,
  `Papers.arxiv_2407_18825.sum_softSlackPenalty_eq_qpObj`,
  `Papers.arxiv_2407_18825.posSemidef_softSlackQPHessian`,
  `Papers.arxiv_2407_18825.posDef_softSlackQPHessian`.

## Source correspondence

Compiled source in `arXiv:2407.18825` (`NumericalMethods_ZHAZ.tex`):
- `\label{eq:trackingError}`,
  `\label{eq:Hzgz}`: `diagTrackingWeight`, `integral_trackingObj_zoh_eq_sum`,
  `expected_quadError_ns_decomposition`, `rolloutFreeResponse`, `rolloutInputMap`,
  `controlTrajectory_eq_rolloutFreeResponse_add_rolloutInputMap`, `trackingQPHessian`,
  `trackingQPGradient`, `sum_trackingStageCost_eq_qpObj`, `posSemidef_trackingQPHessian`.
- `\label{eq:ContinuousTimeLQOCP-InputROM}`, `\label{eq:gu}`: `romStepWeight`, `romEcoStageCost`,
  `romEcoQPHessian`, `romEcoQPGradient`, `sum_romEcoStageCost_eq_qpObj`,
  `posSemidef_romEcoQPHessian`, `posDef_romEcoQPHessian_of_posDef`.
- `\label{eq:softConstraints}`, `\label{eq:QP-softConstraintPenalty}`:
  `softSlackPenaltyStageCost`, `softSlackQPHessian`, `softSlackQPGradient`,
  `sum_softSlackPenalty_eq_qpObj`, `posSemidef_softSlackQPHessian`, `posDef_softSlackQPHessian`.

## Formalization Notes

1. **Upper summation limit in `\label{eq:bkandGammak}`** (`NumericalMethods_ZHAZ.tex`, line 240):
   prints $\Gamma_k = \sum_{i=0}^k A^{k-1-i} B I_i$ instead of $\sum_{i=0}^{k-1} A^{k-1-i} B I_i$.
   Repaired in `rolloutInputMap` and `controlTrajectory_eq_rolloutFreeResponse_add_rolloutInputMap`;
   refuted at $k = 0$ in `rolloutInputMap_upper_limit_counterexample`.
2. **Unparenthesized summation in `\label{eq:gu}`** (`NumericalMethods_ZHAZ.tex`, line 331):
   prints $g_{\tilde u} = \sum_{k=0}^{N-1} -I_0' Q_{\Delta u} u_{-1} + I_k' q_{eco}$ instead of
   $-I_0' Q_{\Delta u} u_{-1} + \sum_{k=0}^{N-1} I_k' q_{eco}$. Repaired in `romEcoQPGradient` and
   `sum_romEcoStageCost_eq_qpObj`; refuted for $N \ge 2$ in
   `romEcoQPGradient_unparenthesized_sum_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18825

open MeasureTheory Matrix Dynamics Optimization PaperLib.Dynamics
open scoped Matrix

section ReferenceTrackingDiscretization

/-- Block-diagonal continuous-time tracking weight $Q_{c\tilde z} = \mathrm{diag}(Q_{cz}, Q_{cu})$.
-/
def diagTrackingWeight {nz nu : Type*} (Qcz : Matrix nz nz ℝ) (Qcu : Matrix nu nu ℝ) :
    Matrix (nz ⊕ nu) (nz ⊕ nu) ℝ :=
  Matrix.fromBlocks Qcz 0 0 Qcu

lemma diagTrackingWeight_def {nz nu : Type*} (Qcz : Matrix nz nz ℝ) (Qcu : Matrix nu nu ℝ) :
    diagTrackingWeight Qcz Qcu = Matrix.fromBlocks Qcz 0 0 Qcu := rfl

/-- Augmented output matrix $\tilde C_c = \begin{bmatrix} C_c \\ 0 \end{bmatrix}$ for joint
output-input tracking. -/
def augTrackingOutputMat {nx nz nu : Type*} (Cc : Matrix nz nx ℝ) : Matrix (nz ⊕ nu) nx ℝ :=
  Matrix.fromRows Cc 0

/-- Augmented feedthrough matrix $\tilde D_c = \begin{bmatrix} D_c \\ I \end{bmatrix}$ for joint
output-input tracking. -/
def augTrackingFeedthroughMat {nz nu : Type*} [DecidableEq nu] (Dc : Matrix nz nu ℝ) :
    Matrix (nz ⊕ nu) nu ℝ :=
  Matrix.fromRows Dc 1

/-- Symmetry of `diagTrackingWeight Qcz Qcu` when $Q_{cz}$ and $Q_{cu}$ are symmetric. -/
theorem isSymm_diagTrackingWeight {nz nu : Type*} {Qcz : Matrix nz nz ℝ} {Qcu : Matrix nu nu ℝ}
    (hQcz : Qcz.IsSymm) (hQcu : Qcu.IsSymm) : (diagTrackingWeight Qcz Qcu).IsSymm := by
  ext (i | i) (j | j) <;> simp [diagTrackingWeight_def, hQcz.apply, hQcu.apply]

/-- Splitting of the joint output-input quadratic form into output and input terms. -/
theorem dotProduct_diagTrackingWeight_sumElim {nz nu : Type*} [Fintype nz] [Fintype nu]
    (Qcz : Matrix nz nz ℝ) (Qcu : Matrix nu nu ℝ) (ez : nz → ℝ) (eu : nu → ℝ) :
    (1 / 2 : ℝ) * (Sum.elim ez eu ⬝ᵥ (diagTrackingWeight Qcz Qcu *ᵥ Sum.elim ez eu)) =
      (1 / 2 : ℝ) * (ez ⬝ᵥ (Qcz *ᵥ ez)) + (1 / 2 : ℝ) * (eu ⬝ᵥ (Qcu *ᵥ eu)) := by
  rw [diagTrackingWeight_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add, dotProduct, Fintype.sum_sum_type]
  simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring

/-- **Exact ZOH discretization of the continuous-time output and input tracking objective**
$\int_{t_0}^{t_0 + N T_s} \frac{1}{2}(\|z(t) - \bar z(t)\|_{Q_{cz}}^2 +
\|u(t) - \bar u(t)\|_{Q_{cu}}^2)\,dt$. -/
theorem integral_trackingObj_zoh_eq_sum {nx nu nz : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu] [Fintype nz]
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx nu ℝ} (Cc : Matrix nz nx ℝ) (Dc : Matrix nz nu ℝ)
    {Qcz : Matrix nz nz ℝ} {Qcu : Matrix nu nu ℝ} (hQcz : Qcz.IsSymm) (hQcu : Qcu.IsSymm)
    {x : ℝ → nx → ℝ} {x₀ : nx → ℝ} {u : ℕ → nu → ℝ} (zBar : ℕ → nz → ℝ) (uBar : ℕ → nu → ℝ)
    {t₀ Ts : ℝ} (N : ℕ) (hTs : 0 ≤ Ts) (hx₀ : x t₀ = x₀)
    (hx : ContinuousOn x (Set.Icc t₀ (t₀ + (N : ℝ) * Ts)))
    (hderiv : ∀ t ∈ Set.Ioo t₀ (t₀ + (N : ℝ) * Ts) \
        (gridNodesFinset t₀ (t₀ + (N : ℝ) * Ts) N : Set ℝ),
      HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) t) :
    (∫ t in t₀..(t₀ + (N : ℝ) * Ts),
        ((1 / 2 : ℝ) *
          (((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
              piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N zBar t) ⬝ᵥ
            (Qcz *ᵥ ((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
              piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N zBar t))) +
         (1 / 2 : ℝ) *
          ((piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t -
              piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N uBar t) ⬝ᵥ
            (Qcu *ᵥ (piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t -
              piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N uBar t))))) =
      ∑ k ∈ Finset.range N,
        sampledLQStageCost
          (sampledLQWeight Ac Bc (augTrackingOutputMat Cc) (augTrackingFeedthroughMat Dc)
            (diagTrackingWeight Qcz Qcu) Ts)
          (sampledLQRefMat Ac Bc (augTrackingOutputMat Cc) (augTrackingFeedthroughMat Dc)
            (diagTrackingWeight Qcz Qcu) Ts *ᵥ Sum.elim (zBar k) (uBar k))
          (((1 / 2 : ℝ) * (Sum.elim (zBar k) (uBar k) ⬝ᵥ
            (diagTrackingWeight Qcz Qcu *ᵥ Sum.elim (zBar k) (uBar k)))) * Ts)
          (Matrix.controlTrajectory (zohStateMat Ac Ts) (zohInputMat Ac Bc Ts) x₀ u k) (u k) := by
  have hQsymm := isSymm_diagTrackingWeight hQcz hQcu
  have hint_eq : ∀ t : ℝ,
      (1 / 2 : ℝ) *
        (((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
            piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N zBar t) ⬝ᵥ
          (Qcz *ᵥ ((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
            piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N zBar t))) +
       (1 / 2 : ℝ) *
        ((piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t -
            piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N uBar t) ⬝ᵥ
          (Qcu *ᵥ (piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t -
            piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N uBar t))) =
      (1 / 2 : ℝ) *
        (((augTrackingOutputMat Cc *ᵥ x t +
            augTrackingFeedthroughMat Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
            piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N (fun k ↦ Sum.elim (zBar k) (uBar k)) t) ⬝ᵥ
          (diagTrackingWeight Qcz Qcu *ᵥ
            ((augTrackingOutputMat Cc *ᵥ x t +
              augTrackingFeedthroughMat Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
              piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N
                (fun k ↦ Sum.elim (zBar k) (uBar k)) t))) := by
    intro t
    have heq_vec :
        ((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
            piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N zBar t) ⊕ᵥ
          (piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t -
            piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N uBar t) =
        (augTrackingOutputMat Cc *ᵥ x t +
            augTrackingFeedthroughMat Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
          piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N (fun k ↦ Sum.elim (zBar k) (uBar k)) t := by
      ext (i | j) <;>
        simp [augTrackingOutputMat, augTrackingFeedthroughMat, Matrix.fromRows_mulVec,
          Dynamics.piecewiseConstFun_apply]
    rw [← dotProduct_diagTrackingWeight_sumElim Qcz Qcu, heq_vec]
  simp_rw [hint_eq]
  rw [← hx₀]
  exact integral_sampled_lq_horizon_eq_sum_sampledLQStageCost
    (augTrackingOutputMat Cc) (augTrackingFeedthroughMat Dc)
    (fun k ↦ Sum.elim (zBar k) (uBar k)) N hTs hQsymm hx hderiv

/-- **Certainty-equivalence expectation decomposition for NS stochastic tracking**: for a zero-mean
square-integrable estimation error $\eta$, $\mathbb{E}[\frac{1}{2}\|d + \eta\|_{Q_{cz}}^2] =
\frac{1}{2}\|d\|_{Q_{cz}}^2 + \mathbb{E}[\frac{1}{2}\|\eta\|_{Q_{cz}}^2]$, separating the
shifted deterministic objective ($\bar z - \hat z^s$) from an input-independent noise variance. -/
theorem expected_quadError_ns_decomposition {Ω nz : Type*} [MeasurableSpace Ω] [Fintype nz]
    {P : Measure Ω} [IsProbabilityMeasure P] {Qcz : Matrix nz nz ℝ} (hQcz : Qcz.IsSymm)
    (d : nz → ℝ) {η : Ω → nz → ℝ} (hη_int : ∀ i, Integrable (fun ω ↦ η ω i) P)
    (hη_mean : ∀ i, ∫ ω, η ω i ∂P = 0)
    (hη_quad : Integrable (fun ω ↦ (1 / 2 : ℝ) * (η ω ⬝ᵥ (Qcz *ᵥ η ω))) P) :
    ∫ ω, (1 / 2 : ℝ) * ((d + η ω) ⬝ᵥ (Qcz *ᵥ (d + η ω))) ∂P =
      (1 / 2 : ℝ) * (d ⬝ᵥ (Qcz *ᵥ d)) +
        ∫ ω, (1 / 2 : ℝ) * (η ω ⬝ᵥ (Qcz *ᵥ η ω)) ∂P := by
  have hcross : ∀ ω, (1 / 2 : ℝ) * ((d + η ω) ⬝ᵥ (Qcz *ᵥ (d + η ω))) =
      ((1 / 2 : ℝ) * (d ⬝ᵥ (Qcz *ᵥ d)) + ∑ i : nz, (Qcz *ᵥ d) i * η ω i) +
        (1 / 2 : ℝ) * (η ω ⬝ᵥ (Qcz *ᵥ η ω)) := by
    intro ω
    have hsym : η ω ⬝ᵥ (Qcz *ᵥ d) = (Qcz *ᵥ d) ⬝ᵥ η ω := dotProduct_comm _ _
    have hsym2 : d ⬝ᵥ (Qcz *ᵥ η ω) = (Qcz *ᵥ d) ⬝ᵥ η ω := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQcz.eq]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym, hsym2]
    simp only [dotProduct]
    ring
  let f₀ : Ω → ℝ := fun _ ↦ (1 / 2 : ℝ) * (d ⬝ᵥ (Qcz *ᵥ d))
  let f₁ : Ω → ℝ := fun ω ↦ ∑ i : nz, (Qcz *ᵥ d) i * η ω i
  let f₂ : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * (η ω ⬝ᵥ (Qcz *ᵥ η ω))
  have hf₀ : Integrable f₀ P := integrable_const _
  have hsum_props : ∀ s : Finset nz,
      Integrable (fun ω ↦ ∑ i ∈ s, (Qcz *ᵥ d) i * η ω i) P ∧
      ∫ ω, (∑ i ∈ s, (Qcz *ᵥ d) i * η ω i) ∂P = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine ⟨((hη_int a).const_mul ((Qcz *ᵥ d) a)).add ih.1, ?_⟩
      rw [integral_add ((hη_int a).const_mul ((Qcz *ᵥ d) a)) ih.1, integral_const_mul,
        hη_mean a, mul_zero, zero_add, ih.2]
  have hlin_int : Integrable f₁ P := (hsum_props Finset.univ).1
  have hlin_zero : ∫ ω, f₁ ω ∂P = 0 := (hsum_props Finset.univ).2
  have hrew : (fun ω ↦ (1 / 2 : ℝ) * ((d + η ω) ⬝ᵥ (Qcz *ᵥ (d + η ω)))) =
      fun ω ↦ (f₀ ω + f₁ ω) + f₂ ω := funext hcross
  rw [hrew, integral_add (f := fun ω ↦ f₀ ω + f₁ ω) (g := f₂) (hf₀.add hlin_int) hη_quad,
    integral_add hf₀ hlin_int]
  simp only [f₀, f₂, integral_const, probReal_univ, one_smul, hlin_zero, add_zero]

end ReferenceTrackingDiscretization

section CondensedTrackingQP

/-- Horizon control selector matrix $I_k = [0 \cdots I_{n_u} \cdots 0]$ extracting $u_k = I_k u$.
-/
def horizonInputSelector (N : ℕ) (nu : Type*) [DecidableEq nu] (k : Fin N) :
    Matrix nu (Fin N × nu) ℝ :=
  Matrix.of fun j p ↦ if p.1 = k ∧ p.2 = j then 1 else 0

lemma horizonInputSelector_def (N : ℕ) (nu : Type*) [DecidableEq nu] (k : Fin N) :
    horizonInputSelector N nu k = Matrix.of fun j p ↦ if p.1 = k ∧ p.2 = j then 1 else 0 := rfl

@[simp, grind =] lemma horizonInputSelector_mulVec {N : ℕ} {nu : Type*}
    [Fintype nu] [DecidableEq nu] (k : Fin N) (u : (Fin N × nu) → ℝ) (j : nu) :
    (horizonInputSelector N nu k *ᵥ u) j = u (k, j) := by
  simp only [horizonInputSelector_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro k' _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Free-response state vector $b_k = A^k x_0$. -/
def rolloutFreeResponse {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (x₀ : nx → ℝ) (k : ℕ) : nx → ℝ :=
  (A ^ k) *ᵥ x₀

lemma rolloutFreeResponse_def {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (x₀ : nx → ℝ) (k : ℕ) :
    rolloutFreeResponse A x₀ k = (A ^ k) *ᵥ x₀ := rfl

@[simp, grind =] lemma rolloutFreeResponse_zero {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (x₀ : nx → ℝ) : rolloutFreeResponse A x₀ 0 = x₀ := by
  simp [rolloutFreeResponse]

/-- Forced-response control-to-state matrix $\Gamma_k = \sum_{i < k} A^{k - 1 - i} B I_i$. -/
def rolloutInputMap (N : ℕ) {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (k : ℕ) :
    Matrix nx (Fin N × nu) ℝ :=
  ∑ i ∈ Finset.filter (fun i : Fin N ↦ i.1 < k) Finset.univ,
    A ^ (k - 1 - i.1) * B * horizonInputSelector N nu i

lemma rolloutInputMap_def (N : ℕ) {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (k : ℕ) :
    rolloutInputMap N A B k =
      ∑ i ∈ Finset.filter (fun i : Fin N ↦ i.1 < k) Finset.univ,
        A ^ (k - 1 - i.1) * B * horizonInputSelector N nu i := rfl

@[simp, grind =] lemma rolloutInputMap_zero (N : ℕ) {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) :
    rolloutInputMap N A B 0 = 0 := by simp [rolloutInputMap]

/-- **Counterexample to the upper summation limit $i = k$ in `\label{eq:bkandGammak}`**
(`NumericalMethods_ZHAZ.tex`, line 240): including $i = k$ at $k = 0$ yields a nonzero matrix
$I_0 \neq 0$ instead of $\Gamma_0 = 0$. -/
theorem rolloutInputMap_upper_limit_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    (∑ i ∈ Finset.filter (fun i : Fin 2 ↦ i.1 ≤ 0) Finset.univ,
        A * B * horizonInputSelector 2 (Fin 1) i) ≠ rolloutInputMap 2 A B 0 := by
  intro A B h
  have h00 := congr_fun (congr_fun h 0) (0, 0)
  rw [Finset.sum_eq_single 0] at h00
  · simp [A, B, horizonInputSelector] at h00
  · intro i hi hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hval : i.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
    omega
  · intro hmem; simp at hmem

/-- **Exact affine state rollout decomposition** $x_k = b_k + \Gamma_k u$ for all $k \le N$. -/
theorem controlTrajectory_eq_rolloutFreeResponse_add_rolloutInputMap
    {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (x₀ : nx → ℝ)
    {N : ℕ} (u : (Fin N × nu) → ℝ) {k : ℕ} (hk : k ≤ N) :
    Matrix.controlTrajectory A B x₀ (fun t j ↦ if ht : t < N then u (⟨t, ht⟩, j) else 0) k =
      rolloutFreeResponse A x₀ k + rolloutInputMap N A B k *ᵥ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    rw [Matrix.controlTrajectory_succ, ih (Nat.le_of_succ_le hk), Matrix.mulVec_add,
      rolloutFreeResponse_def, rolloutFreeResponse_def, pow_succ', Matrix.mulVec_mulVec,
      add_assoc]
    congr 1
    have hfilt : Finset.filter (fun i : Fin N ↦ i.1 < k + 1) Finset.univ =
        insert ⟨k, hk_lt⟩ (Finset.filter (fun i : Fin N ↦ i.1 < k) Finset.univ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk_lt⟩ : Fin N) ∉
        Finset.filter (fun i : Fin N ↦ i.1 < k) Finset.univ := by simp
    rw [rolloutInputMap_def (k := k + 1), hfilt, Finset.sum_insert hnotmem, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, add_comm]
    congr 1
    · congr 1; ext j; simp [hk_lt]
    · rw [rolloutInputMap_def, Matrix.sum_mulVec, Matrix.sum_mulVec, Matrix.mulVec_sum (x := A)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i.1 < k := (Finset.mem_filter.mp hi).2
      have hexp : k - i.1 = (k - 1 - i.1) + 1 := by omega
      rw [hexp, pow_succ']
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Stage lifting matrix $\begin{bmatrix} \Gamma_k \\ I_k \end{bmatrix}$ mapping stacked controls
$u$ to $(x_k - b_k, u_k)$. -/
def trackingStageLiftMat (N : ℕ) {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (k : Fin N) :
    Matrix (nx ⊕ nu) (Fin N × nu) ℝ :=
  Matrix.fromRows (rolloutInputMap N A B k.1) (horizonInputSelector N nu k)

/-- Condensed tracking QP Hessian $H_{\tilde z} = \sum_{k=0}^{N-1}
\begin{bmatrix} \Gamma_k \\ I_k \end{bmatrix}^\top Q \begin{bmatrix} \Gamma_k \\ I_k \end{bmatrix}$.
-/
noncomputable def trackingQPHessian (N : ℕ) {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) : Matrix (Fin N × nu) (Fin N × nu) ℝ :=
  ∑ k : Fin N, (trackingStageLiftMat N A B k)ᵀ * Q * trackingStageLiftMat N A B k

/-- Condensed tracking QP gradient $g_{\tilde z} = \sum_{k=0}^{N-1}
\begin{bmatrix} \Gamma_k \\ I_k \end{bmatrix}^\top \left(Q \begin{bmatrix} b_k \\ 0 \end{bmatrix}
+ q_k\right)$. -/
noncomputable def trackingQPGradient (N : ℕ) {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (q : Fin N → (nx ⊕ nu) → ℝ) (x₀ : nx → ℝ) :
    (Fin N × nu) → ℝ :=
  ∑ k : Fin N, (trackingStageLiftMat N A B k)ᵀ *ᵥ
    (Q *ᵥ Sum.elim (rolloutFreeResponse A x₀ k.1) 0 + q k)

/-- Positive semidefiniteness of $H_{\tilde z}$ whenever $Q \succeq 0$. -/
theorem posSemidef_trackingQPHessian (N : ℕ) {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hQ : Q.PosSemidef) :
    (trackingQPHessian N A B Q).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same _

/-- **Exact condensed QP equivalence for the discrete tracking objective**
$\sum_{k=0}^{N-1} l_{\tilde z, k}(x_k, u_k) = \frac{1}{2} u^\top H_{\tilde z} u +
g_{\tilde z}^\top u + c_{\tilde z}$. -/
theorem sum_trackingStageCost_eq_qpObj (N : ℕ) {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hQ : Q.IsSymm) (q : Fin N → (nx ⊕ nu) → ℝ)
    (ρ : Fin N → ℝ) (x₀ : nx → ℝ) (u : (Fin N × nu) → ℝ) :
    (∑ k : Fin N,
        sampledLQStageCost Q (q k) (ρ k)
          (Matrix.controlTrajectory A B x₀
            (fun t j ↦ if ht : t < N then u (⟨t, ht⟩, j) else 0) k.1)
          (fun j ↦ u (k, j))) =
      qpObj (trackingQPHessian N A B Q) (trackingQPGradient N A B Q q x₀) u +
        ∑ k : Fin N,
          ((1 / 2 : ℝ) * (Sum.elim (rolloutFreeResponse A x₀ k.1) 0 ⬝ᵥ
              (Q *ᵥ Sum.elim (rolloutFreeResponse A x₀ k.1) 0)) +
            (q k ⬝ᵥ Sum.elim (rolloutFreeResponse A x₀ k.1) 0) + ρ k) := by
  have hterm : ∀ k : Fin N,
      sampledLQStageCost Q (q k) (ρ k)
        (Matrix.controlTrajectory A B x₀
          (fun t j ↦ if ht : t < N then u (⟨t, ht⟩, j) else 0) k.1)
        (fun j ↦ u (k, j)) =
      ((1 / 2 : ℝ) *
          (u ⬝ᵥ (((trackingStageLiftMat N A B k)ᵀ * Q * trackingStageLiftMat N A B k) *ᵥ u)) +
        (((trackingStageLiftMat N A B k)ᵀ *ᵥ
          (Q *ᵥ Sum.elim (rolloutFreeResponse A x₀ k.1) 0 + q k)) ⬝ᵥ u)) +
      ((1 / 2 : ℝ) * (Sum.elim (rolloutFreeResponse A x₀ k.1) 0 ⬝ᵥ
          (Q *ᵥ Sum.elim (rolloutFreeResponse A x₀ k.1) 0)) +
        (q k ⬝ᵥ Sum.elim (rolloutFreeResponse A x₀ k.1) 0) + ρ k) := by
    intro k
    let b0 : (nx ⊕ nu) → ℝ := Sum.elim (rolloutFreeResponse A x₀ k.1) 0
    let Lk := trackingStageLiftMat N A B k
    have hz : Sum.elim
        (Matrix.controlTrajectory A B x₀
          (fun t j ↦ if ht : t < N then u (⟨t, ht⟩, j) else 0) k.1)
        (fun j ↦ u (k, j)) = b0 + Lk *ᵥ u := by
      ext (i | j)
      · simp [b0, Lk, trackingStageLiftMat, Matrix.fromRows_mulVec,
          controlTrajectory_eq_rolloutFreeResponse_add_rolloutInputMap A B x₀ u k.2.le]
      · simp [b0, Lk, trackingStageLiftMat, Matrix.fromRows_mulVec]
    rw [sampledLQStageCost_def, hz, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_add]
    have hsym : (Lk *ᵥ u) ⬝ᵥ (Q *ᵥ b0) = b0 ⬝ᵥ (Q *ᵥ (Lk *ᵥ u)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
    have hquad : (Lk *ᵥ u) ⬝ᵥ (Q *ᵥ (Lk *ᵥ u)) = u ⬝ᵥ ((Lkᵀ * Q * Lk) *ᵥ u) := by
      symm
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hlin1 : b0 ⬝ᵥ (Q *ᵥ (Lk *ᵥ u)) = (Lkᵀ *ᵥ (Q *ᵥ b0)) ⬝ᵥ u := by
      rw [← hsym, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hlin2 : q k ⬝ᵥ (Lk *ᵥ u) = (Lkᵀ *ᵥ q k) ⬝ᵥ u := by
      symm
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    rw [hsym, hquad, hlin1, hlin2, Matrix.mulVec_add, add_dotProduct]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, qpObj_def, trackingQPHessian, trackingQPGradient,
    Matrix.sum_mulVec, dotProduct_sum, sum_dotProduct, ← Finset.mul_sum]
  ring

end CondensedTrackingQP

section InputROMAndEconomics

/-- Paired discrete ROM quadratic weight $\bar Q_{\Delta u} =
\begin{bmatrix} Q_{\Delta u} & -Q_{\Delta u} \\ -Q_{\Delta u} & Q_{\Delta u} \end{bmatrix}$. -/
def romStepWeight {nu : Type*} (Q_du : Matrix nu nu ℝ) : Matrix (nu ⊕ nu) (nu ⊕ nu) ℝ :=
  Matrix.fromBlocks Q_du (-Q_du) (-Q_du) Q_du

lemma romStepWeight_def {nu : Type*} (Q_du : Matrix nu nu ℝ) :
    romStepWeight Q_du = Matrix.fromBlocks Q_du (-Q_du) (-Q_du) Q_du := rfl

/-- Discrete input ROM and economic stage cost
$l_{\tilde u, k}(u_k, u_{k-1}) = \frac{1}{2} \begin{bmatrix} u_k \\ u_{k-1} \end{bmatrix}^\top
\bar Q_{\Delta u} \begin{bmatrix} u_k \\ u_{k-1} \end{bmatrix} + q_{eco}^\top u_k$. -/
noncomputable def romEcoStageCost {nu : Type*} [Fintype nu] (Q_du : Matrix nu nu ℝ)
    (q_eco : nu → ℝ) (u_curr u_prev : nu → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Sum.elim u_curr u_prev ⬝ᵥ (romStepWeight Q_du *ᵥ Sum.elim u_curr u_prev)) +
    (q_eco ⬝ᵥ u_curr)

lemma romEcoStageCost_def {nu : Type*} [Fintype nu] (Q_du : Matrix nu nu ℝ) (q_eco : nu → ℝ)
    (u_curr u_prev : nu → ℝ) :
    romEcoStageCost Q_du q_eco u_curr u_prev =
      (1 / 2 : ℝ) * (Sum.elim u_curr u_prev ⬝ᵥ (romStepWeight Q_du *ᵥ Sum.elim u_curr u_prev)) +
        (q_eco ⬝ᵥ u_curr) := rfl

/-- Equivalence of `romEcoStageCost` with
$\frac{1}{2}(u_k - u_{k-1})^\top Q_{\Delta u}(u_k - u_{k-1}) + q_{eco}^\top u_k$ when
$Q_{\Delta u}$ is symmetric. -/
theorem romEcoStageCost_eq_sub {nu : Type*} [Fintype nu] {Q_du : Matrix nu nu ℝ}
    (hQ : Q_du.IsSymm) (q_eco u_curr u_prev : nu → ℝ) :
    romEcoStageCost Q_du q_eco u_curr u_prev =
      (1 / 2 : ℝ) * ((u_curr - u_prev) ⬝ᵥ (Q_du *ᵥ (u_curr - u_prev))) + (q_eco ⬝ᵥ u_curr) := by
  have hsym : u_curr ⬝ᵥ (Q_du *ᵥ u_prev) = u_prev ⬝ᵥ (Q_du *ᵥ u_curr) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq]
  rw [romEcoStageCost_def, romStepWeight_def, Matrix.fromBlocks_mulVec, dotProduct,
    Fintype.sum_sum_type]
  simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Matrix.mulVec_sub,
    mul_add, mul_neg, sub_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib] at hsym ⊢
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Positive semidefiniteness of `romStepWeight Q_du` when $Q_{\Delta u} \succeq 0$. -/
theorem posSemidef_romStepWeight {nu : Type*} [Finite nu] {Q_du : Matrix nu nu ℝ}
    (hQ : Q_du.PosSemidef) : (romStepWeight Q_du).PosSemidef := by
  classical
  let _ := Fintype.ofFinite nu
  have hQsymm : Q_du.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hsym : (romStepWeight Q_du).IsSymm := by
    ext (i | i) (j | j) <;> simp [romStepWeight_def, hQsymm.apply]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun x ↦ ?_
  rw [star_trivial]
  have hsym2 : (x ∘ Sum.inr) ⬝ᵥ (Q_du *ᵥ (x ∘ Sum.inl)) =
      (x ∘ Sum.inl) ⬝ᵥ (Q_du *ᵥ (x ∘ Sum.inr)) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQsymm.eq]
  have hquad : (x ∘ Sum.inl - x ∘ Sum.inr) ⬝ᵥ (Q_du *ᵥ (x ∘ Sum.inl - x ∘ Sum.inr)) =
      (x ∘ Sum.inl) ⬝ᵥ (Q_du *ᵥ (x ∘ Sum.inl)) -
      2 * ((x ∘ Sum.inl) ⬝ᵥ (Q_du *ᵥ (x ∘ Sum.inr))) +
      (x ∘ Sum.inr) ⬝ᵥ (Q_du *ᵥ (x ∘ Sum.inr)) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym2]; ring
  have hlhs : x ⬝ᵥ (romStepWeight Q_du *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ (Q_du *ᵥ (x ∘ Sum.inl)) -
      2 * ((x ∘ Sum.inl) ⬝ᵥ (Q_du *ᵥ (x ∘ Sum.inr))) +
      (x ∘ Sum.inr) ⬝ᵥ (Q_du *ᵥ (x ∘ Sum.inr)) := by
    rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) from by ext (i | i) <;> rfl,
      romStepWeight_def, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib] at hsym2 ⊢
    linarith
  rw [hlhs, ← hquad]
  simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inl - x ∘ Sum.inr)

/-- Paired step-selector matrix $\begin{bmatrix} I_k \\ I_{k-1} \end{bmatrix}$ for $k \ge 1$. -/
def romStepPairMat (N : ℕ) (nu : Type*) [DecidableEq nu] (k : Fin N) :
    Matrix (nu ⊕ nu) (Fin N × nu) ℝ :=
  Matrix.fromRows (horizonInputSelector N nu k)
    (if hk : 0 < k.1 then horizonInputSelector N nu ⟨k.1 - 1, by omega⟩ else 0)

/-- Condensed input ROM QP Hessian $H_{\tilde u} = \sum_{k=1}^{N-1}
\begin{bmatrix} I_k \\ I_{k-1} \end{bmatrix}^\top \bar Q_{\Delta u}
\begin{bmatrix} I_k \\ I_{k-1} \end{bmatrix} + I_0^\top Q_{\Delta u} I_0$. -/
noncomputable def romEcoQPHessian (N : ℕ) {nu : Type*} [Fintype nu] [DecidableEq nu]
    (Q_du : Matrix nu nu ℝ) : Matrix (Fin N × nu) (Fin N × nu) ℝ :=
  ∑ k : Fin N,
    if k.1 = 0 then (horizonInputSelector N nu k)ᵀ * Q_du * horizonInputSelector N nu k
    else (romStepPairMat N nu k)ᵀ * romStepWeight Q_du * romStepPairMat N nu k

/-- Condensed input ROM and economic QP gradient
$g_{\tilde u} = -I_0^\top Q_{\Delta u} u_{-1} + \sum_{k=0}^{N-1} I_k^\top q_{eco}$. -/
noncomputable def romEcoQPGradient (N : ℕ) {nu : Type*} [Fintype nu] [DecidableEq nu]
    (Q_du : Matrix nu nu ℝ) (q_eco : nu → ℝ) (u_prev0 : nu → ℝ) : (Fin N × nu) → ℝ :=
  (if hN : 0 < N then -((horizonInputSelector N nu ⟨0, hN⟩)ᵀ *ᵥ (Q_du *ᵥ u_prev0)) else 0) +
    ∑ k : Fin N, (horizonInputSelector N nu k)ᵀ *ᵥ q_eco

/-- **Counterexample to the unparenthesized summation in `\label{eq:gu}`**
(`NumericalMethods_ZHAZ.tex`, line 331): summing $-I_0^\top Q_{\Delta u} u_{-1}$ inside
$\sum_{k=0}^{N-1}$ scales the initial-control gradient by $N$ instead of $1$ whenever $N \ge 2$. -/
theorem romEcoQPGradient_unparenthesized_sum_counterexample :
    let Q_du : Matrix (Fin 1) (Fin 1) ℝ := 1
    let q_eco : Fin 1 → ℝ := 0
    let u_prev0 : Fin 1 → ℝ := fun _ ↦ 1
    (∑ _k : Fin 2, (-((horizonInputSelector 2 (Fin 1) ⟨0, by omega⟩)ᵀ *ᵥ (Q_du *ᵥ u_prev0)) +
        (horizonInputSelector 2 (Fin 1) _k)ᵀ *ᵥ q_eco)) ≠
      romEcoQPGradient 2 Q_du q_eco u_prev0 := by
  intro Q_du q_eco u_prev0 h
  have h0 := congr_fun h (0, 0)
  simp [Q_du, q_eco, u_prev0, romEcoQPGradient, horizonInputSelector, Matrix.mulVec,
    dotProduct] at h0

/-- Positive semidefiniteness of $H_{\tilde u}$ whenever $Q_{\Delta u} \succeq 0$. -/
theorem posSemidef_romEcoQPHessian (N : ℕ) {nu : Type*} [Fintype nu] [DecidableEq nu]
    {Q_du : Matrix nu nu ℝ} (hQ : Q_du.PosSemidef) :
    (romEcoQPHessian N Q_du).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  split_ifs
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same _
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_romStepWeight hQ).conjTranspose_mul_mul_same _

/-- **Strict positive definiteness of $H_{\tilde u}$** whenever $Q_{\Delta u} \succ 0$ (via
injectivity of the block-bidiagonal backward-difference operator). -/
theorem posDef_romEcoQPHessian_of_posDef (N : ℕ) {nu : Type*} [Fintype nu] [DecidableEq nu]
    {Q_du : Matrix nu nu ℝ} (hQ : Q_du.PosDef) :
    (romEcoQPHessian N Q_du).PosDef := by
  have hpsd := posSemidef_romEcoQPHessian N hQ.posSemidef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun u hu ↦ ?_
  rw [star_trivial]
  have hnonneg : 0 ≤ u ⬝ᵥ (romEcoQPHessian N Q_du *ᵥ u) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg u
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hu ?_
  have hsum0 : ∑ k : Fin N,
      u ⬝ᵥ ((if k.1 = 0 then (horizonInputSelector N nu k)ᵀ * Q_du * horizonInputSelector N nu k
        else (romStepPairMat N nu k)ᵀ * romStepWeight Q_du * romStepPairMat N nu k) *ᵥ u) = 0 := by
    simpa [romEcoQPHessian, Matrix.sum_mulVec, dotProduct_sum] using hzero.symm
  have hsum_zero : ∀ k ∈ Finset.univ,
      u ⬝ᵥ ((if k.1 = 0 then (horizonInputSelector N nu k)ᵀ * Q_du * horizonInputSelector N nu k
        else (romStepPairMat N nu k)ᵀ * romStepWeight Q_du * romStepPairMat N nu k) *ᵥ u) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      split_ifs
      · simpa [star_trivial] using (hQ.posSemidef.conjTranspose_mul_mul_same
          (horizonInputSelector N nu k)).dotProduct_mulVec_nonneg u
      · simpa [star_trivial] using
          ((posSemidef_romStepWeight hQ.posSemidef).conjTranspose_mul_mul_same
            (romStepPairMat N nu k)).dotProduct_mulVec_nonneg u).mp hsum0
  have hu_step : ∀ k : ℕ, (hk : k < N) → (fun j ↦ u (⟨k, hk⟩, j)) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hk0 := hsum_zero ⟨0, hk⟩ (Finset.mem_univ _)
      simp only [↓reduceIte] at hk0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose] at hk0
      by_contra hne
      have hpos : 0 < (fun j ↦ u (⟨0, hk⟩, j)) ⬝ᵥ (Q_du *ᵥ fun j ↦ u (⟨0, hk⟩, j)) := by
        simpa [star_trivial] using hQ.dotProduct_mulVec_pos hne
      have heq : (horizonInputSelector N nu ⟨0, hk⟩ *ᵥ u) = fun j ↦ u (⟨0, hk⟩, j) := by
        ext j; simp
      rw [heq] at hk0; linarith
    | succ k ih =>
      intro hk
      have hprev : (fun j ↦ u (⟨k, by omega⟩, j)) = 0 := ih (by omega)
      have hks := hsum_zero ⟨k + 1, hk⟩ (Finset.mem_univ _)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hks
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose] at hks
      have hpair : romStepPairMat N nu ⟨k + 1, hk⟩ *ᵥ u =
          Sum.elim (fun j ↦ u (⟨k + 1, hk⟩, j)) 0 := by
        ext (j | j)
        · simp [romStepPairMat, Matrix.fromRows_mulVec]
        · simp only [romStepPairMat, Matrix.fromRows_mulVec, Sum.elim_inr,
            Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, horizonInputSelector_mulVec]
          exact congr_fun hprev j
      rw [hpair, romStepWeight_def, Matrix.fromBlocks_mulVec] at hks
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero] at hks
      rw [dotProduct, Fintype.sum_sum_type] at hks
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] at hks
      by_contra hne
      have hpos : 0 < (fun j ↦ u (⟨k + 1, hk⟩, j)) ⬝ᵥ (Q_du *ᵥ fun j ↦ u (⟨k + 1, hk⟩, j)) := by
        simpa [star_trivial] using hQ.dotProduct_mulVec_pos hne
      change (fun j ↦ u (⟨k + 1, hk⟩, j)) ⬝ᵥ (Q_du *ᵥ fun j ↦ u (⟨k + 1, hk⟩, j)) = 0 at hks
      linarith
  ext ⟨k, j⟩
  exact congr_fun (hu_step k.1 k.2) j

/-- **Exact condensed QP equivalence for the discrete input ROM and economic objective**
$\sum_{k=0}^{N-1} l_{\tilde u, k}(u_k, u_{k-1}) = \frac{1}{2} u^\top H_{\tilde u} u +
g_{\tilde u}^\top u + c_{\tilde u}$. -/
theorem sum_romEcoStageCost_eq_qpObj (N : ℕ) {nu : Type*} [Fintype nu] [DecidableEq nu]
    {Q_du : Matrix nu nu ℝ} (hQ : Q_du.IsSymm) (q_eco : nu → ℝ) (u_prev0 : nu → ℝ)
    (u : (Fin N × nu) → ℝ) :
    (∑ k : Fin N,
        romEcoStageCost Q_du q_eco (fun j ↦ u (k, j))
          (if hk : 0 < k.1 then fun j ↦ u (⟨k.1 - 1, by omega⟩, j) else u_prev0)) =
      qpObj (romEcoQPHessian N Q_du) (romEcoQPGradient N Q_du q_eco u_prev0) u +
        (if 0 < N then (1 / 2 : ℝ) * (u_prev0 ⬝ᵥ (Q_du *ᵥ u_prev0)) else 0) := by
  cases N with
  | zero => simp [qpObj_def, romEcoQPHessian, romEcoQPGradient]
  | succ N =>
    have hsplit := Fin.sum_univ_succ (f := fun k : Fin (N + 1) ↦
      romEcoStageCost Q_du q_eco (fun j ↦ u (k, j))
        (if hk : 0 < k.1 then fun j ↦ u (⟨k.1 - 1, by omega⟩, j) else u_prev0))
    have hquad_split := Fin.sum_univ_succ (f := fun k : Fin (N + 1) ↦
      u ⬝ᵥ ((if k.1 = 0 then (horizonInputSelector (N + 1) nu k)ᵀ * Q_du *
          horizonInputSelector (N + 1) nu k
        else (romStepPairMat (N + 1) nu k)ᵀ * romStepWeight Q_du *
          romStepPairMat (N + 1) nu k) *ᵥ u))
    have hu_sel : ∀ k : Fin (N + 1),
        horizonInputSelector (N + 1) nu k *ᵥ u = fun j ↦ u (k, j) := by
      intro k; ext j; simp
    have h0 : romEcoStageCost Q_du q_eco (fun j ↦ u (0, j)) u_prev0 =
        ((1 / 2 : ℝ) * (u ⬝ᵥ (((horizonInputSelector (N + 1) nu 0)ᵀ * Q_du *
            horizonInputSelector (N + 1) nu 0) *ᵥ u)) +
          (-((horizonInputSelector (N + 1) nu 0)ᵀ *ᵥ (Q_du *ᵥ u_prev0)) ⬝ᵥ u) +
          ((horizonInputSelector (N + 1) nu 0)ᵀ *ᵥ q_eco) ⬝ᵥ u) +
        (1 / 2 : ℝ) * (u_prev0 ⬝ᵥ (Q_du *ᵥ u_prev0)) := by
      rw [romEcoStageCost_eq_sub hQ, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
        dotProduct_sub]
      have hsym : u_prev0 ⬝ᵥ (Q_du *ᵥ fun j ↦ u (0, j)) =
          (fun j ↦ u (0, j)) ⬝ᵥ (Q_du *ᵥ u_prev0) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq]
      have hq0 : u ⬝ᵥ (((horizonInputSelector (N + 1) nu 0)ᵀ * Q_du *
          horizonInputSelector (N + 1) nu 0) *ᵥ u) =
          (fun j ↦ u (0, j)) ⬝ᵥ (Q_du *ᵥ fun j ↦ u (0, j)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hu_sel]
      have hl0 : (((horizonInputSelector (N + 1) nu 0)ᵀ *ᵥ (Q_du *ᵥ u_prev0)) ⬝ᵥ u) =
          (fun j ↦ u (0, j)) ⬝ᵥ (Q_du *ᵥ u_prev0) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, hu_sel]
      have he0 : (((horizonInputSelector (N + 1) nu 0)ᵀ *ᵥ q_eco) ⬝ᵥ u) =
          q_eco ⬝ᵥ (fun j ↦ u (0, j)) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, hu_sel, dotProduct_comm]
      rw [neg_dotProduct, hsym, hq0, hl0, he0]; ring
    have hsucc : ∀ k : Fin N,
        romEcoStageCost Q_du q_eco (fun j ↦ u (k.succ, j)) (fun j ↦ u (k.castSucc, j)) =
          (1 / 2 : ℝ) * (u ⬝ᵥ (((romStepPairMat (N + 1) nu k.succ)ᵀ * romStepWeight Q_du *
              romStepPairMat (N + 1) nu k.succ) *ᵥ u)) +
            ((horizonInputSelector (N + 1) nu k.succ)ᵀ *ᵥ q_eco) ⬝ᵥ u := by
      intro k
      rw [romEcoStageCost_def]
      have hpair : romStepPairMat (N + 1) nu k.succ *ᵥ u =
          Sum.elim (fun j ↦ u (k.succ, j)) (fun j ↦ u (k.castSucc, j)) := by
        ext (j | j)
        · simp [romStepPairMat, Matrix.fromRows_mulVec]
        · simp only [romStepPairMat, Matrix.fromRows_mulVec, Sum.elim_inr,
            Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
            horizonInputSelector_mulVec]
          rfl
      have hq : u ⬝ᵥ (((romStepPairMat (N + 1) nu k.succ)ᵀ * romStepWeight Q_du *
          romStepPairMat (N + 1) nu k.succ) *ᵥ u) =
          Sum.elim (fun j ↦ u (k.succ, j)) (fun j ↦ u (k.castSucc, j)) ⬝ᵥ
            (romStepWeight Q_du *ᵥ
              Sum.elim (fun j ↦ u (k.succ, j)) (fun j ↦ u (k.castSucc, j))) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hpair]
      have he : (((horizonInputSelector (N + 1) nu k.succ)ᵀ *ᵥ q_eco) ⬝ᵥ u) =
          q_eco ⬝ᵥ (fun j ↦ u (k.succ, j)) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, hu_sel, dotProduct_comm]
      rw [hq, he]
    rw [hsplit]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_succ, Nat.zero_lt_succ,
      Nat.add_sub_cancel]
    have hcast : ∀ k : Fin N,
        (fun j ↦ u (⟨k.1, by omega⟩, j)) = (fun j ↦ u (k.castSucc, j)) := fun _ ↦ rfl
    simp only [hcast]
    simp_rw [hsucc]
    rw [h0, Finset.sum_add_distrib, qpObj_def, romEcoQPHessian, romEcoQPGradient,
      Matrix.sum_mulVec, dotProduct_sum, hquad_split, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte, add_dotProduct, sum_dotProduct, ← Finset.mul_sum]
    have hzero_fin : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
    rw [hzero_fin]
    ring

end InputROMAndEconomics

section SoftConstraintPenalty

/-- Discrete soft output constraint slack penalty stage cost
$\frac{1}{2}(\xi_k^\top Q_\xi \xi_k + \eta_k^\top Q_\eta \eta_k) + q_\xi^\top \xi_k +
q_\eta^\top \eta_k$. -/
noncomputable def softSlackPenaltyStageCost {nz : Type*} [Fintype nz]
    (Q_xi Q_eta : Matrix nz nz ℝ) (q_xi q_eta xi eta : nz → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (xi ⬝ᵥ (Q_xi *ᵥ xi) + eta ⬝ᵥ (Q_eta *ᵥ eta)) + (q_xi ⬝ᵥ xi + q_eta ⬝ᵥ eta)

/-- Block-diagonal slack QP Hessian $H_{\tilde s} = \mathrm{diag}(H_\xi, H_\eta)$. -/
def softSlackQPHessian (N : ℕ) {nz : Type*}
    (Q_xi Q_eta : Matrix nz nz ℝ) :
    Matrix ((Fin N × nz) ⊕ (Fin N × nz)) ((Fin N × nz) ⊕ (Fin N × nz)) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun p q ↦ if p.1 = q.1 then Q_xi p.2 q.2 else 0) 0 0
    (Matrix.of fun p q ↦ if p.1 = q.1 then Q_eta p.2 q.2 else 0)

/-- Stacked slack QP linear gradient $g_{\tilde s} = \begin{bmatrix} g_\xi \\ g_\eta \end{bmatrix}$.
-/
def softSlackQPGradient (N : ℕ) {nz : Type*} (q_xi q_eta : nz → ℝ) :
    ((Fin N × nz) ⊕ (Fin N × nz)) → ℝ :=
  Sum.elim (fun p ↦ q_xi p.2) (fun p ↦ q_eta p.2)

/-- Positive semidefiniteness of $H_{\tilde s}$ when $Q_\xi \succeq 0$ and $Q_\eta \succeq 0$. -/
theorem posSemidef_softSlackQPHessian (N : ℕ) {nz : Type*} [Finite nz]
    {Q_xi Q_eta : Matrix nz nz ℝ} (hxi : Q_xi.PosSemidef) (heta : Q_eta.PosSemidef) :
    (softSlackQPHessian N Q_xi Q_eta).PosSemidef := by
  classical
  let _ := Fintype.ofFinite nz
  have hxi_symm : Q_xi.IsSymm := Matrix.isHermitian_iff_isSymm.mp hxi.1
  have heta_symm : Q_eta.IsSymm := Matrix.isHermitian_iff_isSymm.mp heta.1
  have hsym : (softSlackQPHessian N Q_xi Q_eta).IsSymm := by
    ext (⟨k, i⟩ | ⟨k, i⟩) (⟨k', i'⟩ | ⟨k', i'⟩) <;>
      simp only [softSlackQPHessian, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.of_apply]
    · by_cases hk : k' = k
      · subst hk; simp [hxi_symm.apply]
      · simp [hk, Ne.symm hk]
    · by_cases hk : k' = k
      · subst hk; simp [heta_symm.apply]
      · simp [hk, Ne.symm hk]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun s ↦ ?_
  rw [star_trivial,
    show s = Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr) from by ext (p | p) <;> rfl,
    softSlackQPHessian, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add, dotProduct, Fintype.sum_sum_type]
  simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Function.comp_apply, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 : 0 ≤ ∑ k : Fin N, (fun i ↦ s (Sum.inl (k, i))) ⬝ᵥ
      (Q_xi *ᵥ fun i ↦ s (Sum.inl (k, i))) :=
    Finset.sum_nonneg fun k _ ↦ by simpa [star_trivial] using hxi.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ ∑ k : Fin N, (fun i ↦ s (Sum.inr (k, i))) ⬝ᵥ
      (Q_eta *ᵥ fun i ↦ s (Sum.inr (k, i))) :=
    Finset.sum_nonneg fun k _ ↦ by simpa [star_trivial] using heta.dotProduct_mulVec_nonneg _
  have heq1 : (∑ k : Fin N, ∑ i : nz, s (Sum.inl (k, i)) *
      ∑ k' : Fin N, ∑ i' : nz, (if k = k' then Q_xi i i' else 0) * s (Sum.inl (k', i'))) =
      ∑ k : Fin N, (fun i ↦ s (Sum.inl (k, i))) ⬝ᵥ
        (Q_xi *ᵥ fun i ↦ s (Sum.inl (k, i))) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [dotProduct, Matrix.mulVec]
    · intro k' _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have heq2 : (∑ k : Fin N, ∑ i : nz, s (Sum.inr (k, i)) *
      ∑ k' : Fin N, ∑ i' : nz, (if k = k' then Q_eta i i' else 0) * s (Sum.inr (k', i'))) =
      ∑ k : Fin N, (fun i ↦ s (Sum.inr (k, i))) ⬝ᵥ
        (Q_eta *ᵥ fun i ↦ s (Sum.inr (k, i))) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [dotProduct, Matrix.mulVec]
    · intro k' _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq1, heq2]
  linarith

/-- **Strict positive definiteness of $H_{\tilde s}$** whenever $Q_\xi \succ 0$ and
$Q_\eta \succ 0$. -/
theorem posDef_softSlackQPHessian (N : ℕ) {nz : Type*} [Finite nz]
    {Q_xi Q_eta : Matrix nz nz ℝ} (hxi : Q_xi.PosDef) (heta : Q_eta.PosDef) :
    (softSlackQPHessian N Q_xi Q_eta).PosDef := by
  classical
  let _ := Fintype.ofFinite nz
  have hpsd := posSemidef_softSlackQPHessian N hxi.posSemidef heta.posSemidef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun s hs ↦ ?_
  rw [star_trivial]
  have hnonneg : 0 ≤ s ⬝ᵥ (softSlackQPHessian N Q_xi Q_eta *ᵥ s) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg s
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hs ?_
  have hdecomp : s ⬝ᵥ (softSlackQPHessian N Q_xi Q_eta *ᵥ s) =
      (∑ k : Fin N, (fun i ↦ s (Sum.inl (k, i))) ⬝ᵥ
        (Q_xi *ᵥ fun i ↦ s (Sum.inl (k, i)))) +
      (∑ k : Fin N, (fun i ↦ s (Sum.inr (k, i))) ⬝ᵥ
        (Q_eta *ᵥ fun i ↦ s (Sum.inr (k, i)))) := by
    rw [show s = Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr) from by ext (p | p) <;> rfl,
      softSlackQPHessian, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add, dotProduct, Fintype.sum_sum_type]
    simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hdecomp] at hzero
  have h1 : 0 ≤ ∑ k : Fin N, (fun i ↦ s (Sum.inl (k, i))) ⬝ᵥ
      (Q_xi *ᵥ fun i ↦ s (Sum.inl (k, i))) :=
    Finset.sum_nonneg fun k _ ↦ by
      simpa [star_trivial] using hxi.posSemidef.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ ∑ k : Fin N, (fun i ↦ s (Sum.inr (k, i))) ⬝ᵥ
      (Q_eta *ᵥ fun i ↦ s (Sum.inr (k, i))) :=
    Finset.sum_nonneg fun k _ ↦ by
      simpa [star_trivial] using heta.posSemidef.dotProduct_mulVec_nonneg _
  have hz1 : ∀ k ∈ Finset.univ, (fun i ↦ s (Sum.inl (k, i))) ⬝ᵥ
      (Q_xi *ᵥ fun i ↦ s (Sum.inl (k, i))) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      simpa [star_trivial] using hxi.posSemidef.dotProduct_mulVec_nonneg _).mp (by linarith)
  have hz2 : ∀ k ∈ Finset.univ, (fun i ↦ s (Sum.inr (k, i))) ⬝ᵥ
      (Q_eta *ᵥ fun i ↦ s (Sum.inr (k, i))) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      simpa [star_trivial] using heta.posSemidef.dotProduct_mulVec_nonneg _).mp (by linarith)
  ext (⟨k, i⟩ | ⟨k, i⟩)
  · by_contra hne
    have hvec_ne : (fun j ↦ s (Sum.inl (k, j))) ≠ 0 := fun h0 ↦ hne (congr_fun h0 i)
    have hpos : 0 < (fun j ↦ s (Sum.inl (k, j))) ⬝ᵥ (Q_xi *ᵥ fun j ↦ s (Sum.inl (k, j))) := by
      simpa [star_trivial] using hxi.dotProduct_mulVec_pos hvec_ne
    linarith [hz1 k (Finset.mem_univ k)]
  · by_contra hne
    have hvec_ne : (fun j ↦ s (Sum.inr (k, j))) ≠ 0 := fun h0 ↦ hne (congr_fun h0 i)
    have hpos : 0 < (fun j ↦ s (Sum.inr (k, j))) ⬝ᵥ (Q_eta *ᵥ fun j ↦ s (Sum.inr (k, j))) := by
      simpa [star_trivial] using heta.dotProduct_mulVec_pos hvec_ne
    linarith [hz2 k (Finset.mem_univ k)]

/-- **Exact condensed QP equivalence for the discrete soft output constraint penalty**
$\sum_{k=0}^{N-1} (\frac{1}{2}\|\xi_k\|_{Q_\xi}^2 + \frac{1}{2}\|\eta_k\|_{Q_\eta}^2 +
q_\xi^\top \xi_k + q_\eta^\top \eta_k) = \frac{1}{2} s^\top H_{\tilde s} s +
g_{\tilde s}^\top s$. -/
theorem sum_softSlackPenalty_eq_qpObj (N : ℕ) {nz : Type*} [Fintype nz]
    (Q_xi Q_eta : Matrix nz nz ℝ) (q_xi q_eta : nz → ℝ) (xi eta : (Fin N × nz) → ℝ) :
    (∑ k : Fin N, softSlackPenaltyStageCost Q_xi Q_eta q_xi q_eta
        (fun i ↦ xi (k, i)) (fun i ↦ eta (k, i))) =
      qpObj (softSlackQPHessian N Q_xi Q_eta) (softSlackQPGradient N q_xi q_eta)
        (Sum.elim xi eta) := by
  classical
  rw [qpObj_def, softSlackQPHessian, softSlackQPGradient, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add, dotProduct,
    Fintype.sum_sum_type, dotProduct, Fintype.sum_sum_type]
  simp only [softSlackPenaltyStageCost, dotProduct, Sum.elim_inl, Sum.elim_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type]
  have heq1 : (∑ k : Fin N, ∑ i : nz, xi (k, i) *
      ∑ k' : Fin N, ∑ i' : nz, (if k = k' then Q_xi i i' else 0) * xi (k', i')) =
      ∑ k : Fin N, ∑ i : nz, xi (k, i) * ∑ i' : nz, Q_xi i i' * xi (k, i') := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have heq2 : (∑ k : Fin N, ∑ i : nz, eta (k, i) *
      ∑ k' : Fin N, ∑ i' : nz, (if k = k' then Q_eta i i' else 0) * eta (k', i')) =
      ∑ k : Fin N, ∑ i : nz, eta (k, i) * ∑ i' : nz, Q_eta i i' * eta (k, i') := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq1, heq2, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  ring

end SoftConstraintPenalty

end Papers.arxiv_2407_18825
