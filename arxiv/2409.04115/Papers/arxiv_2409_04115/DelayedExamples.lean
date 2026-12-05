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

public import Papers.arxiv_2409_04115.ExplicitSynthesis
public import Papers.arxiv_2409_04115.OutputFeedback
public import Papers.arxiv_2409_04115.StabilityAndTransfer
public import Papers.arxiv_2409_04115.StateFeedback

/-!
# Delayed-Integrator Period-1 Impossibility, Period-1 Input-Delay Synthesis, and Adaptive Witnesses

Formalization of Section 4.1 of `arXiv:2409.04115v1`,
establishing both the impossibility of period-`1` LMI synthesis when sign uncertainty enters the
state matrix (`\eqref{eq:sf:linear:delay:state}`, `\eqref{eq:example:propineq}`) and the positive
period-`1`, `γ = 6` synthesis when sign uncertainty enters the input matrix
(`\eqref{eq:sf:linear:delay:input}`), together with an explicit multi-model open-loop-unstable
output-feedback adaptive control witness instantiating the output-feedback reduction.

## Main declarations

- State-delayed `τ = 1` impossibility (`\eqref{eq:sf:linear:delay:state}`,
  `\eqref{eq:example:propineq}`):
  `not_exists_tau1_stateDelayed_lmi_posSemidef`, `not_exists_tau1_stateDelayed_lmi`,
  `not_exists_tau1_stateDelayed_lmi_scalarR`.
- Input-delayed `τ = 1`, `γ = 6` explicit synthesis (`\eqref{eq:sf:linear:delay:input}`):
  `inputDelayedSign`, `inputDelayedModel`, `inputDelayedProblem`, `inputDelayedGain`,
  `inputDelayedPmat`, `exists_tau1_inputDelayed_synthesis`.
- Multi-model unstable output-feedback adaptive witness:
  `unstableOutputModel`, `unstableOutputProblem`, `unstableOutput_stabilizing_reduction`.

## Source correspondence

Corresponds to `tex/examples.tex`
(`\label{sec:examples:statefeedback}`, equations
`\eqref{eq:sf:linear:delay:state}`–`\eqref{eq:example:propineq}` and line 14) and intended-domain
multi-model instantiation of `\label{thm:output_feedback:reduction}` in
`tex/output_feedback.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Topology
open scoped MatrixOrder

namespace Papers.arxiv_2409_04115

/-! ## Period-1 Impossibility for the State-Delayed Integrator -/

section StateDelayedImpossibility

private lemma vecQuadForm_fin2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    vecQuadForm M x =
      x 0 * (M 0 0 * x 0 + M 0 1 * x 1) + x 1 * (M 1 0 * x 0 + M 1 1 * x 1) := by
  simp [vecQuadForm_def, mulVec, dotProduct, Fin.sum_univ_two]

private lemma vecQuadForm_fin1_apply (R : Matrix (Fin 1) (Fin 1) ℝ) (u : Fin 1 → ℝ) :
    vecQuadForm R u = R 0 0 * (u 0) ^ 2 := by
  simp [vecQuadForm_def, mulVec, dotProduct, sq]
  ring

private lemma delayedIntegrator_residual_at_e0 (s : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    let x : Fin 2 → ℝ := ![1, 0]
    let u : Fin 1 → ℝ := -(K *ᵥ x)
    let d : Fin 2 → ℝ := ![1, -K 0 0]
    d - delayedIntegratorA s *ᵥ x - delayedIntegratorB *ᵥ u = 0 := by
  intro x u d
  ext i
  fin_cases i <;>
    simp [x, u, d, delayedIntegratorA_def, delayedIntegratorB_def, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

/-- Impossibility of a `τ = 1` LMI certificate for the state-delayed integrator
`\eqref{eq:sf:linear:delay:state}` under positive semidefinite `P` and positive definite `Q` and
`R` (generalizing Proposition 1's `0 < γ` and `P.PosDef` to arbitrary `γ : ℝ` and `P.PosSemidef`,
since at `x = ![1, 0]` and `d = ![1, -K 0 0]` both model disturbance residuals vanish): no
Schur-stabilizing gains `K₁, K₂` can simultaneously satisfy `\eqref{eq:example:propineq}` for
`(1, -1, 1)` and `(-1, 1, -1)`. -/
theorem not_exists_tau1_stateDelayed_lmi_posSemidef
    (γ : ℝ)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    {R : Matrix (Fin 1) (Fin 1) ℝ} (hR : R.PosDef) :
    ¬ ∃ (K₁ K₂ : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ),
      P.PosSemidef ∧
      (delayedIntegratorA 1 - delayedIntegratorB * K₁).IsSchurStable ∧
      (delayedIntegratorA (-1) - delayedIntegratorB * K₂).IsSchurStable ∧
      (padStateBlock P -
        lmiOperatorG (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) P K₁
          ((2 : ℝ)⁻¹ • (stateFeedbackHessian Q R γ (delayedIntegratorA 1) delayedIntegratorB +
            stateFeedbackHessian Q R γ (delayedIntegratorA (-1)) delayedIntegratorB))).PosSemidef ∧
      (padStateBlock P -
        lmiOperatorG (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) P K₂
          ((2 : ℝ)⁻¹ • (stateFeedbackHessian Q R γ (delayedIntegratorA (-1)) delayedIntegratorB +
            stateFeedbackHessian Q R γ (delayedIntegratorA 1) delayedIntegratorB))).PosSemidef := by
  rintro ⟨K₁, K₂, P, hP, hS₁, hS₂, hLMI₁, hLMI₂⟩
  have hk₁ : 0 < K₁ 0 0 := by
    have h := (isSchurStable_delayedIntegrator_sub_iff (Or.inl rfl) K₁).mp hS₁
    linarith [h.1]
  have hk₂ : K₂ 0 0 < 0 := by
    have h := (isSchurStable_delayedIntegrator_sub_iff (Or.inr rfl) K₂).mp hS₂
    linarith [h.1]
  have hQ00 : 0 < Q 0 0 := by
    have hq := vecQuadForm_pos_of_posDef hQ (v := ![1, 0]) (by
      intro h0; have := congrFun h0 0; norm_num at this)
    rw [vecQuadForm_fin2_apply] at hq
    simpa using hq
  have hR00 : 0 < R 0 0 := by
    have hr := vecQuadForm_pos_of_posDef hR (v := ![1]) (by
      intro h0; have := congrFun h0 0; norm_num at this)
    rw [vecQuadForm_fin1_apply] at hr
    simpa using hr
  have hP11 : 0 ≤ P 1 1 := by
    have hp := vecQuadForm_nonneg_of_posSemidef hP ![0, 1]
    rw [vecQuadForm_fin2_apply] at hp
    simpa using hp
  have key : ∀ (K : Matrix (Fin 1) (Fin 2) ℝ)
      (Havg : Matrix (((Fin 2 ⊕ Fin 1) ⊕ Fin 2)) (((Fin 2 ⊕ Fin 1) ⊕ Fin 2)) ℝ),
      Havg = (2 : ℝ)⁻¹ • (stateFeedbackHessian Q R γ (delayedIntegratorA 1) delayedIntegratorB +
        stateFeedbackHessian Q R γ (delayedIntegratorA (-1)) delayedIntegratorB) →
      (padStateBlock P - lmiOperatorG 0 0 1 P K Havg).PosSemidef →
      Q 0 0 + R 0 0 * (K 0 0) ^ 2 + P 1 1 * (K 0 0) ^ 2 ≤ K 0 0 * (P 0 1 + P 1 0) := by
    intro K Havg hHavg hLMI
    let x : Fin 2 → ℝ := ![1, 0]
    let d : Fin 2 → ℝ := ![1, -K 0 0]
    have hineq := vecQuadForm_le_of_posSemidef_sub hLMI (Sum.elim x d)
    rw [vecQuadForm_padStateBlock, vecQuadForm_lmiOperatorG, hHavg,
      quadForm₃_smul_mat, quadForm₃_add_mat,
      quadForm₃_stateFeedbackHessian, quadForm₃_stateFeedbackHessian] at hineq
    have hd1 := delayedIntegrator_residual_at_e0 1 K
    have hd2 := delayedIntegrator_residual_at_e0 (-1) K
    dsimp only at hd1 hd2
    have hdyn : ((0 : Matrix (Fin 2) (Fin 2) ℝ) - (0 : Matrix (Fin 2) (Fin 1) ℝ) * K) *ᵥ x +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ d = d := by simp
    have hu0 : (-(K *ᵥ x)) 0 = -K 0 0 := by
      simp [x, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hdyn, hd1, hd2, dotProduct_zero, mul_zero, sub_zero] at hineq
    rw [vecQuadForm_fin2_apply P x, vecQuadForm_fin2_apply P d,
      vecQuadForm_fin2_apply Q x, vecQuadForm_fin1_apply R (-(K *ᵥ x)), hu0] at hineq
    simp only [x, d, Matrix.cons_val_zero, Matrix.cons_val_one] at hineq
    linarith
  have h1 := key K₁ _ rfl hLMI₁
  have h2 := key K₂ _ (by rw [add_comm]) hLMI₂
  have hpos₁ : 0 < K₁ 0 0 * (P 0 1 + P 1 0) := by nlinarith [sq_nonneg (K₁ 0 0)]
  have hpos₂ : 0 < K₂ 0 0 * (P 0 1 + P 1 0) := by nlinarith [sq_nonneg (K₂ 0 0)]
  have hsum_pos : 0 < P 0 1 + P 1 0 := by nlinarith
  nlinarith

/-- Statement of the `τ = 1` state-delayed impossibility proposition (`\eqref{eq:example:propineq}`)
for positive definite `P`, `Q`, and `R` (valid for arbitrary `γ : ℝ`, generalizing the source's
`0 < γ` assumption). -/
theorem not_exists_tau1_stateDelayed_lmi
    (γ : ℝ)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    {R : Matrix (Fin 1) (Fin 1) ℝ} (hR : R.PosDef) :
    ¬ ∃ (K₁ K₂ : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ),
      P.PosDef ∧
      (delayedIntegratorA 1 - delayedIntegratorB * K₁).IsSchurStable ∧
      (delayedIntegratorA (-1) - delayedIntegratorB * K₂).IsSchurStable ∧
      (padStateBlock P -
        lmiOperatorG (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) P K₁
          ((2 : ℝ)⁻¹ • (stateFeedbackHessian Q R γ (delayedIntegratorA 1) delayedIntegratorB +
            stateFeedbackHessian Q R γ (delayedIntegratorA (-1)) delayedIntegratorB))).PosSemidef ∧
      (padStateBlock P -
        lmiOperatorG (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) P K₂
          ((2 : ℝ)⁻¹ • (stateFeedbackHessian Q R γ (delayedIntegratorA (-1)) delayedIntegratorB +
            stateFeedbackHessian Q R γ (delayedIntegratorA 1) delayedIntegratorB))).PosSemidef := by
  rintro ⟨K₁, K₂, P, hP, hS₁, hS₂, h1, h2⟩
  exact not_exists_tau1_stateDelayed_lmi_posSemidef γ hQ hR ⟨K₁, K₂, P, hP.posSemidef, hS₁, hS₂,
    h1, h2⟩

/-- Scalar-`R` formulation (`0 < r`) of `not_exists_tau1_stateDelayed_lmi` (for arbitrary
`γ : ℝ`). -/
theorem not_exists_tau1_stateDelayed_lmi_scalarR
    (γ : ℝ) {r : ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) (hr : 0 < r) :
    let R : Matrix (Fin 1) (Fin 1) ℝ := r • 1
    ¬ ∃ (K₁ K₂ : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ),
      P.PosDef ∧
      (delayedIntegratorA 1 - delayedIntegratorB * K₁).IsSchurStable ∧
      (delayedIntegratorA (-1) - delayedIntegratorB * K₂).IsSchurStable ∧
      (padStateBlock P -
        lmiOperatorG (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) P K₁
          ((2 : ℝ)⁻¹ • (stateFeedbackHessian Q R γ (delayedIntegratorA 1) delayedIntegratorB +
            stateFeedbackHessian Q R γ (delayedIntegratorA (-1)) delayedIntegratorB))).PosSemidef ∧
      (padStateBlock P -
        lmiOperatorG (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) P K₂
          ((2 : ℝ)⁻¹ • (stateFeedbackHessian Q R γ (delayedIntegratorA (-1)) delayedIntegratorB +
            stateFeedbackHessian Q R γ (delayedIntegratorA 1) delayedIntegratorB))).PosSemidef :=
  not_exists_tau1_stateDelayed_lmi γ hQ (Matrix.PosDef.one.smul hr)

end StateDelayedImpossibility

/-! ## Period-1, `γ = 6` Explicit Synthesis for the Input-Delayed Integrator -/

section InputDelayedSynthesis

/-- Sign indexing `0 ↦ 1`, `1 ↦ -1` for the two uncertain input-gain models in
`\eqref{eq:sf:linear:delay:input}`. -/
def inputDelayedSign : Fin 2 → ℝ := ![1, -1]

theorem inputDelayedSign_def : inputDelayedSign = ![1, -1] := rfl

/-- Two-model family `(A, B_i)` for the input-delayed integrator
`\eqref{eq:sf:linear:delay:input}`. -/
def inputDelayedModel (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ :=
  (inputDelayedIntegratorA, inputDelayedIntegratorB (inputDelayedSign i))

theorem inputDelayedModel_def (i : Fin 2) :
    inputDelayedModel i =
      (inputDelayedIntegratorA, inputDelayedIntegratorB (inputDelayedSign i)) := rfl

/-- State-feedback minimax adaptive control problem for the
uncertain-sign input-delayed integrator `\eqref{eq:sf:linear:delay:input}` with `Q = I₂`,
`R = I₁`, and `γ = 6`. -/
def inputDelayedProblem : StateFeedbackProblem (Fin 2) (Fin 1) where
  Q := 1
  R := 1
  hQ := Matrix.PosDef.one
  hR := Matrix.PosDef.one
  γ := 6
  hγ := by norm_num
  M := Set.range inputDelayedModel
  nonempty_M := Set.range_nonempty _
  compact_M := (Set.finite_range _).isCompact

/-- Stabilizing linear feedback gains `K_0 = [9/16, 9/16]` and `K_1 = [-9/16, -9/16]` for
`inputDelayedProblem`. -/
noncomputable def inputDelayedGain (i : Fin 2) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![inputDelayedSign i * (9 / 16 : ℝ), inputDelayedSign i * (9 / 16 : ℝ)]]

theorem inputDelayedGain_def (i : Fin 2) :
    inputDelayedGain i =
      Matrix.of ![![inputDelayedSign i * (9 / 16 : ℝ), inputDelayedSign i * (9 / 16 : ℝ)]] := rfl

/-- Piecewise-quadratic Lyapunov matrix family `P_{ii} = [[17/5, 23/10], [23/10, 17/5]]` and
`P_{ij} = [[10, 8], [8, 23/2]]` (`i ≠ j`) certifying `τ = 1`, `γ = 6` synthesis for
`inputDelayedProblem`. -/
noncomputable def inputDelayedPmat (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i = j then Matrix.of ![![(17 / 5 : ℝ), (23 / 10 : ℝ)], ![(23 / 10 : ℝ), (17 / 5 : ℝ)]]
  else Matrix.of ![![10, 8], ![8, (23 / 2 : ℝ)]]

theorem inputDelayedPmat_def (i j : Fin 2) :
    inputDelayedPmat i j =
      if i = j then Matrix.of ![![(17 / 5 : ℝ), (23 / 10 : ℝ)], ![(23 / 10 : ℝ), (17 / 5 : ℝ)]]
      else Matrix.of ![![10, 8], ![8, (23 / 2 : ℝ)]] := rfl

private lemma isSymm_inputDelayedPmat (i j : Fin 2) : (inputDelayedPmat i j).IsSymm := by
  rw [inputDelayedPmat_def]
  split_ifs <;> (ext r c; fin_cases r <;> fin_cases c <;> norm_num)

private lemma posDef_inputDelayedPmat (i j : Fin 2) : (inputDelayedPmat i j).PosDef := by
  rw [inputDelayedPmat_def]
  split_ifs
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext r c; fin_cases r <;> fin_cases c <;> norm_num
    · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx; ext r; fin_cases r <;> simp [h]
      have hval : star x ⬝ᵥ
            (Matrix.of ![![(17 / 5 : ℝ), (23 / 10 : ℝ)], ![(23 / 10 : ℝ), (17 / 5 : ℝ)]] *ᵥ x) =
          (17 / 5 : ℝ) * (x 0 + (23 / 34 : ℝ) * x 1) ^ 2 + (627 / 340 : ℝ) * (x 1) ^ 2 := by
        simp [mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [hval]
      rcases hne with h0 | h1
      · by_cases h1' : x 1 = 0
        · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
        · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1'
          nlinarith [sq_nonneg (x 0 + (23 / 34 : ℝ) * x 1)]
      · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (x 0 + (23 / 34 : ℝ) * x 1)]
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext r c; fin_cases r <;> fin_cases c <;> norm_num
    · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx; ext r; fin_cases r <;> simp [h]
      have hval : star x ⬝ᵥ (Matrix.of ![![10, 8], ![8, (23 / 2 : ℝ)]] *ᵥ x) =
          10 * (x 0 + (4 / 5 : ℝ) * x 1) ^ 2 + (51 / 10 : ℝ) * (x 1) ^ 2 := by
        simp [mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [hval]
      rcases hne with h0 | h1
      · by_cases h1' : x 1 = 0
        · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
        · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1'
          nlinarith [sq_nonneg (x 0 + (4 / 5 : ℝ) * x 1)]
      · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (x 0 + (4 / 5 : ℝ) * x 1)]

private lemma isSchurStable_inputDelayedGain (i : Fin 2) :
    (inputDelayedIntegratorA -
      inputDelayedIntegratorB (inputDelayedSign i) * inputDelayedGain i).IsSchurStable := by
  have hs : inputDelayedSign i = 1 ∨ inputDelayedSign i = -1 := by
    fin_cases i <;> simp [inputDelayedSign]
  rw [isSchurStable_inputDelayedIntegrator_sub_iff hs]
  fin_cases i <;> norm_num [inputDelayedSign, inputDelayedGain, Matrix.vecHead, Matrix.vecTail]

private lemma posSemidef_of_isSymm_and_vecQuadForm_nonneg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (hQ : ∀ v : ι → ℝ, 0 ≤ vecQuadForm M v) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rwa [Matrix.isHermitian_iff_isSymm]
  · simpa only [star_trivial, ← vecQuadForm_def] using hQ v

private lemma inputDelayed_lmi_posSemidef (i j k : Fin 2) (hijk : ¬ (i ≠ j ∧ j = k)) :
    let H : Fin 2 → Matrix (((Fin 2 ⊕ Fin 1) ⊕ Fin 2)) (((Fin 2 ⊕ Fin 1) ⊕ Fin 2)) ℝ := fun m ↦
      stateFeedbackHessian 1 1 6 inputDelayedIntegratorA
        (inputDelayedIntegratorB (inputDelayedSign m))
    (padStateBlock (inputDelayedPmat j k) -
      lmiOperatorG (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (inputDelayedPmat i j) (inputDelayedGain k)
        ((2 : ℝ)⁻¹ • (H i + H j))).PosSemidef := by
  intro H
  have hHs : ∀ m, (H m).IsSymm := fun m ↦
    (isAdmissibleHessian_stateFeedbackHessian Matrix.PosDef.one Matrix.PosDef.one
      (by norm_num : (0 : ℝ) < 6) _ _).isSymm
  have hHavgs : ((2 : ℝ)⁻¹ • (H i + H j)).IsSymm := ((hHs i).add (hHs j)).smul _
  refine posSemidef_of_isSymm_and_vecQuadForm_nonneg
    ((isSymm_padStateBlock (isSymm_inputDelayedPmat j k)).sub
      (isSymm_lmiOperatorG 0 0 1 (isSymm_inputDelayedPmat i j) (inputDelayedGain k) hHavgs)) ?_
  intro v
  let x : Fin 2 → ℝ := v ∘ Sum.inl
  let d : Fin 2 → ℝ := v ∘ Sum.inr
  have hv : v = Sum.elim x d := by ext (r | r) <;> rfl
  rw [hv, vecQuadForm_sub_mat, vecQuadForm_padStateBlock, vecQuadForm_lmiOperatorG,
    quadForm₃_smul_mat, quadForm₃_add_mat]
  dsimp only [H]
  rw [quadForm₃_stateFeedbackHessian, quadForm₃_stateFeedbackHessian]
  have hdyn : ((0 : Matrix (Fin 2) (Fin 2) ℝ) -
      (0 : Matrix (Fin 2) (Fin 1) ℝ) * inputDelayedGain k) *ᵥ x +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ d = d := by simp
  rw [hdyn]
  let sos₁ : ℝ :=
    (63327 / 1280 : ℝ) *
        (x 0 + (63199 / 63327 : ℝ) * x 1 - (15360 / 21109 : ℝ) * d 0 +
          (8640 / 21109 : ℝ) * d 1) ^ 2 +
      (63263 / 316635 : ℝ) *
        (x 1 - (23040 / 63263 : ℝ) * d 0 + (12960 / 63263 : ℝ) * d 1) ^ 2 +
      (2017469 / 316315 : ℝ) * (d 0 + (7876151 / 4034938 : ℝ) * d 1) ^ 2 +
      (50061 / 40349380 : ℝ) * (d 1) ^ 2
  let sos₂ : ℝ :=
    (14355 / 256 : ℝ) *
        (x 0 + (14099 / 14355 : ℝ) * x 1 - (1024 / 1595 : ℝ) * d 0 -
          (576 / 1595 : ℝ) * d 1) ^ 2 +
      (99973 / 28710 : ℝ) *
        (x 1 - (18432 / 99973 : ℝ) * d 0 - (10368 / 99973 : ℝ) * d 1) ^ 2 +
      (4683439 / 499865 : ℝ) * (d 0 - (15363059 / 9366878 : ℝ) * d 1) ^ 2 +
      (4234911 / 93668780 : ℝ) * (d 1) ^ 2
  let sos₃ : ℝ :=
    (14355 / 256 : ℝ) *
        (x 0 + (14099 / 14355 : ℝ) * x 1 - (1024 / 1595 : ℝ) * d 0) ^ 2 +
      (99973 / 28710 : ℝ) * (x 1 - (18432 / 99973 : ℝ) * d 0) ^ 2 +
      (276866 / 99973 : ℝ) * (d 0 - (399892 / 138433 : ℝ) * d 1) ^ 2 +
      (384945 / 276866 : ℝ) * (d 1) ^ 2
  fin_cases i <;> fin_cases j <;> fin_cases k
  · refine (by positivity : 0 ≤ sos₁).trans_eq ?_
    dsimp only [sos₁]
    simp [Fin.zero_eta, inputDelayedPmat, inputDelayedSign, inputDelayedGain,
      inputDelayedIntegratorA_def, inputDelayedIntegratorB_def, vecQuadForm_def, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  · refine (by positivity : 0 ≤ sos₂).trans_eq ?_
    dsimp only [sos₂]
    simp [Fin.zero_eta, Fin.mk_one, inputDelayedPmat, inputDelayedSign, inputDelayedGain,
      inputDelayedIntegratorA_def, inputDelayedIntegratorB_def, vecQuadForm_def, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  · refine (by positivity : 0 ≤ sos₃).trans_eq ?_
    dsimp only [sos₃]
    simp [Fin.zero_eta, Fin.mk_one, inputDelayedPmat, inputDelayedSign, inputDelayedGain,
      inputDelayedIntegratorA_def, inputDelayedIntegratorB_def, vecQuadForm_def, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  · exfalso; exact hijk ⟨by decide, rfl⟩
  · exfalso; exact hijk ⟨by decide, rfl⟩
  · refine (by positivity : 0 ≤ sos₃).trans_eq ?_
    dsimp only [sos₃]
    simp [Fin.zero_eta, Fin.mk_one, inputDelayedPmat, inputDelayedSign, inputDelayedGain,
      inputDelayedIntegratorA_def, inputDelayedIntegratorB_def, vecQuadForm_def, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  · refine (by positivity : 0 ≤ sos₂).trans_eq ?_
    dsimp only [sos₂]
    simp [Fin.zero_eta, Fin.mk_one, inputDelayedPmat, inputDelayedSign, inputDelayedGain,
      inputDelayedIntegratorA_def, inputDelayedIntegratorB_def, vecQuadForm_def, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  · refine (by positivity : 0 ≤ sos₁).trans_eq ?_
    dsimp only [sos₁]
    simp [Fin.mk_one, inputDelayedPmat, inputDelayedSign, inputDelayedGain,
      inputDelayedIntegratorA_def, inputDelayedIntegratorB_def, vecQuadForm_def, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring

/-- Canonical two-element model enumeration of `inputDelayedProblem.toPrincipalProblem`. -/
def inputDelayedHessianEnum (i : Fin 2) : inputDelayedProblem.toPrincipalProblem.M :=
  ⟨stateFeedbackHessian 1 1 6 (inputDelayedModel i).1 (inputDelayedModel i).2,
    ⟨inputDelayedModel i, ⟨i, rfl⟩, rfl⟩⟩

/-- Explicit `τ = 1`, `γ = 6` synthesis for the uncertain-sign input-delayed integrator
`\eqref{eq:sf:linear:delay:input}` (`tex/examples.tex`, line 14), contrasting with the `τ = 1`
impossibility for `\eqref{eq:sf:linear:delay:state}`: both candidate closed-loop systems are Schur
stable, all `τ = 1` LMI conditions hold, and the minimax state-feedback value is bounded above by
`piecewiseQuadVal` at every initial state `x₀`. -/
theorem exists_tau1_inputDelayed_synthesis (x₀ : Fin 2 → ℝ) :
    (∀ i : Fin 2, (inputDelayedPmat i i).PosDef) ∧
      (∀ i : Fin 2,
        (inputDelayedIntegratorA -
          inputDelayedIntegratorB (inputDelayedSign i) * inputDelayedGain i).IsSchurStable) ∧
      stateFeedbackValue inputDelayedProblem x₀ ≤
        piecewiseQuadVal inputDelayedProblem.toPrincipalProblem inputDelayedHessianEnum
          inputDelayedPmat x₀ 0 ∧
      piecewiseQuadVal inputDelayedProblem.toPrincipalProblem inputDelayedHessianEnum
        inputDelayedPmat x₀ 0 < ⊤ := by
  let P_red := inputDelayedProblem.toPrincipalProblem
  have hH_surj : Function.Surjective inputDelayedHessianEnum := by
    rintro ⟨_, ⟨m, ⟨i, rfl⟩, rfl⟩⟩
    exact ⟨i, rfl⟩
  have hPsymm : ∀ i j, inputDelayedPmat i j = inputDelayedPmat j i := fun i j ↦ by
    simp [inputDelayedPmat_def, eq_comm]
  let Pstep : Fin 1 → Fin 2 → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ j k ↦ inputDelayedPmat j k
  have hsyn := explicit_periodic_synthesis_ceArgmax P_red hH_surj
    (fun i ↦ (posDef_inputDelayedPmat i i).posSemidef) hPsymm inputDelayedGain Nat.one_pos Pstep
    (fun i j k hijk ↦ inputDelayed_lmi_posSemidef i j k hijk)
    (fun _ _ _ _ s ↦ Fin.elim0 s)
    (fun _ j k _ ↦ by simpa [Pstep] using Matrix.PosSemidef.zero) x₀
  refine ⟨fun i ↦ posDef_inputDelayedPmat i i, isSchurStable_inputDelayedGain, ?_,
    piecewiseQuadVal_lt_top P_red inputDelayedHessianEnum inputDelayedPmat x₀ 0⟩
  rw [stateFeedbackValue_eq_principalValue]
  exact (principalValue_eq_valueLimit P_red x₀).trans_le (hsyn.2.2.1 x₀ 0)

end InputDelayedSynthesis

/-! ## Multi-Model Unstable-Plant Output-Feedback Adaptive Control Witness -/

section UnstableOutputFeedbackWitness

/-- Two-model family of open-loop-unstable output-feedback plants with state matrices `A = ±2`,
`B = 1`, `G = 2/3`, `C = 2`, and `D = 1`. -/
noncomputable def unstableOutputModel (i : Fin 2) :
    OutputFeedbackModel (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  A := (2 * inputDelayedSign i) • 1
  B := 1
  G := (2 / 3 : ℝ) • 1
  C := (2 : ℝ) • 1
  D := 1

theorem unstableOutputModel_def (i : Fin 2) :
    unstableOutputModel i =
      { A := (2 * inputDelayedSign i) • 1
        B := 1
        G := (2 / 3 : ℝ) • 1
        C := (2 : ℝ) • 1
        D := 1 } := rfl

/-- Two-model output-feedback minimax adaptive control problem with unstable open-loop dynamics
`A = ±2`, `Q = 1`, `R = 1`, `γ = 2`, and stationary Riccati weight `S₀ = 3`. -/
noncomputable def unstableOutputProblem :
    OutputFeedbackProblem (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  Q := 1
  R := 1
  hQ := Matrix.PosDef.one
  hR := Matrix.PosDef.one
  γ := 2
  hγ := by norm_num
  M := Set.range unstableOutputModel
  nonempty_M := Set.range_nonempty _
  S₀ := fun _ ↦ (3 : ℝ) • 1
  hS₀ := fun _ ↦ (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3)).posSemidef

/-- Canonical two-element enumeration of `unstableOutputProblem.M`. -/
noncomputable def unstableOutputEnum (i : Fin 2) : unstableOutputProblem.M :=
  ⟨unstableOutputModel i, ⟨i, rfl⟩⟩

private lemma fin1_inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine inv_eq_right_inv ?_
  rw [smul_mul_smul, mul_inv_cancel₀ hc, Matrix.mul_one, one_smul]

private lemma not_isSchurStable_unstableOutputModel (i : Fin 2) :
    ¬ (unstableOutputModel i).A.IsSchurStable := by
  intro hS
  rw [Matrix.isSchurStable_iff] at hS
  have hcont : Continuous (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ |M 0 0|) := by fun_prop
  have hzero : |(0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0| = 0 := by simp
  have habs_lim : Tendsto (fun k : ℕ ↦ |((unstableOutputModel i).A ^ k) 0 0|) atTop (𝓝 0) := by
    rw [← hzero]
    exact (hcont.tendsto 0).comp hS
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ |((unstableOutputModel i).A ^ k) 0 0| := fun k ↦ by
    have hpow : (unstableOutputModel i).A ^ k = ((2 * inputDelayedSign i) ^ k) • 1 := by
      simp [unstableOutputModel, smul_pow]
    rw [hpow]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, abs_pow]
    have habs : |2 * inputDelayedSign i| = 2 := by fin_cases i <;> norm_num [inputDelayedSign]
    rw [habs]
    exact one_le_pow₀ (by norm_num)
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' habs_lim hge
  linarith

/-- Every model in `unstableOutputProblem` satisfies `IsRegularOutputFeedbackModel`. -/
theorem isRegular_unstableOutputProblem (m : unstableOutputProblem.M) :
    IsRegularOutputFeedbackModel m.1 := by
  rcases m with ⟨_, ⟨i, rfl⟩⟩
  constructor
  · have hAG : (unstableOutputModel i).A * (unstableOutputModel i).Aᵀ +
        (unstableOutputModel i).G * (unstableOutputModel i).Gᵀ =
        (40 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext r c; fin_cases r; fin_cases c
      fin_cases i <;> norm_num [unstableOutputModel, inputDelayedSign, Matrix.mul_apply]
    rw [hAG]
    exact Matrix.PosDef.one.smul (by norm_num)
  · have hDD : (unstableOutputModel i).D * (unstableOutputModel i).Dᵀ = 1 := by
      simp [unstableOutputModel]
    rw [hDD]
    exact Matrix.PosDef.one

/-- Stationary weight `S₀ = 3` is a stabilizing Riccati fixed point (`X = 18`, `Â = ±1/3`) for
every model in `unstableOutputProblem`. -/
theorem isStabilizingRiccatiFixedPoint_unstableOutputProblem (m : unstableOutputProblem.M) :
    IsStabilizingRiccatiFixedPoint m.1 unstableOutputProblem.Q unstableOutputProblem.γ
      (unstableOutputProblem.S₀ m) := by
  rcases m with ⟨_, ⟨i, rfl⟩⟩
  change IsStabilizingRiccatiFixedPoint (unstableOutputModel i) 1 2 ((3 : ℝ) • 1)
  have hDDinv : ((unstableOutputModel i).D * (unstableOutputModel i).Dᵀ)⁻¹ = 1 := by
    simp [unstableOutputModel]
  have hX : riccatiX (unstableOutputModel i) 1 2 ((3 : ℝ) • 1) = (18 : ℝ) • 1 := by
    rw [riccatiX_def, hDDinv]
    ext r c; fin_cases r; fin_cases c
    norm_num [unstableOutputModel, Matrix.mul_apply]
  have hXinv : (riccatiX (unstableOutputModel i) 1 2 ((3 : ℝ) • 1))⁻¹ = (18 : ℝ)⁻¹ • 1 := by
    rw [hX, fin1_inv_smul_one (by norm_num)]
  refine ⟨⟨Matrix.isSymm_one.smul 3, ?_, ?_⟩, ?_⟩
  · have hSQ : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) - 1 = (2 : ℝ) • 1 := by
      ext r c; fin_cases r; fin_cases c; norm_num
    rw [hSQ]
    exact Matrix.PosDef.one.smul (by norm_num)
  · rw [riccatiNextS_def, hXinv]
    have hinner : (unstableOutputModel i).A * ((18 : ℝ)⁻¹ • 1) * (unstableOutputModel i).Aᵀ +
        ((2 : ℝ) ^ 2)⁻¹ • ((unstableOutputModel i).G * (unstableOutputModel i).Gᵀ) =
        (3 : ℝ)⁻¹ • 1 := by
      ext r c; fin_cases r; fin_cases c
      fin_cases i <;> norm_num [unstableOutputModel, inputDelayedSign, Matrix.mul_apply]
    rw [hinner, fin1_inv_smul_one (by norm_num), inv_inv]
  · rw [hXinv]
    have hAhat : (unstableOutputModel i).A * ((18 : ℝ)⁻¹ • 1) * ((3 : ℝ) • 1) =
        ((inputDelayedSign i / 3 : ℝ)) • 1 := by
      ext r c; fin_cases r; fin_cases c
      fin_cases i <;> norm_num [unstableOutputModel, inputDelayedSign, Matrix.mul_apply]
    rw [hAhat]
    refine Matrix.isSchurStable_smul_one ?_
    fin_cases i <;> norm_num [inputDelayedSign]

/-- Concrete non-degenerate two-model output-feedback adaptive witness with strictly unstable
open-loop dynamics (`A = ±2`, `¬ IsSchurStable`), regular disturbance/noise matrices, and exact
rational stabilizing Riccati fixed point `S = 3` (`X = 18`, `Â = ±1/3`), instantiating the full
adaptive output-feedback reduction (`adaptive_stabilizing_reduction`). -/
theorem unstableOutput_stabilizing_reduction
    (xhat₀ : unstableOutputProblem.M → Fin 1 → ℝ) :
    let z₀ : Fin 2 × Fin 1 → ℝ := fun p ↦ xhat₀ (unstableOutputEnum p.1) p.2
    let P_red := adaptivePrincipalProblem
      (fun i ↦ (unstableOutputEnum i).1)
      unstableOutputProblem.Q unstableOutputProblem.R unstableOutputProblem.γ
      (fun i ↦ unstableOutputProblem.S₀ (unstableOutputEnum i))
      unstableOutputProblem.hQ unstableOutputProblem.hR unstableOutputProblem.hγ
      (fun i ↦ isRegular_unstableOutputProblem (unstableOutputEnum i))
      (fun i ↦ (isStabilizingRiccatiFixedPoint_unstableOutputProblem (unstableOutputEnum i)).1.2.1)
    (∀ i : Fin 2, ¬ (unstableOutputModel i).A.IsSchurStable) ∧
      P_red.Ahat.IsSchurStable ∧
      outputFeedbackValue unstableOutputProblem xhat₀ = principalValue P_red z₀ := by
  intro z₀ P_red
  have hsurj : Function.Surjective unstableOutputEnum := by
    rintro ⟨_, ⟨i, rfl⟩⟩
    exact ⟨i, rfl⟩
  have hadapt := adaptive_stabilizing_reduction unstableOutputProblem xhat₀ unstableOutputEnum
    hsurj isRegular_unstableOutputProblem isStabilizingRiccatiFixedPoint_unstableOutputProblem
  exact ⟨not_isSchurStable_unstableOutputModel, hadapt.1, hadapt.2.2⟩

end UnstableOutputFeedbackWitness

end Papers.arxiv_2409_04115
