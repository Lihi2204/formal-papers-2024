module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raman Goyal, Dhrubajit Chowdhury, Shantanu
   Rane, "System Design Approach for Control of Differentially Private Dynamical Systems",
   arXiv:2403.08065 (v1), https://arxiv.org/abs/2403.08065v1, DOI:
   https://doi.org/10.23919/ACC60939.2024.10644971. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.OutputFeedbackLMI

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Estimator and Dynamic Controller Co-Design for Unstable Differentially Private Systems

This module formalizes the Luenberger-restricted estimator and dynamic output-feedback controller
co-design results for unstable discrete-time linear time-invariant (LTI) systems with input and
output differential privacy noise, under standard Lean axioms:

1. **Luenberger-restricted closed-loop error decoupling**: When the adversary restricts the
   observer dynamics matrix to $\hat{A} = A - \hat{B} C$, transforming the coupled three-block
   state $(x_k, x_k^c, \hat{x}_k)$ into error coordinates $(x_k, x_k^c, e_k)$ with
   $e_k = x_k - \hat{x}_k$ cancels the control-input coupling $B C_c x_k^c$ identically, yielding
   a block-diagonal transition matrix whose Schur stability is equivalent to simultaneous Schur
   stability of the closed-loop controller-plant matrix and the observer error matrix
   $A - \hat{B} C$.
2. **Communication-channel adversary co-design**: Equivalence between the linearized convex LMI
   formulation and the coupled discrete-time Lyapunov covariance inequalities when the adversary
   observes the privacy-perturbed channel output $\bar{y}_k = C x_k + v_k + v_k^p$, together with
   closed-loop and estimation-error Schur stability.
3. **Direct-sensor adversary co-design**: Equivalence between the reduced linearized LMI
   formulation and the discrete-time Lyapunov covariance inequalities when the adversary measures
   $y_k = C x_k + v_k$ directly without output privacy noise $v_k^p$, together with closed-loop and
   estimation-error Schur stability.
4. **Adversary comparison and output-noise monotonicity**: Every feasible design against a
   communication-channel adversary remains feasible against a direct-sensor adversary with
   strictly smaller privacy precision objective $\mathrm{tr}(\Gamma_w) < \mathrm{tr}(\Gamma_w) +
   \mathrm{tr}(\Gamma_v)$, and reducing output privacy noise covariance $V^p = \Gamma_v^{-1}$
   preserves closed-loop feasibility under a direct-sensor adversary.
5. **Two-dimensional open-loop unstable witness**: Explicit joint feasibility witness on an
   open-loop unstable discrete double integrator.

## Main declarations

- `Papers.arxiv_2403_08065.luenbergerClosedLoopErrorA`,
  `Papers.arxiv_2403_08065.luenbergerCoupledA`,
  `Papers.arxiv_2403_08065.luenbergerErrorChangeOfBasis`,
  `Papers.arxiv_2403_08065.luenberger_error_decoupling`,
  `Papers.arxiv_2403_08065.isSchurStable_luenbergerClosedLoopErrorA_iff`,
  `Papers.arxiv_2403_08065.isSchurStable_luenbergerCoupledA_iff`.
- `Papers.arxiv_2403_08065.channelEstBoundLMI`,
  `Papers.arxiv_2403_08065.channelEstGainLMI`,
  `Papers.arxiv_2403_08065.channelEstGainLMI_posDef_iff_observerLMI`,
  `Papers.arxiv_2403_08065.corollary1_equiv`,
  `Papers.arxiv_2403_08065.corollary1_isSchurStable`.
- `Papers.arxiv_2403_08065.sensorEstNoiseInvCov`,
  `Papers.arxiv_2403_08065.sensorEstGainLMI`,
  `Papers.arxiv_2403_08065.sensorEstGainLMI_posDef_iff_observerLMI`,
  `Papers.arxiv_2403_08065.corollary2_equiv`,
  `Papers.arxiv_2403_08065.corollary2_isSchurStable`.
- `Papers.arxiv_2403_08065.corollary1_implies_corollary2`,
  `Papers.arxiv_2403_08065.directSensor_outputNoise_monotone`,
  `Papers.arxiv_2403_08065.exists_corollary1_and_corollary2_feasible_fin_two`.

## Source correspondence

Formalizes Section 4.3 ("Estimator for unstable systems") and the accompanying adversary
comparison in Section 5 of `main.tex`:
- Luenberger-restricted observer error decoupling (`luenbergerClosedLoopErrorA`,
  `luenberger_error_decoupling`, `isSchurStable_luenbergerClosedLoopErrorA_iff`).
- Communication-channel adversary unstable-system co-design (`channelEstBoundLMI`,
  `channelEstGainLMI`, `corollary1_equiv`, `corollary1_isSchurStable`).
- Direct-sensor adversary unstable-system co-design (`sensorEstGainLMI`, `corollary2_equiv`,
  `corollary2_isSchurStable`).
- Adversary comparison, output-noise dominance, and unstable double-integrator feasibility
  (`corollary1_implies_corollary2`, `directSensor_outputNoise_monotone`,
  `exists_corollary1_and_corollary2_feasible_fin_two`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Filter
open scoped Matrix Topology

namespace Papers.arxiv_2403_08065

/-! ### Luenberger-Restricted Closed-Loop Dynamics and Error Decoupling -/

section LuenbergerErrorDecoupling

variable {nₓ nᵤ n_y : Type*}

/-- Augmented state-error transition matrix in coordinates `(x_k, x_k^c, e_k)` with
`e_k = x_k - x_hat_k` when the observer matrix is restricted to `A_hat = A - B_hat * C`:
`fromBlocks (Dynamics.closedLoopAugA A B C A_c B_c C_c) 0 0 (A - B_hat * C)`. -/
@[expose] def luenbergerClosedLoopErrorA [Fintype nᵤ] [Fintype n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    Matrix ((nₓ ⊕ nₓ) ⊕ nₓ) ((nₓ ⊕ nₓ) ⊕ nₓ) ℝ :=
  fromBlocks (Dynamics.closedLoopAugA A B C A_c B_c C_c) 0 0 (A - B_hat * C)

/-- Definitional unfolding of `luenbergerClosedLoopErrorA`. -/
theorem luenbergerClosedLoopErrorA_def [Fintype nᵤ] [Fintype n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    luenbergerClosedLoopErrorA A B C A_c B_c C_c B_hat =
      fromBlocks (Dynamics.closedLoopAugA A B C A_c B_c C_c) 0 0 (A - B_hat * C) := rfl

/-- Block evaluation of `luenbergerClosedLoopErrorA`. -/
@[simp, grind =]
theorem luenbergerClosedLoopErrorA_apply [Fintype nᵤ] [Fintype n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    luenbergerClosedLoopErrorA A B C A_c B_c C_c B_hat =
      fromBlocks (Dynamics.closedLoopAugA A B C A_c B_c C_c) 0 0 (A - B_hat * C) := rfl

/-- Coupled three-block state transition matrix in original coordinates `(x_k, x_k^c, x_hat_k)`
for the plant, dynamic output-feedback controller `u_k = C_c x_k^c`, and Luenberger-restricted
observer `x_hat_{k+1} = (A - B_hat * C) x_hat_k + B C_c x_k^c + B_hat y_k^a`. -/
@[expose] def luenbergerCoupledA [Fintype nᵤ] [Fintype n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    Matrix ((nₓ ⊕ nₓ) ⊕ nₓ) ((nₓ ⊕ nₓ) ⊕ nₓ) ℝ :=
  fromBlocks (Dynamics.closedLoopAugA A B C A_c B_c C_c) 0
    (fromCols (B_hat * C) (B * C_c)) (A - B_hat * C)

/-- Definitional unfolding of `luenbergerCoupledA`. -/
theorem luenbergerCoupledA_def [Fintype nᵤ] [Fintype n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    luenbergerCoupledA A B C A_c B_c C_c B_hat =
      fromBlocks (Dynamics.closedLoopAugA A B C A_c B_c C_c) 0
        (fromCols (B_hat * C) (B * C_c)) (A - B_hat * C) := rfl

/-- Block evaluation of `luenbergerCoupledA`. -/
@[simp, grind =]
theorem luenbergerCoupledA_apply [Fintype nᵤ] [Fintype n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    luenbergerCoupledA A B C A_c B_c C_c B_hat =
      fromBlocks (Dynamics.closedLoopAugA A B C A_c B_c C_c) 0
        (fromCols (B_hat * C) (B * C_c)) (A - B_hat * C) := rfl

/-- Involutive block-triangular change-of-coordinates matrix mapping `(x, x_c, x_hat)` to
`(x, x_c, x - x_hat)`. -/
@[expose] def luenbergerErrorChangeOfBasis [DecidableEq nₓ] :
    Matrix ((nₓ ⊕ nₓ) ⊕ nₓ) ((nₓ ⊕ nₓ) ⊕ nₓ) ℝ :=
  fromBlocks 1 0 (fromCols 1 0) (-1)

/-- Definitional unfolding of `luenbergerErrorChangeOfBasis`. -/
theorem luenbergerErrorChangeOfBasis_def [DecidableEq nₓ] :
    (luenbergerErrorChangeOfBasis : Matrix ((nₓ ⊕ nₓ) ⊕ nₓ) ((nₓ ⊕ nₓ) ⊕ nₓ) ℝ) =
      fromBlocks 1 0 (fromCols 1 0) (-1) := rfl

/-- Block evaluation of `luenbergerErrorChangeOfBasis`. -/
@[simp, grind =]
theorem luenbergerErrorChangeOfBasis_apply [DecidableEq nₓ] :
    (luenbergerErrorChangeOfBasis : Matrix ((nₓ ⊕ nₓ) ⊕ nₓ) ((nₓ ⊕ nₓ) ⊕ nₓ) ℝ) =
      fromBlocks 1 0 (fromCols 1 0) (-1) := rfl

/-- `luenbergerErrorChangeOfBasis` is self-inverse (`T * T = 1`). -/
theorem luenbergerErrorChangeOfBasis_mul_self [Fintype nₓ] [DecidableEq nₓ] :
    (luenbergerErrorChangeOfBasis : Matrix ((nₓ ⊕ nₓ) ⊕ nₓ) ((nₓ ⊕ nₓ) ⊕ nₓ) ℝ) *
      luenbergerErrorChangeOfBasis = 1 := by
  rw [luenbergerErrorChangeOfBasis_apply, fromBlocks_multiply]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq]

/-- `luenbergerErrorChangeOfBasis` is invertible with inverse equal to itself. -/
theorem isUnit_luenbergerErrorChangeOfBasis [Fintype nₓ] [DecidableEq nₓ] :
    IsUnit (luenbergerErrorChangeOfBasis : Matrix ((nₓ ⊕ nₓ) ⊕ nₓ) ((nₓ ⊕ nₓ) ⊕ nₓ) ℝ) :=
  isUnit_iff_exists_inv.mpr ⟨_, luenbergerErrorChangeOfBasis_mul_self⟩

/-- **Luenberger-restricted estimator error decoupling**: transforming the coupled three-block
dynamics `luenbergerCoupledA` via the invertible basis change `(x, x_c, x_hat) ↦ (x, x_c, x -
x_hat)` cancels the control-input term `B * C_c * x_k^c` identically and produces the
block-diagonal transition matrix `luenbergerClosedLoopErrorA`. -/
theorem luenberger_error_decoupling [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [DecidableEq nₓ]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    luenbergerErrorChangeOfBasis * luenbergerCoupledA A B C A_c B_c C_c B_hat *
        luenbergerErrorChangeOfBasis =
      luenbergerClosedLoopErrorA A B C A_c B_c C_c B_hat := by
  rw [luenbergerErrorChangeOfBasis_apply, luenbergerCoupledA_apply,
    luenbergerClosedLoopErrorA_apply, Dynamics.closedLoopAugA_apply,
    fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · rw [fromCols_mul_fromBlocks]
    ext i (j | j)
    · simp; ring
    · simp
  · simp

private lemma pow_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M₁ : Matrix α α ℝ) (M₂ : Matrix β β ℝ) (k : ℕ) :
    (fromBlocks M₁ (0 : Matrix α β ℝ) 0 M₂) ^ k = fromBlocks (M₁ ^ k) 0 0 (M₂ ^ k) := by
  induction k with
  | zero => simp [fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih, fromBlocks_multiply, pow_succ, pow_succ]
    simp

private lemma isSchurStable_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M₁ : Matrix α α ℝ) (M₂ : Matrix β β ℝ) :
    (fromBlocks M₁ (0 : Matrix α β ℝ) 0 M₂).IsSchurStable ↔
      M₁.IsSchurStable ∧ M₂.IsSchurStable := by
  rw [isSchurStable_iff, isSchurStable_iff, isSchurStable_iff]
  refine ⟨fun h ↦ ⟨tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_,
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  · simpa [pow_fromBlocks_diag] using
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h) (Sum.inl i))) (Sum.inl j)
  · simpa [pow_fromBlocks_diag] using
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h) (Sum.inr i))) (Sum.inr j)
  · rcases i with i | i <;> rcases j with j | j
    · simpa [pow_fromBlocks_diag] using
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h₁) i)) j
    · simp [pow_fromBlocks_diag]
    · simp [pow_fromBlocks_diag]
    · simpa [pow_fromBlocks_diag] using
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h₂) i)) j

/-- **Schur stability of the decoupled Luenberger closed-loop system**: the augmented error
transition matrix `luenbergerClosedLoopErrorA` is Schur stable if and only if both the
closed-loop controller-plant matrix `Dynamics.closedLoopAugA` and the observer error matrix
`A - B_hat * C` are Schur stable. -/
theorem isSchurStable_luenbergerClosedLoopErrorA_iff
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [DecidableEq nₓ]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    (luenbergerClosedLoopErrorA A B C A_c B_c C_c B_hat).IsSchurStable ↔
      (Dynamics.closedLoopAugA A B C A_c B_c C_c).IsSchurStable ∧
        (A - B_hat * C).IsSchurStable := by
  rw [luenbergerClosedLoopErrorA_apply]
  exact isSchurStable_fromBlocks_diag (Dynamics.closedLoopAugA A B C A_c B_c C_c) (A - B_hat * C)

private lemma pow_involution_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T M : Matrix ι ι ℝ} (hTT : T * T = 1) (k : ℕ) :
    (T * M * T) ^ k = T * (M ^ k) * T := by
  induction k with
  | zero => simpa [pow_zero] using hTT.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (T * M ^ k * T) * (T * M * T)
        = T * M ^ k * (T * T) * M * T := by simp only [Matrix.mul_assoc]
      _ = T * (M ^ k * M) * T := by
          rw [hTT, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- **Schur stability of the coupled three-block Luenberger closed-loop system**: the coupled
transition matrix `luenbergerCoupledA` is Schur stable if and only if both
`Dynamics.closedLoopAugA` and `A - B_hat * C` are Schur stable. -/
theorem isSchurStable_luenbergerCoupledA_iff
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [DecidableEq nₓ]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    (luenbergerCoupledA A B C A_c B_c C_c B_hat).IsSchurStable ↔
      (Dynamics.closedLoopAugA A B C A_c B_c C_c).IsSchurStable ∧
        (A - B_hat * C).IsSchurStable := by
  rw [← isSchurStable_luenbergerClosedLoopErrorA_iff,
    ← luenberger_error_decoupling A B C A_c B_c C_c B_hat, isSchurStable_iff, isSchurStable_iff]
  simp_rw [pow_involution_conj luenbergerErrorChangeOfBasis_mul_self]
  have hcontL : Continuous (fun M : Matrix ((nₓ ⊕ nₓ) ⊕ nₓ) ((nₓ ⊕ nₓ) ⊕ nₓ) ℝ ↦
      luenbergerErrorChangeOfBasis * M) := by fun_prop
  have hcontR : Continuous (fun M : Matrix ((nₓ ⊕ nₓ) ⊕ nₓ) ((nₓ ⊕ nₓ) ⊕ nₓ) ℝ ↦
      M * luenbergerErrorChangeOfBasis) := by fun_prop
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : Tendsto (fun k ↦ luenbergerErrorChangeOfBasis *
        ((luenbergerCoupledA A B C A_c B_c C_c B_hat) ^ k * luenbergerErrorChangeOfBasis))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] using
        hcontL.continuousAt.tendsto.comp (hcontR.continuousAt.tendsto.comp h)
    refine h'.congr' (Eventually.of_forall fun k ↦ ?_)
    simp only [Matrix.mul_assoc]
  · have h' : Tendsto (fun k ↦ luenbergerErrorChangeOfBasis *
        ((luenbergerErrorChangeOfBasis * (luenbergerCoupledA A B C A_c B_c C_c B_hat) ^ k *
          luenbergerErrorChangeOfBasis) * luenbergerErrorChangeOfBasis))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] using
        hcontL.continuousAt.tendsto.comp (hcontR.continuousAt.tendsto.comp h)
    refine h'.congr' (Eventually.of_forall fun k ↦ ?_)
    calc luenbergerErrorChangeOfBasis *
          ((luenbergerErrorChangeOfBasis * (luenbergerCoupledA A B C A_c B_c C_c B_hat) ^ k *
            luenbergerErrorChangeOfBasis) * luenbergerErrorChangeOfBasis)
        = (luenbergerErrorChangeOfBasis * luenbergerErrorChangeOfBasis) *
            ((luenbergerCoupledA A B C A_c B_c C_c B_hat) ^ k *
              (luenbergerErrorChangeOfBasis * luenbergerErrorChangeOfBasis)) := by
          simp only [Matrix.mul_assoc]
      _ = (luenbergerCoupledA A B C A_c B_c C_c B_hat) ^ k := by
          rw [luenbergerErrorChangeOfBasis_mul_self, Matrix.one_mul, Matrix.mul_one]

end LuenbergerErrorDecoupling

/-! ### Communication-Channel Adversary Unstable-System Co-Design -/

section CommunicationChannelAdversary

variable {nₓ nᵤ n_y n_w n_z : Type*}

/-- Linearized estimator error covariance upper-bound LMI `fromBlocks E_bar 1 1 Y_hat`
enforcing `E = Y_hat⁻¹ < E_bar`. -/
@[expose] def channelEstBoundLMI [DecidableEq nₓ] (E_bar Y_hat : Matrix nₓ nₓ ℝ) :
    Matrix (nₓ ⊕ nₓ) (nₓ ⊕ nₓ) ℝ :=
  fromBlocks E_bar 1 1 Y_hat

/-- Definitional unfolding of `channelEstBoundLMI`. -/
theorem channelEstBoundLMI_def [DecidableEq nₓ] (E_bar Y_hat : Matrix nₓ nₓ ℝ) :
    channelEstBoundLMI E_bar Y_hat = fromBlocks E_bar 1 1 Y_hat := rfl

/-- Block evaluation of `channelEstBoundLMI`. -/
@[simp, grind =]
theorem channelEstBoundLMI_apply [DecidableEq nₓ] (E_bar Y_hat : Matrix nₓ nₓ ℝ) :
    channelEstBoundLMI E_bar Y_hat = fromBlocks E_bar 1 1 Y_hat := rfl

/-- For positive definite `Y_hat`, `channelEstBoundLMI E_bar Y_hat` is positive definite if and
only if `E_bar - Y_hat⁻¹` is positive definite. -/
theorem channelEstBoundLMI_posDef_iff [Fintype nₓ] [DecidableEq nₓ]
    (E_bar Y_hat : Matrix nₓ nₓ ℝ) (hY : Y_hat.PosDef) :
    (channelEstBoundLMI E_bar Y_hat).PosDef ↔ (E_bar - Y_hat⁻¹).PosDef := by
  rw [channelEstBoundLMI_apply]
  exact Dynamics.observerErrorBoundLMI_posDef_iff E_bar Y_hat hY

/-- Linearized Luenberger observer error covariance LMI for an unstable system under a
communication-channel adversary observing `y_k^a = y_bar_k = C x_k + v_k + v_k^p`. -/
@[expose] def channelEstGainLMI [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    Matrix ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)))
      ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y))) ℝ :=
  let B₁₃ := fromCols (Y_hat * fromCols D B) (fromCols Z_hat Z_hat)
  fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C) (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat)
    (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) (Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v)

/-- Definitional unfolding of `channelEstGainLMI`. -/
theorem channelEstGainLMI_def [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v =
      let B₁₃ := fromCols (Y_hat * fromCols D B) (fromCols Z_hat Z_hat)
      fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C) (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat)
        (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) (Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v) := rfl

/-- Block evaluation of `channelEstGainLMI`. -/
@[simp, grind =]
theorem channelEstGainLMI_apply [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v =
      let B₁₃ := fromCols (Y_hat * fromCols D B) (fromCols Z_hat Z_hat)
      fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C) (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat)
        (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) (Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v) := rfl

/-- Sign-flip congruence equivalence relating `channelEstGainLMI` to `Dynamics.observerLMI`. -/
theorem channelEstGainLMI_posDef_iff_observerLMI
    [Fintype nₓ] [Finite nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    (channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v).PosDef ↔
      (Dynamics.observerLMI A (fromRows C (0 : Matrix n_y nₓ ℝ)) (fromCols D B) Y_hat
        (fromCols Z_hat Z_hat) (Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v)).PosDef := by
  cases nonempty_fintype nᵤ
  classical
  let J : Matrix ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ :=
    fromBlocks 1 0 0 (-1)
  let P : Matrix ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)))
      ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y))) ℝ :=
    fromBlocks 1 0 0 J
  have hJ_tr : Jᵀ = J := by
    dsimp [J]
    rw [fromBlocks_transpose]
    simp
  have hJJ : J * J = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  have hPP : P * P = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp [hJJ]
  have hP_unit : IsUnit P := isUnit_iff_exists_inv.mpr ⟨P, hPP⟩
  have hconj :
      Pᵀ * channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v * P =
        Dynamics.observerLMI A (fromRows C (0 : Matrix n_y nₓ ℝ)) (fromCols D B) Y_hat
          (fromCols Z_hat Z_hat) (Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v) := by
    let B₁₃ := fromCols (fromCols (Y_hat * D) (Y_hat * B)) (fromCols Z_hat Z_hat)
    have hB₁₃J :
        B₁₃ * J = fromCols (fromCols (Y_hat * D) (Y_hat * B)) (fromCols (-Z_hat) (-Z_hat)) := by
      dsimp [B₁₃, J]
      rw [fromCols_mul_fromBlocks]
      simp
    have hJtrB₁₃ :
        J * B₁₃ᵀ =
          (fromCols (fromCols (Y_hat * D) (Y_hat * B)) (fromCols (-Z_hat) (-Z_hat)))ᵀ := by
      rw [← hJ_tr, ← transpose_mul, hB₁₃J]
    have hJWJ : J * Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v * J =
        Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v := by
      rw [Dynamics.closedLoopNoiseCov_apply]
      dsimp [J]
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp
    have hZC : fromCols Z_hat Z_hat * fromRows C (0 : Matrix n_y nₓ ℝ) = Z_hat * C := by
      rw [fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
    have hCTZT : (fromRows C (0 : Matrix n_y nₓ ℝ))ᵀ * (fromCols Z_hat Z_hat)ᵀ =
        Cᵀ * Z_hatᵀ := by
      rw [← transpose_mul, hZC, transpose_mul]
    rw [channelEstGainLMI_apply, Dynamics.observerLMI_apply]
    dsimp only [P]
    rw [fromBlocks_transpose, hJ_tr, fromBlocks_multiply]
    simp only [transpose_one, transpose_zero, Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, Matrix.mul_fromCols]
    dsimp [B₁₃] at hB₁₃J hJtrB₁₃
    rw [fromRows_mul, hB₁₃J, hJtrB₁₃, hJWJ]
    simp [hZC, hCTZT]
  have hiff := (hP_unit.posDef_star_left_conjugate_iff
    (x := channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v)).symm
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hconj] at hiff

private lemma channelEstGainLMI_posDef_iff_lyapunov
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ) (B_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hY : Y_hat.PosDef) (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hB : B_hat = Y_hat⁻¹ * Z_hat) :
    let E := Y_hat⁻¹
    (channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v).PosDef ↔
      (E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ -
        D * W * Dᵀ - B * Γ_w⁻¹ * Bᵀ - B_hat * V * B_hatᵀ - B_hat * Γ_v⁻¹ * B_hatᵀ).PosDef := by
  intro E
  cases hY.isUnit.nonempty_invertible
  cases hW.isUnit.nonempty_invertible
  cases hV.isUnit.nonempty_invertible
  cases hΓw.isUnit.nonempty_invertible
  cases hΓv.isUnit.nonempty_invertible
  let W_inv := Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v
  let W_cl := Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹
  have hW_inv : W_inv.PosDef := Dynamics.posDef_closedLoopNoiseCov hW.inv hΓw hV.inv hΓv
  have hZ_aug : fromCols Z_hat Z_hat = Y_hat * fromCols B_hat B_hat := by
    rw [Matrix.mul_fromCols, hB, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hobs := Dynamics.observerLMI_posDef_iff_lyapunov A (fromRows C (0 : Matrix n_y nₓ ℝ))
    (fromCols D B) Y_hat (fromCols Z_hat Z_hat) (fromCols B_hat B_hat) W_inv hY hW_inv hZ_aug
  dsimp only at hobs
  rw [channelEstGainLMI_posDef_iff_observerLMI, hobs]
  have hBC : fromCols B_hat B_hat * fromRows C (0 : Matrix n_y nₓ ℝ) = B_hat * C := by
    rw [fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have hWinv_eq : W_inv⁻¹ = W_cl := by
    refine Matrix.inv_eq_right_inv ?_
    change Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v *
        Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹ = 1
    rw [Dynamics.closedLoopNoiseCov_apply, Dynamics.closedLoopNoiseCov_apply,
      fromBlocks_multiply, ← fromBlocks_one]
    simp [fromBlocks_multiply, ← fromBlocks_one, Matrix.inv_mul_of_invertible,
      Matrix.mul_inv_of_invertible]
  have hnoise :
      Dynamics.observerNoiseMat (fromCols D B) (fromCols B_hat B_hat) * W_inv⁻¹ *
          (Dynamics.observerNoiseMat (fromCols D B) (fromCols B_hat B_hat))ᵀ =
        D * W * Dᵀ + B * Γ_w⁻¹ * Bᵀ + B_hat * V * B_hatᵀ + B_hat * Γ_v⁻¹ * B_hatᵀ := by
    rw [hWinv_eq, Dynamics.observerNoiseMat_apply]
    change fromCols (fromCols D B) (-fromCols B_hat B_hat) *
        Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹ *
        (fromCols (fromCols D B) (-fromCols B_hat B_hat))ᵀ = _
    rw [Dynamics.closedLoopNoiseCov_apply]
    have hL : fromCols (fromCols D B) (fromCols (-B_hat) (-B_hat)) *
        fromBlocks (fromBlocks W 0 0 Γ_w⁻¹) 0 0 (fromBlocks V 0 0 Γ_v⁻¹) =
        fromCols (fromCols (D * W) (B * Γ_w⁻¹))
          (fromCols (-(B_hat * V)) (-(B_hat * Γ_v⁻¹))) := by
      rw [fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add]
      rw [fromCols_mul_fromBlocks, fromCols_mul_fromBlocks]
      simp
    rw [show -fromCols B_hat B_hat = fromCols (-B_hat) (-B_hat) by ext i (j | j) <;> simp]
    rw [hL, transpose_fromCols, transpose_fromCols, transpose_fromCols, transpose_neg]
    rw [fromCols_mul_fromRows, fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    abel
  rw [hBC, hnoise]
  have heq :
      Y_hat⁻¹ - (A - B_hat * C) * Y_hat⁻¹ * (A - B_hat * C)ᵀ -
          (D * W * Dᵀ + B * Γ_w⁻¹ * Bᵀ + B_hat * V * B_hatᵀ + B_hat * Γ_v⁻¹ * B_hatᵀ) =
        E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ -
          D * W * Dᵀ - B * Γ_w⁻¹ * Bᵀ - B_hat * V * B_hatᵀ - B_hat * Γ_v⁻¹ * B_hatᵀ := by
    dsimp [E]
    abel
  rw [heq]

/-- **Unstable-system co-design under communication-channel adversary**: when the adversary
observes `y_k^a = y_bar_k = C x_k + v_k + v_k^p` and restricts the estimator transition matrix to
`A_hat = A - B_hat * C`, strict positive definiteness of the four co-design LMIs is equivalent
to the coupled closed-loop state covariance Lyapunov inequality, closed-loop performance bound,
observer error covariance bound, and observer error covariance Lyapunov inequality. -/
theorem corollary1_equiv
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w] [Finite n_z]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (Z_bar : Matrix n_z n_z ℝ) (E_bar : Matrix nₓ nₓ ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hY_hat : Y_hat.PosDef) (hS : IsUnit S) (hU : IsUnit U) (hYX : Y * X + S * U = 1) :
    let B_c := S⁻¹ * F
    let C_c := L * U⁻¹
    let A_c := S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹
    let X_cl := Dynamics.closedLoopAugX X Y S U
    let A_cl := Dynamics.closedLoopAugA A B C A_c B_c C_c
    let B_cl := Dynamics.closedLoopAugB D B B_c
    let C_cl := Dynamics.closedLoopAugC C_z
    let W_cl := Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹
    let B_hat := Y_hat⁻¹ * Z_hat
    let E := Y_hat⁻¹
    (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelEstBoundLMI E_bar Y_hat).PosDef ∧
      (channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v).PosDef ↔
    (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef ∧
      X_cl.PosDef ∧
      (Z_bar - C_cl * X_cl * C_clᵀ).PosDef ∧
      (E_bar - E).PosDef ∧
      (E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ -
        D * W * Dᵀ - B * Γ_w⁻¹ * Bᵀ - B_hat * V * B_hatᵀ - B_hat * Γ_v⁻¹ * B_hatᵀ).PosDef := by
  intro B_c C_c A_c X_cl A_cl B_cl C_cl W_cl B_hat E
  have hgain := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y S U Q F L
    W Γ_w⁻¹ V Γ_v⁻¹ hX hY hW hΓw.inv hV hΓv.inv hS hU hYX
  dsimp only at hgain
  have hbound := channelEstBoundLMI_posDef_iff E_bar Y_hat hY_hat
  have hest := channelEstGainLMI_posDef_iff_lyapunov A B C D Y_hat Z_hat B_hat W V Γ_w Γ_v
    hY_hat hW hV hΓw hΓv rfl
  dsimp only at hest
  refine ⟨fun ⟨hg, hp, hb, he⟩ ↦ ?_, fun ⟨hlyap, hX_cl, hp, hb, he⟩ ↦ ?_⟩
  · obtain ⟨hlyap, hX_cl⟩ := hgain.mp hg
    have hperf := (Dynamics.closedLoopPerfLMI_posDef_iff Z_bar C_z X Y S U
      hX hY hS hYX hX_cl).mp hp
    exact ⟨hlyap, hX_cl, hperf, hbound.mp hb, hest.mp he⟩
  · have hperf := (Dynamics.closedLoopPerfLMI_posDef_iff Z_bar C_z X Y S U
      hX hY hS hYX hX_cl).mpr hp
    exact ⟨hgain.mpr ⟨hlyap, hX_cl⟩, hperf, hbound.mpr hb, hest.mpr he⟩

/-- **Schur stability under communication-channel adversary co-design**: any feasible solution of
the communication-channel co-design LMIs yields a Schur-stable closed-loop controller-plant
matrix `A_cl`, a Schur-stable observer error matrix `A - B_hat * C`, and a Schur-stable
decoupled three-block transition matrix `luenbergerClosedLoopErrorA`. -/
theorem corollary1_isSchurStable
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hY_hat : Y_hat.PosDef) (hS : IsUnit S) (hU : IsUnit U) (hYX : Y * X + S * U = 1)
    (hgain : (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef)
    (hest : (channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v).PosDef) :
    let B_c := S⁻¹ * F
    let C_c := L * U⁻¹
    let A_c := S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹
    let B_hat := Y_hat⁻¹ * Z_hat
    (Dynamics.closedLoopAugA A B C A_c B_c C_c).IsSchurStable ∧
      (A - B_hat * C).IsSchurStable ∧
      (luenbergerClosedLoopErrorA A B C A_c B_c C_c B_hat).IsSchurStable := by
  intro B_c C_c A_c B_hat
  have hgain_iff := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y S U Q F L
    W Γ_w⁻¹ V Γ_v⁻¹ hX hY hW hΓw.inv hV hΓv.inv hS hU hYX
  dsimp only at hgain_iff
  obtain ⟨hlyap, hX_cl⟩ := hgain_iff.mp hgain
  have hW_cl : (Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹).PosSemidef :=
    (Dynamics.posDef_closedLoopNoiseCov hW hΓw.inv hV hΓv.inv).posSemidef
  have hA_cl := Dynamics.isSchurStable_closedLoopAugA_of_lyapunov hX_cl hW_cl hlyap
  cases hY_hat.isUnit.nonempty_invertible
  have hZ_aug : fromCols Z_hat Z_hat = Y_hat * fromCols B_hat B_hat := by
    rw [Matrix.mul_fromCols]
    simp [B_hat, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible]
  have hW_inv : (Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v).PosDef :=
    Dynamics.posDef_closedLoopNoiseCov hW.inv hΓw hV.inv hΓv
  have herr_aug := Dynamics.isSchurStable_sub_mul_of_observerLMI A
    (fromRows C (0 : Matrix n_y nₓ ℝ)) (fromCols D B) Y_hat (fromCols Z_hat Z_hat)
    (fromCols B_hat B_hat) (Dynamics.closedLoopNoiseCov W⁻¹ Γ_w V⁻¹ Γ_v) hY_hat hW_inv hZ_aug
    (channelEstGainLMI_posDef_iff_observerLMI A B C D Y_hat Z_hat W V Γ_w Γ_v |>.mp hest)
  have hBC : fromCols B_hat B_hat * fromRows C (0 : Matrix n_y nₓ ℝ) = B_hat * C := by
    rw [fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  rw [hBC] at herr_aug
  exact ⟨hA_cl, herr_aug,
    (isSchurStable_luenbergerClosedLoopErrorA_iff A B C A_c B_c C_c B_hat).mpr
      ⟨hA_cl, herr_aug⟩⟩

end CommunicationChannelAdversary

/-! ### Direct-Sensor Adversary Unstable-System Co-Design -/

section DirectSensorAdversary

variable {nₓ nᵤ n_y n_w n_z : Type*}

/-- Block-diagonal inverse noise covariance `blockDiag(blockDiag(W⁻¹, Γ_w), V⁻¹)` for the
direct-sensor adversary observer LMI (omitting `Γ_v`). -/
@[expose] def sensorEstNoiseInvCov (W_inv : Matrix n_w n_w ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ)
    (V_inv : Matrix n_y n_y ℝ) :
    Matrix ((n_w ⊕ nᵤ) ⊕ n_y) ((n_w ⊕ nᵤ) ⊕ n_y) ℝ :=
  fromBlocks (fromBlocks W_inv 0 0 Γ_w) 0 0 V_inv

/-- Definitional unfolding of `sensorEstNoiseInvCov`. -/
theorem sensorEstNoiseInvCov_def (W_inv : Matrix n_w n_w ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ)
    (V_inv : Matrix n_y n_y ℝ) :
    sensorEstNoiseInvCov W_inv Γ_w V_inv =
      fromBlocks (fromBlocks W_inv 0 0 Γ_w) 0 0 V_inv := rfl

/-- Block evaluation of `sensorEstNoiseInvCov`. -/
@[simp, grind =]
theorem sensorEstNoiseInvCov_apply (W_inv : Matrix n_w n_w ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ)
    (V_inv : Matrix n_y n_y ℝ) :
    sensorEstNoiseInvCov W_inv Γ_w V_inv =
      fromBlocks (fromBlocks W_inv 0 0 Γ_w) 0 0 V_inv := rfl

private lemma posDef_sensorEstNoiseInvCov [Finite n_w] [Finite nᵤ] [Finite n_y]
    {W_inv : Matrix n_w n_w ℝ} {Γ_w : Matrix nᵤ nᵤ ℝ} {V_inv : Matrix n_y n_y ℝ}
    (hW : W_inv.PosDef) (hΓw : Γ_w.PosDef) (hV : V_inv.PosDef) :
    (sensorEstNoiseInvCov W_inv Γ_w V_inv).PosDef := by
  cases nonempty_fintype n_w
  cases nonempty_fintype nᵤ
  cases nonempty_fintype n_y
  classical
  have h1 : (fromBlocks W_inv (0 : Matrix n_w nᵤ ℝ) 0 Γ_w).PosDef := by
    have hz : (0 : Matrix nᵤ n_w ℝ) = (0 : Matrix n_w nᵤ ℝ)ᵀ := transpose_zero.symm
    rw [hz, PosDef.fromBlocks₂₂_posDef W_inv 0 hΓw]
    simpa using hW
  have hz2 : (0 : Matrix n_y (n_w ⊕ nᵤ) ℝ) = (0 : Matrix (n_w ⊕ nᵤ) n_y ℝ)ᵀ :=
    transpose_zero.symm
  rw [sensorEstNoiseInvCov_apply, hz2, PosDef.fromBlocks₂₂_posDef _ 0 hV]
  simpa using h1

/-- Linearized Luenberger observer error covariance LMI for an unstable system under a
direct-sensor adversary measuring `y_k^a = y_k = C x_k + v_k` directly. -/
@[expose] def sensorEstGainLMI [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ) :
    Matrix ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ n_y)) ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ n_y)) ℝ :=
  let B₁₃ := fromCols (Y_hat * fromCols D B) Z_hat
  fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C) (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat)
    (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) (sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹)

/-- Definitional unfolding of `sensorEstGainLMI`. -/
theorem sensorEstGainLMI_def [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ) :
    sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w =
      let B₁₃ := fromCols (Y_hat * fromCols D B) Z_hat
      fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C) (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat)
        (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) (sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹) := rfl

/-- Block evaluation of `sensorEstGainLMI`. -/
@[simp, grind =]
theorem sensorEstGainLMI_apply [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ) :
    sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w =
      let B₁₃ := fromCols (Y_hat * fromCols D B) Z_hat
      fromBlocks (fromBlocks Y_hat (Y_hat * A - Z_hat * C) (Aᵀ * Y_hat - Cᵀ * Z_hatᵀ) Y_hat)
        (fromRows B₁₃ 0) (fromCols B₁₃ᵀ 0) (sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹) := rfl

/-- Sign-flip congruence equivalence relating `sensorEstGainLMI` to `Dynamics.observerLMI`. -/
theorem sensorEstGainLMI_posDef_iff_observerLMI
    [Fintype nₓ] [Finite nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ) :
    (sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w).PosDef ↔
      (Dynamics.observerLMI A C (fromCols D B) Y_hat Z_hat
        (sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹)).PosDef := by
  cases nonempty_fintype nᵤ
  classical
  let J : Matrix ((n_w ⊕ nᵤ) ⊕ n_y) ((n_w ⊕ nᵤ) ⊕ n_y) ℝ := fromBlocks 1 0 0 (-1)
  let P : Matrix ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ n_y))
      ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ n_y)) ℝ :=
    fromBlocks 1 0 0 J
  have hJ_tr : Jᵀ = J := by
    dsimp [J]
    rw [fromBlocks_transpose]
    simp
  have hJJ : J * J = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  have hPP : P * P = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp [hJJ]
  have hP_unit : IsUnit P := isUnit_iff_exists_inv.mpr ⟨P, hPP⟩
  have hconj :
      Pᵀ * sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w * P =
        Dynamics.observerLMI A C (fromCols D B) Y_hat Z_hat
          (sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹) := by
    let B₁₃ := fromCols (fromCols (Y_hat * D) (Y_hat * B)) Z_hat
    have hB₁₃J : B₁₃ * J = fromCols (fromCols (Y_hat * D) (Y_hat * B)) (-Z_hat) := by
      dsimp [B₁₃, J]
      rw [fromCols_mul_fromBlocks]
      simp
    have hJtrB₁₃ : J * B₁₃ᵀ = (fromCols (fromCols (Y_hat * D) (Y_hat * B)) (-Z_hat))ᵀ := by
      rw [← hJ_tr, ← transpose_mul, hB₁₃J]
    have hJWJ : J * sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹ * J =
        sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹ := by
      rw [sensorEstNoiseInvCov_apply]
      dsimp [J]
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp
    rw [sensorEstGainLMI_apply, Dynamics.observerLMI_apply]
    dsimp only [P]
    rw [fromBlocks_transpose, hJ_tr, fromBlocks_multiply]
    simp only [transpose_one, transpose_zero, Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, Matrix.mul_fromCols]
    dsimp [B₁₃] at hB₁₃J hJtrB₁₃
    rw [fromRows_mul, hB₁₃J, hJtrB₁₃, hJWJ]
    simp
  have hiff := (hP_unit.posDef_star_left_conjugate_iff
    (x := sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w)).symm
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hconj] at hiff

private lemma sensorEstGainLMI_posDef_iff_lyapunov
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ) (B_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ)
    (hY : Y_hat.PosDef) (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef)
    (hB : B_hat = Y_hat⁻¹ * Z_hat) :
    let E := Y_hat⁻¹
    (sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w).PosDef ↔
      (E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ -
        D * W * Dᵀ - B * Γ_w⁻¹ * Bᵀ - B_hat * V * B_hatᵀ).PosDef := by
  intro E
  cases hY.isUnit.nonempty_invertible
  cases hW.isUnit.nonempty_invertible
  cases hV.isUnit.nonempty_invertible
  cases hΓw.isUnit.nonempty_invertible
  let W_inv := sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹
  let W_cov := sensorEstNoiseInvCov W Γ_w⁻¹ V
  have hW_inv : W_inv.PosDef := posDef_sensorEstNoiseInvCov hW.inv hΓw hV.inv
  have hZ : Z_hat = Y_hat * B_hat := by
    rw [hB, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hobs := Dynamics.observerLMI_posDef_iff_lyapunov A C (fromCols D B) Y_hat Z_hat B_hat
    W_inv hY hW_inv hZ
  dsimp only at hobs
  rw [sensorEstGainLMI_posDef_iff_observerLMI, hobs]
  have hWinv_eq : W_inv⁻¹ = W_cov := by
    refine Matrix.inv_eq_right_inv ?_
    change sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹ * sensorEstNoiseInvCov W Γ_w⁻¹ V = 1
    rw [sensorEstNoiseInvCov_apply, sensorEstNoiseInvCov_apply,
      fromBlocks_multiply, ← fromBlocks_one]
    simp [fromBlocks_multiply, ← fromBlocks_one, Matrix.inv_mul_of_invertible,
      Matrix.mul_inv_of_invertible]
  have hnoise :
      Dynamics.observerNoiseMat (fromCols D B) B_hat * W_inv⁻¹ *
          (Dynamics.observerNoiseMat (fromCols D B) B_hat)ᵀ =
        D * W * Dᵀ + B * Γ_w⁻¹ * Bᵀ + B_hat * V * B_hatᵀ := by
    rw [hWinv_eq, Dynamics.observerNoiseMat_apply]
    change fromCols (fromCols D B) (-B_hat) * sensorEstNoiseInvCov W Γ_w⁻¹ V *
        (fromCols (fromCols D B) (-B_hat))ᵀ = _
    rw [sensorEstNoiseInvCov_apply]
    have hL : fromCols (fromCols D B) (-B_hat) *
        fromBlocks (fromBlocks W 0 0 Γ_w⁻¹) 0 0 V =
        fromCols (fromCols (D * W) (B * Γ_w⁻¹)) (-(B_hat * V)) := by
      rw [fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add]
      rw [fromCols_mul_fromBlocks]
      simp
    rw [hL, transpose_fromCols, transpose_fromCols, transpose_neg,
      fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [hnoise]
  have heq :
      Y_hat⁻¹ - (A - B_hat * C) * Y_hat⁻¹ * (A - B_hat * C)ᵀ -
          (D * W * Dᵀ + B * Γ_w⁻¹ * Bᵀ + B_hat * V * B_hatᵀ) =
        E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ -
          D * W * Dᵀ - B * Γ_w⁻¹ * Bᵀ - B_hat * V * B_hatᵀ := by
    dsimp [E]
    abel
  rw [heq]

/-- **Unstable-system co-design under direct-sensor adversary**: when the adversary has direct
access to the unperturbed output `y_k^a = y_k = C x_k + v_k`, strict positive definiteness of
the reduced four-LMI co-design system is equivalent to the coupled closed-loop Lyapunov
inequality, performance bound, observer error bound, and direct-sensor observer error covariance
inequality (which omits the `B_hat * Γ_v⁻¹ * B_hatᵀ` noise term). -/
theorem corollary2_equiv
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w] [Finite n_z]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (Z_bar : Matrix n_z n_z ℝ) (E_bar : Matrix nₓ nₓ ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hY_hat : Y_hat.PosDef) (hS : IsUnit S) (hU : IsUnit U) (hYX : Y * X + S * U = 1) :
    let B_c := S⁻¹ * F
    let C_c := L * U⁻¹
    let A_c := S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹
    let X_cl := Dynamics.closedLoopAugX X Y S U
    let A_cl := Dynamics.closedLoopAugA A B C A_c B_c C_c
    let B_cl := Dynamics.closedLoopAugB D B B_c
    let C_cl := Dynamics.closedLoopAugC C_z
    let W_cl := Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹
    let B_hat := Y_hat⁻¹ * Z_hat
    let E := Y_hat⁻¹
    (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelEstBoundLMI E_bar Y_hat).PosDef ∧
      (sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w).PosDef ↔
    (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef ∧
      X_cl.PosDef ∧
      (Z_bar - C_cl * X_cl * C_clᵀ).PosDef ∧
      (E_bar - E).PosDef ∧
      (E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ -
        D * W * Dᵀ - B * Γ_w⁻¹ * Bᵀ - B_hat * V * B_hatᵀ).PosDef := by
  intro B_c C_c A_c X_cl A_cl B_cl C_cl W_cl B_hat E
  have hgain := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y S U Q F L
    W Γ_w⁻¹ V Γ_v⁻¹ hX hY hW hΓw.inv hV hΓv.inv hS hU hYX
  dsimp only at hgain
  have hbound := channelEstBoundLMI_posDef_iff E_bar Y_hat hY_hat
  have hest := sensorEstGainLMI_posDef_iff_lyapunov A B C D Y_hat Z_hat B_hat W V Γ_w
    hY_hat hW hV hΓw rfl
  dsimp only at hest
  refine ⟨fun ⟨hg, hp, hb, he⟩ ↦ ?_, fun ⟨hlyap, hX_cl, hp, hb, he⟩ ↦ ?_⟩
  · obtain ⟨hlyap, hX_cl⟩ := hgain.mp hg
    have hperf := (Dynamics.closedLoopPerfLMI_posDef_iff Z_bar C_z X Y S U
      hX hY hS hYX hX_cl).mp hp
    exact ⟨hlyap, hX_cl, hperf, hbound.mp hb, hest.mp he⟩
  · have hperf := (Dynamics.closedLoopPerfLMI_posDef_iff Z_bar C_z X Y S U
      hX hY hS hYX hX_cl).mpr hp
    exact ⟨hgain.mpr ⟨hlyap, hX_cl⟩, hperf, hbound.mpr hb, hest.mpr he⟩

/-- **Schur stability under direct-sensor adversary co-design**: any feasible solution of the
direct-sensor co-design LMIs yields a Schur-stable closed-loop controller-plant matrix `A_cl`,
a Schur-stable observer error matrix `A - B_hat * C`, and a Schur-stable decoupled three-block
transition matrix `luenbergerClosedLoopErrorA`. -/
theorem corollary2_isSchurStable
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hY_hat : Y_hat.PosDef) (hS : IsUnit S) (hU : IsUnit U) (hYX : Y * X + S * U = 1)
    (hgain : (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef)
    (hest : (sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w).PosDef) :
    let B_c := S⁻¹ * F
    let C_c := L * U⁻¹
    let A_c := S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹
    let B_hat := Y_hat⁻¹ * Z_hat
    (Dynamics.closedLoopAugA A B C A_c B_c C_c).IsSchurStable ∧
      (A - B_hat * C).IsSchurStable ∧
      (luenbergerClosedLoopErrorA A B C A_c B_c C_c B_hat).IsSchurStable := by
  intro B_c C_c A_c B_hat
  have hgain_iff := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y S U Q F L
    W Γ_w⁻¹ V Γ_v⁻¹ hX hY hW hΓw.inv hV hΓv.inv hS hU hYX
  dsimp only at hgain_iff
  obtain ⟨hlyap, hX_cl⟩ := hgain_iff.mp hgain
  have hW_cl : (Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹).PosSemidef :=
    (Dynamics.posDef_closedLoopNoiseCov hW hΓw.inv hV hΓv.inv).posSemidef
  have hA_cl := Dynamics.isSchurStable_closedLoopAugA_of_lyapunov hX_cl hW_cl hlyap
  cases hY_hat.isUnit.nonempty_invertible
  have hZ : Z_hat = Y_hat * B_hat := by
    simp [B_hat, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible]
  have hW_inv : (sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹).PosDef :=
    posDef_sensorEstNoiseInvCov hW.inv hΓw hV.inv
  have herr := Dynamics.isSchurStable_sub_mul_of_observerLMI A C (fromCols D B) Y_hat Z_hat
    B_hat (sensorEstNoiseInvCov W⁻¹ Γ_w V⁻¹) hY_hat hW_inv hZ
    (sensorEstGainLMI_posDef_iff_observerLMI A B C D Y_hat Z_hat W V Γ_w |>.mp hest)
  exact ⟨hA_cl, herr,
    (isSchurStable_luenbergerClosedLoopErrorA_iff A B C A_c B_c C_c B_hat).mpr ⟨hA_cl, herr⟩⟩

end DirectSensorAdversary

/-! ### Adversary Comparison, Output-Noise Monotonicity, and Joint Non-Vacuity Witness -/

section ComparisonAndWitness

variable {nₓ nᵤ n_y n_w n_z : Type*}

private lemma sensorEstGainLMI_eq_submatrix_channelEstGainLMI
    [Fintype nₓ] [Fintype n_y] [Fintype n_w] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    (channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v).submatrix
        (Sum.map id (Sum.map id Sum.inl)) (Sum.map id (Sum.map id Sum.inl)) =
      sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w := by
  ext i j
  rcases i with (i | i) | ((i | i) | i) <;> rcases j with (j | j) | ((j | j) | j) <;>
    simp [channelEstGainLMI_apply, sensorEstGainLMI_apply,
      Dynamics.closedLoopNoiseCov_apply, sensorEstNoiseInvCov_apply]

/-- **Adversary comparison (communication-channel vs. direct-sensor adversary)**: every feasible
solution `(X, Y, Q, F, L, Y_hat, Z_hat, Γ_w, Γ_v)` against a communication-channel adversary
is also feasible against a direct-sensor adversary, and when `n_y` is nonempty and `Γ_v` is
positive definite, the direct-sensor privacy precision trace `Γ_w.trace` is strictly smaller
than `Γ_w.trace + Γ_v.trace`. -/
theorem corollary1_implies_corollary2
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w] [Nonempty n_y]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (Z_bar : Matrix n_z n_z ℝ) (E_bar : Matrix nₓ nₓ ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hΓv : Γ_v.PosDef)
    (hfeas :
      (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelEstBoundLMI E_bar Y_hat).PosDef ∧
      (channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v).PosDef) :
    (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelEstBoundLMI E_bar Y_hat).PosDef ∧
      (sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w).PosDef ∧
      Γ_w.trace < Γ_w.trace + Γ_v.trace := by
  rcases hfeas with ⟨hgain, hperf, hbound, hest⟩
  let ι : ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ n_y)) →
      ((nₓ ⊕ nₓ) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y))) :=
    Sum.map id (Sum.map id Sum.inl)
  have hι : Function.Injective ι :=
    Function.Injective.sumMap Function.injective_id
      (Function.Injective.sumMap Function.injective_id Sum.inl_injective)
  have hsens : (sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w).PosDef := by
    rw [← sensorEstGainLMI_eq_submatrix_channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v]
    exact hest.submatrix hι
  have htr : 0 < Γ_v.trace :=
    Finset.sum_pos (fun i _ ↦ hΓv.diag_pos) Finset.univ_nonempty
  exact ⟨hgain, hperf, hbound, hsens, lt_add_of_pos_right Γ_w.trace htr⟩

/-- **Output-noise variance monotonicity in closed-loop Lyapunov feasibility**: reducing the
output privacy noise covariance from `V_p₁ = Γ_v₁⁻¹` to `V_p₂ = Γ_v₂⁻¹` (`(Γ_v₁⁻¹ -
Γ_v₂⁻¹).PosSemidef`) preserves strict feasibility of the closed-loop discrete-time Lyapunov
covariance inequality. -/
theorem directSensor_outputNoise_monotone_lyapunov
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w] [DecidableEq nᵤ] [DecidableEq n_y]
    (A_cl X_cl : Matrix (nₓ ⊕ nₓ) (nₓ ⊕ nₓ) ℝ)
    (B_cl : Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v₁ Γ_v₂ : Matrix n_y n_y ℝ)
    (hVp_le : (Γ_v₁⁻¹ - Γ_v₂⁻¹).PosSemidef)
    (hlyap :
      (X_cl - A_cl * X_cl * A_clᵀ -
        B_cl * Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₁⁻¹ * B_clᵀ).PosDef) :
    (X_cl - A_cl * X_cl * A_clᵀ -
      B_cl * Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₂⁻¹ * B_clᵀ).PosDef := by
  let E : Matrix n_y ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ :=
    fromCols 0 (fromCols (0 : Matrix n_y n_y ℝ) 1)
  have hΔ_eq :
      Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₁⁻¹ -
          Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₂⁻¹ =
        Eᵀ * (Γ_v₁⁻¹ - Γ_v₂⁻¹) * E := by
    rw [Dynamics.closedLoopNoiseCov_apply, Dynamics.closedLoopNoiseCov_apply]
    dsimp [E]
    rw [transpose_fromCols, transpose_fromCols, transpose_zero, transpose_zero, transpose_one,
      fromRows_mul]
    simp only [Matrix.zero_mul]
    rw [fromRows_mul_fromCols]
    simp only [Matrix.zero_mul, Matrix.mul_zero]
    rw [fromRows_mul]
    simp only [Matrix.zero_mul, Matrix.one_mul]
    rw [fromRows_mul_fromCols]
    simp only [Matrix.zero_mul, Matrix.mul_one]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp
  have hΔ_psd :
      (Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₁⁻¹ -
        Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₂⁻¹).PosSemidef := by
    rw [hΔ_eq]
    simpa [conjTranspose_eq_transpose_of_trivial] using hVp_le.conjTranspose_mul_mul_same E
  have hBΔ_psd :
      (B_cl * (Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₁⁻¹ -
        Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₂⁻¹) * B_clᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hΔ_psd.mul_mul_conjTranspose_same B_cl
  have hadd :
      X_cl - A_cl * X_cl * A_clᵀ -
          B_cl * Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₂⁻¹ * B_clᵀ =
        (X_cl - A_cl * X_cl * A_clᵀ -
          B_cl * Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₁⁻¹ * B_clᵀ) +
        B_cl * (Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₁⁻¹ -
          Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v₂⁻¹) * B_clᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hadd]
  exact hlyap.add_posSemidef hBΔ_psd

/-- **Output-noise dominance under direct-sensor adversary**: under a direct-sensor adversary,
`sensorEstGainLMI` does not depend on `Γ_v`, while decreasing output privacy noise covariance
from `V_p₁ = Γ_v₁⁻¹` to `V_p₂ = Γ_v₂⁻¹` (`(Γ_v₁⁻¹ - Γ_v₂⁻¹).PosSemidef`) preserves both full
LMI feasibility and closed-loop Lyapunov feasibility. -/
theorem directSensor_outputNoise_monotone
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (Z_bar : Matrix n_z n_z ℝ) (E_bar : Matrix nₓ nₓ ℝ)
    (Y_hat : Matrix nₓ nₓ ℝ) (Z_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v₁ Γ_v₂ : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef)
    (hΓv₁ : Γ_v₁.PosDef) (hΓv₂ : Γ_v₂.PosDef)
    (hVp_le : (Γ_v₁⁻¹ - Γ_v₂⁻¹).PosSemidef)
    (hfeas :
      (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v₁⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelEstBoundLMI E_bar Y_hat).PosDef ∧
      (sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w).PosDef) :
    (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v₂⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelEstBoundLMI E_bar Y_hat).PosDef ∧
      (sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w).PosDef := by
  rcases hfeas with ⟨hgain₁, hperf, hbound, hsens⟩
  have hX_hat : (fromBlocks X 1 1 Y).PosDef := by
    let f : nₓ ⊕ nₓ → ((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) :=
      Sum.inl ∘ Sum.inl
    have hsub := hgain₁.submatrix (Sum.inl_injective.comp Sum.inl_injective : Function.Injective f)
    have heq :
        (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v₁⁻¹).submatrix f f =
          fromBlocks X 1 1 Y := by
      ext i j
      change (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v₁⁻¹)
        (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = fromBlocks X 1 1 Y i j
      rw [Dynamics.closedLoopGainLMI_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₁]
    rwa [heq] at hsub
  obtain ⟨-, hY_unit, hU_unit, hYX⟩ := Dynamics.isUnit_one_sub_mul_of_fromBlocks_posDef hX_hat
  let U := Y⁻¹ - X
  have hiff₁ := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y Y U Q F L
    W Γ_w⁻¹ V Γ_v₁⁻¹ hX hY hW hΓw.inv hV hΓv₁.inv hY_unit hU_unit hYX
  have hiff₂ := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y Y U Q F L
    W Γ_w⁻¹ V Γ_v₂⁻¹ hX hY hW hΓw.inv hV hΓv₂.inv hY_unit hU_unit hYX
  dsimp only at hiff₁ hiff₂
  obtain ⟨hlyap₁, hX_cl⟩ := hiff₁.mp hgain₁
  have hlyap₂ := directSensor_outputNoise_monotone_lyapunov _ _ _ W V Γ_w Γ_v₁ Γ_v₂ hVp_le hlyap₁
  exact ⟨hiff₂.mpr ⟨hlyap₂, hX_cl⟩, hperf, hbound, hsens⟩

private lemma posDef_fin_two_of_sylvester {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 0 1 = M 1 0) (ha : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1) :
    M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h01]
  · have hquad : star x ⬝ᵥ M *ᵥ x =
        M 0 0 * (x 0 + (M 0 1 / M 0 0) * x 1) ^ 2 +
          ((M 0 0 * M 1 1 - M 0 1 * M 0 1) / M 0 0) * x 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, h01]
      field_simp [ha.ne']
      ring
    by_contra! hle
    have h1 : 0 ≤ M 0 0 * (x 0 + (M 0 1 / M 0 0) * x 1) ^ 2 := by positivity
    have h2 : 0 ≤ ((M 0 0 * M 1 1 - M 0 1 * M 0 1) / M 0 0) * x 1 ^ 2 := by positivity
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.mp (by linarith :
          ((M 0 0 * M 1 1 - M 0 1 * M 0 1) / M 0 0) * x 1 ^ 2 = 0) with h | h
      · exact absurd h (div_pos hdet ha).ne'
      · exact sq_eq_zero_iff.mp h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp (by linarith :
          M 0 0 * (x 0 + (M 0 1 / M 0 0) * x 1) ^ 2 = 0) with h | h
      · exact absurd h ha.ne'
      · rw [hx1, mul_zero, add_zero] at h
        exact sq_eq_zero_iff.mp h
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private lemma doubleIntegrator_pow_zero_zero (k : ℕ) :
    ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 0 0 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]; simp

private lemma not_isSchurStable_doubleIntegrator :
    ¬ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable := by
  intro hstab
  rw [isSchurStable_iff] at hstab
  have h00 : Tendsto (fun k : ℕ ↦
      ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 0 0) atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hstab) 0)) 0
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds :
    Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
    (h00.congr doubleIntegrator_pow_zero_zero))

/-- **Joint non-vacuity witness on an open-loop unstable `Fin 2` plant**: for the unstable
discrete double-integrator plant `A = !![1, 1; 0, 1]` (`¬ A.IsSchurStable`), there exist
symmetric positive-definite covariance matrices `(X, Y, Z_bar, E_bar, Y_hat)`, positive-definite
noise covariances `(W, V, Γ_w, Γ_v)`, and controller/estimator gains `(Q, F, L, Z_hat)` that
simultaneously satisfy both the communication-channel adversary LMIs and the direct-sensor
adversary LMIs, with Schur-stable closed-loop dynamics and estimation error dynamics. -/
theorem exists_corollary1_and_corollary2_feasible_fin_two :
    ∃ (A B C D C_z : Matrix (Fin 2) (Fin 2) ℝ)
      (X Y S U Q F L Z_bar E_bar : Matrix (Fin 2) (Fin 2) ℝ)
      (Y_hat Z_hat : Matrix (Fin 2) (Fin 2) ℝ)
      (W V Γ_w Γ_v : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ A.IsSchurStable ∧ X.IsSymm ∧ Y.IsSymm ∧
      W.PosDef ∧ V.PosDef ∧ Γ_w.PosDef ∧ Γ_v.PosDef ∧
      IsUnit S ∧ IsUnit U ∧ Y * X + S * U = 1 ∧ Y_hat.PosDef ∧
      (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelEstBoundLMI E_bar Y_hat).PosDef ∧
      (channelEstGainLMI A B C D Y_hat Z_hat W V Γ_w Γ_v).PosDef ∧
      (sensorEstGainLMI A B C D Y_hat Z_hat W V Γ_w).PosDef ∧
      Γ_w.trace < Γ_w.trace + Γ_v.trace ∧
      (Dynamics.closedLoopAugA A B C
        (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
        (S⁻¹ * F) (L * U⁻¹)).IsSchurStable ∧
      (A - (Y_hat⁻¹ * Z_hat) * C).IsSchurStable ∧
      (luenbergerClosedLoopErrorA A B C
        (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
        (S⁻¹ * F) (L * U⁻¹) (Y_hat⁻¹ * Z_hat)).IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X := (4 : ℝ) • I2; let U := (-(15 / 4 : ℝ)) • I2; let F := (-4 : ℝ) • A
  let Z_bar := (5 : ℝ) • I2; let W := (1 / 64 : ℝ) • I2; let Γ_w := (64 : ℝ) • I2
  let Z_hat := (4 : ℝ) • A
  have hX_symm : X.IsSymm := by simp [X, I2, IsSymm]
  have hW_pos : W.PosDef := PosDef.one.smul (by norm_num)
  have hΓw_pos : Γ_w.PosDef := PosDef.one.smul (by norm_num)
  have hX_pos : X.PosDef := PosDef.one.smul (by norm_num)
  have hU_pos : ((15 / 4 : ℝ) • I2).PosDef := PosDef.one.smul (by norm_num)
  have hU_unit : IsUnit U := by
    rw [show U = -((15 / 4 : ℝ) • I2) by simp [U, neg_smul]]
    exact hU_pos.isUnit.neg
  have hXX : X * X + X * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, U, I2] <;> norm_num
  have hXinv_eq : X⁻¹ = (1 / 4 : ℝ) • I2 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, I2]
  have hΓwinv_eq : Γ_w⁻¹ = (1 / 64 : ℝ) • I2 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ_w, I2]
  have hX_hat : (fromBlocks X 1 1 X).PosDef := by
    nth_rw 2 [← transpose_one (α := ℝ) (n := Fin 2)]
    rw [PosDef.fromBlocks₂₂_posDef X 1 hX_pos, hXinv_eq, show X - 1 * ((1 / 4 : ℝ) • I2) * 1ᵀ =
      (15 / 4 : ℝ) • I2 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X, I2]; all_goals norm_num]
    exact hU_pos
  have hAAt : A * Aᵀ = (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [A]
    norm_num
  have hgain : (Dynamics.closedLoopGainLMI A I2 I2 I2 X X 0 F F W Γ_w⁻¹ W Γ_w⁻¹).PosDef := by
    rw [Dynamics.closedLoopGainLMI_apply]
    dsimp only
    let X_hat := fromBlocks X 1 1 X
    let A_hat := fromBlocks (A * X + I2 * F) A (0 : Matrix (Fin 2) (Fin 2) ℝ) (X * A + F * I2)
    let B_hat := fromBlocks (fromCols I2 I2) 0 (fromCols (X * I2) (X * I2)) (fromCols F F)
    let W_inv_cl := Dynamics.closedLoopNoiseCov W⁻¹ (Γ_w⁻¹)⁻¹ W⁻¹ (Γ_w⁻¹)⁻¹
    have hWinv_eq_smul : W_inv_cl = (64 : ℝ) • 1 := by
      rw [show W_inv_cl = Dynamics.closedLoopNoiseCov W⁻¹ (Γ_w⁻¹)⁻¹ W⁻¹ (Γ_w⁻¹)⁻¹ from rfl,
        Dynamics.closedLoopNoiseCov_apply, show W⁻¹ = (64 : ℝ) • I2 by
          refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [W, I2],
        hΓwinv_eq, show ((1 / 64 : ℝ) • I2)⁻¹ = (64 : ℝ) • I2 by
          refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [I2]]
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> fin_cases i <;> fin_cases j <;> simp [I2]
    have hWinv_pos : W_inv_cl.PosDef := hWinv_eq_smul ▸ PosDef.one.smul (by norm_num)
    have hWinv_inv : W_inv_cl⁻¹ = (1 / 64 : ℝ) • 1 := by
      rw [hWinv_eq_smul]
      refine Matrix.inv_eq_right_inv ?_
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> fin_cases i <;> fin_cases j <;> simp
    have htr_B : (fromCols B_hatᵀ (0 : Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2))
        (Fin 2 ⊕ Fin 2) ℝ)) =
        (fromRows B_hat (0 : Matrix (Fin 2 ⊕ Fin 2)
          ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℝ))ᵀ := by
      rw [transpose_fromRows, transpose_zero]
    rw [htr_B, PosDef.fromBlocks₂₂_posDef _ _ hWinv_pos]
    have hprod : (fromRows B_hat (0 : Matrix (Fin 2 ⊕ Fin 2)
        ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℝ)) * W_inv_cl⁻¹ *
        (fromRows B_hat (0 : Matrix (Fin 2 ⊕ Fin 2)
          ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℝ))ᵀ =
        fromBlocks (B_hat * W_inv_cl⁻¹ * B_hatᵀ) 0 0 0 := by
      rw [transpose_fromRows, transpose_zero, fromRows_mul, fromRows_mul_fromCols]
      simp [Matrix.mul_assoc]
    rw [hprod, show fromBlocks X_hat A_hat A_hatᵀ X_hat -
        fromBlocks (B_hat * W_inv_cl⁻¹ * B_hatᵀ) 0 0 0 =
        fromBlocks (X_hat - B_hat * W_inv_cl⁻¹ * B_hatᵀ) A_hat A_hatᵀ X_hat by
      ext (i | i) (j | j) <;> simp, PosDef.fromBlocks₂₂_posDef _ A_hat hX_hat]
    have hXhat_inv : X_hat⁻¹ = fromBlocks ((4 / 15 : ℝ) • I2) ((-(1 / 15 : ℝ)) • I2)
        ((-(1 / 15 : ℝ)) • I2) ((4 / 15 : ℝ) • I2) := by
      refine Matrix.inv_eq_right_inv ?_; rw [fromBlocks_multiply]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [X, I2] <;> norm_num
    have hAterm : A_hat * X_hat⁻¹ * A_hatᵀ =
        fromBlocks ((4 / 15 : ℝ) • (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 0 := by
      have hAhat' : A_hat = fromBlocks 0 A 0 0 := by
        simp only [A_hat]; congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [A, X, F, I2]
      rw [hAhat', hXhat_inv, fromBlocks_transpose, transpose_zero,
        fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add,
        Matrix.mul_smul, Matrix.smul_mul]
      dsimp [I2]; rw [Matrix.mul_one, hAAt]; rfl
    have hBterm : B_hat * W_inv_cl⁻¹ * B_hatᵀ =
        fromBlocks ((1 / 32 : ℝ) • I2) ((1 / 8 : ℝ) • I2) ((1 / 8 : ℝ) • I2)
          ((1 / 2 : ℝ) • I2 + (1 / 2 : ℝ) • (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [hWinv_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      dsimp [B_hat]
      rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, transpose_fromCols,
        fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, X, F, hAAt]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [I2] <;> norm_num
    rw [show X_hat - B_hat * W_inv_cl⁻¹ * B_hatᵀ - A_hat * X_hat⁻¹ * A_hatᵀ =
        fromBlocks ((127 / 32 : ℝ) • I2 - (4 / 15 : ℝ) • !![2, 1; 1, 1])
          ((7 / 8 : ℝ) • I2) ((7 / 8 : ℝ) • I2)
          ((7 / 2 : ℝ) • I2 - (1 / 2 : ℝ) • !![2, 1; 1, 1]) by
      rw [hBterm, hAterm]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [X_hat, X, I2] <;> norm_num]
    let M₂₂ : Matrix (Fin 2) (Fin 2) ℝ := (7 / 2 : ℝ) • I2 - (1 / 2 : ℝ) • !![2, 1; 1, 1]
    have hM₂₂ : M₂₂.PosDef := by
      refine posDef_fin_two_of_sylvester (by simp [M₂₂, I2])
        (by simp [M₂₂, I2]; norm_num) (by simp [M₂₂, I2]; norm_num)
    have h12 : ((7 / 8 : ℝ) • I2)ᵀ = (7 / 8 : ℝ) • I2 := by simp [I2]
    nth_rw 2 [← h12]; rw [PosDef.fromBlocks₂₂_posDef _ ((7 / 8 : ℝ) • I2) hM₂₂]
    rw [h12, show M₂₂⁻¹ = !![12 / 29, 2 / 29; 2 / 29, 10 / 29] by
        refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
          rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [M₂₂, I2]; all_goals norm_num]
    refine posDef_fin_two_of_sylvester ?_ ?_ ?_ <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, I2, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true, one_ne_zero] <;> norm_num
  have hperf : (Dynamics.closedLoopPerfLMI Z_bar I2 X X).PosDef := by
    rw [Dynamics.closedLoopPerfLMI_posDef_iff_sub_and_fromBlocks Z_bar I2 X X hX_symm]
    refine ⟨?_, hX_hat⟩
    rw [show Z_bar - I2 * X * I2ᵀ = I2 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z_bar, X, I2] <;> norm_num]
    exact PosDef.one
  have hbound : (channelEstBoundLMI I2 X).PosDef := by
    rw [channelEstBoundLMI_posDef_iff I2 X hX_pos, hXinv_eq]
    nth_rw 1 [← one_smul ℝ I2]
    rw [← sub_smul, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
    exact PosDef.one.smul (by norm_num)
  have hest : (channelEstGainLMI A I2 I2 I2 X Z_hat W W Γ_w Γ_w).PosDef := by
    have hB_eq : A = X⁻¹ * Z_hat := by
      rw [hXinv_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z_hat, A, I2]
    have hest_iff := channelEstGainLMI_posDef_iff_lyapunov A I2 I2 I2 X Z_hat A W W Γ_w Γ_w
      hX_pos hW_pos hW_pos hΓw_pos hΓw_pos hB_eq
    dsimp only at hest_iff
    rw [hest_iff, hXinv_eq, hΓwinv_eq, show A - A * I2 = 0 by simp [I2],
      Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    have hmat :
        (1 / 4 : ℝ) • I2 - I2 * W * I2ᵀ - I2 * ((1 / 64 : ℝ) • I2) * I2ᵀ -
            A * W * Aᵀ - A * ((1 / 64 : ℝ) • I2) * Aᵀ =
          !![5 / 32, -(1 / 32); -(1 / 32), 6 / 32] := by
      simp only [W, I2, Matrix.mul_one, transpose_one,
        Matrix.mul_smul, Matrix.smul_mul, hAAt]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hmat]
    refine posDef_fin_two_of_sylvester (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, hsens, htr⟩ := corollary1_implies_corollary2 A I2 I2 I2 I2 X X 0 F F
    Z_bar I2 X Z_hat W W Γ_w Γ_w hΓw_pos ⟨hgain, hperf, hbound, hest⟩
  obtain ⟨hcl_stab, herr_stab, hdec_stab⟩ := corollary1_isSchurStable A I2 I2 I2 X X X U 0 F F
    X Z_hat W W Γ_w Γ_w hX_symm hX_symm hW_pos hW_pos hΓw_pos hΓw_pos hX_pos hX_pos.isUnit
    hU_unit hXX hgain hest
  exact ⟨A, I2, I2, I2, I2, X, X, X, U, 0, F, F, Z_bar, I2, X, Z_hat, W, W, Γ_w, Γ_w,
    not_isSchurStable_doubleIntegrator, hX_symm, hX_symm, hW_pos, hW_pos, hΓw_pos, hΓw_pos,
    hX_pos.isUnit, hU_unit, hXX, hX_pos, hgain, hperf, hbound, hest, hsens, htr,
    hcl_stab, herr_stab, hdec_stab⟩

end ComparisonAndWitness

end Papers.arxiv_2403_08065
end
