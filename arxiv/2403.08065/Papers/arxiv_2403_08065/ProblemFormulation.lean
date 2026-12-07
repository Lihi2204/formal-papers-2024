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

public import PaperLib.InformationTheory.DifferentialPrivacy.TrajectoryGaussianMechanism
public import PaperLib.Optimization.Control.OutputFeedbackLMI
public import Papers.arxiv_2403_08065.DifferentialPrivacy

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Problem Formulation, LTI Gaussian Mechanism, and Co-Design Optimization

This module formalizes the system model, LTI Gaussian mechanism, and co-design optimization
formulations of Section 3 in Raman Goyal, Dhrubajit Chowdhury, and Shantanu Rane,
*"System Design Approach for Control of Differentially Private Dynamical Systems"*
(`arXiv:2403.08065v1`), developing:

1. **Discrete-time LTI state-space dynamics, dynamic controller, and adversary estimator**:
   the noisy LTI plant with control-input privacy noise `w_k^p` and sensor output privacy noise
   `v_k^p`, general dynamic feedback controllers, smart adversary estimators under both
   communication-channel and direct-sensor access, and exact algebraic equivalences for the
   augmented closed-loop and estimation-error transition operators.
2. **Shift-invariant LTI trajectory operators and Lemma 2**: right-shift invariance
   `IsLtiSystemOp`, the $H_\infty$ trajectory gain `ltiHInfNorm`, the causal Schur-stable
   state-space convolution operator `ltiStateSpaceSystemOp`, and the trajectory
   $(\varepsilon, \delta)$-differential privacy guarantee `ltiGaussianMechanism_isTrajDiffPrivate`
   together with a concrete state-space witness.
3. **Co-design optimization formulations**: steady-state covariance feasibility predicates
   `IsPerfBoundedDesign` and `IsPrivacyBoundedDesign` for the dual privacy-maximization and
   performance-minimization problems.

## Main declarations

- `Papers.arxiv_2403_08065.plantNextState`,
  `Papers.arxiv_2403_08065.plantUnperturbedOutput`,
  `Papers.arxiv_2403_08065.plantPrivateOutput`,
  `Papers.arxiv_2403_08065.plantPerfOutput`,
  `Papers.arxiv_2403_08065.adversaryEstNextState`,
  `Papers.arxiv_2403_08065.dynControllerNextState`,
  `Papers.arxiv_2403_08065.dynControllerOutput`,
  `Papers.arxiv_2403_08065.closedLoopStep_eq_aug`,
  `Papers.arxiv_2403_08065.luenbergerErrorStep_eq`.
- `Papers.arxiv_2403_08065.trajRightShift`, `Papers.arxiv_2403_08065.IsLtiSystemOp`,
  `Papers.arxiv_2403_08065.ltiHInfNorm`,
  `Papers.arxiv_2403_08065.ltiGaussianMechanism_isTrajDiffPrivate`,
  `Papers.arxiv_2403_08065.stateSpaceKernelEntry`,
  `Papers.arxiv_2403_08065.stateSpaceConvSeq`,
  `Papers.arxiv_2403_08065.ltiStateSpaceSystemOp`,
  `Papers.arxiv_2403_08065.isLtiSystemOp_ltiStateSpaceSystemOp`,
  `Papers.arxiv_2403_08065.ltiStateSpaceGaussianMechanism_isTrajDiffPrivate`,
  `Papers.arxiv_2403_08065.exists_ltiStateSpaceGaussianMechanism_isTrajDiffPrivate`.
- `Papers.arxiv_2403_08065.IsPerfBoundedDesign`,
  `Papers.arxiv_2403_08065.IsPrivacyBoundedDesign`.

## Source correspondence

From `main.tex` (`arXiv:2403.08065v1`), Section 3
(compiled lines 159–273):

- Plant, output, performance, and estimator equations (lines 187–204): `plantNextState`,
  `plantUnperturbedOutput`, `plantPrivateOutput`, `plantPerfOutput`, `adversaryEstNextState`.
- Lemma 2 (lines 209–212, Gaussian mechanism for dynamical systems, with the standing
  high-privacy hypothesis $\delta \in (0, 1 / 2)$ from Definition 3):
  `ltiGaussianMechanism_isTrajDiffPrivate`, `ltiStateSpaceSystemOp`,
  `ltiStateSpaceGaussianMechanism_isTrajDiffPrivate`, and
  `exists_ltiStateSpaceGaussianMechanism_isTrajDiffPrivate`.
- Main Design Problem Formulations (lines 245–272, dynamic controller and dual optimization
  problems): `dynControllerNextState`, `dynControllerOutput`, `closedLoopStep_eq_aug`,
  `IsPerfBoundedDesign`, `IsPrivacyBoundedDesign`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_08065

/-! ### 1. Discrete-Time LTI System, Dynamic Controller, and Adversary Estimator -/

section StateSpaceDynamics

variable {nₓ nᵤ n_y n_w n_z : Type*}

/-- One-step state update of the discrete-time LTI plant with control-input privacy noise `w_p`
and process disturbance `w`: `x_{k+1} = A *ᵥ x + B *ᵥ (u + w_p) + D *ᵥ w`. -/
@[expose] def plantNextState [Fintype nₓ] [Fintype nᵤ] [Fintype n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (D : Matrix nₓ n_w ℝ)
    (x : nₓ → ℝ) (u w_p : nᵤ → ℝ) (w : n_w → ℝ) : nₓ → ℝ :=
  A *ᵥ x + B *ᵥ (u + w_p) + D *ᵥ w

/-- Definitional unfolding of `plantNextState`. -/
theorem plantNextState_def [Fintype nₓ] [Fintype nᵤ] [Fintype n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (D : Matrix nₓ n_w ℝ)
    (x : nₓ → ℝ) (u w_p : nᵤ → ℝ) (w : n_w → ℝ) :
    plantNextState A B D x u w_p w = A *ᵥ x + B *ᵥ (u + w_p) + D *ᵥ w := rfl

/-- Coordinate evaluation of `plantNextState`. -/
@[simp, grind =]
lemma plantNextState_apply [Fintype nₓ] [Fintype nᵤ] [Fintype n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (D : Matrix nₓ n_w ℝ)
    (x : nₓ → ℝ) (u w_p : nᵤ → ℝ) (w : n_w → ℝ) (i : nₓ) :
    plantNextState A B D x u w_p w i = (A *ᵥ x + B *ᵥ (u + w_p) + D *ᵥ w) i := rfl

/-- Unperturbed sensor measurement equation `y_k = C *ᵥ x + v`. -/
@[expose] def plantUnperturbedOutput [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) (x : nₓ → ℝ) (v : n_y → ℝ) : n_y → ℝ :=
  C *ᵥ x + v

/-- Definitional unfolding of `plantUnperturbedOutput`. -/
theorem plantUnperturbedOutput_def [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) (x : nₓ → ℝ) (v : n_y → ℝ) :
    plantUnperturbedOutput C x v = C *ᵥ x + v := rfl

/-- Coordinate evaluation of `plantUnperturbedOutput`. -/
@[simp, grind =]
lemma plantUnperturbedOutput_apply [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) (x : nₓ → ℝ) (v : n_y → ℝ) (i : n_y) :
    plantUnperturbedOutput C x v i = (C *ᵥ x + v) i := rfl

/-- Privatized sensor measurement transmitted over the communication channel:
`y_bar_k = C *ᵥ x + v + v_p`. -/
@[expose] def plantPrivateOutput [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) (x : nₓ → ℝ) (v v_p : n_y → ℝ) : n_y → ℝ :=
  C *ᵥ x + v + v_p

/-- Definitional unfolding of `plantPrivateOutput`. -/
theorem plantPrivateOutput_def [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) (x : nₓ → ℝ) (v v_p : n_y → ℝ) :
    plantPrivateOutput C x v v_p = C *ᵥ x + v + v_p := rfl

/-- Coordinate evaluation of `plantPrivateOutput`. -/
@[simp, grind =]
lemma plantPrivateOutput_apply [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) (x : nₓ → ℝ) (v v_p : n_y → ℝ) (i : n_y) :
    plantPrivateOutput C x v v_p i = (C *ᵥ x + v + v_p) i := rfl

/-- Relation between privatized and unperturbed sensor outputs:
`plantPrivateOutput C x v v_p = plantUnperturbedOutput C x v + v_p`. -/
theorem plantPrivateOutput_eq_add [Fintype nₓ]
    (C : Matrix n_y nₓ ℝ) (x : nₓ → ℝ) (v v_p : n_y → ℝ) :
    plantPrivateOutput C x v v_p = plantUnperturbedOutput C x v + v_p := rfl

/-- Regulated performance output `z_k = C_z *ᵥ x`. -/
@[expose] def plantPerfOutput [Fintype nₓ] (C_z : Matrix n_z nₓ ℝ) (x : nₓ → ℝ) : n_z → ℝ :=
  C_z *ᵥ x

/-- Definitional unfolding of `plantPerfOutput`. -/
theorem plantPerfOutput_def [Fintype nₓ] (C_z : Matrix n_z nₓ ℝ) (x : nₓ → ℝ) :
    plantPerfOutput C_z x = C_z *ᵥ x := rfl

/-- Coordinate evaluation of `plantPerfOutput`. -/
@[simp, grind =]
lemma plantPerfOutput_apply [Fintype nₓ] (C_z : Matrix n_z nₓ ℝ) (x : nₓ → ℝ) (i : n_z) :
    plantPerfOutput C_z x i = (C_z *ᵥ x) i := rfl

/-- Smart adversary state-estimator update
`x_hat_{k+1} = A_hat *ᵥ x_hat + B *ᵥ u + B_hat *ᵥ y_a`. -/
@[expose] def adversaryEstNextState [Fintype nₓ] [Fintype nᵤ] [Fintype n_y]
    (A_hat : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (B_hat : Matrix nₓ n_y ℝ)
    (x_hat : nₓ → ℝ) (u : nᵤ → ℝ) (y_a : n_y → ℝ) : nₓ → ℝ :=
  A_hat *ᵥ x_hat + B *ᵥ u + B_hat *ᵥ y_a

/-- Definitional unfolding of `adversaryEstNextState`. -/
theorem adversaryEstNextState_def [Fintype nₓ] [Fintype nᵤ] [Fintype n_y]
    (A_hat : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (B_hat : Matrix nₓ n_y ℝ)
    (x_hat : nₓ → ℝ) (u : nᵤ → ℝ) (y_a : n_y → ℝ) :
    adversaryEstNextState A_hat B B_hat x_hat u y_a =
      A_hat *ᵥ x_hat + B *ᵥ u + B_hat *ᵥ y_a := rfl

/-- Coordinate evaluation of `adversaryEstNextState`. -/
@[simp, grind =]
lemma adversaryEstNextState_apply [Fintype nₓ] [Fintype nᵤ] [Fintype n_y]
    (A_hat : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (B_hat : Matrix nₓ n_y ℝ)
    (x_hat : nₓ → ℝ) (u : nᵤ → ℝ) (y_a : n_y → ℝ) (i : nₓ) :
    adversaryEstNextState A_hat B B_hat x_hat u y_a i =
      (A_hat *ᵥ x_hat + B *ᵥ u + B_hat *ᵥ y_a) i := rfl

/-- Dynamic output-feedback controller state update `x^c_{k+1} = A_c *ᵥ x_c + B_c *ᵥ y_bar`. -/
@[expose] def dynControllerNextState [Fintype nₓ] [Fintype n_y]
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ)
    (x_c : nₓ → ℝ) (y_bar : n_y → ℝ) : nₓ → ℝ :=
  A_c *ᵥ x_c + B_c *ᵥ y_bar

/-- Definitional unfolding of `dynControllerNextState`. -/
theorem dynControllerNextState_def [Fintype nₓ] [Fintype n_y]
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ)
    (x_c : nₓ → ℝ) (y_bar : n_y → ℝ) :
    dynControllerNextState A_c B_c x_c y_bar = A_c *ᵥ x_c + B_c *ᵥ y_bar := rfl

/-- Coordinate evaluation of `dynControllerNextState`. -/
@[simp, grind =]
lemma dynControllerNextState_apply [Fintype nₓ] [Fintype n_y]
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ)
    (x_c : nₓ → ℝ) (y_bar : n_y → ℝ) (i : nₓ) :
    dynControllerNextState A_c B_c x_c y_bar i = (A_c *ᵥ x_c + B_c *ᵥ y_bar) i := rfl

/-- Dynamic output-feedback controller control-law output `u_k = C_c *ᵥ x_c + D_c *ᵥ y_bar`. -/
@[expose] def dynControllerOutput [Fintype nₓ] [Fintype n_y]
    (C_c : Matrix nᵤ nₓ ℝ) (D_c : Matrix nᵤ n_y ℝ)
    (x_c : nₓ → ℝ) (y_bar : n_y → ℝ) : nᵤ → ℝ :=
  C_c *ᵥ x_c + D_c *ᵥ y_bar

/-- Definitional unfolding of `dynControllerOutput`. -/
theorem dynControllerOutput_def [Fintype nₓ] [Fintype n_y]
    (C_c : Matrix nᵤ nₓ ℝ) (D_c : Matrix nᵤ n_y ℝ)
    (x_c : nₓ → ℝ) (y_bar : n_y → ℝ) :
    dynControllerOutput C_c D_c x_c y_bar = C_c *ᵥ x_c + D_c *ᵥ y_bar := rfl

/-- Coordinate evaluation of `dynControllerOutput`. -/
@[simp, grind =]
lemma dynControllerOutput_apply [Fintype nₓ] [Fintype n_y]
    (C_c : Matrix nᵤ nₓ ℝ) (D_c : Matrix nᵤ n_y ℝ)
    (x_c : nₓ → ℝ) (y_bar : n_y → ℝ) (i : nᵤ) :
    dynControllerOutput C_c D_c x_c y_bar i = (C_c *ᵥ x_c + D_c *ᵥ y_bar) i := rfl

private lemma mulVec_fromBlocks_inl {r₁ r₂ c₁ c₂ : Type*} [Fintype c₁] [Fintype c₂]
    (A₁₁ : Matrix r₁ c₁ ℝ) (A₁₂ : Matrix r₁ c₂ ℝ)
    (A₂₁ : Matrix r₂ c₁ ℝ) (A₂₂ : Matrix r₂ c₂ ℝ)
    (v₁ : c₁ → ℝ) (v₂ : c₂ → ℝ) (i : r₁) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ Sum.elim v₁ v₂) (Sum.inl i) =
      (A₁₁ *ᵥ v₁ + A₁₂ *ᵥ v₂) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_fromBlocks_inr {r₁ r₂ c₁ c₂ : Type*} [Fintype c₁] [Fintype c₂]
    (A₁₁ : Matrix r₁ c₁ ℝ) (A₁₂ : Matrix r₁ c₂ ℝ)
    (A₂₁ : Matrix r₂ c₁ ℝ) (A₂₂ : Matrix r₂ c₂ ℝ)
    (v₁ : c₁ → ℝ) (v₂ : c₂ → ℝ) (i : r₂) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ Sum.elim v₁ v₂) (Sum.inr i) =
      (A₂₁ *ᵥ v₁ + A₂₂ *ᵥ v₂) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_fromCols {r c₁ c₂ : Type*} [Fintype c₁] [Fintype c₂]
    (A₁ : Matrix r c₁ ℝ) (A₂ : Matrix r c₂ ℝ) (v₁ : c₁ → ℝ) (v₂ : c₂ → ℝ) :
    Matrix.fromCols A₁ A₂ *ᵥ Sum.elim v₁ v₂ = A₁ *ᵥ v₁ + A₂ *ᵥ v₂ := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Exact closed-loop state-space equivalence**: for a strictly proper dynamic controller
(`D_c = 0`), coupling `plantNextState` with `dynControllerNextState` and `dynControllerOutput`
on the augmented state `Sum.elim x x_c` and augmented noise
`Sum.elim (Sum.elim w w_p) (Sum.elim v v_p)` matches `Dynamics.closedLoopAugA`,
`Dynamics.closedLoopAugB`, and `Dynamics.closedLoopAugC` identically. -/
theorem closedLoopStep_eq_aug
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (x x_c : nₓ → ℝ) (w : n_w → ℝ) (w_p : nᵤ → ℝ) (v v_p : n_y → ℝ) :
    let y_bar := plantPrivateOutput C x v v_p
    let u := dynControllerOutput C_c 0 x_c y_bar
    let x_next := plantNextState A B D x u w_p w
    let x_c_next := dynControllerNextState A_c B_c x_c y_bar
    let A_cl := Dynamics.closedLoopAugA A B C A_c B_c C_c
    let B_cl := Dynamics.closedLoopAugB D B B_c
    let C_cl := Dynamics.closedLoopAugC C_z
    let w_aug := Sum.elim (Sum.elim w w_p) (Sum.elim v v_p)
    Sum.elim x_next x_c_next = A_cl *ᵥ Sum.elim x x_c + B_cl *ᵥ w_aug ∧
      plantPerfOutput C_z x = C_cl *ᵥ Sum.elim x x_c := by
  intro y_bar u x_next x_c_next A_cl B_cl C_cl w_aug
  refine ⟨?_, ?_⟩
  · ext (i | i)
    · simp only [Sum.elim_inl, Pi.add_apply, x_next, plantNextState_apply, u,
        dynControllerOutput, Matrix.zero_mulVec, add_zero, A_cl, Dynamics.closedLoopAugA_apply,
        B_cl, Dynamics.closedLoopAugB_apply, w_aug, mulVec_fromBlocks_inl, mulVec_fromCols,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Pi.zero_apply]
      ring
    · simp only [Sum.elim_inr, Pi.add_apply, x_c_next, dynControllerNextState_apply, y_bar,
        plantPrivateOutput, A_cl, Dynamics.closedLoopAugA_apply, B_cl,
        Dynamics.closedLoopAugB_apply, w_aug, mulVec_fromBlocks_inr, mulVec_fromCols,
        Matrix.zero_mulVec, Matrix.mulVec_add, Pi.zero_apply]
      rw [Matrix.mulVec_mulVec]
      ring
  · dsimp only [C_cl]
    rw [plantPerfOutput_def, Dynamics.closedLoopAugC_apply, mulVec_fromCols,
      Matrix.zero_mulVec, add_zero]

/-- **Exact Luenberger estimation-error step identity**: when the adversary uses
`A_hat = A - B_hat * C` with noisy output `y_a = C x + v + v_p`, the control input `B *ᵥ u`
cancels identically in `e_{k+1} = x_{k+1} - x_hat_{k+1}`, leaving
`(A - B_hat * C) *ᵥ (x - x_hat) + D *ᵥ w + B *ᵥ w_p - B_hat *ᵥ v - B_hat *ᵥ v_p`. -/
theorem luenbergerErrorStep_eq
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (B_hat : Matrix nₓ n_y ℝ)
    (x x_hat : nₓ → ℝ) (u w_p : nᵤ → ℝ) (w : n_w → ℝ) (v v_p : n_y → ℝ) :
    plantNextState A B D x u w_p w -
        adversaryEstNextState (A - B_hat * C) B B_hat x_hat u (plantPrivateOutput C x v v_p) =
      (A - B_hat * C) *ᵥ (x - x_hat) +
        D *ᵥ w + B *ᵥ w_p - B_hat *ᵥ v - B_hat *ᵥ v_p := by
  ext i
  rw [plantNextState_def, adversaryEstNextState_def, plantPrivateOutput_def,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.sub_mulVec,
    Matrix.mulVec_sub]
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  ring

end StateSpaceDynamics

/-! ### 2. Shift-Invariant LTI Operators and Lemma 2 -/

section LtiGaussianMechanism

/-- Squared $\ell^2$ trajectory norm as an infinite series `∑' k, ‖u k‖ ^ 2`. -/
theorem lp_norm_sq_eq_tsum {n : ℕ} (u : InformationTheory.TrajL2 n) :
    ‖u‖ ^ 2 = ∑' k : ℕ, ‖u k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
  simpa using h

/-- Right-shifted sequence of an $\ell^2$ trajectory belongs to $\ell^2$. -/
theorem memℓp_trajRightShift {n : ℕ} (u : InformationTheory.TrajL2 n) :
    Memℓp (fun k : ℕ ↦ match k with
      | 0 => (0 : EuclideanSpace ℝ (Fin n))
      | k + 1 => u k) 2 := by
  refine memℓp_gen ?_
  have hu : Summable (fun k : ℕ ↦ ‖u k‖ ^ (2 : ℝ)) :=
    (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat]
  rw [← summable_nat_add_iff 1]
  exact hu

/-- Right-shift operator `S : TrajL2 n →L[ℝ] TrajL2 n` inserting `0` at time `0` and shifting
`(S u) (k + 1) = u k`. -/
@[expose] def trajRightShift {n : ℕ} :
    InformationTheory.TrajL2 n →L[ℝ] InformationTheory.TrajL2 n :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨_, memℓp_trajRightShift u⟩
      map_add' := fun u v ↦ by
        apply lp.ext
        funext k
        cases k with
        | zero =>
          change (0 : EuclideanSpace ℝ (Fin n)) = 0 + 0
          simp
        | succ k => rfl
      map_smul' := fun c u ↦ by
        apply lp.ext
        funext k
        cases k with
        | zero =>
          change (0 : EuclideanSpace ℝ (Fin n)) = c • 0
          simp
        | succ k => rfl }
    1
    (by
      intro u
      rw [one_mul]
      have hu : Summable (fun k : ℕ ↦ ‖u k‖ ^ 2) := by
        simpa using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hnorm_sq :
          ‖(⟨_, memℓp_trajRightShift u⟩ : InformationTheory.TrajL2 n)‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
        have hsplit := Summable.sum_add_tsum_nat_add 1
          (f := fun k : ℕ ↦ ‖(match k with
            | 0 => (0 : EuclideanSpace ℝ (Fin n))
            | k + 1 => u k)‖ ^ 2)
          (by rw [← summable_nat_add_iff 1]; exact hu)
        have h0 : (∑ i ∈ Finset.range 1, ‖(match i with
            | 0 => (0 : EuclideanSpace ℝ (Fin n))
            | k + 1 => u k)‖ ^ 2) = 0 := by
          simp
        have hrest : (∑' k : ℕ, ‖(match k + 1 with
            | 0 => (0 : EuclideanSpace ℝ (Fin n))
            | m + 1 => u m)‖ ^ 2) = ∑' k : ℕ, ‖u k‖ ^ 2 := rfl
        linarith
      exact le_of_sq_le_sq hnorm_sq.le (norm_nonneg u))

/-- Evaluation of `trajRightShift u` at time `0`. -/
@[simp, grind =]
theorem trajRightShift_zero {n : ℕ} (u : InformationTheory.TrajL2 n) :
    trajRightShift u 0 = 0 := rfl

/-- Evaluation of `trajRightShift u` at successor time `k + 1`. -/
@[simp, grind =]
theorem trajRightShift_succ {n : ℕ} (u : InformationTheory.TrajL2 n) (k : ℕ) :
    trajRightShift u (k + 1) = u k := rfl

/-- `trajRightShift` preserves the $\ell^2$ trajectory norm: `‖trajRightShift u‖ = ‖u‖`. -/
theorem norm_trajRightShift {n : ℕ} (u : InformationTheory.TrajL2 n) :
    ‖trajRightShift u‖ = ‖u‖ := by
  have hu : Summable (fun k : ℕ ↦ ‖u k‖ ^ 2) := by
    simpa using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hsq : ‖trajRightShift u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    have hsplit := Summable.sum_add_tsum_nat_add 1
      (f := fun k : ℕ ↦ ‖trajRightShift u k‖ ^ 2)
      (by rw [← summable_nat_add_iff 1]; simpa [trajRightShift_succ] using hu)
    have h0 : (∑ i ∈ Finset.range 1, ‖trajRightShift u i‖ ^ 2) = 0 := by
      simp [trajRightShift_zero]
    have hrest : (∑' k : ℕ, ‖trajRightShift u (k + 1)‖ ^ 2) = ∑' k : ℕ, ‖u k‖ ^ 2 := by
      simp_rw [trajRightShift_succ]
    linarith
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
    (le_of_sq_le_sq hsq.ge (norm_nonneg (trajRightShift u)))

/-- A bounded linear trajectory operator `G : TrajL2 nᵤ →L[ℝ] TrajL2 n_y` is **time-invariant**
(LTI) if it commutes with `trajRightShift`: `∀ u, G (trajRightShift u) = trajRightShift (G u)`. -/
@[expose] def IsLtiSystemOp {nᵤ n_y : ℕ}
    (G : InformationTheory.TrajL2 nᵤ →L[ℝ] InformationTheory.TrajL2 n_y) : Prop :=
  ∀ u : InformationTheory.TrajL2 nᵤ, G (trajRightShift u) = trajRightShift (G u)

/-- Unfolding formula for `IsLtiSystemOp`. -/
theorem isLtiSystemOp_def {nᵤ n_y : ℕ}
    (G : InformationTheory.TrajL2 nᵤ →L[ℝ] InformationTheory.TrajL2 n_y) :
    IsLtiSystemOp G =
      (∀ u : InformationTheory.TrajL2 nᵤ, G (trajRightShift u) = trajRightShift (G u)) := rfl

/-- Characterization of `IsLtiSystemOp`. -/
@[simp, grind =]
theorem isLtiSystemOp_iff {nᵤ n_y : ℕ}
    (G : InformationTheory.TrajL2 nᵤ →L[ℝ] InformationTheory.TrajL2 n_y) :
    IsLtiSystemOp G ↔
      ∀ u : InformationTheory.TrajL2 nᵤ, G (trajRightShift u) = trajRightShift (G u) :=
  Iff.rfl

/-- System $H_\infty$ gain `‖G‖_∞` of an $\ell^2$-bounded LTI operator `G`, coinciding by
Plancherel's theorem with the $\ell^2 \to \ell^2$ induced operator norm `‖G‖`. -/
@[expose] def ltiHInfNorm {nᵤ n_y : ℕ}
    (G : InformationTheory.TrajL2 nᵤ →L[ℝ] InformationTheory.TrajL2 n_y) : ℝ :=
  ‖G‖

/-- Definitional unfolding of `ltiHInfNorm`. -/
theorem ltiHInfNorm_def {nᵤ n_y : ℕ}
    (G : InformationTheory.TrajL2 nᵤ →L[ℝ] InformationTheory.TrajL2 n_y) :
    ltiHInfNorm G = ‖G‖ := rfl

/-- For any bounded linear trajectory operator `G`, `ltiHInfNorm G` equals the unit-radius
trajectory sensitivity `InformationTheory.unitTrajSensitivity G`. -/
theorem ltiHInfNorm_eq_unitTrajSensitivity {nᵤ n_y : ℕ}
    (G : InformationTheory.TrajL2 nᵤ →L[ℝ] InformationTheory.TrajL2 n_y) :
    ltiHInfNorm G = InformationTheory.unitTrajSensitivity G :=
  (InformationTheory.unitTrajSensitivity_continuousLinearMap G).symm

/-- **Gaussian mechanism for $\ell^2$-bounded linear dynamical systems**: for any
$\ell^2$-bounded linear trajectory operator `G : TrajL2 nᵤ →L[ℝ] TrajL2 n_y` (in particular any
shift-invariant LTI system `IsLtiSystemOp G`), privacy parameters `0 < ε` and
`δ ∈ Set.Ioo 0 (1 / 2)`, adjacency radius `β : ℝ`, and noise standard deviation
`σ ≥ β * κ(δ, ε) * ‖G‖_∞` (`0 < σ`), the Gaussian mechanism `u ↦ G u + w^p` is
`(ε, δ)`-differentially private with respect to $\beta$-adjacency in `u`. -/
theorem ltiGaussianMechanism_isTrajDiffPrivate {nᵤ n_y : ℕ}
    (G : InformationTheory.TrajL2 nᵤ →L[ℝ] InformationTheory.TrajL2 n_y)
    {β ε δ σ : ℝ}
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2)) (hσ_pos : 0 < σ)
    (hσ : β * InformationTheory.gaussianMechanismScale δ ε * ltiHInfNorm G ≤ σ) :
    IsTrajDiffPrivate β ε δ
      (InformationTheory.trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hσ' : InformationTheory.unitTrajSensitivity G * β *
      InformationTheory.gaussianMechanismScale δ ε ≤ σ := by
    rw [← ltiHInfNorm_eq_unitTrajSensitivity]
    nlinarith
  exact gaussianMechanism_isTrajDiffPrivate_linear G hε hδ hσ_pos hσ'

/-- Markov impulse-response matrix `C * A ^ (m - 1) * B` (`D_ff` at `m = 0`) of a discrete-time
LTI state-space realization `(A, B, C, D_ff)`. -/
@[expose] def stateSpaceKernelEntry {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ) (m : ℕ) :
    Matrix (Fin n_y) (Fin nᵤ) ℝ :=
  match m with
  | 0 => D_ff
  | m + 1 => C * A ^ m * B

/-- Impulse-response Markov parameter at lag `0`. -/
@[simp, grind =]
theorem stateSpaceKernelEntry_zero {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ) :
    stateSpaceKernelEntry A B C D_ff 0 = D_ff := rfl

/-- Impulse-response Markov parameter at lag `m + 1`. -/
@[simp, grind =]
theorem stateSpaceKernelEntry_succ {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ) (m : ℕ) :
    stateSpaceKernelEntry A B C D_ff (m + 1) = C * A ^ m * B := rfl

/-- Zero-initial-state causal discrete-time state-space convolution sequence
`y(k) = ∑_{j=0}^k stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ u(j)`. -/
@[expose] def stateSpaceConvSeq {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin nᵤ)) (k : ℕ) : EuclideanSpace ℝ (Fin n_y) :=
  (EuclideanSpace.equiv (Fin n_y) ℝ).symm
    (∑ j ∈ Finset.range (k + 1), stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ u j)

/-- Definitional unfolding of `stateSpaceConvSeq`. -/
theorem stateSpaceConvSeq_def {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin nᵤ)) (k : ℕ) :
    stateSpaceConvSeq A B C D_ff u k =
      (EuclideanSpace.equiv (Fin n_y) ℝ).symm
        (∑ j ∈ Finset.range (k + 1), stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ u j) := rfl

/-- Successor time step of `stateSpaceConvSeq`:
`y(k + 1) = D_ff *ᵥ u(k + 1) + ∑_{j=0}^k (C * A ^ (k - j) * B) *ᵥ u(j)`. -/
theorem stateSpaceConvSeq_succ {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin nᵤ)) (k : ℕ) :
    stateSpaceConvSeq A B C D_ff u (k + 1) =
      (EuclideanSpace.equiv (Fin n_y) ℝ).symm
        (D_ff *ᵥ u (k + 1) + ∑ j ∈ Finset.range (k + 1), (C * A ^ (k - j) * B) *ᵥ u j) := by
  dsimp [stateSpaceConvSeq]
  rw [Finset.sum_range_succ, Nat.sub_self, stateSpaceKernelEntry_zero, add_comm]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k + 1 - j = (k - j) + 1 by omega, stateSpaceKernelEntry_succ]

private lemma euclideanSpace_norm_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ C_M ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ v)‖ ≤ C_M * ‖v‖ := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun v ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ v)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] }
  let fc : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    f.toContinuousLinearMap
  exact ⟨‖fc‖, norm_nonneg fc, fun v ↦ fc.le_opNorm v⟩

private lemma stateSpaceKernel_exponential_bound {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (hA : A.IsSchurStable) :
    ∃ (K : ℕ → ℝ) (H : ℝ), (∀ m, 0 ≤ K m) ∧ 0 ≤ H ∧ Summable K ∧ (∑' m, K m) = H ∧
      ∀ (m : ℕ) (v : EuclideanSpace ℝ (Fin nᵤ)),
        ‖(EuclideanSpace.equiv (Fin n_y) ℝ).symm
          (stateSpaceKernelEntry A B C D_ff m *ᵥ v)‖ ≤ K m * ‖v‖ := by
  obtain ⟨c₀, hc₀_nn, hc₀⟩ := euclideanSpace_norm_mulVec_le D_ff
  obtain ⟨c_B, hcB_nn, hcB⟩ := euclideanSpace_norm_mulVec_le B
  obtain ⟨c_C, hcC_nn, hcC⟩ := euclideanSpace_norm_mulVec_le C
  obtain ⟨M, hM_pos, γ, hγ_mem, hA_bound⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  let K : ℕ → ℝ := fun m ↦ match m with
    | 0 => c₀
    | k + 1 => c_C * M * c_B * γ ^ k
  have hK_nn : ∀ m, 0 ≤ K m := fun m ↦ by
    cases m with
    | zero => exact hc₀_nn
    | succ k => have := hγ_mem.1.le; positivity
  have hK_tail_summ : Summable (fun k : ℕ ↦ c_C * M * c_B * γ ^ k) :=
    (summable_geometric_of_lt_one hγ_mem.1.le hγ_mem.2).mul_left _
  have hK_summ : Summable K := by
    rw [← summable_nat_add_iff 1]
    simpa [K] using hK_tail_summ
  refine ⟨K, ∑' m, K m, hK_nn, tsum_nonneg hK_nn, hK_summ, rfl, fun m v ↦ ?_⟩
  cases m with
  | zero => exact hc₀ v
  | succ k =>
    have h1 :
        (EuclideanSpace.equiv (Fin n_y) ℝ).symm ((C * A ^ k * B) *ᵥ v) =
          (EuclideanSpace.equiv (Fin n_y) ℝ).symm
            (C *ᵥ ((EuclideanSpace.equiv (Fin nₓ) ℝ).symm
              (A ^ k *ᵥ (B *ᵥ v)))) := by
      congr 1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    rw [stateSpaceKernelEntry_succ, h1]
    have hC1 := hcC ((EuclideanSpace.equiv (Fin nₓ) ℝ).symm (A ^ k *ᵥ (B *ᵥ v)))
    have hA1 : ‖(EuclideanSpace.equiv (Fin nₓ) ℝ).symm (A ^ k *ᵥ (B *ᵥ v))‖ ≤
        M * γ ^ k * ‖(EuclideanSpace.equiv (Fin nₓ) ℝ).symm (B *ᵥ v)‖ :=
      hA_bound k (B *ᵥ v)
    have hB1 := hcB v
    have hMγ : 0 ≤ M * γ ^ k := mul_nonneg hM_pos.le (pow_nonneg hγ_mem.1.le k)
    calc ‖(EuclideanSpace.equiv (Fin n_y) ℝ).symm
          (C *ᵥ ((EuclideanSpace.equiv (Fin nₓ) ℝ).symm (A ^ k *ᵥ (B *ᵥ v))))‖
        ≤ c_C * ‖(EuclideanSpace.equiv (Fin nₓ) ℝ).symm (A ^ k *ᵥ (B *ᵥ v))‖ := hC1
      _ ≤ c_C * (M * γ ^ k * ‖(EuclideanSpace.equiv (Fin nₓ) ℝ).symm (B *ᵥ v)‖) :=
          mul_le_mul_of_nonneg_left hA1 hcC_nn
      _ ≤ c_C * (M * γ ^ k * (c_B * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB1 hMγ) hcC_nn
      _ = K (k + 1) * ‖v‖ := by dsimp [K]; ring

private lemma stateSpaceConvSeq_bound {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (hA : A.IsSchurStable) :
    ∃ H ≥ (0 : ℝ), ∀ (u : InformationTheory.TrajL2 nᵤ) (N : ℕ),
      (∑ k ∈ Finset.range N, ‖stateSpaceConvSeq A B C D_ff u k‖ ^ 2) ≤ H ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨K, H, hK_nn, hH_nn, hK_summ, hK_sum, hK_bound⟩ :=
    stateSpaceKernel_exponential_bound A B C D_ff hA
  refine ⟨H, hH_nn, fun u N ↦ ?_⟩
  have hu_summ : Summable (fun j : ℕ ↦ ‖u j‖ ^ 2) := by
    simpa using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hpt : ∀ k : ℕ, ‖stateSpaceConvSeq A B C D_ff u k‖ ^ 2 ≤
      H * ∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ ^ 2 := fun k ↦ by
    have htri : ‖stateSpaceConvSeq A B C D_ff u k‖ ≤
        ∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ := by
      have hlin : stateSpaceConvSeq A B C D_ff u k =
          ∑ j ∈ Finset.range (k + 1),
            (EuclideanSpace.equiv (Fin n_y) ℝ).symm
              (stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ u j) := by
        ext i
        simp [stateSpaceConvSeq, Finset.sum_apply]
      rw [hlin]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hK_bound (k - j) (u j))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
      (fun j ↦ √(K (k - j))) (fun j ↦ √(K (k - j)) * ‖u j‖)
    have hcs1 :
        (∑ j ∈ Finset.range (k + 1), √(K (k - j)) * (√(K (k - j)) * ‖u j‖)) =
          ∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hK_nn (k - j))]
    have hcs2 : (∑ j ∈ Finset.range (k + 1), √(K (k - j)) ^ 2) ≤ H := by
      have hsq_eq : (∑ j ∈ Finset.range (k + 1), √(K (k - j)) ^ 2) =
          ∑ j ∈ Finset.range (k + 1), K (k - j) :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hK_nn (k - j))
      rw [hsq_eq, show (∑ j ∈ Finset.range (k + 1), K (k - j)) =
          ∑ j ∈ Finset.range (k + 1), K (k + 1 - 1 - j) by rfl,
        Finset.sum_range_reflect (fun m ↦ K m) (k + 1), ← hK_sum]
      exact hK_summ.sum_le_tsum (Finset.range (k + 1)) fun m _ ↦ hK_nn m
    have hcs3 : (∑ j ∈ Finset.range (k + 1), (√(K (k - j)) * ‖u j‖) ^ 2) =
        ∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hK_nn (k - j))]
    have htri_sq : ‖stateSpaceConvSeq A B C D_ff u k‖ ^ 2 ≤
        (∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [hcs1, hcs3] at hcs
    have hprod_le : (∑ j ∈ Finset.range (k + 1), √(K (k - j)) ^ 2) *
        (∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ ^ 2) ≤
        H * (∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hcs2
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK_nn (k - j)) (sq_nonneg _))
    exact htri_sq.trans (hcs.trans hprod_le)
  calc (∑ k ∈ Finset.range N, ‖stateSpaceConvSeq A B C D_ff u k‖ ^ 2)
      ≤ ∑ k ∈ Finset.range N,
          H * ∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hpt k
    _ = H * ∑ k ∈ Finset.range N,
          ∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ H * (H * ‖u‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hH_nn
          have hfilter :
              (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ ^ 2) =
                ∑ k ∈ Finset.range N,
                  ∑ j ∈ (Finset.range N).filter (· ≤ k), K (k - j) * ‖u j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkN : k < N := Finset.mem_range.mp hk
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          have hswap :
              (∑ k ∈ Finset.range N,
                  ∑ j ∈ Finset.range (k + 1), K (k - j) * ‖u j‖ ^ 2) =
                ∑ j ∈ Finset.range N,
                  ‖u j‖ ^ 2 * ∑ m ∈ Finset.range (N - j), K m := by
            rw [hfilter]
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjN : j < N := Finset.mem_range.mp hj
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_bij (fun k _ ↦ k - j) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_filter, Finset.mem_range] at hk
              rw [Finset.mem_range]
              omega
            · intro k₁ hk₁ k₂ hk₂ hdiff
              rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
              omega
            · intro m hm
              rw [Finset.mem_range] at hm
              refine ⟨j + m, ?_, by omega⟩
              rw [Finset.mem_filter, Finset.mem_range]
              omega
            · intro k _
              ring
          rw [hswap]
          calc (∑ j ∈ Finset.range N, ‖u j‖ ^ 2 * ∑ m ∈ Finset.range (N - j), K m)
              ≤ ∑ j ∈ Finset.range N, ‖u j‖ ^ 2 * H := by
                  refine Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                  rw [← hK_sum]
                  exact hK_summ.sum_le_tsum (Finset.range (N - j)) fun m _ ↦ hK_nn m
            _ = H * ∑ j ∈ Finset.range N, ‖u j‖ ^ 2 := by
                  rw [← Finset.sum_mul, mul_comm]
            _ ≤ H * ‖u‖ ^ 2 := by
                  refine mul_le_mul_of_nonneg_left ?_ hH_nn
                  rw [lp_norm_sq_eq_tsum]
                  exact hu_summ.sum_le_tsum (Finset.range N) fun j _ ↦ sq_nonneg _
    _ = H ^ 2 * ‖u‖ ^ 2 := by ring

/-- The zero-initial-state convolution output of a Schur-stable state-space realization on an
$\ell^2$ input trajectory belongs to $\ell^2$. -/
theorem memℓp_stateSpaceConvSeq {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (hA : A.IsSchurStable) (u : InformationTheory.TrajL2 nᵤ) :
    Memℓp (stateSpaceConvSeq A B C D_ff u) 2 := by
  refine memℓp_gen ?_
  obtain ⟨H, -, hbound⟩ := stateSpaceConvSeq_bound A B C D_ff hA
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (hbound u)

/-- **Causal Schur-stable state-space LTI convolution operator**: for a Schur-stable state matrix
`A : Matrix (Fin nₓ) (Fin nₓ) ℝ`, input matrix `B`, output matrix `C`, and feedthrough matrix
`D_ff`, maps an input trajectory `u ∈ TrajL2 nᵤ` to the zero-initial-state output trajectory
`y(k) = D_ff u(k) + ∑_{j=0}^{k-1} C A^{k - 1 - j} B u(j)` in `TrajL2 n_y`. -/
@[expose] def ltiStateSpaceSystemOp {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (hA : A.IsSchurStable) :
    InformationTheory.TrajL2 nᵤ →L[ℝ] InformationTheory.TrajL2 n_y :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u ↦ ⟨stateSpaceConvSeq A B C D_ff u, memℓp_stateSpaceConvSeq A B C D_ff hA u⟩
      map_add' := fun u v ↦ by
        apply lp.ext
        funext k
        apply PiLp.ext
        intro i
        change (∑ j ∈ Finset.range (k + 1),
            stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ (u j + v j)) i =
          (∑ j ∈ Finset.range (k + 1),
            stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ u j) i +
          (∑ j ∈ Finset.range (k + 1),
            stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ v j) i
        simp [Matrix.mulVec_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        apply lp.ext
        funext k
        apply PiLp.ext
        intro i
        change (∑ j ∈ Finset.range (k + 1),
            stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ (c • u j)) i =
          c * (∑ j ∈ Finset.range (k + 1),
            stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ u j) i
        simp [Matrix.mulVec_smul, Finset.mul_sum] }
    (by
      obtain ⟨H, hH_nn, hbound⟩ := stateSpaceConvSeq_bound A B C D_ff hA
      refine ⟨H, fun u ↦ ?_⟩
      have hnorm_sq :
          ‖(⟨stateSpaceConvSeq A B C D_ff u, memℓp_stateSpaceConvSeq A B C D_ff hA u⟩ :
              InformationTheory.TrajL2 n_y)‖ ^ 2 ≤ (H * ‖u‖) ^ 2 := by
        rw [lp_norm_sq_eq_tsum]
        calc (∑' k : ℕ, ‖stateSpaceConvSeq A B C D_ff u k‖ ^ 2)
            ≤ H ^ 2 * ‖u‖ ^ 2 := Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) (hbound u)
          _ = (H * ‖u‖) ^ 2 := by ring
      exact le_of_sq_le_sq hnorm_sq (mul_nonneg hH_nn (norm_nonneg u)))

/-- Coordinate evaluation of `ltiStateSpaceSystemOp A B C D_ff hA u` at time `0`:
`(G u) 0 = D_ff *ᵥ u 0`. -/
@[simp, grind =]
theorem ltiStateSpaceSystemOp_zero {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (hA : A.IsSchurStable) (u : InformationTheory.TrajL2 nᵤ) :
    ltiStateSpaceSystemOp A B C D_ff hA u 0 =
      (EuclideanSpace.equiv (Fin n_y) ℝ).symm (D_ff *ᵥ u 0) := by
  simp [ltiStateSpaceSystemOp, stateSpaceConvSeq]

/-- Coordinate evaluation of `ltiStateSpaceSystemOp A B C D_ff hA u` at successor time `k + 1`:
`(G u) (k + 1) = D_ff *ᵥ u (k + 1) + ∑_{j=0}^k C A^{k - j} B u(j)`. -/
theorem ltiStateSpaceSystemOp_succ {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (hA : A.IsSchurStable) (u : InformationTheory.TrajL2 nᵤ) (k : ℕ) :
    ltiStateSpaceSystemOp A B C D_ff hA u (k + 1) =
      (EuclideanSpace.equiv (Fin n_y) ℝ).symm
        (D_ff *ᵥ u (k + 1) + ∑ j ∈ Finset.range (k + 1), (C * A ^ (k - j) * B) *ᵥ u j) :=
  stateSpaceConvSeq_succ A B C D_ff u k

/-- Every causal Schur-stable state-space convolution operator `ltiStateSpaceSystemOp A B C D_ff hA`
is time-invariant (`IsLtiSystemOp`). -/
theorem isLtiSystemOp_ltiStateSpaceSystemOp {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (hA : A.IsSchurStable) :
    IsLtiSystemOp (ltiStateSpaceSystemOp A B C D_ff hA) := by
  intro u
  ext (_ | k) i
  · simp
  · rw [trajRightShift_succ]
    change (stateSpaceConvSeq A B C D_ff (trajRightShift u) (k + 1)) i =
      (stateSpaceConvSeq A B C D_ff u k) i
    simp only [stateSpaceConvSeq_def]
    have hsum :
        (∑ j ∈ Finset.range (k + 2),
            stateSpaceKernelEntry A B C D_ff (k + 1 - j) *ᵥ (trajRightShift u j)) =
          ∑ j ∈ Finset.range (k + 1),
            stateSpaceKernelEntry A B C D_ff (k - j) *ᵥ u j := by
      rw [Finset.sum_range_succ'
        (f := fun j ↦ stateSpaceKernelEntry A B C D_ff (k + 1 - j) *ᵥ (trajRightShift u j))
        (k + 1)]
      have h0 :
          stateSpaceKernelEntry A B C D_ff (k + 1 - 0) *ᵥ (trajRightShift u 0) = 0 := by
        rw [trajRightShift_zero]
        exact Matrix.mulVec_zero _
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      rw [trajRightShift_succ, show k + 1 - (j + 1) = k - j by omega]
    rw [hsum]

/-- **Gaussian mechanism for causal Schur-stable state-space LTI systems**: for any Schur-stable
state-space realization `(A, B, C, D_ff)`, privacy parameters `0 < ε`, `δ ∈ Set.Ioo 0 (1 / 2)`,
adjacency radius `β`, and noise scale `σ ≥ β * κ(δ, ε) * ‖G‖_∞` (`0 < σ`), the trajectory
Gaussian mechanism `u ↦ G u + w^p` is `(ε, δ)`-differentially private with respect to
$\beta$-adjacency. -/
theorem ltiStateSpaceGaussianMechanism_isTrajDiffPrivate {nₓ nᵤ n_y : ℕ}
    (A : Matrix (Fin nₓ) (Fin nₓ) ℝ) (B : Matrix (Fin nₓ) (Fin nᵤ) ℝ)
    (C : Matrix (Fin n_y) (Fin nₓ) ℝ) (D_ff : Matrix (Fin n_y) (Fin nᵤ) ℝ)
    (hA : A.IsSchurStable) {β ε δ σ : ℝ}
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 (1 / 2)) (hσ_pos : 0 < σ)
    (hσ : β * InformationTheory.gaussianMechanismScale δ ε *
      ltiHInfNorm (ltiStateSpaceSystemOp A B C D_ff hA) ≤ σ) :
    IsTrajDiffPrivate β ε δ
      (InformationTheory.trajGaussianMechanism (ltiStateSpaceSystemOp A B C D_ff hA)
        ⟨σ ^ 2, sq_nonneg σ⟩) :=
  ltiGaussianMechanism_isTrajDiffPrivate (ltiStateSpaceSystemOp A B C D_ff hA)
    hε hδ hσ_pos hσ

private lemma nontrivial_trajL2_local (n : ℕ) [NeZero n] :
    Nontrivial (InformationTheory.TrajL2 n) := by
  let u : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun _ ↦ 1)
  let x : InformationTheory.TrajL2 n := lp.single 2 (0 : ℕ) u
  refine ⟨⟨x, 0, fun hx0 ↦ ?_⟩⟩
  have hval : (x 0) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ =
      (0 : InformationTheory.TrajL2 n) 0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := by
    rw [hx0]
  simp [x, u] at hval

/-- **Non-vacuity witness for Lemma 2 on a nontrivial causal Schur-stable LTI state-space
system**: for `A = (1 / 2) • 1` on `Fin 2` (`A.IsSchurStable`), `B = 1`, `C = 1`, `D_ff = 1`, the
convolution operator `G = ltiStateSpaceSystemOp A B C D_ff hA` satisfies `G ≠ 0`, `IsLtiSystemOp G`,
`0 < ltiHInfNorm G`, and `(ε, δ)`-differential privacy under the calibrated Gaussian mechanism. -/
theorem exists_ltiStateSpaceGaussianMechanism_isTrajDiffPrivate :
    ∃ (A B C D_ff : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSchurStable)
      (β ε δ σ : ℝ),
      let G := ltiStateSpaceSystemOp A B C D_ff hA
      G ≠ 0 ∧ IsLtiSystemOp G ∧ 0 < ltiHInfNorm G ∧
      0 < β ∧ 0 < ε ∧ δ ∈ Set.Ioo 0 (1 / 2) ∧ 0 < σ ∧
      IsTrajDiffPrivate β ε δ
        (InformationTheory.trajGaussianMechanism G ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA : A.IsSchurStable := by
    rw [Matrix.isSchurStable_iff]
    have hpow : ∀ k : ℕ, A ^ k = ((1 / 2 : ℝ) ^ k) • I2 := fun k ↦ by
      induction k with
      | zero => simp [I2]
      | succ k ih =>
        rw [pow_succ, ih]
        dsimp [A, I2]
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, pow_succ]
    have ht : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • I2) atTop (𝓝 ((0 : ℝ) • I2)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).smul_const I2
    rw [zero_smul] at ht
    exact ht.congr fun k ↦ (hpow k).symm
  let G := ltiStateSpaceSystemOp A I2 I2 I2 hA
  have hNontrivial : Nontrivial (InformationTheory.TrajL2 2) := nontrivial_trajL2_local 2
  have hTop : NontrivialTopology (InformationTheory.TrajL2 2) := inferInstance
  let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let u₀ : InformationTheory.TrajL2 2 := lp.single 2 (0 : ℕ) e₀
  have hGu₀_ne : G u₀ ≠ 0 := by
    intro h0
    have hv : (G u₀ 0) 0 = (0 : InformationTheory.TrajL2 2) 0 0 := by rw [h0]
    rw [ltiStateSpaceSystemOp_zero] at hv
    simp [u₀, e₀, I2] at hv
  have hG_ne : G ≠ 0 := fun h0 ↦ hGu₀_ne (by simp [h0])
  have hnorm_pos : 0 < ltiHInfNorm G := norm_pos_iff.mpr hG_ne
  set β : ℝ := 1 / 2
  set ε : ℝ := 1
  set δ : ℝ := 1 / 4
  set σ : ℝ := β * InformationTheory.gaussianMechanismScale δ ε * ltiHInfNorm G
  have hε : 0 < ε := by norm_num
  have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hc_pos : 0 < InformationTheory.gaussianMechanismScale δ ε :=
    InformationTheory.gaussianMechanismScale_pos hε hδ
  have hσ_pos : 0 < σ := by positivity
  exact ⟨A, I2, I2, I2, hA, β, ε, δ, σ, hG_ne,
    isLtiSystemOp_ltiStateSpaceSystemOp A I2 I2 I2 hA,
    hnorm_pos, by norm_num, hε, hδ, hσ_pos,
    ltiStateSpaceGaussianMechanism_isTrajDiffPrivate A I2 I2 I2 hA hε hδ hσ_pos le_rfl⟩

end LtiGaussianMechanism

/-! ### 3. Main Design Optimization Formulations -/

section OptimizationFormulations

variable {nₓ nᵤ n_y n_w n_z : Type*}

/-- Steady-state closed-loop performance and stability feasibility predicate for Eq. (11)
(`max tr(E) s.t. E[z_k z_k^T] ≤ Z_bar`): there exists a positive-definite closed-loop
covariance `X_cl` solving the discrete Lyapunov covariance inequality
`X_cl - A_cl X_cl A_cl^T - B_cl W_cl B_cl^T ≻ 0` with `C_cl X_cl C_cl^T ≺ Z_bar`. -/
@[expose] def IsPerfBoundedDesign
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nᵤ] [DecidableEq n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Z_bar : Matrix n_z n_z ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) : Prop :=
  ∃ X_cl : Matrix (nₓ ⊕ nₓ) (nₓ ⊕ nₓ) ℝ,
    let A_cl := Dynamics.closedLoopAugA A B C A_c B_c C_c
    let B_cl := Dynamics.closedLoopAugB D B B_c
    let C_cl := Dynamics.closedLoopAugC C_z
    let W_cl := Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹
    X_cl.PosDef ∧
      (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef ∧
      (Z_bar - C_cl * X_cl * C_clᵀ).PosDef

/-- Unfolding formula for `IsPerfBoundedDesign`. -/
theorem isPerfBoundedDesign_def
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nᵤ] [DecidableEq n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Z_bar : Matrix n_z n_z ℝ)
    (A_c : Matrix nₓ nₓ ℝ) (B_c : Matrix nₓ n_y ℝ) (C_c : Matrix nᵤ nₓ ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    IsPerfBoundedDesign A B C D C_z W V Z_bar A_c B_c C_c Γ_w Γ_v =
      (∃ X_cl : Matrix (nₓ ⊕ nₓ) (nₓ ⊕ nₓ) ℝ,
        let A_cl := Dynamics.closedLoopAugA A B C A_c B_c C_c
        let B_cl := Dynamics.closedLoopAugB D B B_c
        let C_cl := Dynamics.closedLoopAugC C_z
        let W_cl := Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹
        X_cl.PosDef ∧
          (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef ∧
          (Z_bar - C_cl * X_cl * C_clᵀ).PosDef) := rfl

/-- Steady-state Luenberger estimation-error lower-bound feasibility predicate for Eq. (12)
(`min tr(Z_bar) s.t. E[e_k e_k^T] ≥ E_under` across candidate observer gains `B_hat`). -/
@[expose] def IsPrivacyBoundedDesign
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nᵤ] [DecidableEq n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (E_under : Matrix nₓ nₓ ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) : Prop :=
  ∀ (B_hat : Matrix nₓ n_y ℝ) (E : Matrix nₓ nₓ ℝ),
    E.PosDef →
    (E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ -
      D * W * Dᵀ - B * Γ_w⁻¹ * Bᵀ - B_hat * V * B_hatᵀ - B_hat * Γ_v⁻¹ * B_hatᵀ).PosDef →
    (E - E_under).PosSemidef

/-- Unfolding formula for `IsPrivacyBoundedDesign`. -/
theorem isPrivacyBoundedDesign_def
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nᵤ] [DecidableEq n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (E_under : Matrix nₓ nₓ ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    IsPrivacyBoundedDesign A B C D W V E_under Γ_w Γ_v =
      (∀ (B_hat : Matrix nₓ n_y ℝ) (E : Matrix nₓ nₓ ℝ),
        E.PosDef →
        (E - (A - B_hat * C) * E * (A - B_hat * C)ᵀ -
          D * W * Dᵀ - B * Γ_w⁻¹ * Bᵀ - B_hat * V * B_hatᵀ - B_hat * Γ_v⁻¹ * B_hatᵀ).PosDef →
        (E - E_under).PosSemidef) := rfl

end OptimizationFormulations

end Papers.arxiv_2403_08065
end
