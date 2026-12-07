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

/-!
# Full-Order Dynamic Controller and Adversary Estimator Co-Design (Theorems 1 & 2)

This module formalizes Subsections 4.1 and 4.2 of Section 4 in Raman Goyal,
Dhrubajit Chowdhury, and Shantanu Rane, *"System Design Approach for Control of Differentially
Private Dynamical Systems"* (`arXiv:2403.08065v1`), developing:

1. **Full-order augmented estimator operators and Scherer–Gahinet–Chilali congruence**:
   the augmented plant–estimator state matrix `fullOrderEstAugA`, noise matrices
   `channelFullEstAugB` and `sensorFullEstAugB`, estimation-error readout matrix
   `fullOrderEstAugC = [I, -I]`, and exact congruence identities reducing the nonlinear
   covariance inequalities to linear matrix inequalities.
2. **Theorem 1 (Communication-channel adversary co-design)**:
   `channelFullEstGainLMI`, `fullEstBoundLMI`, the exact LMI-to-Lyapunov equivalence
   `theorem1_equiv`, closed-loop and estimator Schur stability `theorem1_isSchurStable`, and
   the three-matrix dynamic controller factorization `theorem1_controller_factorization`.
3. **Theorem 2 (Direct-sensor adversary co-design)**:
   `sensorFullEstGainLMI`, the exact LMI-to-Lyapunov equivalence `theorem2_equiv`, and
   closed-loop and estimator Schur stability `theorem2_isSchurStable`.
4. **Adversary comparison and non-vacuity witness**:
   `theorem1_implies_theorem2` showing every communication-channel feasible solution is
   direct-sensor feasible with strictly smaller precision trace `tr(Γ_w) < tr(Γ_w + Γ_v)`, and
   `exists_theorem1_and_theorem2_feasible_fin_two` exhibiting a nontrivial `Fin 2` joint
   witness.

## Main declarations

- `Papers.arxiv_2403_08065.fullOrderEstAugA`,
  `Papers.arxiv_2403_08065.channelFullEstAugB`,
  `Papers.arxiv_2403_08065.sensorFullEstAugB`,
  `Papers.arxiv_2403_08065.fullOrderEstAugC`,
  `Papers.arxiv_2403_08065.fullOrderEst_congruence_augA`,
  `Papers.arxiv_2403_08065.channelFullEst_congruence_augB`,
  `Papers.arxiv_2403_08065.sensorFullEst_congruence_augB`,
  `Papers.arxiv_2403_08065.fullOrderEst_congruence_augC`.
- `Papers.arxiv_2403_08065.channelFullEstGainLMI`,
  `Papers.arxiv_2403_08065.fullEstBoundLMI`,
  `Papers.arxiv_2403_08065.theorem1_equiv`,
  `Papers.arxiv_2403_08065.theorem1_isSchurStable`,
  `Papers.arxiv_2403_08065.theorem1_controller_factorization`.
- `Papers.arxiv_2403_08065.sensorFullEstNoiseCov`,
  `Papers.arxiv_2403_08065.sensorFullEstGainLMI`,
  `Papers.arxiv_2403_08065.theorem2_equiv`,
  `Papers.arxiv_2403_08065.theorem2_isSchurStable`.
- `Papers.arxiv_2403_08065.theorem1_implies_theorem2`,
  `Papers.arxiv_2403_08065.exists_theorem1_and_theorem2_feasible_fin_two`.

## Source correspondence

From `main.tex` (`arXiv:2403.08065v1`), Section 4,
Subsections 4.1–4.2 (compiled lines 274–558):

- Subsection 4.1 (Adversary with access to communication channels, Theorem 1, Eqs. 13–30,
  lines 277–520): `channelFullEstGainLMI`, `fullEstBoundLMI`, `theorem1_equiv`,
  `theorem1_isSchurStable`, and `theorem1_controller_factorization`.
- Subsection 4.2 (Adversary with direct access to measurements, Theorem 2, Eq. 31–32,
  lines 522–554): `sensorFullEstGainLMI`, `theorem2_equiv`, and `theorem2_isSchurStable`.
- Comparison and joint witness: `theorem1_implies_theorem2` and
  `exists_theorem1_and_theorem2_feasible_fin_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2403_08065

/-! ### 1. Full-Order Augmented Estimator Operators and Congruence Identities -/

section FullOrderCongruence

variable {nₓ nᵤ n_y n_w : Type*}

/-- Augmented plant–estimator state transition matrix
`A_hat_cl = [A, 0; B_hat * C, A_hat]` coupling plant state `x_k` and estimator state `x_hat_k`
when `u_k` enters both equations identically. -/
@[expose] def fullOrderEstAugA [Fintype n_y] (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_hat : Matrix nₓ nₓ ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    Matrix (nₓ ⊕ nₓ) (nₓ ⊕ nₓ) ℝ :=
  fromBlocks A 0 (B_hat * C) A_hat

/-- Definitional unfolding of `fullOrderEstAugA`. -/
theorem fullOrderEstAugA_def [Fintype n_y] (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_hat : Matrix nₓ nₓ ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    fullOrderEstAugA A C A_hat B_hat = fromBlocks A 0 (B_hat * C) A_hat := rfl

/-- Block evaluation of `fullOrderEstAugA`. -/
@[simp, grind =]
theorem fullOrderEstAugA_apply [Fintype n_y] (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_hat : Matrix nₓ nₓ ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    fullOrderEstAugA A C A_hat B_hat = fromBlocks A 0 (B_hat * C) A_hat := rfl

/-- `fullOrderEstAugA` coincides with `Dynamics.closedLoopAugA` evaluated at zero controller
feedthrough `C_c = 0`. -/
theorem fullOrderEstAugA_eq_closedLoopAugA [Fintype nᵤ] [Fintype n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (A_hat : Matrix nₓ nₓ ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    fullOrderEstAugA A C A_hat B_hat = Dynamics.closedLoopAugA A B C A_hat B_hat 0 := by
  simp [fullOrderEstAugA_apply, Dynamics.closedLoopAugA_apply]

/-- Augmented plant–estimator noise input matrix under a communication-channel adversary
observing `y_k^a = y_bar_k`:
`B_hat_cl = [D, B, 0, 0; 0, 0, B_hat, B_hat] = Dynamics.closedLoopAugB D B B_hat`. -/
@[expose] def channelFullEstAugB
    (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) ℝ :=
  Dynamics.closedLoopAugB D B B_hat

/-- Definitional unfolding of `channelFullEstAugB`. -/
theorem channelFullEstAugB_def (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    channelFullEstAugB D B B_hat = Dynamics.closedLoopAugB D B B_hat := rfl

/-- Block evaluation of `channelFullEstAugB`. -/
@[simp, grind =]
theorem channelFullEstAugB_apply (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ)
    (B_hat : Matrix nₓ n_y ℝ) :
    channelFullEstAugB D B B_hat = fromBlocks (fromCols D B) 0 0 (fromCols B_hat B_hat) := rfl

/-- Estimation-error readout matrix `C_hat_cl = [I, -I]` mapping `(x_k, x_hat_k)` to
`e_k = x_k - x_hat_k`. -/
@[expose] def fullOrderEstAugC [DecidableEq nₓ] : Matrix nₓ (nₓ ⊕ nₓ) ℝ :=
  fromCols 1 (-1)

/-- Definitional unfolding of `fullOrderEstAugC`. -/
theorem fullOrderEstAugC_def [DecidableEq nₓ] :
    (fullOrderEstAugC : Matrix nₓ (nₓ ⊕ nₓ) ℝ) = fromCols 1 (-1) := rfl

/-- Block evaluation of `fullOrderEstAugC`. -/
@[simp, grind =]
theorem fullOrderEstAugC_apply [DecidableEq nₓ] :
    (fullOrderEstAugC : Matrix nₓ (nₓ ⊕ nₓ) ℝ) = fromCols 1 (-1) := rfl

/-- **Scherer–Gahinet–Chilali congruence on full-order estimator dynamics**:
for `S_hat = (1 - Y_hat * X_hat) * U_hat⁻¹`, `B_hat = S_hat⁻¹ * F_hat`, and
`A_hat = S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹`,
`Π_hatᵀ * fullOrderEstAugA A C A_hat B_hat * closedLoopAugX X_hat Y_hat S_hat U_hat * Π_hat =
  fromBlocks (A * X_hat) A Q_hat (Y_hat * A + F_hat * C)`. -/
theorem fullOrderEst_congruence_augA
    [Fintype nₓ] [Fintype n_y] [DecidableEq nₓ]
    (A : Matrix nₓ nₓ ℝ) (C : Matrix n_y nₓ ℝ)
    (X_hat Y_hat S_hat U_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (hX : X_hat.IsSymm) (hY : Y_hat.IsSymm)
    (hS : IsUnit S_hat) (hU : IsUnit U_hat) (hYX : Y_hat * X_hat + S_hat * U_hat = 1) :
    let B_hat := S_hat⁻¹ * F_hat
    let A_hat := S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹
    (Dynamics.schererCongruenceMat Y_hat S_hat)ᵀ *
        fullOrderEstAugA A C A_hat B_hat *
        Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat *
        Dynamics.schererCongruenceMat Y_hat S_hat =
      fromBlocks (A * X_hat) A Q_hat (Y_hat * A + F_hat * C) := by
  intro B_hat A_hat
  have hcl := Dynamics.schererCongruence_closedLoopAugA A (0 : Matrix nₓ nₓ ℝ) C
    X_hat Y_hat S_hat U_hat Q_hat F_hat 0 hX hY hS hU hYX
  dsimp only at hcl
  simpa [fullOrderEstAugA_eq_closedLoopAugA A (0 : Matrix nₓ nₓ ℝ) C A_hat B_hat,
    Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero] using hcl

/-- **Scherer–Gahinet–Chilali congruence on communication-channel estimator noise matrix**:
`(schererCongruenceMat Y_hat S_hat)ᵀ * channelFullEstAugB D B (S_hat⁻¹ * F_hat) =
  fromBlocks (fromCols D B) 0 (fromCols (Y_hat * D) (Y_hat * B)) (fromCols F_hat F_hat)`. -/
theorem channelFullEst_congruence_augB
    [Fintype nₓ] [DecidableEq nₓ]
    (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ)
    (Y_hat S_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (hY : Y_hat.IsSymm) (hS : IsUnit S_hat) :
    (Dynamics.schererCongruenceMat Y_hat S_hat)ᵀ *
        channelFullEstAugB D B (S_hat⁻¹ * F_hat) =
      fromBlocks (fromCols D B) 0 (fromCols (Y_hat * D) (Y_hat * B)) (fromCols F_hat F_hat) :=
  Dynamics.schererCongruence_closedLoopAugB D B Y_hat S_hat F_hat hY hS

/-- **Scherer–Gahinet–Chilali congruence on estimation-error readout `[I, -I]`**:
`fullOrderEstAugC * closedLoopAugX X_hat Y_hat S_hat U_hat * schererCongruenceMat Y_hat S_hat =
  fromCols (X_hat - U_hat) 1`. -/
theorem fullOrderEst_congruence_augC
    [Fintype nₓ] [DecidableEq nₓ]
    {X_hat Y_hat S_hat U_hat : Matrix nₓ nₓ ℝ}
    (hX : X_hat.IsSymm) (hY : Y_hat.IsSymm)
    (hS : IsUnit S_hat) (hYX : Y_hat * X_hat + S_hat * U_hat = 1) :
    fullOrderEstAugC * Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat *
        Dynamics.schererCongruenceMat Y_hat S_hat =
      fromCols (X_hat - U_hat) 1 := by
  rw [Matrix.mul_assoc, Dynamics.closedLoopAugX_mul_schererCongruenceMat hX hY hS hYX,
    fullOrderEstAugC_apply, fromCols_mul_fromBlocks]
  simp [sub_eq_add_neg]

end FullOrderCongruence

/-! ### 2. Theorem 1: Communication-Channel Adversary Full-Order Co-Design -/

section Theorem1CommunicationChannel

variable {nₓ nᵤ n_y n_w n_z : Type*}

/-- Linearized full-order estimator covariance LMI under a communication-channel adversary
observing `y_k^a = y_bar_k = C x_k + v_k + v_k^p`. -/
@[expose] def channelFullEstGainLMI [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    Matrix (((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)))
      (((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y))) ℝ :=
  Dynamics.closedLoopGainLMI A B C D X_hat Y_hat Q_hat F_hat 0 W Γ_w⁻¹ V Γ_v⁻¹

/-- Definitional unfolding of `channelFullEstGainLMI`. -/
theorem channelFullEstGainLMI_def [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v =
      Dynamics.closedLoopGainLMI A B C D X_hat Y_hat Q_hat F_hat 0 W Γ_w⁻¹ V Γ_v⁻¹ := rfl

/-- Block evaluation of `channelFullEstGainLMI`. -/
@[simp, grind =]
theorem channelFullEstGainLMI_apply [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) :
    channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v =
      Dynamics.closedLoopGainLMI A B C D X_hat Y_hat Q_hat F_hat 0 W Γ_w⁻¹ V Γ_v⁻¹ := rfl

/-- Linearized full-order estimation-error covariance upper-bound LMI
`fromBlocks E_bar (fromCols (X_hat - U_hat) 1) (fromRows (X_hatᵀ - U_hatᵀ) 1)
  (fromBlocks X_hat 1 1 Y_hat)` enforcing `C_hat_cl * X_hat_cl * C_hat_clᵀ < E_bar`. -/
@[expose] def fullEstBoundLMI [DecidableEq nₓ]
    (E_bar X_hat Y_hat U_hat : Matrix nₓ nₓ ℝ) :
    Matrix (nₓ ⊕ (nₓ ⊕ nₓ)) (nₓ ⊕ (nₓ ⊕ nₓ)) ℝ :=
  fromBlocks E_bar (fromCols (X_hat - U_hat) 1) (fromRows (X_hatᵀ - U_hatᵀ) 1)
    (fromBlocks X_hat 1 1 Y_hat)

/-- Definitional unfolding of `fullEstBoundLMI`. -/
theorem fullEstBoundLMI_def [DecidableEq nₓ]
    (E_bar X_hat Y_hat U_hat : Matrix nₓ nₓ ℝ) :
    fullEstBoundLMI E_bar X_hat Y_hat U_hat =
      fromBlocks E_bar (fromCols (X_hat - U_hat) 1) (fromRows (X_hatᵀ - U_hatᵀ) 1)
        (fromBlocks X_hat 1 1 Y_hat) := rfl

/-- Block evaluation of `fullEstBoundLMI`. -/
@[simp, grind =]
theorem fullEstBoundLMI_apply [DecidableEq nₓ]
    (E_bar X_hat Y_hat U_hat : Matrix nₓ nₓ ℝ) :
    fullEstBoundLMI E_bar X_hat Y_hat U_hat =
      fromBlocks E_bar (fromCols (X_hat - U_hat) 1) (fromRows (X_hatᵀ - U_hatᵀ) 1)
        (fromBlocks X_hat 1 1 Y_hat) := rfl

private lemma isUnit_sub_mul_inv_of_posDef [Fintype nₓ] [DecidableEq nₓ]
    {X_hat Y_hat U_hat : Matrix nₓ nₓ ℝ}
    (hXY : (fromBlocks X_hat (1 : Matrix nₓ nₓ ℝ) 1 Y_hat).PosDef) (hU : IsUnit U_hat) :
    let S_hat := (1 - Y_hat * X_hat) * U_hat⁻¹
    IsUnit S_hat ∧ Y_hat * X_hat + S_hat * U_hat = 1 := by
  intro S_hat
  obtain ⟨h1sub, -, -, -⟩ := Dynamics.isUnit_one_sub_mul_of_fromBlocks_posDef hXY
  have hS_unit : IsUnit S_hat := h1sub.mul (isUnit_nonsing_inv_iff.mpr hU)
  cases hU.nonempty_invertible
  have hYX : Y_hat * X_hat + S_hat * U_hat = 1 := by
    dsimp [S_hat]
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible U_hat, Matrix.mul_one]
    abel
  exact ⟨hS_unit, hYX⟩

private lemma isUnit_sub_mul_inv_of_closedLoopAugX_posDef [Fintype nₓ] [DecidableEq nₓ]
    {X_hat Y_hat U_hat : Matrix nₓ nₓ ℝ}
    (hX_cl : (Dynamics.closedLoopAugX X_hat Y_hat
      ((1 - Y_hat * X_hat) * U_hat⁻¹) U_hat).PosDef)
    (hU : IsUnit U_hat) :
    let S_hat := (1 - Y_hat * X_hat) * U_hat⁻¹
    IsUnit S_hat ∧ Y_hat * X_hat + S_hat * U_hat = 1 := by
  intro S_hat
  have hS_unit : IsUnit S_hat := by
    by_cases hne : Nonempty nₓ
    · obtain ⟨i₀⟩ := hne
      by_contra hnot
      have hnotT : ¬ IsUnit S_hatᵀ := fun hT ↦
        hnot ((Matrix.isUnit_iff_isUnit_det S_hat).mpr (by
          rw [← Matrix.det_transpose]
          exact (Matrix.isUnit_iff_isUnit_det S_hatᵀ).mp hT))
      have hdet : ¬ IsUnit (S_hatᵀ).det := fun hd ↦ hnotT ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
      have hinv0 : (S_hatᵀ)⁻¹ = 0 := by
        rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet, zero_smul]
      have hsub := hX_cl.submatrix (@Sum.inr_injective nₓ nₓ)
      have hdiag := hsub.diag_pos (i := i₀)
      have heq0 : (Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat).submatrix Sum.inr Sum.inr =
          (0 : Matrix nₓ nₓ ℝ) := by
        ext i j
        simp [Dynamics.closedLoopAugX_apply, hinv0]
      rw [heq0, Matrix.zero_apply] at hdiag
      exact lt_irrefl (0 : ℝ) hdiag
    · have : IsEmpty nₓ := not_nonempty_iff.mp hne
      rw [Subsingleton.elim S_hat 1]
      exact isUnit_one
  cases hU.nonempty_invertible
  have hYX : Y_hat * X_hat + S_hat * U_hat = 1 := by
    dsimp [S_hat]
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible U_hat, Matrix.mul_one]
    abel
  exact ⟨hS_unit, hYX⟩

private lemma channelFullEstGainLMI_posDef_iff_lyapunov
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat S_hat U_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X_hat.IsSymm) (hY : Y_hat.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hS : IsUnit S_hat) (hU : IsUnit U_hat) (hYX : Y_hat * X_hat + S_hat * U_hat = 1) :
    let B_hat := S_hat⁻¹ * F_hat
    let A_hat := S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹
    let X_hat_cl := Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat
    let A_hat_cl := fullOrderEstAugA A C A_hat B_hat
    let B_hat_cl := channelFullEstAugB D B B_hat
    let W_cl := Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹
    (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v).PosDef ↔
      (X_hat_cl - A_hat_cl * X_hat_cl * A_hat_clᵀ - B_hat_cl * W_cl * B_hat_clᵀ).PosDef ∧
        X_hat_cl.PosDef := by
  intro B_hat A_hat X_hat_cl A_hat_cl B_hat_cl W_cl
  have hgain := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D
    X_hat Y_hat S_hat U_hat Q_hat F_hat 0 W Γ_w⁻¹ V Γ_v⁻¹
    hX hY hW hΓw.inv hV hΓv.inv hS hU hYX
  dsimp only at hgain
  have hA_eq :
      Dynamics.closedLoopAugA A B C
          (S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat -
            Y_hat * B * (0 : Matrix nᵤ nₓ ℝ)) * U_hat⁻¹)
          (S_hat⁻¹ * F_hat) ((0 : Matrix nᵤ nₓ ℝ) * U_hat⁻¹) =
        fullOrderEstAugA A C (S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹)
          (S_hat⁻¹ * F_hat) := by
    rw [fullOrderEstAugA_eq_closedLoopAugA A B C _ (S_hat⁻¹ * F_hat)]
    simp only [Matrix.mul_zero, sub_zero, Matrix.zero_mul]
  rw [hA_eq] at hgain
  dsimp only [X_hat_cl, A_hat_cl, B_hat_cl, W_cl, A_hat, B_hat]
  rw [channelFullEstGainLMI_apply, channelFullEstAugB_def]
  exact hgain

private lemma channelFullEstGainLMI_topLeft_posDef
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    {A : Matrix nₓ nₓ ℝ} {B : Matrix nₓ nᵤ ℝ} {C : Matrix n_y nₓ ℝ} {D : Matrix nₓ n_w ℝ}
    {X_hat Y_hat Q_hat : Matrix nₓ nₓ ℝ} {F_hat : Matrix nₓ n_y ℝ}
    {W : Matrix n_w n_w ℝ} {V : Matrix n_y n_y ℝ}
    {Γ_w : Matrix nᵤ nᵤ ℝ} {Γ_v : Matrix n_y n_y ℝ}
    (he : (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v).PosDef) :
    (fromBlocks X_hat (1 : Matrix nₓ nₓ ℝ) 1 Y_hat).PosDef := by
  let f : nₓ ⊕ nₓ → ((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) :=
    Sum.inl ∘ Sum.inl
  have hsub := he.submatrix (Sum.inl_injective.comp Sum.inl_injective : Function.Injective f)
  have heq :
      (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v).submatrix f f =
        fromBlocks X_hat 1 1 Y_hat := by
    ext i j
    change (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v)
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = fromBlocks X_hat 1 1 Y_hat i j
    rw [channelFullEstGainLMI_apply, Dynamics.closedLoopGainLMI_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₁]
  rwa [heq] at hsub

private lemma fullEstBoundLMI_posDef_iff
    [Fintype nₓ] [DecidableEq nₓ]
    (E_bar X_hat Y_hat S_hat U_hat : Matrix nₓ nₓ ℝ)
    (hX : X_hat.IsSymm) (hY : Y_hat.IsSymm)
    (hS : IsUnit S_hat) (hYX : Y_hat * X_hat + S_hat * U_hat = 1)
    (hX_cl : (Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat).PosDef) :
    let X_hat_cl := Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat
    let C_hat_cl : Matrix nₓ (nₓ ⊕ nₓ) ℝ := fullOrderEstAugC
    (fullEstBoundLMI E_bar X_hat Y_hat U_hat).PosDef ↔
      (E_bar - C_hat_cl * X_hat_cl * C_hat_clᵀ).PosDef := by
  intro X_hat_cl C_hat_cl
  let Pi_hat := Dynamics.schererCongruenceMat Y_hat S_hat
  let P₂ : Matrix (nₓ ⊕ (nₓ ⊕ nₓ)) (nₓ ⊕ (nₓ ⊕ nₓ)) ℝ := fromBlocks 1 0 0 Pi_hat
  have hPi_unit : IsUnit Pi_hat := (Dynamics.isUnit_schererCongruenceMat_iff Y_hat S_hat).mpr hS
  have hP₂_unit : IsUnit P₂ := by
    rw [isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, hPi_unit⟩
  have hX_symm : X_hat_clᵀ = X_hat_cl :=
    (Dynamics.isSymm_closedLoopAugX hX hY hS hYX).eq
  have htr_left : X_hat_cl * C_hat_clᵀ = (C_hat_cl * X_hat_cl)ᵀ := by
    rw [transpose_mul, hX_symm]
  have htr_top : (fromRows (X_hatᵀ - U_hatᵀ) (1 : Matrix nₓ nₓ ℝ)) =
      (fromCols (X_hat - U_hat) 1)ᵀ := by
    rw [transpose_fromCols, transpose_sub, transpose_one]
  have hconj :
      P₂ᵀ * fromBlocks E_bar (C_hat_cl * X_hat_cl) (X_hat_cl * C_hat_clᵀ) X_hat_cl * P₂ =
        fullEstBoundLMI E_bar X_hat Y_hat U_hat := by
    rw [fullEstBoundLMI_apply, htr_top]
    dsimp only [P₂]
    rw [fromBlocks_transpose, transpose_one, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one,
      zero_add, add_zero]
    congr 1
    · exact fullOrderEst_congruence_augC hX hY hS hYX
    · rw [htr_left, ← transpose_mul, fullOrderEst_congruence_augC hX hY hS hYX]
    · exact Dynamics.schererCongruence_closedLoopAugX hX hY hS hYX
  have hiff := (hP₂_unit.posDef_star_left_conjugate_iff
    (x := fromBlocks E_bar (C_hat_cl * X_hat_cl) (X_hat_cl * C_hat_clᵀ) X_hat_cl)).symm
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hconj] at hiff
  rw [← hiff, htr_left, PosDef.fromBlocks₂₂_posDef E_bar (C_hat_cl * X_hat_cl) hX_cl]
  cases hX_cl.isUnit.nonempty_invertible
  have hprod : (C_hat_cl * X_hat_cl) * X_hat_cl⁻¹ * (C_hat_cl * X_hat_cl)ᵀ =
      C_hat_cl * X_hat_cl * C_hat_clᵀ := by
    rw [transpose_mul, hX_symm]
    calc (C_hat_cl * X_hat_cl) * X_hat_cl⁻¹ * (X_hat_cl * C_hat_clᵀ)
        = C_hat_cl * (X_hat_cl * X_hat_cl⁻¹) * X_hat_cl * C_hat_clᵀ := by
            simp only [Matrix.mul_assoc]
      _ = C_hat_cl * X_hat_cl * C_hat_clᵀ := by
            rw [Matrix.mul_inv_of_invertible X_hat_cl, Matrix.mul_one]
  rw [hprod]

/-- **Theorem 1 (Full-order dynamic controller and adversary estimator co-design under
communication-channel adversary)**:
for symmetric `X, Y, X_hat, Y_hat`, positive-definite noise covariances `W, V, Γ_w, Γ_v`,
invertible `S, U, U_hat`, and `Y * X + S * U = 1`, setting
`S_hat = (1 - Y_hat * X_hat) * U_hat⁻¹` (with `IsUnit (1 - Y_hat * X_hat)` when
`fromBlocks X_hat 1 1 Y_hat > 0`),
- `B_c = S⁻¹ * F`, `C_c = L * U⁻¹`,
  `A_c = S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹`,
- `B_hat = S_hat⁻¹ * F_hat`,
  `A_hat = S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹`,
the four co-design LMIs (Eqs. 13–16) are jointly positive definite if and only if:
1. the closed-loop state covariance `X_cl` satisfies `X_cl > 0` and
   `X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ > 0`,
2. the regulated output covariance satisfies `Z_bar - C_cl * X_cl * C_clᵀ > 0`,
3. the augmented plant–estimator state covariance `X_hat_cl` satisfies `X_hat_cl > 0` and
   `X_hat_cl - A_hat_cl * X_hat_cl * A_hat_clᵀ - B_hat_cl * W_cl * B_hat_clᵀ > 0`, and
4. the estimation error covariance satisfies `E_bar - C_hat_cl * X_hat_cl * C_hat_clᵀ > 0`. -/
theorem theorem1_equiv
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w] [Finite n_z]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (Z_bar : Matrix n_z n_z ℝ) (E_bar : Matrix nₓ nₓ ℝ)
    (X_hat Y_hat U_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (hX_hat : X_hat.IsSymm) (hY_hat : Y_hat.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hS : IsUnit S) (hU : IsUnit U) (hYX : Y * X + S * U = 1)
    (hU_hat : IsUnit U_hat) :
    let S_hat := (1 - Y_hat * X_hat) * U_hat⁻¹
    let B_c := S⁻¹ * F
    let C_c := L * U⁻¹
    let A_c := S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹
    let B_hat := S_hat⁻¹ * F_hat
    let A_hat := S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹
    let X_cl := Dynamics.closedLoopAugX X Y S U
    let A_cl := Dynamics.closedLoopAugA A B C A_c B_c C_c
    let B_cl := Dynamics.closedLoopAugB D B B_c
    let C_cl := Dynamics.closedLoopAugC C_z
    let X_hat_cl := Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat
    let A_hat_cl := fullOrderEstAugA A C A_hat B_hat
    let B_hat_cl := channelFullEstAugB D B B_hat
    let C_hat_cl : Matrix nₓ (nₓ ⊕ nₓ) ℝ := fullOrderEstAugC
    let W_cl := Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹
    (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v).PosDef ∧
      (fullEstBoundLMI E_bar X_hat Y_hat U_hat).PosDef ↔
    (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef ∧
      X_cl.PosDef ∧
      (Z_bar - C_cl * X_cl * C_clᵀ).PosDef ∧
      (X_hat_cl - A_hat_cl * X_hat_cl * A_hat_clᵀ - B_hat_cl * W_cl * B_hat_clᵀ).PosDef ∧
      X_hat_cl.PosDef ∧
      (E_bar - C_hat_cl * X_hat_cl * C_hat_clᵀ).PosDef := by
  intro S_hat B_c C_c A_c B_hat A_hat X_cl A_cl B_cl C_cl X_hat_cl A_hat_cl B_hat_cl C_hat_cl W_cl
  have hgain := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y S U Q F L
    W Γ_w⁻¹ V Γ_v⁻¹ hX hY hW hΓw.inv hV hΓv.inv hS hU hYX
  dsimp only at hgain
  refine ⟨fun ⟨hg, hp, he, hb⟩ ↦ ?_, fun ⟨hlyap, hX_cl, hp, helyap, hX_hat_cl, hb⟩ ↦ ?_⟩
  · obtain ⟨hlyap, hX_cl⟩ := hgain.mp hg
    have hperf := (Dynamics.closedLoopPerfLMI_posDef_iff Z_bar C_z X Y S U
      hX hY hS hYX hX_cl).mp hp
    obtain ⟨hS_hat, hYX_hat⟩ :=
      isUnit_sub_mul_inv_of_posDef (channelFullEstGainLMI_topLeft_posDef he) hU_hat
    have hest := channelFullEstGainLMI_posDef_iff_lyapunov A B C D
      X_hat Y_hat S_hat U_hat Q_hat F_hat W V Γ_w Γ_v
      hX_hat hY_hat hW hV hΓw hΓv hS_hat hU_hat hYX_hat
    dsimp only at hest
    obtain ⟨helyap, hX_hat_cl⟩ := hest.mp he
    have hbound := fullEstBoundLMI_posDef_iff E_bar X_hat Y_hat S_hat U_hat
      hX_hat hY_hat hS_hat hYX_hat hX_hat_cl
    dsimp only at hbound
    exact ⟨hlyap, hX_cl, hperf, helyap, hX_hat_cl, hbound.mp hb⟩
  · have hperf := (Dynamics.closedLoopPerfLMI_posDef_iff Z_bar C_z X Y S U
      hX hY hS hYX hX_cl).mpr hp
    obtain ⟨hS_hat, hYX_hat⟩ := isUnit_sub_mul_inv_of_closedLoopAugX_posDef hX_hat_cl hU_hat
    have hest := channelFullEstGainLMI_posDef_iff_lyapunov A B C D
      X_hat Y_hat S_hat U_hat Q_hat F_hat W V Γ_w Γ_v
      hX_hat hY_hat hW hV hΓw hΓv hS_hat hU_hat hYX_hat
    dsimp only at hest
    have hbound := fullEstBoundLMI_posDef_iff E_bar X_hat Y_hat S_hat U_hat
      hX_hat hY_hat hS_hat hYX_hat hX_hat_cl
    dsimp only at hbound
    exact ⟨hgain.mpr ⟨hlyap, hX_cl⟩, hperf, hest.mpr ⟨helyap, hX_hat_cl⟩, hbound.mpr hb⟩

/-- **Schur stability for Theorem 1**: any feasible solution of the communication-channel
co-design LMIs yields a Schur-stable closed-loop state matrix `A_cl` and a Schur-stable augmented
plant–estimator state matrix `fullOrderEstAugA A C A_hat B_hat`. -/
theorem theorem1_isSchurStable
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (X_hat Y_hat U_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (hX_hat : X_hat.IsSymm) (hY_hat : Y_hat.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hS : IsUnit S) (hU : IsUnit U) (hYX : Y * X + S * U = 1) (hU_hat : IsUnit U_hat)
    (hgain : (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef)
    (hest : (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v).PosDef) :
    (Dynamics.closedLoopAugA A B C
        (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
        (S⁻¹ * F) (L * U⁻¹)).IsSchurStable ∧
      (fullOrderEstAugA A C
        (((1 - Y_hat * X_hat) * U_hat⁻¹)⁻¹ *
          (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹)
        (((1 - Y_hat * X_hat) * U_hat⁻¹)⁻¹ * F_hat)).IsSchurStable := by
  set S_hat := (1 - Y_hat * X_hat) * U_hat⁻¹
  obtain ⟨hS_hat, hYX_hat⟩ :=
    isUnit_sub_mul_inv_of_posDef (channelFullEstGainLMI_topLeft_posDef hest) hU_hat
  have hgain_iff := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y S U Q F L
    W Γ_w⁻¹ V Γ_v⁻¹ hX hY hW hΓw.inv hV hΓv.inv hS hU hYX
  dsimp only at hgain_iff
  obtain ⟨hlyap, hX_cl⟩ := hgain_iff.mp hgain
  have hest_iff := channelFullEstGainLMI_posDef_iff_lyapunov A B C D
    X_hat Y_hat S_hat U_hat Q_hat F_hat W V Γ_w Γ_v
    hX_hat hY_hat hW hV hΓw hΓv hS_hat hU_hat hYX_hat
  dsimp only at hest_iff
  obtain ⟨helyap, hX_hat_cl⟩ := hest_iff.mp hest
  have hW_cl : (Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹).PosSemidef :=
    (Dynamics.posDef_closedLoopNoiseCov hW hΓw.inv hV hΓv.inv).posSemidef
  exact ⟨Dynamics.isSchurStable_closedLoopAugA_of_lyapunov hX_cl hW_cl hlyap,
    Dynamics.isSchurStable_closedLoopAugA_of_lyapunov hX_hat_cl hW_cl helyap⟩

/-- **Dynamic controller three-matrix reconstruction factorization (Eq. 19)**:
`fromBlocks A_c B_c C_c 0` equals the three-matrix block product
`fromBlocks S⁻¹ (-S⁻¹ * Y * B) 0 1 * fromBlocks (Q - Y * A * X) F L 0 *
  fromBlocks U⁻¹ 0 (-C * X * U⁻¹) 1`. -/
theorem theorem1_controller_factorization
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ) :
    fromBlocks (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
      (S⁻¹ * F) (L * U⁻¹) 0 =
      fromBlocks S⁻¹ (-S⁻¹ * Y * B) 0 1 *
        fromBlocks (Q - Y * A * X) F L 0 *
        fromBlocks U⁻¹ 0 (-C * X * U⁻¹) 1 :=
  Dynamics.fromBlocks_controller_eq_mul_mul A B C X Y S U Q F L

end Theorem1CommunicationChannel

/-! ### 3. Theorem 2: Direct-Sensor Adversary Full-Order Co-Design -/

section Theorem2DirectSensor

variable {nₓ nᵤ n_y n_w n_z : Type*}

/-- Block-diagonal noise covariance `blockDiag(blockDiag(W, Γ_w_inv), V)` for the three-channel
noise vector `(w_k, w_k^p, v_k)` when the adversary accesses `y_k^a = y_k = C x_k + v_k`
directly (omitting `v_k^p`). -/
@[expose] def sensorFullEstNoiseCov
    (W : Matrix n_w n_w ℝ) (Γ_w_inv : Matrix nᵤ nᵤ ℝ) (V : Matrix n_y n_y ℝ) :
    Matrix ((n_w ⊕ nᵤ) ⊕ n_y) ((n_w ⊕ nᵤ) ⊕ n_y) ℝ :=
  fromBlocks (fromBlocks W 0 0 Γ_w_inv) 0 0 V

/-- Definitional unfolding of `sensorFullEstNoiseCov`. -/
theorem sensorFullEstNoiseCov_def
    (W : Matrix n_w n_w ℝ) (Γ_w_inv : Matrix nᵤ nᵤ ℝ) (V : Matrix n_y n_y ℝ) :
    sensorFullEstNoiseCov W Γ_w_inv V =
      fromBlocks (fromBlocks W 0 0 Γ_w_inv) 0 0 V := rfl

/-- Block evaluation of `sensorFullEstNoiseCov`. -/
@[simp, grind =]
theorem sensorFullEstNoiseCov_apply
    (W : Matrix n_w n_w ℝ) (Γ_w_inv : Matrix nᵤ nᵤ ℝ) (V : Matrix n_y n_y ℝ) :
    sensorFullEstNoiseCov W Γ_w_inv V =
      fromBlocks (fromBlocks W 0 0 Γ_w_inv) 0 0 V := rfl

private lemma posDef_sensorFullEstNoiseCov [Finite n_w] [Finite nᵤ] [Finite n_y]
    {W : Matrix n_w n_w ℝ} {Γ_w_inv : Matrix nᵤ nᵤ ℝ} {V : Matrix n_y n_y ℝ}
    (hW : W.PosDef) (hΓw : Γ_w_inv.PosDef) (hV : V.PosDef) :
    (sensorFullEstNoiseCov W Γ_w_inv V).PosDef := by
  cases nonempty_fintype n_w
  cases nonempty_fintype nᵤ
  cases nonempty_fintype n_y
  classical
  have h1 : (fromBlocks W (0 : Matrix n_w nᵤ ℝ) 0 Γ_w_inv).PosDef := by
    have hz : (0 : Matrix nᵤ n_w ℝ) = (0 : Matrix n_w nᵤ ℝ)ᵀ := transpose_zero.symm
    rw [hz, PosDef.fromBlocks₂₂_posDef W 0 hΓw]
    simpa using hW
  have hz2 : (0 : Matrix n_y (n_w ⊕ nᵤ) ℝ) = (0 : Matrix (n_w ⊕ nᵤ) n_y ℝ)ᵀ :=
    transpose_zero.symm
  rw [sensorFullEstNoiseCov_apply, hz2, PosDef.fromBlocks₂₂_posDef _ 0 hV]
  simpa using h1

/-- Augmented plant–estimator noise input matrix under a direct-sensor adversary observing
`y_k^a = y_k`: `B_hat_sens = [D, B, 0; 0, 0, B_hat]`. -/
@[expose] def sensorFullEstAugB
    (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ n_y) ℝ :=
  fromBlocks (fromCols D B) 0 0 B_hat

/-- Definitional unfolding of `sensorFullEstAugB`. -/
theorem sensorFullEstAugB_def
    (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    sensorFullEstAugB D B B_hat = fromBlocks (fromCols D B) 0 0 B_hat := rfl

/-- Block evaluation of `sensorFullEstAugB`. -/
@[simp, grind =]
theorem sensorFullEstAugB_apply
    (D : Matrix nₓ n_w ℝ) (B : Matrix nₓ nᵤ ℝ) (B_hat : Matrix nₓ n_y ℝ) :
    sensorFullEstAugB D B B_hat = fromBlocks (fromCols D B) 0 0 B_hat := rfl

/-- Linearized full-order estimator covariance LMI (Eq. 31) under a direct-sensor adversary
measuring `y_k^a = y_k = C x_k + v_k` directly. -/
@[expose] def sensorFullEstGainLMI [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ) :
    Matrix (((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ n_y))
      (((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ n_y)) ℝ :=
  let X_tilde := fromBlocks X_hat 1 1 Y_hat
  let A_tilde := fromBlocks (A * X_hat) A Q_hat (Y_hat * A + F_hat * C)
  let B_tilde := fromBlocks (fromCols D B) 0 (fromCols (Y_hat * D) (Y_hat * B)) F_hat
  fromBlocks (fromBlocks X_tilde A_tilde A_tildeᵀ X_tilde) (fromRows B_tilde 0)
    (fromCols B_tildeᵀ 0) (sensorFullEstNoiseCov W⁻¹ Γ_w V⁻¹)

/-- Definitional unfolding of `sensorFullEstGainLMI`. -/
theorem sensorFullEstGainLMI_def [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ) :
    sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w =
      let X_tilde := fromBlocks X_hat 1 1 Y_hat
      let A_tilde := fromBlocks (A * X_hat) A Q_hat (Y_hat * A + F_hat * C)
      let B_tilde := fromBlocks (fromCols D B) 0 (fromCols (Y_hat * D) (Y_hat * B)) F_hat
      fromBlocks (fromBlocks X_tilde A_tilde A_tildeᵀ X_tilde) (fromRows B_tilde 0)
        (fromCols B_tildeᵀ 0) (sensorFullEstNoiseCov W⁻¹ Γ_w V⁻¹) := rfl

/-- Block evaluation of `sensorFullEstGainLMI`. -/
@[simp, grind =]
theorem sensorFullEstGainLMI_apply [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ) :
    sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w =
      let X_tilde := fromBlocks X_hat 1 1 Y_hat
      let A_tilde := fromBlocks (A * X_hat) A Q_hat (Y_hat * A + F_hat * C)
      let B_tilde := fromBlocks (fromCols D B) 0 (fromCols (Y_hat * D) (Y_hat * B)) F_hat
      fromBlocks (fromBlocks X_tilde A_tilde A_tildeᵀ X_tilde) (fromRows B_tilde 0)
        (fromCols B_tildeᵀ 0) (sensorFullEstNoiseCov W⁻¹ Γ_w V⁻¹) := rfl

private lemma sensorFullEstGainLMI_topLeft_posDef
    [Fintype nₓ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq n_y] [DecidableEq n_w]
    {A : Matrix nₓ nₓ ℝ} {B : Matrix nₓ nᵤ ℝ} {C : Matrix n_y nₓ ℝ} {D : Matrix nₓ n_w ℝ}
    {X_hat Y_hat Q_hat : Matrix nₓ nₓ ℝ} {F_hat : Matrix nₓ n_y ℝ}
    {W : Matrix n_w n_w ℝ} {V : Matrix n_y n_y ℝ} {Γ_w : Matrix nᵤ nᵤ ℝ}
    (he : (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w).PosDef) :
    (fromBlocks X_hat (1 : Matrix nₓ nₓ ℝ) 1 Y_hat).PosDef := by
  classical
  let f : nₓ ⊕ nₓ → ((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ n_y) := Sum.inl ∘ Sum.inl
  have hsub := he.submatrix (Sum.inl_injective.comp Sum.inl_injective : Function.Injective f)
  have heq :
      (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w).submatrix f f =
        fromBlocks X_hat 1 1 Y_hat := by
    ext i j
    change (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w)
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = fromBlocks X_hat 1 1 Y_hat i j
    rw [sensorFullEstGainLMI_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₁]
  rwa [heq] at hsub

private lemma sensorFullEstGainLMI_congruence_eq
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat S_hat U_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W_sens : Matrix ((n_w ⊕ nᵤ) ⊕ n_y) ((n_w ⊕ nᵤ) ⊕ n_y) ℝ)
    (hX : X_hat.IsSymm) (hY : Y_hat.IsSymm)
    (hS : IsUnit S_hat) (hU : IsUnit U_hat) (hYX : Y_hat * X_hat + S_hat * U_hat = 1)
    (hX_tilde : (fromBlocks X_hat (1 : Matrix nₓ nₓ ℝ) 1 Y_hat).PosDef) :
    let X_tilde := fromBlocks X_hat 1 1 Y_hat
    let A_tilde := fromBlocks (A * X_hat) A Q_hat (Y_hat * A + F_hat * C)
    let B_tilde := fromBlocks (fromCols D B) 0 (fromCols (Y_hat * D) (Y_hat * B)) F_hat
    let B_hat := S_hat⁻¹ * F_hat
    let A_hat := S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹
    let X_hat_cl := Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat
    let A_hat_cl := fullOrderEstAugA A C A_hat B_hat
    let B_hat_sens := sensorFullEstAugB D B B_hat
    let Pi_hat := Dynamics.schererCongruenceMat Y_hat S_hat
    X_tilde - B_tilde * W_sens * B_tildeᵀ - A_tilde * X_tilde⁻¹ * A_tildeᵀ =
      Pi_hatᵀ * (X_hat_cl - A_hat_cl * X_hat_cl * A_hat_clᵀ -
        B_hat_sens * W_sens * B_hat_sensᵀ) * Pi_hat := by
  classical
  intro X_tilde A_tilde B_tilde B_hat A_hat X_hat_cl A_hat_cl B_hat_sens Pi_hat
  cases hS.nonempty_invertible
  have hPi_unit : IsUnit Pi_hat :=
    (Dynamics.isUnit_schererCongruenceMat_iff Y_hat S_hat).mpr hS
  have hX_hat_cl : X_hat_cl.PosDef :=
    (Dynamics.posDef_closedLoopAugX_iff hX hY hS hYX).mpr hX_tilde
  have hX_symm : X_hat_cl.IsSymm := Dynamics.isSymm_closedLoopAugX hX hY hS hYX
  have hXtilde_eq : X_tilde = Pi_hatᵀ * X_hat_cl * Pi_hat :=
    (Dynamics.schererCongruence_closedLoopAugX hX hY hS hYX).symm
  have hAtilde_eq : A_tilde = Pi_hatᵀ * A_hat_cl * X_hat_cl * Pi_hat :=
    (fullOrderEst_congruence_augA A C X_hat Y_hat S_hat U_hat Q_hat F_hat
      hX hY hS hU hYX).symm
  have hBtilde_eq : B_tilde = Pi_hatᵀ * B_hat_sens := by
    dsimp only [B_tilde, Pi_hat, B_hat_sens, B_hat]
    rw [sensorFullEstAugB_apply, Dynamics.schererCongruenceMat_apply,
      fromBlocks_transpose, transpose_one, transpose_zero, transpose_transpose, hY.eq,
      fromBlocks_multiply]
    simp [Matrix.mul_fromCols, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible]
  cases hPi_unit.nonempty_invertible
  cases hX_hat_cl.isUnit.nonempty_invertible
  cases (by simpa using hPi_unit : IsUnit Pi_hatᵀ).nonempty_invertible
  have hXtilde_inv : X_tilde⁻¹ = Pi_hat⁻¹ * X_hat_cl⁻¹ * (Pi_hatᵀ)⁻¹ := by
    rw [hXtilde_eq]
    refine Matrix.inv_eq_right_inv ?_
    calc (Pi_hatᵀ * X_hat_cl * Pi_hat) * (Pi_hat⁻¹ * X_hat_cl⁻¹ * (Pi_hatᵀ)⁻¹)
        = Pi_hatᵀ * X_hat_cl * (Pi_hat * Pi_hat⁻¹) * X_hat_cl⁻¹ * (Pi_hatᵀ)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Pi_hatᵀ * (X_hat_cl * X_hat_cl⁻¹) * (Pi_hatᵀ)⁻¹ := by
            rw [Matrix.mul_inv_of_invertible Pi_hat, Matrix.mul_one,
              Matrix.mul_assoc Pi_hatᵀ X_hat_cl X_hat_cl⁻¹]
      _ = Pi_hatᵀ * (Pi_hatᵀ)⁻¹ := by
            rw [Matrix.mul_inv_of_invertible X_hat_cl, Matrix.mul_one]
      _ = 1 := Matrix.mul_inv_of_invertible Pi_hatᵀ
  have hA_term : A_tilde * X_tilde⁻¹ * A_tildeᵀ =
      Pi_hatᵀ * (A_hat_cl * X_hat_cl * A_hat_clᵀ) * Pi_hat := by
    rw [hAtilde_eq, hXtilde_inv]
    have hAtr : (Pi_hatᵀ * A_hat_cl * X_hat_cl * Pi_hat)ᵀ =
        Pi_hatᵀ * X_hat_cl * A_hat_clᵀ * Pi_hat := by
      simp [transpose_mul, hX_symm.eq, Matrix.mul_assoc]
    rw [hAtr]
    calc (Pi_hatᵀ * A_hat_cl * X_hat_cl * Pi_hat) *
          (Pi_hat⁻¹ * X_hat_cl⁻¹ * (Pi_hatᵀ)⁻¹) *
          (Pi_hatᵀ * X_hat_cl * A_hat_clᵀ * Pi_hat)
        = Pi_hatᵀ * A_hat_cl * X_hat_cl * (Pi_hat * Pi_hat⁻¹) * X_hat_cl⁻¹ *
            ((Pi_hatᵀ)⁻¹ * Pi_hatᵀ) * X_hat_cl * A_hat_clᵀ * Pi_hat := by
            simp only [Matrix.mul_assoc]
      _ = Pi_hatᵀ * A_hat_cl * (X_hat_cl * X_hat_cl⁻¹) * X_hat_cl * A_hat_clᵀ * Pi_hat := by
            rw [Matrix.mul_inv_of_invertible Pi_hat, Matrix.inv_mul_of_invertible Pi_hatᵀ]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Pi_hatᵀ * (A_hat_cl * X_hat_cl * A_hat_clᵀ) * Pi_hat := by
            rw [Matrix.mul_inv_of_invertible X_hat_cl]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hB_term : B_tilde * W_sens * B_tildeᵀ =
      Pi_hatᵀ * (B_hat_sens * W_sens * B_hat_sensᵀ) * Pi_hat := by
    rw [hBtilde_eq, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [hA_term, hB_term, hXtilde_eq]
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

private lemma sensorFullEstGainLMI_posDef_iff_lyapunov
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat S_hat U_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ) (Γ_w : Matrix nᵤ nᵤ ℝ)
    (hX : X_hat.IsSymm) (hY : Y_hat.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef)
    (hS : IsUnit S_hat) (hU : IsUnit U_hat) (hYX : Y_hat * X_hat + S_hat * U_hat = 1) :
    let B_hat := S_hat⁻¹ * F_hat
    let A_hat := S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹
    let X_hat_cl := Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat
    let A_hat_cl := fullOrderEstAugA A C A_hat B_hat
    let B_hat_sens := sensorFullEstAugB D B B_hat
    let W_sens := sensorFullEstNoiseCov W Γ_w⁻¹ V
    (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w).PosDef ↔
      (X_hat_cl - A_hat_cl * X_hat_cl * A_hat_clᵀ -
        B_hat_sens * W_sens * B_hat_sensᵀ).PosDef ∧ X_hat_cl.PosDef := by
  intro B_hat A_hat X_hat_cl A_hat_cl B_hat_sens W_sens
  cases hW.isUnit.nonempty_invertible
  cases hV.isUnit.nonempty_invertible
  cases hΓw.isUnit.nonempty_invertible
  cases hS.nonempty_invertible
  let X_tilde := fromBlocks X_hat 1 1 Y_hat
  let A_tilde := fromBlocks (A * X_hat) A Q_hat (Y_hat * A + F_hat * C)
  let B_tilde := fromBlocks (fromCols D B) 0 (fromCols (Y_hat * D) (Y_hat * B)) F_hat
  let W_inv := sensorFullEstNoiseCov W⁻¹ Γ_w V⁻¹
  have hW_inv : W_inv.PosDef := posDef_sensorFullEstNoiseCov hW.inv hΓw hV.inv
  have hW_inv_eq : W_inv⁻¹ = W_sens := by
    refine Matrix.inv_eq_right_inv ?_
    change sensorFullEstNoiseCov W⁻¹ Γ_w V⁻¹ * sensorFullEstNoiseCov W Γ_w⁻¹ V = 1
    rw [sensorFullEstNoiseCov_apply, sensorFullEstNoiseCov_apply,
      fromBlocks_multiply, ← fromBlocks_one]
    simp [fromBlocks_multiply, ← fromBlocks_one, Matrix.inv_mul_of_invertible,
      Matrix.mul_inv_of_invertible]
  have htr_B : (fromCols B_tildeᵀ (0 : Matrix ((n_w ⊕ nᵤ) ⊕ n_y) (nₓ ⊕ nₓ) ℝ)) =
      (fromRows B_tilde (0 : Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ n_y) ℝ))ᵀ := by
    rw [transpose_fromRows, transpose_zero]
  have hstep1 :
      (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w).PosDef ↔
        (fromBlocks (X_tilde - B_tilde * W_sens * B_tildeᵀ) A_tilde A_tildeᵀ X_tilde).PosDef := by
    rw [sensorFullEstGainLMI_apply]
    dsimp only
    rw [htr_B, PosDef.fromBlocks₂₂_posDef _ _ hW_inv, hW_inv_eq]
    have hprod : (fromRows B_tilde (0 : Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ n_y) ℝ)) *
        W_sens * (fromRows B_tilde (0 : Matrix (nₓ ⊕ nₓ) ((n_w ⊕ nᵤ) ⊕ n_y) ℝ))ᵀ =
        fromBlocks (B_tilde * W_sens * B_tildeᵀ) 0 0 0 := by
      rw [transpose_fromRows, transpose_zero, fromRows_mul, fromRows_mul_fromCols]
      simp [Matrix.mul_assoc]
    rw [hprod, show fromBlocks X_tilde A_tilde A_tildeᵀ X_tilde -
        fromBlocks (B_tilde * W_sens * B_tildeᵀ) 0 0 0 =
        fromBlocks (X_tilde - B_tilde * W_sens * B_tildeᵀ) A_tilde A_tildeᵀ X_tilde by
      ext (i | i) (j | j) <;> simp]
  have hX_iff : X_hat_cl.PosDef ↔ X_tilde.PosDef :=
    Dynamics.posDef_closedLoopAugX_iff hX hY hS hYX
  let Pi_hat := Dynamics.schererCongruenceMat Y_hat S_hat
  have hPi_unit : IsUnit Pi_hat :=
    (Dynamics.isUnit_schererCongruenceMat_iff Y_hat S_hat).mpr hS
  rw [hstep1, hX_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hlyap, hX_tilde⟩ ↦ ?_⟩
  · have hX_tilde : X_tilde.PosDef := by
      have hsub := h.submatrix (@Sum.inr_injective (nₓ ⊕ nₓ) (nₓ ⊕ nₓ))
      have heq : (fromBlocks (X_tilde - B_tilde * W_sens * B_tildeᵀ)
          A_tilde A_tildeᵀ X_tilde).submatrix Sum.inr Sum.inr = X_tilde := by
        ext i j; simp
      rwa [heq] at hsub
    have hcong_eq := sensorFullEstGainLMI_congruence_eq A B C D
      X_hat Y_hat S_hat U_hat Q_hat F_hat W_sens hX hY hS hU hYX hX_tilde
    dsimp only at hcong_eq
    rw [PosDef.fromBlocks₂₂_posDef _ A_tilde hX_tilde, hcong_eq] at h
    exact ⟨(hPi_unit.posDef_star_left_conjugate_iff).mp (by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h),
      hX_tilde⟩
  · have hcong_eq := sensorFullEstGainLMI_congruence_eq A B C D
      X_hat Y_hat S_hat U_hat Q_hat F_hat W_sens hX hY hS hU hYX hX_tilde
    dsimp only at hcong_eq
    rw [PosDef.fromBlocks₂₂_posDef _ A_tilde hX_tilde, hcong_eq]
    exact (hPi_unit.posDef_star_left_conjugate_iff).mpr (by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hlyap)

/-- **Theorem 2 (Full-order dynamic controller and adversary estimator co-design under
direct-sensor adversary)**:
when the adversary directly measures `y_k^a = y_k = C x_k + v_k` without the communication-channel
privacy noise `v_k^p`, strict positive definiteness of the reduced four-LMI system
(`closedLoopGainLMI`, `closedLoopPerfLMI`, `sensorFullEstGainLMI`, `fullEstBoundLMI`) is
equivalent to the coupled controller Lyapunov inequality, performance bound, three-channel
estimator Lyapunov inequality (with `B_hat_sens = sensorFullEstAugB D B B_hat` and
`W_sens = sensorFullEstNoiseCov W Γ_w⁻¹ V`), and estimation-error covariance bound. -/
theorem theorem2_equiv
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w] [Finite n_z]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (Z_bar : Matrix n_z n_z ℝ) (E_bar : Matrix nₓ nₓ ℝ)
    (X_hat Y_hat U_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (hX_hat : X_hat.IsSymm) (hY_hat : Y_hat.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hS : IsUnit S) (hU : IsUnit U) (hYX : Y * X + S * U = 1)
    (hU_hat : IsUnit U_hat) :
    let S_hat := (1 - Y_hat * X_hat) * U_hat⁻¹
    let B_c := S⁻¹ * F
    let C_c := L * U⁻¹
    let A_c := S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹
    let B_hat := S_hat⁻¹ * F_hat
    let A_hat := S_hat⁻¹ * (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹
    let X_cl := Dynamics.closedLoopAugX X Y S U
    let A_cl := Dynamics.closedLoopAugA A B C A_c B_c C_c
    let B_cl := Dynamics.closedLoopAugB D B B_c
    let C_cl := Dynamics.closedLoopAugC C_z
    let W_cl := Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹
    let X_hat_cl := Dynamics.closedLoopAugX X_hat Y_hat S_hat U_hat
    let A_hat_cl := fullOrderEstAugA A C A_hat B_hat
    let B_hat_sens := sensorFullEstAugB D B B_hat
    let W_sens := sensorFullEstNoiseCov W Γ_w⁻¹ V
    let C_hat_cl : Matrix nₓ (nₓ ⊕ nₓ) ℝ := fullOrderEstAugC
    (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w).PosDef ∧
      (fullEstBoundLMI E_bar X_hat Y_hat U_hat).PosDef ↔
    (X_cl - A_cl * X_cl * A_clᵀ - B_cl * W_cl * B_clᵀ).PosDef ∧
      X_cl.PosDef ∧
      (Z_bar - C_cl * X_cl * C_clᵀ).PosDef ∧
      (X_hat_cl - A_hat_cl * X_hat_cl * A_hat_clᵀ -
        B_hat_sens * W_sens * B_hat_sensᵀ).PosDef ∧
      X_hat_cl.PosDef ∧
      (E_bar - C_hat_cl * X_hat_cl * C_hat_clᵀ).PosDef := by
  intro S_hat B_c C_c A_c B_hat A_hat X_cl A_cl B_cl C_cl W_cl
    X_hat_cl A_hat_cl B_hat_sens W_sens C_hat_cl
  have hgain := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y S U Q F L
    W Γ_w⁻¹ V Γ_v⁻¹ hX hY hW hΓw.inv hV hΓv.inv hS hU hYX
  dsimp only at hgain
  refine ⟨fun ⟨hg, hp, he, hb⟩ ↦ ?_, fun ⟨hlyap, hX_cl, hp, helyap, hX_hat_cl, hb⟩ ↦ ?_⟩
  · obtain ⟨hlyap, hX_cl⟩ := hgain.mp hg
    have hperf := (Dynamics.closedLoopPerfLMI_posDef_iff Z_bar C_z X Y S U
      hX hY hS hYX hX_cl).mp hp
    obtain ⟨hS_hat, hYX_hat⟩ :=
      isUnit_sub_mul_inv_of_posDef (sensorFullEstGainLMI_topLeft_posDef he) hU_hat
    have hest := sensorFullEstGainLMI_posDef_iff_lyapunov A B C D
      X_hat Y_hat S_hat U_hat Q_hat F_hat W V Γ_w
      hX_hat hY_hat hW hV hΓw hS_hat hU_hat hYX_hat
    dsimp only at hest
    obtain ⟨helyap, hX_hat_cl⟩ := hest.mp he
    have hbound := fullEstBoundLMI_posDef_iff E_bar X_hat Y_hat S_hat U_hat
      hX_hat hY_hat hS_hat hYX_hat hX_hat_cl
    dsimp only at hbound
    exact ⟨hlyap, hX_cl, hperf, helyap, hX_hat_cl, hbound.mp hb⟩
  · have hperf := (Dynamics.closedLoopPerfLMI_posDef_iff Z_bar C_z X Y S U
      hX hY hS hYX hX_cl).mpr hp
    obtain ⟨hS_hat, hYX_hat⟩ := isUnit_sub_mul_inv_of_closedLoopAugX_posDef hX_hat_cl hU_hat
    have hest := sensorFullEstGainLMI_posDef_iff_lyapunov A B C D
      X_hat Y_hat S_hat U_hat Q_hat F_hat W V Γ_w
      hX_hat hY_hat hW hV hΓw hS_hat hU_hat hYX_hat
    dsimp only at hest
    have hbound := fullEstBoundLMI_posDef_iff E_bar X_hat Y_hat S_hat U_hat
      hX_hat hY_hat hS_hat hYX_hat hX_hat_cl
    dsimp only at hbound
    exact ⟨hgain.mpr ⟨hlyap, hX_cl⟩, hperf, hest.mpr ⟨helyap, hX_hat_cl⟩, hbound.mpr hb⟩

/-- **Schur stability for Theorem 2**: any feasible solution of the direct-sensor co-design LMIs
yields a Schur-stable closed-loop state matrix `A_cl` and a Schur-stable augmented
plant–estimator state matrix `fullOrderEstAugA A C A_hat B_hat`. -/
theorem theorem2_isSchurStable
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X Y S U Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (X_hat Y_hat U_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (hX_hat : X_hat.IsSymm) (hY_hat : Y_hat.IsSymm)
    (hW : W.PosDef) (hV : V.PosDef) (hΓw : Γ_w.PosDef) (hΓv : Γ_v.PosDef)
    (hS : IsUnit S) (hU : IsUnit U) (hYX : Y * X + S * U = 1) (hU_hat : IsUnit U_hat)
    (hgain : (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef)
    (hest : (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w).PosDef) :
    (Dynamics.closedLoopAugA A B C
        (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
        (S⁻¹ * F) (L * U⁻¹)).IsSchurStable ∧
      (fullOrderEstAugA A C
        (((1 - Y_hat * X_hat) * U_hat⁻¹)⁻¹ *
          (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹)
        (((1 - Y_hat * X_hat) * U_hat⁻¹)⁻¹ * F_hat)).IsSchurStable := by
  set S_hat := (1 - Y_hat * X_hat) * U_hat⁻¹
  obtain ⟨hS_hat, hYX_hat⟩ :=
    isUnit_sub_mul_inv_of_posDef (sensorFullEstGainLMI_topLeft_posDef hest) hU_hat
  have hgain_iff := Dynamics.closedLoopGainLMI_posDef_iff_lyapunov A B C D X Y S U Q F L
    W Γ_w⁻¹ V Γ_v⁻¹ hX hY hW hΓw.inv hV hΓv.inv hS hU hYX
  dsimp only at hgain_iff
  obtain ⟨hlyap, hX_cl⟩ := hgain_iff.mp hgain
  have hest_iff := sensorFullEstGainLMI_posDef_iff_lyapunov A B C D
    X_hat Y_hat S_hat U_hat Q_hat F_hat W V Γ_w
    hX_hat hY_hat hW hV hΓw hS_hat hU_hat hYX_hat
  dsimp only at hest_iff
  obtain ⟨helyap, hX_hat_cl⟩ := hest_iff.mp hest
  have hW_cl : (Dynamics.closedLoopNoiseCov W Γ_w⁻¹ V Γ_v⁻¹).PosSemidef :=
    (Dynamics.posDef_closedLoopNoiseCov hW hΓw.inv hV hΓv.inv).posSemidef
  have hW_sens : (sensorFullEstNoiseCov W Γ_w⁻¹ V).PosSemidef :=
    (posDef_sensorFullEstNoiseCov hW hΓw.inv hV).posSemidef
  exact ⟨Dynamics.isSchurStable_closedLoopAugA_of_lyapunov hX_cl hW_cl hlyap,
    Dynamics.isSchurStable_closedLoopAugA_of_lyapunov hX_hat_cl hW_sens helyap⟩

end Theorem2DirectSensor

/-! ### 4. Adversary Comparison and Nontrivial `Fin 2` Joint Feasibility Witness -/

section ComparisonAndWitness

variable {nₓ nᵤ n_y n_w n_z : Type*}

private lemma sensorFullEstGainLMI_eq_submatrix_channelFullEstGainLMI
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ) (D : Matrix nₓ n_w ℝ)
    (X_hat Y_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ) (hΓw : IsUnit Γ_w) :
    (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v).submatrix
        (Sum.map id (Sum.map id Sum.inl)) (Sum.map id (Sum.map id Sum.inl)) =
      sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w := by
  cases hΓw.nonempty_invertible
  ext i j
  rcases i with ((i | i) | (i | i)) | ((i | i) | i) <;>
    rcases j with ((j | j) | (j | j)) | ((j | j) | j) <;>
    simp [channelFullEstGainLMI_apply, Dynamics.closedLoopGainLMI_apply,
      Dynamics.closedLoopNoiseCov_apply, sensorFullEstGainLMI_apply,
      sensorFullEstNoiseCov_apply, Matrix.inv_inv_of_invertible Γ_w]

/-- **Adversary comparison for full-order co-design (Theorem 1 vs. Theorem 2)**:
every feasible tuple `(X, Y, Q, F, L, X_hat, Y_hat, Q_hat, F_hat, Γ_w, Γ_v)` for Theorem 1
(communication-channel adversary) is also feasible for Theorem 2 (direct-sensor adversary), and
when `n_y` is nonempty and `Γ_v` is positive definite, the direct-sensor privacy precision trace
satisfies `tr(Γ_w) < tr(Γ_w + Γ_v)`. -/
theorem theorem1_implies_theorem2
    [Fintype nₓ] [Fintype nᵤ] [Fintype n_y] [Fintype n_w] [Nonempty n_y]
    [DecidableEq nₓ] [DecidableEq nᵤ] [DecidableEq n_y] [DecidableEq n_w]
    (A : Matrix nₓ nₓ ℝ) (B : Matrix nₓ nᵤ ℝ) (C : Matrix n_y nₓ ℝ)
    (D : Matrix nₓ n_w ℝ) (C_z : Matrix n_z nₓ ℝ)
    (X Y Q : Matrix nₓ nₓ ℝ) (F : Matrix nₓ n_y ℝ) (L : Matrix nᵤ nₓ ℝ)
    (Z_bar : Matrix n_z n_z ℝ) (E_bar : Matrix nₓ nₓ ℝ)
    (X_hat Y_hat U_hat Q_hat : Matrix nₓ nₓ ℝ) (F_hat : Matrix nₓ n_y ℝ)
    (W : Matrix n_w n_w ℝ) (V : Matrix n_y n_y ℝ)
    (Γ_w : Matrix nᵤ nᵤ ℝ) (Γ_v : Matrix n_y n_y ℝ)
    (hΓv : Γ_v.PosDef)
    (hfeas :
      (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v).PosDef ∧
      (fullEstBoundLMI E_bar X_hat Y_hat U_hat).PosDef) :
    (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w).PosDef ∧
      (fullEstBoundLMI E_bar X_hat Y_hat U_hat).PosDef ∧
      Γ_w.trace < Γ_w.trace + Γ_v.trace := by
  rcases hfeas with ⟨hgain, hperf, hest, hbound⟩
  have hΓw_unit : IsUnit Γ_w := by
    by_cases hne : Nonempty nᵤ
    · obtain ⟨u₀⟩ := hne
      by_contra hnot
      have hdet : ¬ IsUnit Γ_w.det := fun hd ↦ hnot ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
      have hinv0 : Γ_w⁻¹ = 0 := by
        rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet, zero_smul]
      let g : nᵤ → ((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) :=
        Sum.inr ∘ Sum.inl ∘ Sum.inr
      have hg : Function.Injective g :=
        Sum.inr_injective.comp (Sum.inl_injective.comp Sum.inr_injective)
      have hsub := hest.submatrix hg
      have hdiag := hsub.diag_pos (i := u₀)
      have heq0 :
          (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v).submatrix g g =
            (0 : Matrix nᵤ nᵤ ℝ) := by
        ext i j
        change (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v)
          (Sum.inr (Sum.inl (Sum.inr i))) (Sum.inr (Sum.inl (Sum.inr j))) = 0
        simp [channelFullEstGainLMI_apply, Dynamics.closedLoopGainLMI_apply,
          Dynamics.closedLoopNoiseCov_apply, hinv0]
      rw [heq0, Matrix.zero_apply] at hdiag
      exact lt_irrefl (0 : ℝ) hdiag
    · have : IsEmpty nᵤ := not_nonempty_iff.mp hne
      rw [Subsingleton.elim Γ_w 1]
      exact isUnit_one
  let ι : ((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ n_y) →
      ((nₓ ⊕ nₓ) ⊕ (nₓ ⊕ nₓ)) ⊕ ((n_w ⊕ nᵤ) ⊕ (n_y ⊕ n_y)) :=
    Sum.map id (Sum.map id Sum.inl)
  have hι : Function.Injective ι :=
    Function.Injective.sumMap Function.injective_id
      (Function.Injective.sumMap Function.injective_id Sum.inl_injective)
  have hsens : (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w).PosDef := by
    rw [← sensorFullEstGainLMI_eq_submatrix_channelFullEstGainLMI
      A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v hΓw_unit]
    exact hest.submatrix hι
  have htr : 0 < Γ_v.trace :=
    Finset.sum_pos (fun i _ ↦ hΓv.diag_pos) Finset.univ_nonempty
  exact ⟨hgain, hperf, hsens, hbound, lt_add_of_pos_right Γ_w.trace htr⟩

private lemma posDef_fin_two_of_sylvester_coDesign {M : Matrix (Fin 2) (Fin 2) ℝ}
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

/-- **Joint non-vacuity witness for Theorems 1 and 2 on `Fin 2`**: on the upper-triangular
2-state plant `A = !![1 / 2, 1 / 2; 0, 1 / 2]` (`A ≠ 0`) with `B = C = D = C_z = 1`, there exist
symmetric positive-definite Lyapunov matrices `X, Y, X_hat, Y_hat`, invertible factorization blocks
`S, U, S_hat, U_hat`, nonzero gains `F, L, F_hat`, positive-definite performance and error bounds
`Z_bar, E_bar`, and positive-definite noise/precision covariances `W, V, Γ_w, Γ_v` simultaneously
satisfying all LMIs of Theorem 1 and Theorem 2 with Schur-stable closed-loop and full-order
estimator transition matrices. -/
theorem exists_theorem1_and_theorem2_feasible_fin_two :
    ∃ (A B C D C_z : Matrix (Fin 2) (Fin 2) ℝ)
      (X Y S U Q F L : Matrix (Fin 2) (Fin 2) ℝ)
      (Z_bar E_bar : Matrix (Fin 2) (Fin 2) ℝ)
      (X_hat Y_hat U_hat Q_hat F_hat : Matrix (Fin 2) (Fin 2) ℝ)
      (W V Γ_w Γ_v : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧ F ≠ 0 ∧ L ≠ 0 ∧ F_hat ≠ 0 ∧
      X.IsSymm ∧ Y.IsSymm ∧ X_hat.IsSymm ∧ Y_hat.IsSymm ∧
      W.PosDef ∧ V.PosDef ∧ Γ_w.PosDef ∧ Γ_v.PosDef ∧
      IsUnit S ∧ IsUnit U ∧ Y * X + S * U = 1 ∧ IsUnit U_hat ∧
      (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (channelFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w Γ_v).PosDef ∧
      (fullEstBoundLMI E_bar X_hat Y_hat U_hat).PosDef ∧
      (sensorFullEstGainLMI A B C D X_hat Y_hat Q_hat F_hat W V Γ_w).PosDef ∧
      Γ_w.trace < Γ_w.trace + Γ_v.trace ∧
      (Dynamics.closedLoopAugA A B C
        (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
        (S⁻¹ * F) (L * U⁻¹)).IsSchurStable ∧
      (fullOrderEstAugA A C
        (((1 - Y_hat * X_hat) * U_hat⁻¹)⁻¹ *
          (Q_hat - Y_hat * A * X_hat - F_hat * C * X_hat) * U_hat⁻¹)
        (((1 - Y_hat * X_hat) * U_hat⁻¹)⁻¹ * F_hat)).IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 0, 1 / 2]
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X := (4 : ℝ) • I2
  let U := (-(15 / 4 : ℝ)) • I2
  let F := (-4 : ℝ) • A
  let Z_bar := (5 : ℝ) • I2
  let E_bar := (16 : ℝ) • I2
  let W := (1 / 64 : ℝ) • I2
  let Γ_w := (64 : ℝ) • I2
  have hsmul_inv : ∀ {α : Type} [Fintype α] [DecidableEq α] (c : ℝ),
      c ≠ 0 → (c • (1 : Matrix α α ℝ))⁻¹ = c⁻¹ • (1 : Matrix α α ℝ) := by
    intro α _ _ c hc
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hblk_smul : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (c : ℝ),
      fromBlocks (c • (1 : Matrix α α ℝ)) (0 : Matrix α β ℝ) 0 (c • (1 : Matrix β β ℝ)) =
        c • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) := by
    intro α β _ _ c
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq]
  have hA_ne : A ≠ 0 := by
    intro h0
    have h00 : A 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by rw [h0]
    simp [A] at h00
  have hF_ne : F ≠ 0 := by
    intro h0
    have h00 : F 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by rw [h0]
    simp [F, A] at h00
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
    simpa [X, I2] using hsmul_inv (4 : ℝ) (by norm_num)
  have hΓwinv_eq : Γ_w⁻¹ = (1 / 64 : ℝ) • I2 := by
    simpa [Γ_w, I2] using hsmul_inv (64 : ℝ) (by norm_num)
  have hWinv_cl_eq :
      Dynamics.closedLoopNoiseCov W⁻¹ (Γ_w⁻¹)⁻¹ W⁻¹ (Γ_w⁻¹)⁻¹ = (64 : ℝ) • 1 := by
    rw [Dynamics.closedLoopNoiseCov_apply,
      show W⁻¹ = (64 : ℝ) • I2 by simpa [W, I2] using hsmul_inv (1 / 64 : ℝ) (by norm_num),
      hΓwinv_eq,
      show ((1 / 64 : ℝ) • I2)⁻¹ = (64 : ℝ) • I2 by
        simpa [I2] using hsmul_inv (1 / 64 : ℝ) (by norm_num)]
    dsimp [I2]
    rw [hblk_smul, hblk_smul]
  have hWinv_cl_pos :
      (Dynamics.closedLoopNoiseCov W⁻¹ (Γ_w⁻¹)⁻¹ W⁻¹ (Γ_w⁻¹)⁻¹).PosDef :=
    hWinv_cl_eq ▸ PosDef.one.smul (by norm_num)
  have hWinv_cl_inv :
      (Dynamics.closedLoopNoiseCov W⁻¹ (Γ_w⁻¹)⁻¹ W⁻¹ (Γ_w⁻¹)⁻¹)⁻¹ = (1 / 64 : ℝ) • 1 := by
    rw [hWinv_cl_eq]
    simpa using hsmul_inv (64 : ℝ) (by norm_num)
  have hX_hat : (fromBlocks X 1 1 X).PosDef := by
    nth_rw 2 [← transpose_one (α := ℝ) (n := Fin 2)]
    rw [PosDef.fromBlocks₂₂_posDef X 1 hX_pos, hXinv_eq, show X - 1 * ((1 / 4 : ℝ) • I2) * 1ᵀ =
      (15 / 4 : ℝ) • I2 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X, I2]; all_goals norm_num]
    exact hU_pos
  have hAAt : A * Aᵀ = (!![1 / 2, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [A]
    all_goals norm_num
  have hXhat_inv : (fromBlocks X 1 1 X)⁻¹ =
      fromBlocks ((4 / 15 : ℝ) • I2) ((-(1 / 15 : ℝ)) • I2)
        ((-(1 / 15 : ℝ)) • I2) ((4 / 15 : ℝ) • I2) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [X, I2] <;> norm_num
  have hM₂₂_inv :
      ((7 / 2 : ℝ) • I2 -
          (1 / 2 : ℝ) • (!![1 / 2, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        !![216 / 701, 8 / 701; 8 / 701, 208 / 701] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [I2]; all_goals norm_num
  have hgain : (Dynamics.closedLoopGainLMI A I2 I2 I2 X X 0 F F W Γ_w⁻¹ W Γ_w⁻¹).PosDef := by
    rw [Dynamics.closedLoopGainLMI_apply]
    dsimp only
    let X_hat := fromBlocks X 1 1 X
    let A_hat := fromBlocks (A * X + I2 * F) A (0 : Matrix (Fin 2) (Fin 2) ℝ) (X * A + F * I2)
    let B_hat := fromBlocks (fromCols I2 I2) 0 (fromCols (X * I2) (X * I2)) (fromCols F F)
    let W_inv_cl := Dynamics.closedLoopNoiseCov W⁻¹ (Γ_w⁻¹)⁻¹ W⁻¹ (Γ_w⁻¹)⁻¹
    have htr_B : (fromCols B_hatᵀ (0 : Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2))
        (Fin 2 ⊕ Fin 2) ℝ)) =
        (fromRows B_hat (0 : Matrix (Fin 2 ⊕ Fin 2)
          ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℝ))ᵀ := by
      rw [transpose_fromRows, transpose_zero]
    rw [htr_B, PosDef.fromBlocks₂₂_posDef _ _ hWinv_cl_pos]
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
    have hAterm : A_hat * X_hat⁻¹ * A_hatᵀ =
        fromBlocks ((4 / 15 : ℝ) • (!![1 / 2, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ))
          0 0 0 := by
      have hAhat' : A_hat = fromBlocks 0 A 0 0 := by
        simp only [A_hat]
        congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [A, X, F, I2]
      rw [hAhat', hXhat_inv, fromBlocks_transpose, transpose_zero,
        fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add,
        Matrix.mul_smul, Matrix.smul_mul]
      dsimp [I2]
      rw [Matrix.mul_one, hAAt]
      rfl
    have hBterm : B_hat * W_inv_cl⁻¹ * B_hatᵀ =
        fromBlocks ((1 / 32 : ℝ) • I2) ((1 / 8 : ℝ) • I2) ((1 / 8 : ℝ) • I2)
          ((1 / 2 : ℝ) • I2 +
            (1 / 2 : ℝ) • (!![1 / 2, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [show W_inv_cl⁻¹ = (1 / 64 : ℝ) • 1 from hWinv_cl_inv,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      dsimp [B_hat]
      rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, transpose_fromCols,
        fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, X, F, hAAt]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [I2] <;> norm_num
    rw [show X_hat - B_hat * W_inv_cl⁻¹ * B_hatᵀ - A_hat * X_hat⁻¹ * A_hatᵀ =
        fromBlocks
          ((127 / 32 : ℝ) • I2 - (4 / 15 : ℝ) • !![1 / 2, 1 / 4; 1 / 4, 1 / 4])
          ((7 / 8 : ℝ) • I2) ((7 / 8 : ℝ) • I2)
          ((7 / 2 : ℝ) • I2 - (1 / 2 : ℝ) • !![1 / 2, 1 / 4; 1 / 4, 1 / 4]) by
      rw [hBterm, hAterm]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [X_hat, X, I2] <;> norm_num]
    let M₂₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      (7 / 2 : ℝ) • I2 - (1 / 2 : ℝ) • !![1 / 2, 1 / 4; 1 / 4, 1 / 4]
    have hM₂₂ : M₂₂.PosDef := by
      refine posDef_fin_two_of_sylvester_coDesign (by simp [M₂₂, I2])
        (by simp [M₂₂, I2]; norm_num) (by simp [M₂₂, I2]; norm_num)
    have h12 : ((7 / 8 : ℝ) • I2)ᵀ = (7 / 8 : ℝ) • I2 := by simp [I2]
    nth_rw 2 [← h12]
    rw [PosDef.fromBlocks₂₂_posDef _ ((7 / 8 : ℝ) • I2) hM₂₂, h12, hM₂₂_inv]
    refine posDef_fin_two_of_sylvester_coDesign ?_ ?_ ?_ <;>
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
  have hest : (channelFullEstGainLMI A I2 I2 I2 X X 0 F W W Γ_w Γ_w).PosDef := by
    rw [channelFullEstGainLMI_apply, Dynamics.closedLoopGainLMI_apply]
    dsimp only
    let X_hat := fromBlocks X 1 1 X
    let A_hat := fromBlocks (A * X + I2 * (0 : Matrix (Fin 2) (Fin 2) ℝ)) A
      (0 : Matrix (Fin 2) (Fin 2) ℝ) (X * A + F * I2)
    let B_hat := fromBlocks (fromCols I2 I2) 0 (fromCols (X * I2) (X * I2)) (fromCols F F)
    let W_inv_cl := Dynamics.closedLoopNoiseCov W⁻¹ (Γ_w⁻¹)⁻¹ W⁻¹ (Γ_w⁻¹)⁻¹
    have htr_B : (fromCols B_hatᵀ (0 : Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2))
        (Fin 2 ⊕ Fin 2) ℝ)) =
        (fromRows B_hat (0 : Matrix (Fin 2 ⊕ Fin 2)
          ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℝ))ᵀ := by
      rw [transpose_fromRows, transpose_zero]
    rw [htr_B, PosDef.fromBlocks₂₂_posDef _ _ hWinv_cl_pos]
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
    have hAterm : A_hat * X_hat⁻¹ * A_hatᵀ =
        fromBlocks ((4 : ℝ) • (!![1 / 2, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ))
          0 0 0 := by
      have hAhat' : A_hat = fromBlocks ((4 : ℝ) • A) A 0 0 := by
        have h11 : A * X + I2 * (0 : Matrix (Fin 2) (Fin 2) ℝ) = (4 : ℝ) • A := by
          simp [X, I2]
        have h22 : X * A + F * I2 = 0 := by
          simp [X, F, I2]
        simp only [A_hat, h11, h22]
      rw [hAhat', hXhat_inv, fromBlocks_transpose, transpose_zero,
        fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
      congr 1
      have h1 :
          (((4 : ℝ) • A) * ((4 / 15 : ℝ) • I2) + A * ((-(1 / 15 : ℝ)) • I2)) * ((4 : ℝ) • A)ᵀ +
            (((4 : ℝ) • A) * ((-(1 / 15 : ℝ)) • I2) + A * ((4 / 15 : ℝ) • I2)) * Aᵀ =
            (4 : ℝ) • (A * Aᵀ) := by
        dsimp only [I2]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
          transpose_smul, smul_smul, add_mul]
        module
      rw [h1, hAAt]
    have hBterm : B_hat * W_inv_cl⁻¹ * B_hatᵀ =
        fromBlocks ((1 / 32 : ℝ) • I2) ((1 / 8 : ℝ) • I2) ((1 / 8 : ℝ) • I2)
          ((1 / 2 : ℝ) • I2 +
            (1 / 2 : ℝ) • (!![1 / 2, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [show W_inv_cl⁻¹ = (1 / 64 : ℝ) • 1 from hWinv_cl_inv,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      dsimp [B_hat]
      rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, transpose_fromCols,
        fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, X, F, hAAt]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [I2] <;> norm_num
    rw [show X_hat - B_hat * W_inv_cl⁻¹ * B_hatᵀ - A_hat * X_hat⁻¹ * A_hatᵀ =
        fromBlocks
          ((127 / 32 : ℝ) • I2 - (4 : ℝ) • !![1 / 2, 1 / 4; 1 / 4, 1 / 4])
          ((7 / 8 : ℝ) • I2) ((7 / 8 : ℝ) • I2)
          ((7 / 2 : ℝ) • I2 - (1 / 2 : ℝ) • !![1 / 2, 1 / 4; 1 / 4, 1 / 4]) by
      rw [hBterm, hAterm]
      dsimp [X_hat, X, I2]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num]
    let M₂₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      (7 / 2 : ℝ) • I2 - (1 / 2 : ℝ) • !![1 / 2, 1 / 4; 1 / 4, 1 / 4]
    have hM₂₂ : M₂₂.PosDef := by
      refine posDef_fin_two_of_sylvester_coDesign (by simp [M₂₂, I2])
        (by simp [M₂₂, I2]; norm_num) (by simp [M₂₂, I2]; norm_num)
    have h12 : ((7 / 8 : ℝ) • I2)ᵀ = (7 / 8 : ℝ) • I2 := by simp [I2]
    nth_rw 2 [← h12]
    rw [PosDef.fromBlocks₂₂_posDef _ ((7 / 8 : ℝ) • I2) hM₂₂, h12, hM₂₂_inv]
    refine posDef_fin_two_of_sylvester_coDesign ?_ ?_ ?_ <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, I2, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true, one_ne_zero] <;> norm_num
  have hbound : (fullEstBoundLMI E_bar X X U).PosDef := by
    have hbound_iff := fullEstBoundLMI_posDef_iff E_bar X X X U hX_symm hX_symm
      hX_pos.isUnit hXX ((Dynamics.posDef_closedLoopAugX_iff hX_symm hX_symm
        hX_pos.isUnit hXX).mpr hX_hat)
    dsimp only at hbound_iff
    rw [hbound_iff]
    have hC_prod :
        fullOrderEstAugC * Dynamics.closedLoopAugX X X X U * (fullOrderEstAugC)ᵀ =
          (61 / 4 : ℝ) • I2 := by
      have hXinv_symm : (Xᵀ)⁻¹ = (1 / 4 : ℝ) • I2 := by
        simpa [hX_symm.eq] using hXinv_eq
      rw [fullOrderEstAugC_apply, Dynamics.closedLoopAugX_apply, transpose_fromCols,
        transpose_one, transpose_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
      simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_neg, neg_neg,
        hXinv_symm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, U, I2] <;> norm_num
    rw [hC_prod]
    have hsub : E_bar - (61 / 4 : ℝ) • I2 = (3 / 4 : ℝ) • I2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E_bar, I2] <;> norm_num
    rw [hsub]
    exact PosDef.one.smul (by norm_num)
  obtain ⟨-, -, hsens, -, htr⟩ := theorem1_implies_theorem2 A I2 I2 I2 I2 X X 0 F F
    Z_bar E_bar X X U 0 F W W Γ_w Γ_w hΓw_pos ⟨hgain, hperf, hest, hbound⟩
  obtain ⟨hcl_stab, hest_stab⟩ := theorem1_isSchurStable A I2 I2 I2 X X X U 0 F F
    X X U 0 F W W Γ_w Γ_w hX_symm hX_symm hX_symm hX_symm hW_pos hW_pos hΓw_pos hΓw_pos
    hX_pos.isUnit hU_unit hXX hU_unit hgain hest
  exact ⟨A, I2, I2, I2, I2, X, X, X, U, 0, F, F, Z_bar, E_bar, X, X, U, 0, F,
    W, W, Γ_w, Γ_w, hA_ne, hF_ne, hF_ne, hF_ne,
    hX_symm, hX_symm, hX_symm, hX_symm, hW_pos, hW_pos, hΓw_pos, hΓw_pos,
    hX_pos.isUnit, hU_unit, hXX, hU_unit, hgain, hperf, hest, hbound, hsens, htr,
    hcl_stab, hest_stab⟩

end ComparisonAndWitness

end Papers.arxiv_2403_08065
end
