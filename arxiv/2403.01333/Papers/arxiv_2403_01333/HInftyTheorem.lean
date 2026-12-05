module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishav Das, Eliot Nychka, Raktim
   Bhattacharya, "Quantifying Maximum Actuator Degradation for a Given $H_2/H_{\infty}$
   Performance with Full-State Feedback Control", arXiv:2403.01333 (v1),
   https://arxiv.org/abs/2403.01333. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SProcedure
public import Papers.arxiv_2403_01333.ActuatorBounds
public import Papers.arxiv_2403_01333.HInftyFrequencyBridge

/-!
# Theorem 1: $\mathcal{H}_\infty$ Performance and Maximum Actuator Degradation

This module formalizes Theorem 1 of Section III (`technical_results.tex`, lines 10–107) of
`arXiv:2403.01333v1`, connecting the convexified $\mathcal{H}_\infty$ actuator-degradation LMI to
the Bounded Real Lemma matrix `brlMatrix` and frequency-domain $\mathcal{H}_\infty$ bounds proved in
`Papers.«arxiv-2403.01333».HInftyFrequencyBridge`:

1. **Core LMI definitions (`hInftyLMIMat`, `hInftyLMIMatUnnegated`, `hInftyCongruenceMat`,
   `hInftySchurComplement`, `hInftyPlantSchurBlock`, `IsHInftyFeasible`)**:
   - The repaired convexified Theorem 1 LMI (`technical_results.tex`, lines 83–87) and the
     un-negated printed display (`technical_results.tex`, lines 15–19).
   - Disproofs showing the literal un-negated printed display can never be negative semidefinite
     when $n_z$ is nonempty and $\gamma > 0$ (`not_negSemidef_hInftyLMIMatUnnegated_of_pos`) or
     when $\boldsymbol{C}_z \neq 0$ and $\gamma \ge 0$
     (`not_negSemidef_hInftyLMIMatUnnegated_of_C_z_ne_zero`).
2. **Congruence and Schur-complement equivalences (non-strict and strict)**:
   - Exact block congruence `hInftyCongruenceMat_transpose_mul_hInftyLMIMat_mul` giving both
     `posSemidef_neg_hInftyLMIMat_iff_brlMatrix` and `posDef_neg_hInftyLMIMat_iff_brlMatrix`
     with respect to `brlMatrix` from `HInftyFrequencyBridge`.
   - Schur-complement characterizations `posSemidef_neg_hInftyLMIMat_iff_schur` and
     `posDef_neg_hInftyLMIMat_iff_schur`, together with the passive-feedback block diagonalization
     `hInftySchurComplement_passiveFeedbackV`.
3. **Convexity and main Theorem 1 performance guarantees**:
   - Convexity of the Theorem 1 feasible set (`convex_isHInftyFeasible`) and convexity of the
     degradation objective on that feasible set
     (`convexOn_degradationObjective_on_isHInftyFeasible`).
   - Non-strict (`hInfty_performance_guarantee`) and strict (`hInfty_strict_performance_guarantee`)
     closed-loop $\mathcal{H}_\infty$ performance guarantees via `HInftyFrequencyBridge`.

## Main declarations

- `Papers.«arxiv-2403.01333».hInftyLMIMat`, `hInftyLMIMatUnnegated`,
  `hInftyCongruenceMat`, `hInftySchurComplement`, `hInftyPlantSchurBlock`, `IsHInftyFeasible`
- `Papers.«arxiv-2403.01333».not_negSemidef_hInftyLMIMatUnnegated_of_pos`,
  `not_negSemidef_hInftyLMIMatUnnegated_of_C_z_ne_zero`
- `Papers.«arxiv-2403.01333».posSemidef_neg_hInftyLMIMat_iff_brlMatrix`,
  `posDef_neg_hInftyLMIMat_iff_brlMatrix`, `posSemidef_neg_hInftyLMIMat_iff_schur`,
  `posDef_neg_hInftyLMIMat_iff_schur`, `hInftySchurComplement_passiveFeedbackV`
- `Papers.«arxiv-2403.01333».convex_isHInftyFeasible`,
  `convexOn_degradationObjective_on_isHInftyFeasible`,
  `hInfty_performance_guarantee`, `hInfty_strict_performance_guarantee`

## Source correspondence

- `technical_results.tex`, Theorem 1 (lines 10–32), Proof (lines 34–107), and Eq. (6)
  (`\label{eqn:mi}`).
-/

public section

namespace Papers.arxiv_2403_01333

open Matrix
open scoped MatrixOrder

section HInftyTheorem

variable {n_x n_u n_d n_z : Type*}

/-! ### 1. Core Definitions and Disproofs of the Un-Negated Display -/

/-- The convexified $\mathcal{H}_\infty$ LMI matrix from the proof of Theorem 1
(`technical_results.tex`, lines 83–87) with $(2,2)$ block
$-\gamma\,\mathrm{diag}(\boldsymbol{W}_d^{-2}, \mathrm{diag}(\boldsymbol{\kappa}_a))$ and $(3,3)$
block $-\gamma\boldsymbol{I}$. -/
@[expose] noncomputable def hInftyLMIMat [Fintype n_x] [Fintype n_d]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) (γ : ℝ) :
    Matrix (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z)
      (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z) ℝ :=
  let P := linearizedLyapunovProd sys Y ω_c V
  let F12 := linearizedInputBlock sys Y
  let F22 := -γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
  fromBlocks
    (fromBlocks (P + Pᵀ) F12 F12ᵀ F22)
    (fromRows (closedLoopC sys)ᵀ 0)
    (fromCols (closedLoopC sys) 0)
    (-γ • 1)

/-- Definitional expansion of `hInftyLMIMat`. -/
theorem hInftyLMIMat_def [Fintype n_x] [Fintype n_d]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) (γ : ℝ) :
    hInftyLMIMat sys Y ω_c V W_d κ_a γ =
      let P := linearizedLyapunovProd sys Y ω_c V
      let F12 := linearizedInputBlock sys Y
      let F22 := -γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
      fromBlocks
        (fromBlocks (P + Pᵀ) F12 F12ᵀ F22)
        (fromRows (closedLoopC sys)ᵀ 0)
        (fromCols (closedLoopC sys) 0)
        (-γ • 1) :=
  rfl

/-- The literal un-negated $3 \times 3$ block matrix printed in the statement of Theorem 1
(`technical_results.tex`, lines 15–19), where the minus signs on the $(2,2)$ block
$\gamma \mathrm{blkdiag}(\boldsymbol{W}_d^{-2}, \mathrm{diag}(\boldsymbol{\kappa}_a))$ and the
$(3,3)$ block $\gamma\boldsymbol{I}$ were omitted. -/
@[expose] noncomputable def hInftyLMIMatUnnegated [Fintype n_x] [Fintype n_d]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) (γ : ℝ) :
    Matrix (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z)
      (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z) ℝ :=
  let P := linearizedLyapunovProd sys Y ω_c V
  let F12 := linearizedInputBlock sys Y
  let F22 := γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
  fromBlocks
    (fromBlocks (P + Pᵀ) F12 F12ᵀ F22)
    (fromRows (closedLoopC sys)ᵀ 0)
    (fromCols (closedLoopC sys) 0)
    (γ • 1)

/-- Definitional expansion of `hInftyLMIMatUnnegated`. -/
theorem hInftyLMIMatUnnegated_def [Fintype n_x] [Fintype n_d]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) (γ : ℝ) :
    hInftyLMIMatUnnegated sys Y ω_c V W_d κ_a γ =
      let P := linearizedLyapunovProd sys Y ω_c V
      let F12 := linearizedInputBlock sys Y
      let F22 := γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
      fromBlocks
        (fromBlocks (P + Pᵀ) F12 F12ᵀ F22)
        (fromRows (closedLoopC sys)ᵀ 0)
        (fromCols (closedLoopC sys) 0)
        (γ • 1) :=
  rfl

/-- **Disproof of the Un-Negated Display in Theorem 1**:
Whenever the controlled output dimension $n_z$ is nonempty and the performance bound $\gamma$ is
strictly positive ($\gamma > 0$), the un-negated matrix `hInftyLMIMatUnnegated` cannot be negative
semidefinite (`¬ (-hInftyLMIMatUnnegated ...).PosSemidef`), because its bottom-right $(3,3)$
principal block is $+\gamma \boldsymbol{I}_{n_z} > 0$. -/
theorem not_negSemidef_hInftyLMIMatUnnegated_of_pos
    [Fintype n_x] [Finite n_u] [Fintype n_d] [Finite n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z] [Nonempty n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ¬ (-hInftyLMIMatUnnegated sys Y ω_c V W_d κ_a γ).PosSemidef := by
  cases nonempty_fintype n_u; cases nonempty_fintype n_z
  intro h
  obtain ⟨k⟩ := ‹Nonempty n_z›
  have h33 := h.submatrix (Sum.inr : n_z → ((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z)
  have hdiag : 0 ≤ (-γ) := by
    simpa [hInftyLMIMatUnnegated] using h33.diag_nonneg (i := k)
  linarith

/-- **Disproof of the Un-Negated Display in Theorem 1 for All $\gamma \ge 0$ when
$\boldsymbol{C}_z \neq 0$**:
Even at $\gamma = 0$, if $\boldsymbol{C}_z \neq 0$, a negative semidefinite block matrix with zero
$(3,3)$ block cannot have a nonzero $(1,3)$ off-diagonal block $\boldsymbol{C}_z^{\mathrm{T}}$. -/
theorem not_negSemidef_hInftyLMIMatUnnegated_of_C_z_ne_zero
    [Fintype n_x] [Finite n_u] [Fintype n_d] [Finite n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    {sys : OpenLoopLTISystem n_x n_u n_d n_z} (hCz : sys.C_z ≠ 0)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ¬ (-hInftyLMIMatUnnegated sys Y ω_c V W_d κ_a γ).PosSemidef := by
  cases nonempty_fintype n_u; cases nonempty_fintype n_z
  have hne : ∃ k : n_z, ∃ i : n_x, sys.C_z k i ≠ 0 := by
    by_contra! h0
    exact hCz (Matrix.ext h0)
  rcases hne with ⟨k, i, hki⟩
  have : Nonempty n_z := ⟨k⟩
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · intro h
    let e : Fin 2 → ((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z :=
      ![Sum.inl (Sum.inl (Sum.inl i)), Sum.inr k]
    set a := (-hInftyLMIMatUnnegated sys Y ω_c V W_d κ_a 0)
      (Sum.inl (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inl (Sum.inl i)))
    have h2 := (posSemidef_iff_dotProduct_mulVec.mp (h.submatrix e)).2
      ![1, (a + 1) / (2 * sys.C_z k i)]
    have h11 : (-hInftyLMIMatUnnegated sys Y ω_c V W_d κ_a 0)
        (Sum.inl (Sum.inl (Sum.inl i))) (Sum.inr k) = -sys.C_z k i := by
      simp [hInftyLMIMatUnnegated, closedLoopC_def]
    have h21 : (-hInftyLMIMatUnnegated sys Y ω_c V W_d κ_a 0)
        (Sum.inr k) (Sum.inl (Sum.inl (Sum.inl i))) = -sys.C_z k i := by
      simp [hInftyLMIMatUnnegated, closedLoopC_def]
    have h22 : (-hInftyLMIMatUnnegated sys Y ω_c V W_d κ_a 0)
        (Sum.inr k) (Sum.inr k) = 0 := by
      simp [hInftyLMIMatUnnegated]
    simp only [Fin.sum_univ_two, dotProduct, mulVec, submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, e, star_trivial, h11, h21, h22] at h2
    have hval :
        1 * (a * 1 + -sys.C_z k i * ((a + 1) / (2 * sys.C_z k i))) +
          ((a + 1) / (2 * sys.C_z k i)) *
            (-sys.C_z k i * 1 + 0 * ((a + 1) / (2 * sys.C_z k i))) = -1 := by
      field_simp [hki]
      ring
    linarith
  · exact not_negSemidef_hInftyLMIMatUnnegated_of_pos sys Y ω_c V W_d κ_a hγ_pos

/-! ### 2. Block Congruence and Schur-Complement Equivalences -/

/-- The block-diagonal congruence transformation matrix
$\mathcal{T}(\boldsymbol{W}_d, \boldsymbol{W}_a) :=
\mathrm{blkdiag}(\boldsymbol{I}_{n_x \oplus n_u},
\mathrm{blkdiag}(\boldsymbol{W}_d, \boldsymbol{W}_a), \boldsymbol{I}_{n_z})$
connecting `hInftyLMIMat` to `brlMatrix` in the proof of Theorem 1. -/
@[expose] def hInftyCongruenceMat [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_z]
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) :
    Matrix (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z)
      (((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z) ℝ :=
  fromBlocks (fromBlocks 1 0 0 (fromBlocks W_d 0 0 W_a)) 0 0 1

/-- Definitional expansion of `hInftyCongruenceMat`. -/
theorem hInftyCongruenceMat_def [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_z]
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) :
    hInftyCongruenceMat (n_x := n_x) (n_z := n_z) W_d W_a =
      fromBlocks (fromBlocks 1 0 0 (fromBlocks W_d 0 0 W_a)) 0 0 1 :=
  rfl

/-- When $\boldsymbol{W}_d$ and $\boldsymbol{W}_a$ are symmetric, `hInftyCongruenceMat W_d W_a` is
symmetric. -/
theorem isSymm_hInftyCongruenceMat [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_z]
    {W_d : Matrix n_d n_d ℝ} {W_a : Matrix n_u n_u ℝ}
    (hWd : W_d.IsSymm) (hWa : W_a.IsSymm) :
    (hInftyCongruenceMat (n_x := n_x) (n_z := n_z) W_d W_a).IsSymm := by
  rw [hInftyCongruenceMat, IsSymm, fromBlocks_transpose, fromBlocks_transpose,
    fromBlocks_transpose, hWd.eq, hWa.eq]
  simp

/-- When $\boldsymbol{W}_d$ and $\boldsymbol{W}_a$ are invertible (`IsUnit`),
`hInftyCongruenceMat W_d W_a` is invertible (`IsUnit`). -/
theorem isUnit_hInftyCongruenceMat
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    {W_d : Matrix n_d n_d ℝ} {W_a : Matrix n_u n_u ℝ}
    (hWd : IsUnit W_d) (hWa : IsUnit W_a) :
    IsUnit (hInftyCongruenceMat (n_x := n_x) (n_z := n_z) W_d W_a) := by
  rw [isUnit_iff_isUnit_det] at hWd hWa ⊢
  rw [hInftyCongruenceMat, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₁₂, det_one, det_one, one_mul, mul_one]
  exact hWd.mul hWa

private lemma posDef_transpose_mul_mul_iff {q : Type*} [Fintype q] [DecidableEq q]
    {A T : Matrix q q ℝ} (hT : IsUnit T) :
    (Tᵀ * A * T).PosDef ↔ A.PosDef := by
  have hT_inj : Function.Injective T.mulVec := mulVec_injective_iff_isUnit.mpr hT
  have hT_det : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT
  have hTinv : IsUnit T⁻¹ := (isUnit_iff_isUnit_det T⁻¹).mpr (by
    rw [det_nonsing_inv]
    exact hT_det.ringInverse)
  have hTinv_inj : Function.Injective T⁻¹.mulVec := mulVec_injective_iff_isUnit.mpr hTinv
  constructor
  · intro h
    have hback : (T⁻¹)ᴴ * (Tᵀ * A * T) * T⁻¹ = A := by
      rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← transpose_mul, mul_nonsing_inv _ hT_det, transpose_one, Matrix.one_mul,
        Matrix.mul_assoc, mul_nonsing_inv _ hT_det, Matrix.mul_one]
    rw [← hback]
    exact h.conjTranspose_mul_mul_same hTinv_inj
  · intro h
    simpa [conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same hT_inj

/-- **Congruence Identity in the Proof of Theorem 1**:
Under $\boldsymbol{X} = \mathrm{blkdiag}(\boldsymbol{Y}, \boldsymbol{I})$,
$\boldsymbol{K} = \mathrm{diag}(\boldsymbol{\omega}_c)^{-1}\boldsymbol{V}$, and
$\boldsymbol{W}_a = \mathrm{diag}(1 / \sqrt{\boldsymbol{\kappa}_a})$, conjugating `hInftyLMIMat` by
`hInftyCongruenceMat W_d W_a` yields `brlMatrix` exactly. -/
theorem hInftyCongruenceMat_transpose_mul_hInftyLMIMat_mul
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm)
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) (V : Matrix n_u n_x ℝ)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd_unit : IsUnit W_d)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) (γ : ℝ) :
    (hInftyCongruenceMat (n_x := n_x) (n_z := n_z) W_d (actuatorNoiseWeight κ_a))ᵀ *
        hInftyLMIMat sys Y ω_c V W_d κ_a γ *
        hInftyCongruenceMat W_d (actuatorNoiseWeight κ_a) =
      brlMatrix sys (structuredLyapunov Y) ω_c (recoverGainMatrix ω_c V)
        W_d (actuatorNoiseWeight κ_a) γ := by
  have hWa_symm : (actuatorNoiseWeight κ_a).IsSymm := isSymm_actuatorNoiseWeight κ_a
  have hT_symm :
      (hInftyCongruenceMat (n_x := n_x) (n_z := n_z) W_d (actuatorNoiseWeight κ_a)).IsSymm :=
    isSymm_hInftyCongruenceMat hWd_symm hWa_symm
  have hW_symm : (fromBlocks W_d 0 0 (actuatorNoiseWeight κ_a)).IsSymm := by
    rw [IsSymm, fromBlocks_transpose, hWd_symm.eq, hWa_symm.eq, transpose_zero, transpose_zero]
  have hWd_det : IsUnit W_d.det := (isUnit_iff_isUnit_det W_d).mp hWd_unit
  have hWd_cancel : W_d * (W_d ^ 2)⁻¹ * W_d = 1 := by
    have hsq : W_d ^ 2 = W_d * W_d := sq W_d
    have hinv : (W_d ^ 2)⁻¹ = W_d⁻¹ * W_d⁻¹ := by
      refine inv_eq_left_inv ?_
      calc W_d⁻¹ * W_d⁻¹ * W_d ^ 2
        _ = W_d⁻¹ * (W_d⁻¹ * W_d) * W_d := by rw [hsq]; noncomm_ring
        _ = 1 := by rw [nonsing_inv_mul _ hWd_det, Matrix.mul_one, nonsing_inv_mul _ hWd_det]
    calc W_d * (W_d ^ 2)⁻¹ * W_d
      _ = (W_d * W_d⁻¹) * (W_d⁻¹ * W_d) := by rw [hinv]; noncomm_ring
      _ = 1 := by rw [mul_nonsing_inv _ hWd_det, nonsing_inv_mul _ hWd_det, Matrix.mul_one]
  have hWa_cancel :
      actuatorNoiseWeight κ_a * diagonal κ_a * actuatorNoiseWeight κ_a = 1 :=
    actuatorNoiseWeight_mul_diagonal_mul hκ
  have hF22 :
      fromBlocks W_d 0 0 (actuatorNoiseWeight κ_a) *
          (-γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)) *
          fromBlocks W_d 0 0 (actuatorNoiseWeight κ_a) =
        -γ • (1 : Matrix (n_d ⊕ n_u) (n_d ⊕ n_u) ℝ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, hWd_cancel, hWa_cancel, fromBlocks_one]
  have hV : auxGainMatrix ω_c (recoverGainMatrix ω_c V) = V :=
    auxGainMatrix_recoverGainMatrix hω V
  have hP :
      (closedLoopA sys ω_c (auxGainMatrix ω_c (recoverGainMatrix ω_c V)))ᵀ *
          structuredLyapunov Y +
        structuredLyapunov Y *
          closedLoopA sys ω_c (auxGainMatrix ω_c (recoverGainMatrix ω_c V)) =
      linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ := by
    rw [hV, closedLoopA_transpose_mul_structuredLyapunov_add sys hY]
  have hM12 :
      structuredLyapunov Y * weightedClosedLoopB sys W_d (actuatorNoiseWeight κ_a) =
        linearizedInputBlock sys Y * fromBlocks W_d 0 0 (actuatorNoiseWeight κ_a) := by
    rw [linearizedInputBlock_def]
    exact structuredLyapunov_mul_weightedClosedLoopB sys Y W_d (actuatorNoiseWeight κ_a)
  have hR :
      fromBlocks (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ) 0 0
          (fromBlocks W_d 0 0 (actuatorNoiseWeight κ_a)) *
        fromRows (closedLoopC sys)ᵀ 0 =
        fromRows (closedLoopC sys)ᵀ 0 := by
    simp [fromBlocks_mul_fromRows]
  have hC :
      fromCols (closedLoopC sys) 0 *
        fromBlocks (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ) 0 0
          (fromBlocks W_d 0 0 (actuatorNoiseWeight κ_a)) =
        fromCols (closedLoopC sys) 0 := by
    simp [fromCols_mul_fromBlocks]
  rw [hT_symm.eq]
  simp only [hInftyCongruenceMat, hInftyLMIMat, brlMatrix_def, fromBlocks_multiply,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    hF22, hP, hM12, transpose_mul, hW_symm.eq, hR, hC]

/-- **Non-Strict Equivalence between the Theorem 1 LMI and the Bounded Real Lemma LMI**:
When $\boldsymbol{Y}$ is symmetric, $\forall i, \omega_{c,i} \neq 0$, $\forall i, 0 < \kappa_{a,i}$,
and $\boldsymbol{W}_d$ is symmetric and invertible, `hInftyLMIMat ≤ 0` holds iff `brlMatrix ≤ 0`
holds for $\boldsymbol{X} = \mathrm{blkdiag}(\boldsymbol{Y}, \boldsymbol{I})$,
$\boldsymbol{K} = \mathrm{diag}(\boldsymbol{\omega}_c)^{-1}\boldsymbol{V}$, and
$\boldsymbol{W}_a = \mathrm{diag}(1 / \sqrt{\boldsymbol{\kappa}_a})$. -/
theorem posSemidef_neg_hInftyLMIMat_iff_brlMatrix
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Finite n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm)
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) (V : Matrix n_u n_x ℝ)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd_unit : IsUnit W_d)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) (γ : ℝ) :
    (-hInftyLMIMat sys Y ω_c V W_d κ_a γ).PosSemidef ↔
      (-brlMatrix sys (structuredLyapunov Y) ω_c (recoverGainMatrix ω_c V)
        W_d (actuatorNoiseWeight κ_a) γ).PosSemidef := by
  classical
  cases nonempty_fintype n_z
  let T := hInftyCongruenceMat (n_x := n_x) (n_z := n_z) W_d (actuatorNoiseWeight κ_a)
  have hTU : IsUnit T := isUnit_hInftyCongruenceMat hWd_unit (isUnit_actuatorNoiseWeight hκ)
  have hcong :=
    hInftyCongruenceMat_transpose_mul_hInftyLMIMat_mul sys hY hω V hWd_symm hWd_unit hκ γ
  have hneg :
      star T * (-hInftyLMIMat sys Y ω_c V W_d κ_a γ) * T =
        -brlMatrix sys (structuredLyapunov Y) ω_c (recoverGainMatrix ω_c V)
          W_d (actuatorNoiseWeight κ_a) γ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg,
      Matrix.neg_mul, hcong]
  rw [← hneg, hTU.posSemidef_star_left_conjugate_iff]

/-- **Strict Equivalence between the Theorem 1 LMI and the Bounded Real Lemma LMI**:
Under the same invertibility and symmetry hypotheses, `(-hInftyLMIMat ...).PosDef` holds iff
`(-brlMatrix ...).PosDef` holds for $\boldsymbol{X} = \mathrm{blkdiag}(\boldsymbol{Y},
\boldsymbol{I})$, $\boldsymbol{K} = \mathrm{diag}(\boldsymbol{\omega}_c)^{-1}\boldsymbol{V}$,
and $\boldsymbol{W}_a = \mathrm{diag}(1 / \sqrt{\boldsymbol{\kappa}_a})$. -/
theorem posDef_neg_hInftyLMIMat_iff_brlMatrix
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Finite n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm)
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) (V : Matrix n_u n_x ℝ)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd_unit : IsUnit W_d)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) (γ : ℝ) :
    (-hInftyLMIMat sys Y ω_c V W_d κ_a γ).PosDef ↔
      (-brlMatrix sys (structuredLyapunov Y) ω_c (recoverGainMatrix ω_c V)
        W_d (actuatorNoiseWeight κ_a) γ).PosDef := by
  classical
  cases nonempty_fintype n_z
  let T := hInftyCongruenceMat (n_x := n_x) (n_z := n_z) W_d (actuatorNoiseWeight κ_a)
  have hTU : IsUnit T := isUnit_hInftyCongruenceMat hWd_unit (isUnit_actuatorNoiseWeight hκ)
  have hcong :=
    hInftyCongruenceMat_transpose_mul_hInftyLMIMat_mul sys hY hω V hWd_symm hWd_unit hκ γ
  have hneg :
      Tᵀ * (-hInftyLMIMat sys Y ω_c V W_d κ_a γ) * T =
        -brlMatrix sys (structuredLyapunov Y) ω_c (recoverGainMatrix ω_c V)
          W_d (actuatorNoiseWeight κ_a) γ := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hcong]
  rw [← hneg, posDef_transpose_mul_mul_iff hTU]

/-- The $(n_x \oplus n_u) \times (n_x \oplus n_u)$ Schur complement of `-hInftyLMIMat`. -/
@[expose] noncomputable def hInftySchurComplement
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) (γ : ℝ) :
    Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ :=
  (-(linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ)) -
    γ⁻¹ • (linearizedInputBlock sys Y *
      fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ *
      (linearizedInputBlock sys Y)ᵀ) -
    γ⁻¹ • ((closedLoopC sys)ᵀ * closedLoopC sys)

/-- Definitional expansion of `hInftySchurComplement`. -/
theorem hInftySchurComplement_def
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) (γ : ℝ) :
    hInftySchurComplement sys Y ω_c V W_d κ_a γ =
      (-(linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ)) -
        γ⁻¹ • (linearizedInputBlock sys Y *
          fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ *
          (linearizedInputBlock sys Y)ᵀ) -
        γ⁻¹ • ((closedLoopC sys)ᵀ * closedLoopC sys) :=
  rfl

/-- **Non-Strict Schur Complement Characterization of the Theorem 1 LMI**:
For $\gamma > 0$, positive definite $\boldsymbol{W}_d^2$, and $\forall i, 0 < \kappa_{a,i}$,
`-hInftyLMIMat` is positive semidefinite iff its Schur complement `hInftySchurComplement` is
positive semidefinite. -/
theorem posSemidef_neg_hInftyLMIMat_iff_schur
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    {W_d : Matrix n_d n_d ℝ} (hWd2 : (W_d ^ 2).PosDef)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) {γ : ℝ} (hγ : 0 < γ) :
    (-hInftyLMIMat sys Y ω_c V W_d κ_a γ).PosSemidef ↔
      (hInftySchurComplement sys Y ω_c V W_d κ_a γ).PosSemidef := by
  let P := linearizedLyapunovProd sys Y ω_c V
  let F12 := linearizedInputBlock sys Y
  let M21 := closedLoopC sys
  let D22 : Matrix (n_d ⊕ n_u) (n_d ⊕ n_u) ℝ :=
    γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
  let D33 : Matrix n_z n_z ℝ := γ • 1
  have hD33_pos : D33.PosDef := PosDef.one.smul hγ
  let _ : Invertible D33 := hD33_pos.isUnit.invertible
  have hD33_inv : D33⁻¹ = γ⁻¹ • (1 : Matrix n_z n_z ℝ) := by
    refine inv_eq_left_inv ?_
    simp [D33, smul_smul, mul_inv_cancel₀ hγ.ne']
  have hD22_pos : D22.PosDef := (posDef_fromBlocks_inv_sq_diagonal hWd2 hκ).smul hγ
  let _ : Invertible D22 := hD22_pos.isUnit.invertible
  have hD22_inv : D22⁻¹ = γ⁻¹ • fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ := by
    refine inv_eq_left_inv ?_
    have hinv := inv_fromBlocks_inv_sq_diagonal hWd2 hκ
    have hdet : IsUnit (fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)).det :=
      (isUnit_iff_isUnit_det _).mp (posDef_fromBlocks_inv_sq_diagonal hWd2 hκ).isUnit
    rw [show D22 = γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a) from rfl,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul, ← hinv,
      nonsing_inv_mul _ hdet]
  have hneg :
      -hInftyLMIMat sys Y ω_c V W_d κ_a γ =
        fromBlocks
          (fromBlocks (-(P + Pᵀ)) (-F12) (-F12)ᵀ D22)
          (-(fromRows M21ᵀ 0))
          (-(fromRows M21ᵀ 0))ᴴ
          D33 := by
    simp only [hInftyLMIMat, P, F12, M21, D22, D33, fromBlocks_neg, neg_smul, neg_neg,
      conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_fromRows,
      transpose_transpose, transpose_zero]
  rw [hneg, hD33_pos.fromBlocks₂₂]
  have hstep1 :
      fromBlocks (-(P + Pᵀ)) (-F12) (-F12)ᵀ D22 -
          -(fromRows M21ᵀ 0) * D33⁻¹ * (-(fromRows M21ᵀ 0))ᴴ =
        fromBlocks (-(P + Pᵀ) - γ⁻¹ • (M21ᵀ * M21)) (-F12) (-F12)ᴴ D22 := by
    have hrows :
        -(fromRows M21ᵀ (0 : Matrix (n_d ⊕ n_u) n_z ℝ)) * D33⁻¹ *
            (-(fromRows M21ᵀ (0 : Matrix (n_d ⊕ n_u) n_z ℝ)))ᴴ =
          fromBlocks (γ⁻¹ • (M21ᵀ * M21)) 0 0 0 := by
      rw [hD33_inv]
      ext (i | i) (j | j) <;>
        simp [conjTranspose_eq_transpose_of_trivial, transpose_fromRows]
    rw [hrows]
    simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero,
      conjTranspose_eq_transpose_of_trivial]
  rw [hstep1, hD22_pos.fromBlocks₂₂, hD22_inv]
  have hschur_eq :
      -(P + Pᵀ) - γ⁻¹ • (M21ᵀ * M21) -
          (-F12) * (γ⁻¹ • fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹) * (-F12)ᴴ =
        hInftySchurComplement sys Y ω_c V W_d κ_a γ := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.mul_smul, Matrix.smul_mul, smul_neg,
      hInftySchurComplement, P, F12, M21, sub_right_comm]
  rw [hschur_eq]

/-- **Strict Schur Complement Characterization of the Theorem 1 LMI**:
For $\gamma > 0$, positive definite $\boldsymbol{W}_d^2$, and $\forall i, 0 < \kappa_{a,i}$,
`-hInftyLMIMat` is strictly positive definite iff its Schur complement `hInftySchurComplement` is
strictly positive definite. -/
theorem posDef_neg_hInftyLMIMat_iff_schur
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    {W_d : Matrix n_d n_d ℝ} (hWd2 : (W_d ^ 2).PosDef)
    {κ_a : n_u → ℝ} (hκ : ∀ i, 0 < κ_a i) {γ : ℝ} (hγ : 0 < γ) :
    (-hInftyLMIMat sys Y ω_c V W_d κ_a γ).PosDef ↔
      (hInftySchurComplement sys Y ω_c V W_d κ_a γ).PosDef := by
  let P := linearizedLyapunovProd sys Y ω_c V
  let F12 := linearizedInputBlock sys Y
  let M21 := closedLoopC sys
  let D22 : Matrix (n_d ⊕ n_u) (n_d ⊕ n_u) ℝ :=
    γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)
  let D33 : Matrix n_z n_z ℝ := γ • 1
  have hD33_pos : D33.PosDef := PosDef.one.smul hγ
  have hD33_inv : D33⁻¹ = γ⁻¹ • (1 : Matrix n_z n_z ℝ) := by
    refine inv_eq_left_inv ?_
    simp [D33, smul_smul, mul_inv_cancel₀ hγ.ne']
  have hD22_pos : D22.PosDef := (posDef_fromBlocks_inv_sq_diagonal hWd2 hκ).smul hγ
  have hD22_inv : D22⁻¹ = γ⁻¹ • fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ := by
    refine inv_eq_left_inv ?_
    have hinv := inv_fromBlocks_inv_sq_diagonal hWd2 hκ
    have hdet : IsUnit (fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a)).det :=
      (isUnit_iff_isUnit_det _).mp (posDef_fromBlocks_inv_sq_diagonal hWd2 hκ).isUnit
    rw [show D22 = γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ_a) from rfl,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul, ← hinv,
      nonsing_inv_mul _ hdet]
  have htr : (fromRows M21ᵀ (0 : Matrix (n_d ⊕ n_u) n_z ℝ))ᵀ = fromCols M21 0 := by
    ext i (j | k) <;> simp
  have hstep0 :
      hInftyLMIMat sys Y ω_c V W_d κ_a γ =
        fromBlocks
          (fromBlocks (P + Pᵀ) F12 F12ᵀ (-D22))
          (fromRows M21ᵀ 0)
          (fromRows M21ᵀ 0)ᵀ
          (-D33) := by
    simp only [hInftyLMIMat, P, F12, M21, D22, D33, htr, neg_smul]
  rw [hstep0, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hD33_pos]
  have hstep1 :
      fromBlocks (P + Pᵀ) F12 F12ᵀ (-D22) +
          fromRows M21ᵀ (0 : Matrix (n_d ⊕ n_u) n_z ℝ) * D33⁻¹ *
            (fromRows M21ᵀ (0 : Matrix (n_d ⊕ n_u) n_z ℝ))ᵀ =
        fromBlocks (P + Pᵀ + γ⁻¹ • (M21ᵀ * M21)) F12 F12ᵀ (-D22) := by
    have hrows :
        fromRows M21ᵀ (0 : Matrix (n_d ⊕ n_u) n_z ℝ) * D33⁻¹ *
            (fromRows M21ᵀ (0 : Matrix (n_d ⊕ n_u) n_z ℝ))ᵀ =
          fromBlocks (γ⁻¹ • (M21ᵀ * M21)) 0 0 0 := by
      rw [hD33_inv]
      ext (i | i) (j | j) <;> simp [transpose_fromRows]
    rw [hrows, fromBlocks_add, add_zero, add_zero, add_zero]
  rw [hstep1, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hD22_pos, hD22_inv]
  have hschur_eq :
      -(P + Pᵀ + γ⁻¹ • (M21ᵀ * M21) +
          F12 * (γ⁻¹ • fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹) * F12ᵀ) =
        hInftySchurComplement sys Y ω_c V W_d κ_a γ := by
    simp only [hInftySchurComplement, P, F12, M21, Matrix.mul_smul, Matrix.smul_mul]
    abel
  rw [hschur_eq]

/-- The $n_x \times n_x$ plant Schur complement block for Theorem 1 under
$\boldsymbol{V} = -\boldsymbol{B}_u^{\mathrm{T}}\boldsymbol{Y}$. -/
@[expose] noncomputable def hInftyPlantSchurBlock
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) (γ : ℝ) :
    Matrix n_x n_x ℝ :=
  (-(Y * sys.A + sys.Aᵀ * Y)) -
    γ⁻¹ • (Y * sys.B_d * (W_d ^ 2) * (Y * sys.B_d)ᵀ +
      Y * sys.B_u * (diagonal κ_a)⁻¹ * (Y * sys.B_u)ᵀ) -
    γ⁻¹ • (sys.C_zᵀ * sys.C_z)

/-- Definitional expansion of `hInftyPlantSchurBlock`. -/
theorem hInftyPlantSchurBlock_def
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) (γ : ℝ) :
    hInftyPlantSchurBlock sys Y W_d κ_a γ =
      (-(Y * sys.A + sys.Aᵀ * Y)) -
        γ⁻¹ • (Y * sys.B_d * (W_d ^ 2) * (Y * sys.B_d)ᵀ +
          Y * sys.B_u * (diagonal κ_a)⁻¹ * (Y * sys.B_u)ᵀ) -
        γ⁻¹ • (sys.C_zᵀ * sys.C_z) :=
  rfl

/-- Under `V = passiveFeedbackV sys Y` with symmetric `Y`, `hInftySchurComplement` decomposes
into the block-diagonal matrix
$\mathrm{fromBlocks}\;(S_\infty(\boldsymbol{Y}))\;0\;0\;(2\,\mathrm{diag}(\boldsymbol{\omega}_c))$.
-/
theorem hInftySchurComplement_passiveFeedbackV
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm) (ω_c : n_u → ℝ)
    (W_d : Matrix n_d n_d ℝ) (κ_a : n_u → ℝ) (γ : ℝ) :
    hInftySchurComplement sys Y ω_c (passiveFeedbackV sys Y) W_d κ_a γ =
      fromBlocks (hInftyPlantSchurBlock sys Y W_d κ_a γ) 0 0 ((2 : ℝ) • diagonal ω_c) := by
  have hF12 :
      linearizedInputBlock sys Y * fromBlocks (W_d ^ 2) 0 0 (diagonal κ_a)⁻¹ *
          (linearizedInputBlock sys Y)ᵀ =
        fromBlocks
          (Y * sys.B_d * (W_d ^ 2) * (Y * sys.B_d)ᵀ +
            Y * sys.B_u * (diagonal κ_a)⁻¹ * (Y * sys.B_u)ᵀ)
          0 0 0 := by
    simp [linearizedInputBlock_def, fromBlocks_transpose, fromBlocks_multiply]
  have hM21 :
      (closedLoopC sys)ᵀ * closedLoopC sys =
        fromBlocks (sys.C_zᵀ * sys.C_z) 0 0 0 := by
    simp only [closedLoopC_def, transpose_fromCols, transpose_zero, fromRows_mul_fromCols,
      Matrix.mul_zero, Matrix.zero_mul]
  rw [hInftySchurComplement, linearizedLyapunovProd_add_transpose_passiveFeedbackV sys hY,
    hF12, hM21, fromBlocks_neg, neg_neg, fromBlocks_smul, fromBlocks_smul,
    sub_eq_add_neg, sub_eq_add_neg, fromBlocks_neg, fromBlocks_neg, fromBlocks_add,
    fromBlocks_add]
  simp [hInftyPlantSchurBlock, sub_eq_add_neg]

/-! ### 3. Theorem 1 Feasibility, Convexity, and Main Performance Guarantees -/

/-- Feasibility predicate for a decision tuple
$(\boldsymbol{\kappa}_a, \boldsymbol{\omega}_c, \gamma_{\boldsymbol{x}_F}, \boldsymbol{V},
\boldsymbol{Y}, \boldsymbol{Q})$ in the $\mathcal{H}_\infty$ convex optimization problem of
Theorem 1 (`technical_results.tex`, lines 13–31 and 83–106). -/
structure IsHInftyFeasible
    [Fintype n_x] [Fintype n_u] [Fintype n_d]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (W_d : Matrix n_d n_d ℝ) (γ : ℝ)
    (κ_a ω_c : n_u → ℝ) (γ_xF : ℝ) (V : Matrix n_u n_x ℝ)
    (Y Q : Matrix n_x n_x ℝ) : Prop where
  /-- The Bounded Real Lemma LMI `hInftyLMIMat ≤ 0` holds. -/
  lmi_negSemidef : (-hInftyLMIMat sys Y ω_c V W_d κ_a γ).PosSemidef
  /-- The actuator gain LMI `(actuatorGainLMIMat Q V).PosSemidef` holds. -/
  gain_lmi_posSemidef : (actuatorGainLMIMat Q V).PosSemidef
  /-- The actuator gain trace bound $\mathrm{tr}[\boldsymbol{Q}] \le \gamma_{\boldsymbol{x}_F}$. -/
  trace_Q_le : Q.trace ≤ γ_xF
  /-- Entrywise nonnegativity $\boldsymbol{\kappa}_a \in \mathbb{R}_+^{n_u}$. -/
  κ_a_nonneg : ∀ i, 0 ≤ κ_a i
  /-- Entrywise nonnegativity $\boldsymbol{\omega}_c \in \mathbb{R}_+^{n_u}$. -/
  ω_c_nonneg : ∀ i, 0 ≤ ω_c i
  /-- Nonnegativity $\gamma_{\boldsymbol{x}_F} \in \mathbb{R}_+$. -/
  γ_xF_nonneg : 0 ≤ γ_xF
  /-- Positive semidefiniteness $\boldsymbol{Y} \in \mathbb{S}_+^{n_x}$. -/
  Y_posSemidef : Y.PosSemidef
  /-- Positive semidefiniteness $\boldsymbol{Q} \in \mathbb{S}_+^{n_x}$. -/
  Q_posSemidef : Q.PosSemidef

/-- **Convexity of the Theorem 1 Feasible Set**:
For fixed open-loop plant `sys`, disturbance weight `W_d`, and attenuation level `γ`, the set of
all decision tuples $(\boldsymbol{\kappa}_a, \boldsymbol{\omega}_c, \gamma_{\boldsymbol{x}_F},
\boldsymbol{V}, \boldsymbol{Y}, \boldsymbol{Q})$ satisfying `IsHInftyFeasible` is convex. -/
theorem convex_isHInftyFeasible
    [Fintype n_x] [Fintype n_u] [Fintype n_d]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (W_d : Matrix n_d n_d ℝ) (γ : ℝ) :
    Convex ℝ {z : (n_u → ℝ) × (n_u → ℝ) × ℝ × Matrix n_u n_x ℝ ×
        Matrix n_x n_x ℝ × Matrix n_x n_x ℝ |
      IsHInftyFeasible sys W_d γ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2} := by
  rintro ⟨κ₁, ω₁, γ₁, V₁, Y₁, Q₁⟩ h₁ ⟨κ₂, ω₂, γ₂, V₂, Y₂, Q₂⟩ h₂ a b ha hb hab
  dsimp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk]
  have hP_aff :
      linearizedLyapunovProd sys (a • Y₁ + b • Y₂) (a • ω₁ + b • ω₂) (a • V₁ + b • V₂) =
        a • linearizedLyapunovProd sys Y₁ ω₁ V₁ + b • linearizedLyapunovProd sys Y₂ ω₂ V₂ := by
    ext (i | i) (j | j)
    · simp [linearizedLyapunovProd_def, Matrix.add_mul, Matrix.smul_mul]
    · simp [linearizedLyapunovProd_def, Matrix.add_mul, Matrix.smul_mul]
    · simp [linearizedLyapunovProd_def]
    · by_cases hij : i = j <;> simp [linearizedLyapunovProd_def, hij]; ring
  have hB_aff :
      linearizedInputBlock sys (a • Y₁ + b • Y₂) =
        a • linearizedInputBlock sys Y₁ + b • linearizedInputBlock sys Y₂ := by
    simp [linearizedInputBlock_def, Matrix.add_mul, Matrix.smul_mul, fromBlocks_smul,
      fromBlocks_add]
  have hLMI_aff :
      -hInftyLMIMat sys (a • Y₁ + b • Y₂) (a • ω₁ + b • ω₂) (a • V₁ + b • V₂) W_d
          (a • κ₁ + b • κ₂) γ =
        a • (-hInftyLMIMat sys Y₁ ω₁ V₁ W_d κ₁ γ) +
          b • (-hInftyLMIMat sys Y₂ ω₂ V₂ W_d κ₂ γ) := by
    have hF22_aff :
        -γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal (a • κ₁ + b • κ₂)) =
          a • (-γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ₁)) +
            b • (-γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ₂)) := by
      have hWd_aff :
          -γ • (W_d ^ 2)⁻¹ = a • (-γ • (W_d ^ 2)⁻¹) + b • (-γ • (W_d ^ 2)⁻¹) := by
        rw [← add_smul, hab, one_smul]
      ext (i | i) (j | j)
      · simpa using congrArg (fun M : Matrix n_d n_d ℝ ↦ M i j) hWd_aff
      · simp
      · simp
      · by_cases hij : i = j <;> simp [hij]; ring
    have hpos_aff :
        hInftyLMIMat sys (a • Y₁ + b • Y₂) (a • ω₁ + b • ω₂) (a • V₁ + b • V₂) W_d
            (a • κ₁ + b • κ₂) γ =
          a • hInftyLMIMat sys Y₁ ω₁ V₁ W_d κ₁ γ +
            b • hInftyLMIMat sys Y₂ ω₂ V₂ W_d κ₂ γ := by
      rw [hInftyLMIMat_def, hInftyLMIMat_def, hInftyLMIMat_def]
      dsimp only
      rw [hP_aff, hB_aff, hF22_aff]
      have h11_aff :
          fromBlocks
              (a • linearizedLyapunovProd sys Y₁ ω₁ V₁ +
                  b • linearizedLyapunovProd sys Y₂ ω₂ V₂ +
                (a • linearizedLyapunovProd sys Y₁ ω₁ V₁ +
                  b • linearizedLyapunovProd sys Y₂ ω₂ V₂)ᵀ)
              (a • linearizedInputBlock sys Y₁ + b • linearizedInputBlock sys Y₂)
              (a • linearizedInputBlock sys Y₁ + b • linearizedInputBlock sys Y₂)ᵀ
              (a • (-γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ₁)) +
                b • (-γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ₂))) =
            a • fromBlocks
                (linearizedLyapunovProd sys Y₁ ω₁ V₁ + (linearizedLyapunovProd sys Y₁ ω₁ V₁)ᵀ)
                (linearizedInputBlock sys Y₁)
                (linearizedInputBlock sys Y₁)ᵀ
                (-γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ₁)) +
              b • fromBlocks
                (linearizedLyapunovProd sys Y₂ ω₂ V₂ + (linearizedLyapunovProd sys Y₂ ω₂ V₂)ᵀ)
                (linearizedInputBlock sys Y₂)
                (linearizedInputBlock sys Y₂)ᵀ
                (-γ • fromBlocks (W_d ^ 2)⁻¹ 0 0 (diagonal κ₂)) := by
        ext (i | i) (j | j)
        · simp only [fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, transpose_apply,
            smul_eq_mul]
          ring
        · simp
        · simp
        · simp
      have hC_aff :
          a • fromRows (closedLoopC sys)ᵀ (0 : Matrix (n_d ⊕ n_u) n_z ℝ) +
            b • fromRows (closedLoopC sys)ᵀ 0 = fromRows (closedLoopC sys)ᵀ 0 := by
        rw [← add_smul, hab, one_smul]
      have hC_aff' :
          a • fromCols (closedLoopC sys) (0 : Matrix n_z (n_d ⊕ n_u) ℝ) +
            b • fromCols (closedLoopC sys) 0 = fromCols (closedLoopC sys) 0 := by
        rw [← add_smul, hab, one_smul]
      have h1_aff :
          a • (-γ • (1 : Matrix n_z n_z ℝ)) + b • (-γ • (1 : Matrix n_z n_z ℝ)) = -γ • 1 := by
        rw [← add_smul, hab, one_smul]
      rw [h11_aff]
      conv_lhs => rw [← hC_aff, ← hC_aff', ← h1_aff, ← fromBlocks_add, ← fromBlocks_smul,
        ← fromBlocks_smul]
    rw [hpos_aff, neg_add, smul_neg, smul_neg]
  have hGain_aff :
      actuatorGainLMIMat (a • Q₁ + b • Q₂) (a • V₁ + b • V₂) =
        a • actuatorGainLMIMat Q₁ V₁ + b • actuatorGainLMIMat Q₂ V₂ :=
    actuatorGainLMIMat_convex_comb Q₁ Q₂ V₁ V₂ hab
  refine
    { lmi_negSemidef := by
        rw [hLMI_aff]
        exact (h₁.lmi_negSemidef.smul ha).add (h₂.lmi_negSemidef.smul hb)
      gain_lmi_posSemidef := by
        rw [hGain_aff]
        exact (h₁.gain_lmi_posSemidef.smul ha).add (h₂.gain_lmi_posSemidef.smul hb)
      trace_Q_le := by
        simp only [trace_add, trace_smul, smul_eq_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left h₁.trace_Q_le ha)
          (mul_le_mul_of_nonneg_left h₂.trace_Q_le hb)
      κ_a_nonneg := fun i ↦
        add_nonneg (mul_nonneg ha (h₁.κ_a_nonneg i)) (mul_nonneg hb (h₂.κ_a_nonneg i))
      ω_c_nonneg := fun i ↦
        add_nonneg (mul_nonneg ha (h₁.ω_c_nonneg i)) (mul_nonneg hb (h₂.ω_c_nonneg i))
      γ_xF_nonneg := add_nonneg (mul_nonneg ha h₁.γ_xF_nonneg) (mul_nonneg hb h₂.γ_xF_nonneg)
      Y_posSemidef := (h₁.Y_posSemidef.smul ha).add (h₂.Y_posSemidef.smul hb)
      Q_posSemidef := (h₁.Q_posSemidef.smul ha).add (h₂.Q_posSemidef.smul hb) }

/-- **Convexity of the Full Theorem 1 Optimization Problem**:
For nonnegative norm weights $\lambda_a \ge 0$ and $\lambda_{\boldsymbol{\omega}_c} \ge 0$ and
any $\lambda_{\boldsymbol{x}_F} \in \mathbb{R}$, the degradation objective
`degradationObjective lam_a lam_ω lam_F` is convex on the convex feasible set of
`IsHInftyFeasible`. -/
theorem convexOn_degradationObjective_on_isHInftyFeasible
    [Fintype n_x] [Fintype n_u] [Fintype n_d]
    [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (W_d : Matrix n_d n_d ℝ) (γ : ℝ)
    {lam_a lam_ω : ℝ} (hlam_a : 0 ≤ lam_a) (hlam_ω : 0 ≤ lam_ω) (lam_F : ℝ) :
    ConvexOn ℝ {z : (n_u → ℝ) × (n_u → ℝ) × ℝ × Matrix n_u n_x ℝ ×
        Matrix n_x n_x ℝ × Matrix n_x n_x ℝ |
      IsHInftyFeasible sys W_d γ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2}
      (fun z ↦ degradationObjective lam_a lam_ω lam_F z.1 z.2.1 z.2.2.1) := by
  refine ⟨convex_isHInftyFeasible sys W_d γ, ?_⟩
  rintro x - y - a b ha hb hab
  simpa using (convexOn_degradationObjective hlam_a hlam_ω lam_F).2
    (Set.mem_univ (x.1, x.2.1, x.2.2.1)) (Set.mem_univ (y.1, y.2.1, y.2.2.1)) ha hb hab

section MainGuarantees

open scoped Matrix.Norms.L2Operator

/-- **Main Non-Strict $\mathcal{H}_\infty$ Guarantee of Theorem 1**:
For any feasible decision tuple of the Theorem 1 convex program with $\omega_{c,i} > 0$,
$\kappa_{a,i} > 0$, $\gamma > 0$, and symmetric invertible $\boldsymbol{W}_d$, the recovered
state-feedback controller gain $\boldsymbol{K} := \mathrm{diag}(\boldsymbol{\omega}_c)^{-1}
\boldsymbol{V}$ and structured Lyapunov matrix $\boldsymbol{X} :=
\mathrm{blkdiag}(\boldsymbol{Y}, \boldsymbol{I}) \ge 0$ satisfy the Bounded Real Lemma inequality,
open-loop Lyapunov stability inequality, actuator gain trace bound, quadratic $\mathcal{L}_2$
dissipation inequality, and (whenever the closed-loop state matrix is Hurwitz stable) the
frequency-domain $\mathcal{H}_\infty$ norm bound
`RobustControl.hInftyNorm (closedLoopFreqResponse ...) ≤ γ`. -/
theorem hInfty_performance_guarantee
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd_unit : IsUnit W_d)
    {γ : ℝ} (hγ : 0 < γ)
    {κ_a ω_c : n_u → ℝ} {γ_xF : ℝ} {V : Matrix n_u n_x ℝ} {Y Q : Matrix n_x n_x ℝ}
    (hfeas : IsHInftyFeasible sys W_d γ κ_a ω_c γ_xF V Y Q)
    (hω_pos : ∀ i, 0 < ω_c i) (hκ_pos : ∀ i, 0 < κ_a i) :
    let K := recoverGainMatrix ω_c V
    let X := structuredLyapunov (n_u := n_u) Y
    let W_a := actuatorNoiseWeight κ_a
    X.PosSemidef ∧
      (-brlMatrix sys X ω_c K W_d W_a γ).PosSemidef ∧
      (-(Y * sys.A + sys.Aᵀ * Y)).PosSemidef ∧
      (Vᵀ * V).trace ≤ γ_xF ∧
      (∀ (ξ : (n_x ⊕ n_u) → ℝ) (w_bar : (n_d ⊕ n_u) → ℝ),
        (closedLoopC sys *ᵥ ξ) ⬝ᵥ (closedLoopC sys *ᵥ ξ) +
          2 * γ * (ξ ⬝ᵥ (X *ᵥ (closedLoopA sys ω_c (auxGainMatrix ω_c K) *ᵥ ξ +
            weightedClosedLoopB sys W_d W_a *ᵥ w_bar))) ≤
          γ ^ 2 * (w_bar ⬝ᵥ w_bar)) ∧
      ((closedLoopA sys ω_c (auxGainMatrix ω_c K)).IsHurwitzStable →
        RobustControl.hInftyNorm
          (closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a) ≤ γ) := by
  intro K X W_a
  have hY_symm : Y.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hfeas.Y_posSemidef.isHermitian.eq]
  have hX : X.PosSemidef := posSemidef_structuredLyapunov_iff.mpr hfeas.Y_posSemidef
  have hX_symm : X.IsSymm := isSymm_structuredLyapunov hY_symm
  have hω_ne : ∀ i, ω_c i ≠ 0 := fun i ↦ (hω_pos i).ne'
  have hBRL : (-brlMatrix sys X ω_c K W_d W_a γ).PosSemidef :=
    (posSemidef_neg_hInftyLMIMat_iff_brlMatrix sys hY_symm
      hω_ne V hWd_symm hWd_unit hκ_pos γ).mp hfeas.lmi_negSemidef
  have hP : (-(linearizedLyapunovProd sys Y ω_c V +
      (linearizedLyapunovProd sys Y ω_c V)ᵀ)).PosSemidef := by
    have hsub := hfeas.lmi_negSemidef.submatrix
      (fun x : n_x ⊕ n_u ↦ Sum.inl (Sum.inl x))
    have heq :
        (-hInftyLMIMat sys Y ω_c V W_d κ_a γ).submatrix
          (fun x : n_x ⊕ n_u ↦ Sum.inl (Sum.inl x))
          (fun x : n_x ⊕ n_u ↦ Sum.inl (Sum.inl x)) =
          -(linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ) := by
      ext i j; rfl
    rwa [heq] at hsub
  have holp : (-(Y * sys.A + sys.Aᵀ * Y)).PosSemidef :=
    (openLoop_lyapunov_negSemidef_of_linearizedLyapunovProd sys hY_symm ω_c V hP).1
  have htr : (Vᵀ * V).trace ≤ γ_xF :=
    (trace_transpose_mul_self_le_of_actuatorGainLMIMat
      hfeas.gain_lmi_posSemidef hfeas.trace_Q_le).2
  refine ⟨hX, hBRL, holp, htr,
    fun ξ w_bar ↦ brlMatrix_quadratic_dissipation sys hX_symm ω_c K W_d W_a hγ hBRL ξ w_bar,
    fun hHurw ↦ (hInftyNorm_freqResponse_le_of_posSemidef_brlMatrix sys hX ω_c K W_d W_a hγ
      hHurw hBRL).2⟩

/-- **Strict $\mathcal{H}_\infty$ Performance Guarantee of Theorem 1**:
When a feasible Theorem 1 solution satisfies strict positive definiteness $\boldsymbol{Y} > 0$ and
strict LMI feasibility `-hInftyLMIMat > 0` with $\gamma > 0$, symmetric invertible
$\boldsymbol{W}_d$, $\forall i, 0 < \omega_{c,i}$, and $\forall i, 0 < \kappa_{a,i}$, then
unconditionally:
1. $\boldsymbol{X} = \mathrm{blkdiag}(\boldsymbol{Y}, \boldsymbol{I}) > 0$;
2. `(-brlMatrix ...).PosDef`;
3. the closed-loop state matrix $\boldsymbol{M}_{11}$ is Hurwitz stable;
4. the open-loop plant state matrix $\boldsymbol{A}$ is Hurwitz stable;
5. the closed-loop $\mathcal{H}_\infty$ norm strictly satisfies
   `RobustControl.hInftyNorm (closedLoopFreqResponse ...) < γ`;
6. the actuator gain trace bound $\mathrm{tr}[\boldsymbol{V}^{\mathrm{T}}\boldsymbol{V}] \le
   \gamma_{\boldsymbol{x}_F}$ holds. -/
theorem hInfty_strict_performance_guarantee
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [Fintype n_z]
    [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d] [DecidableEq n_z]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {W_d : Matrix n_d n_d ℝ} (hWd_symm : W_d.IsSymm) (hWd_unit : IsUnit W_d)
    {γ : ℝ} (hγ : 0 < γ)
    {κ_a ω_c : n_u → ℝ} {γ_xF : ℝ} {V : Matrix n_u n_x ℝ} {Y Q : Matrix n_x n_x ℝ}
    (hfeas : IsHInftyFeasible sys W_d γ κ_a ω_c γ_xF V Y Q)
    (hY_pos : Y.PosDef)
    (hLMI_pos : (-hInftyLMIMat sys Y ω_c V W_d κ_a γ).PosDef)
    (hω_pos : ∀ i, 0 < ω_c i) (hκ_pos : ∀ i, 0 < κ_a i) :
    let K := recoverGainMatrix ω_c V
    let X := structuredLyapunov (n_u := n_u) Y
    let W_a := actuatorNoiseWeight κ_a
    X.PosDef ∧
      (-brlMatrix sys X ω_c K W_d W_a γ).PosDef ∧
      (closedLoopA sys ω_c (auxGainMatrix ω_c K)).IsHurwitzStable ∧
      sys.A.IsHurwitzStable ∧
      RobustControl.hInftyNorm
        (closedLoopFreqResponse sys ω_c (auxGainMatrix ω_c K) W_d W_a) < γ ∧
      (Vᵀ * V).trace ≤ γ_xF := by
  intro K X W_a
  have hY_symm : Y.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hY_pos.isHermitian.eq]
  have hX : X.PosDef := posDef_structuredLyapunov_iff.mpr hY_pos
  have hω_ne : ∀ i, ω_c i ≠ 0 := fun i ↦ (hω_pos i).ne'
  have hBRL : (-brlMatrix sys X ω_c K W_d W_a γ).PosDef :=
    (posDef_neg_hInftyLMIMat_iff_brlMatrix sys hY_symm
      hω_ne V hWd_symm hWd_unit hκ_pos γ).mp hLMI_pos
  obtain ⟨hClpHurw, _, hNormLt⟩ :=
    isHurwitzStable_and_hInftyNorm_lt_of_posDef_brlMatrix sys hX ω_c K W_d W_a hγ hBRL
  have hP : (-(linearizedLyapunovProd sys Y ω_c V +
      (linearizedLyapunovProd sys Y ω_c V)ᵀ)).PosDef := by
    have hsub := hLMI_pos.submatrix (Sum.inl_injective.comp Sum.inl_injective)
    have heq :
        (-hInftyLMIMat sys Y ω_c V W_d κ_a γ).submatrix
          (Sum.inl ∘ Sum.inl : n_x ⊕ n_u → ((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z)
          (Sum.inl ∘ Sum.inl : n_x ⊕ n_u → ((n_x ⊕ n_u) ⊕ (n_d ⊕ n_u)) ⊕ n_z) =
          -(linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ) := by
      ext i j; rfl
    rwa [heq] at hsub
  have hOpenHurw : sys.A.IsHurwitzStable :=
    (openLoop_isHurwitzStable_of_posDef_linearizedLyapunovProd sys hY_pos ω_c V hP).2.2
  have htr : (Vᵀ * V).trace ≤ γ_xF :=
    (trace_transpose_mul_self_le_of_actuatorGainLMIMat
      hfeas.gain_lmi_posSemidef hfeas.trace_Q_le).2
  exact ⟨hX, hBRL, hClpHurw, hOpenHurw, hNormLt, htr⟩

end MainGuarantees

end HInftyTheorem

end Papers.arxiv_2403_01333
