module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15941.IMEXSemiDiscrete
public import Papers.arxiv_2401_15941.PredictorMMatrix

/-!
# Fully-Discrete $\mathcal{Q}^{\mathbf{k}}$ and $\mathcal{Q}^0$ Predictor-Corrector Systems

Formalization under standard Lean axioms of:
- the Gauss elimination Schur-complement reduction (`blockSystem_iff_schurElimination`);
- explicit discrete stage-history vectors and $\mathcal{Q}^0$ predictor/corrector stage equations
  and Picard iterations;
- general $\mathcal{Q}^{\mathbf{k}}$ ($k_1, k_2 \in \{0, 1, 2\}$) variational IMEX-LDG first-order
  and multi-stage predictor/corrector schemes (Eqs. (3.1)–(3.5)) together with $\mathcal{Q}^0$
  elimination bridges; and
- high-order globally stiffly accurate cumulative readout
from Sections 3.2–3.4 of Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- **Schur elimination**: `blockSystem_iff_schurElimination`.
- **Explicit discrete stage-history vectors**: `discretePredictorRhsE`, `discretePredictorRhsB`,
  `discretePredictorFE`, `discretePredictorFB`, `discreteCorrectorRhsQ`.
- **Discrete $\mathcal{Q}^0$ stage equations and Picard iterations**:
  `IsDiscretePredictorStageQ0`, `isDiscretePredictorStageQ0_iff_blocks`,
  `IsDiscretePredictorPicardStepQ0`, `isDiscretePredictorPicardStepQ0_fixed_point_iff`,
  `existsUnique_nonneg_predictorPicardStepQ0`, `IsDiscreteCorrectorStageQ0`,
  `IsDiscreteCorrectorPicardStepQ0`, `isDiscreteCorrectorPicardStepQ0_fixed_point_iff`,
  `existsUnique_correctorPicardEStepQ0`.
- **First-order $\mathcal{Q}^0$ scheme and high-order GSA readout**:
  `IsDiscreteFirstOrderPredictorQ0`, `isDiscreteFirstOrderPredictorQ0_iff_stage`,
  `IsDiscreteFirstOrderCorrectorQ0`, `isDiscreteFirstOrderCorrectorQ0_iff_stage`,
  `IsDiscreteHighOrderCorrectorQ0`, `isDiscreteHighOrderCorrectorQ0_of_isGloballyStifflyAccurate`.
- **General $\mathcal{Q}^{\mathbf{k}}$ variational IMEX-LDG scheme and $\mathcal{Q}^0$ bridges**:
  `vecL2InnerQk`, `l2InnerQkWeighted`, `l2InnerQkWeightedDiffPow4`, `l2FourthRootPairingQk`,
  `variationalPredictorRhsEQk`, `variationalPredictorRhsBQk`, `variationalCorrectorRhsQQk`,
  `IsVariationalPredictorStageQk`, `IsVariationalCorrectorStageQk`,
  `IsVariationalFirstOrderPredictorQk`, `isVariationalFirstOrderPredictorQk_iff_stage`,
  `IsVariationalFirstOrderCorrectorQk`, `isVariationalFirstOrderCorrectorQk_iff_stage`,
  `IsVariationalHighOrderCorrectorQk`,
  `isVariationalHighOrderCorrectorQk_of_isGloballyStifflyAccurate`,
  `periodic2DQkOpG`, `periodic2DQkOpH`, `periodic2DQkOpE`, `neumann2DQkOpG`, `neumann2DQkOpH`,
  `neumann2DQkOpE`, `isDiscretePredictorStageQ0_of_variationalPeriodic2D`,
  `isDiscreteCorrectorStageQ0_of_variationalPeriodic2D`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Eqs. (3.1)–(3.2) (lines 459–501):
    `IsDiscreteFirstOrderPredictorQ0`, `isDiscreteFirstOrderPredictorQ0_iff_stage`,
    `IsDiscreteFirstOrderCorrectorQ0`, `isDiscreteFirstOrderCorrectorQ0_iff_stage`,
    `IsVariationalFirstOrderPredictorQk`, `IsVariationalFirstOrderCorrectorQk`.
  - Eq. (3.3) (lines 545–556): `IsDiscreteHighOrderCorrectorQ0`,
    `isDiscreteHighOrderCorrectorQ0_of_isGloballyStifflyAccurate`,
    `IsVariationalHighOrderCorrectorQk`,
    `isVariationalHighOrderCorrectorQk_of_isGloballyStifflyAccurate`.
  - Eqs. (3.4), (3.5), (3.7), (3.8), and (3.9) (lines 560–670):
    `discretePredictorRhsE`, `discretePredictorRhsB`, `discretePredictorFE`,
    `discretePredictorFB`, `discreteCorrectorRhsQ`, `IsDiscretePredictorStageQ0`,
    `isDiscretePredictorStageQ0_iff_blocks`, `IsDiscreteCorrectorStageQ0`,
    `IsVariationalPredictorStageQk`, `IsVariationalCorrectorStageQk`.
  - Eqs. (3.10), (3.11), and (3.12a) (lines 671–711): `blockSystem_iff_schurElimination`,
    `IsDiscretePredictorPicardStepQ0`, `isDiscretePredictorPicardStepQ0_fixed_point_iff`,
    `existsUnique_nonneg_predictorPicardStepQ0`, `IsDiscreteCorrectorPicardStepQ0`,
    `isDiscreteCorrectorPicardStepQ0_fixed_point_iff`, `existsUnique_correctorPicardEStepQ0`.

## Formalization Notes

- Eq. (3.1b) and Eq. (3.4b) write $z^3(B - E)$ in the predictor `B`-equation instead of
  $4 z^3(E - B)$ from Eq. (2.1b), while Eq. (3.7b) writes $-a_{ii} Z_h$ on the left-hand side
  with $Z_h$ entries $z^3$. Both `cB = 4 z^3` and `cB = z^3` with the sign $(E - B)$ matching
  Eq. (3.7b) are supported via `cB`.
- In Eq. (3.5a) (`main.tex:577`), the implicit divergence term is written with $\tilde{\mathbf{p}}$
  rather than $\mathbf{p}^{(i)}$ from Eq. (3.5d) (whereas Eq. (3.2a) writes $\mathbf{p}$).
  `IsVariationalCorrectorStageQk` uses $\mathbf{p}^{(i)}$ matching Eq. (3.2a) and Eq. (3.5d).
-/

public section

namespace Papers.arxiv_2401_15941

open scoped BigOperators Matrix

/-! ### Gauss Elimination Schur Complement -/

section SchurElimination

private lemma fromBlocks_mulVec_sumElim {ι : Type*} [Fintype ι]
    (M₁ M₂ M₃ M₄ : Matrix ι ι ℝ) (x y : ι → ℝ) :
    Matrix.fromBlocks M₁ M₂ M₃ M₄ *ᵥ Sum.elim x y =
      Sum.elim (M₁ *ᵥ x + M₂ *ᵥ y) (M₃ *ᵥ x + M₄ *ᵥ y) := by
  ext z
  cases z with
  | inl i => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  | inr i => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Whenever `M₃` is invertible (`IsUnit M₃`), the $2 \times 2$ block linear system
`fromBlocks M₁ M₂ M₃ M₄ *ᵥ Sum.elim E B = Sum.elim FE FB` is equivalent to solving the reduced
`B`-system `(M₁ M₃⁻¹ M₄ - M₂) *ᵥ B = (M₁ M₃⁻¹) *ᵥ FB - FE` and recovering `M₃ *ᵥ E = FB - M₄ *ᵥ B`.
-/
theorem blockSystem_iff_schurElimination {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ M₃ M₄ : Matrix ι ι ℝ} (hM₃ : IsUnit M₃) (E B FE FB : ι → ℝ) :
    Matrix.fromBlocks M₁ M₂ M₃ M₄ *ᵥ Sum.elim E B = Sum.elim FE FB ↔
      (M₁ * M₃⁻¹ * M₄ - M₂) *ᵥ B = (M₁ * M₃⁻¹) *ᵥ FB - FE ∧ M₃ *ᵥ E = FB - M₄ *ᵥ B := by
  have hdet : IsUnit M₃.det := (Matrix.isUnit_iff_isUnit_det M₃).mp hM₃
  have hblk : Matrix.fromBlocks M₁ M₂ M₃ M₄ *ᵥ Sum.elim E B = Sum.elim FE FB ↔
      M₁ *ᵥ E + M₂ *ᵥ B = FE ∧ M₃ *ᵥ E + M₄ *ᵥ B = FB := by
    rw [fromBlocks_mulVec_sumElim]
    refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      funext fun i ↦ congrFun h (Sum.inr i)⟩, ?_⟩
    rintro ⟨h1, h2⟩
    ext (i | i)
    · exact congrFun h1 i
    · exact congrFun h2 i
  rw [hblk]
  constructor
  · rintro ⟨h1, h2⟩
    have hE3 : M₃ *ᵥ E = FB - M₄ *ᵥ B := eq_sub_of_add_eq h2
    have hE : E = M₃⁻¹ *ᵥ (FB - M₄ *ᵥ B) := by
      calc
        E = (M₃⁻¹ * M₃) *ᵥ E := by rw [Matrix.nonsing_inv_mul M₃ hdet, Matrix.one_mulVec]
        _ = M₃⁻¹ *ᵥ (M₃ *ᵥ E) := by rw [Matrix.mulVec_mulVec]
        _ = M₃⁻¹ *ᵥ (FB - M₄ *ᵥ B) := by rw [hE3]
    refine ⟨?_, hE3⟩
    rw [hE, Matrix.mulVec_sub, Matrix.mulVec_sub] at h1
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    ext i
    have hi := congrFun h1 i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  · rintro ⟨hB, hE3⟩
    have hE : E = M₃⁻¹ *ᵥ (FB - M₄ *ᵥ B) := by
      calc
        E = (M₃⁻¹ * M₃) *ᵥ E := by rw [Matrix.nonsing_inv_mul M₃ hdet, Matrix.one_mulVec]
        _ = M₃⁻¹ *ᵥ (M₃ *ᵥ E) := by rw [Matrix.mulVec_mulVec]
        _ = M₃⁻¹ *ᵥ (FB - M₄ *ᵥ B) := by rw [hE3]
    refine ⟨?_, add_eq_of_eq_sub hE3⟩
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at hB
    rw [hE, Matrix.mulVec_sub, Matrix.mulVec_sub]
    ext i
    have hi := congrFun hB i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith

end SchurElimination

/-! ### Explicit Discrete Stage-History Vectors -/

section StageHistoryVectors

/-- Explicit stage-history vector `RHS_E^{(i)}` for the discrete $\mathcal{Q}^0$ radiation energy
equation in the multi-stage IMEX-LDG predictor and corrector steps. -/
noncomputable def discretePredictorRhsE {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol α₀ : ℝ) (S : Matrix ι ι ℝ)
    (fluxVecG σStage EStage BStage : Fin s → ι → ℝ) (i : Fin s) : ι → ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i),
    (tab.explicit.matrix i j • (fluxVecG j - α₀ • (S *ᵥ EStage j)) +
      tab.implicit.matrix i j •
        (α₀ • (S *ᵥ EStage j) +
          absorptionMatrixQ0 vol (σStage j) *ᵥ (BStage j - EStage j)))

/-- Definitional unfolding of `discretePredictorRhsE`. -/
theorem discretePredictorRhsE_def {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol α₀ : ℝ) (S : Matrix ι ι ℝ)
    (fluxVecG σStage EStage BStage : Fin s → ι → ℝ) (i : Fin s) :
    discretePredictorRhsE tab vol α₀ S fluxVecG σStage EStage BStage i =
      ∑ j ∈ Finset.univ.filter (· < i),
        (tab.explicit.matrix i j • (fluxVecG j - α₀ • (S *ᵥ EStage j)) +
          tab.implicit.matrix i j •
            (α₀ • (S *ᵥ EStage j) +
              absorptionMatrixQ0 vol (σStage j) *ᵥ (BStage j - EStage j))) := by
  rfl

/-- Explicit stage-history vector `RHS_B^{(i)}` for the discrete $\mathcal{Q}^0$ fourth-power
material variable equation in the multi-stage IMEX-LDG predictor step. -/
noncomputable def discretePredictorRhsB {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol β₀ : ℝ) (S : Matrix ι ι ℝ)
    (fluxVecH : Fin s → ι → ℝ) (cB : ι → ℝ) (EStage BStage : Fin s → ι → ℝ)
    (i : Fin s) : ι → ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i),
    (tab.explicit.matrix i j • (fluxVecH j - β₀ • (S *ᵥ BStage j)) +
      tab.implicit.matrix i j •
        (β₀ • (S *ᵥ BStage j) +
          Matrix.diagonal (fun c ↦ vol * cB c) *ᵥ (EStage j - BStage j)))

/-- Definitional unfolding of `discretePredictorRhsB`. -/
theorem discretePredictorRhsB_def {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol β₀ : ℝ) (S : Matrix ι ι ℝ)
    (fluxVecH : Fin s → ι → ℝ) (cB : ι → ℝ) (EStage BStage : Fin s → ι → ℝ)
    (i : Fin s) :
    discretePredictorRhsB tab vol β₀ S fluxVecH cB EStage BStage i =
      ∑ j ∈ Finset.univ.filter (· < i),
        (tab.explicit.matrix i j • (fluxVecH j - β₀ • (S *ᵥ BStage j)) +
          tab.implicit.matrix i j •
            (β₀ • (S *ᵥ BStage j) +
              Matrix.diagonal (fun c ↦ vol * cB c) *ᵥ (EStage j - BStage j))) := by
  rfl

/-- Assembled right-hand side vector `F_E^{(i)} = (1 / Δt) M_h E^n + RHS_E^{(i)}` for the
discrete $\mathcal{Q}^0$ radiation energy stage equation. -/
noncomputable def discretePredictorFE {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol dt α₀ : ℝ) (S : Matrix ι ι ℝ) (En : ι → ℝ)
    (fluxVecG σStage EStage BStage : Fin s → ι → ℝ) (i : Fin s) : ι → ℝ :=
  (1 / dt) • (massMatrixQ0 ι vol *ᵥ En) +
    discretePredictorRhsE tab vol α₀ S fluxVecG σStage EStage BStage i

/-- Definitional unfolding of `discretePredictorFE`. -/
theorem discretePredictorFE_def {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol dt α₀ : ℝ) (S : Matrix ι ι ℝ) (En : ι → ℝ)
    (fluxVecG σStage EStage BStage : Fin s → ι → ℝ) (i : Fin s) :
    discretePredictorFE tab vol dt α₀ S En fluxVecG σStage EStage BStage i =
      (1 / dt) • (massMatrixQ0 ι vol *ᵥ En) +
        discretePredictorRhsE tab vol α₀ S fluxVecG σStage EStage BStage i := by
  rfl

/-- Assembled right-hand side vector `F_B^{(i)} = (1 / Δt) M_h B^n + RHS_B^{(i)}` for the
discrete $\mathcal{Q}^0$ predictor `B` stage equation. -/
noncomputable def discretePredictorFB {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol dt β₀ : ℝ) (S : Matrix ι ι ℝ) (Bn : ι → ℝ)
    (fluxVecH : Fin s → ι → ℝ) (cB : ι → ℝ) (EStage BStage : Fin s → ι → ℝ)
    (i : Fin s) : ι → ℝ :=
  (1 / dt) • (massMatrixQ0 ι vol *ᵥ Bn) +
    discretePredictorRhsB tab vol β₀ S fluxVecH cB EStage BStage i

/-- Definitional unfolding of `discretePredictorFB`. -/
theorem discretePredictorFB_def {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol dt β₀ : ℝ) (S : Matrix ι ι ℝ) (Bn : ι → ℝ)
    (fluxVecH : Fin s → ι → ℝ) (cB : ι → ℝ) (EStage BStage : Fin s → ι → ℝ)
    (i : Fin s) :
    discretePredictorFB tab vol dt β₀ S Bn fluxVecH cB EStage BStage i =
      (1 / dt) • (massMatrixQ0 ι vol *ᵥ Bn) +
        discretePredictorRhsB tab vol β₀ S fluxVecH cB EStage BStage i := by
  rfl

/-- Explicit stage-history right-hand side vector `RHS_Q^{(i)}` for the discrete $\mathcal{Q}^0$
total-energy equation in the multi-stage IMEX-LDG corrector step. -/
noncomputable def discreteCorrectorRhsQ {ι : Type*} [Fintype ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (fluxVec QStage : Fin s → ι → ℝ) (i : Fin s) : ι → ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i),
    (tab.explicit.matrix i j • (fluxVec j - γ₀ • (S *ᵥ QStage j)) +
      tab.implicit.matrix i j • (γ₀ • (S *ᵥ QStage j)))

/-- Definitional unfolding of `discreteCorrectorRhsQ`. -/
theorem discreteCorrectorRhsQ_def {ι : Type*} [Fintype ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (fluxVec QStage : Fin s → ι → ℝ) (i : Fin s) :
    discreteCorrectorRhsQ tab γ₀ S fluxVec QStage i =
      ∑ j ∈ Finset.univ.filter (· < i),
        (tab.explicit.matrix i j • (fluxVec j - γ₀ • (S *ᵥ QStage j)) +
          tab.implicit.matrix i j • (γ₀ • (S *ᵥ QStage j))) := by
  rfl

end StageHistoryVectors

/-! ### Discrete Predictor and Corrector Stage Equations and Picard Iterations -/

section StageAndPicardSystems

/-- Fully-discrete $\mathcal{Q}^0$ predictor stage algebraic system solving for `(Etilde, Btilde)`
together with `T̃_c = (B̃_c)^{1/4}`. -/
def IsDiscretePredictorStageQ0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ) (z cB FE FB Etilde Btilde Ttilde : ι → ℝ) : Prop :=
  predictorMatrixQ0OfTemp vol dt aii α₀ β₀ S z Ttilde cB *ᵥ Sum.elim Etilde Btilde =
      Sum.elim FE FB ∧
    ∀ c, Ttilde c = Btilde c ^ ((1 : ℝ) / 4)

/-- Definitional unfolding of `IsDiscretePredictorStageQ0`. -/
theorem isDiscretePredictorStageQ0_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ) (z cB FE FB Etilde Btilde Ttilde : ι → ℝ) :
    IsDiscretePredictorStageQ0 vol dt aii α₀ β₀ S z cB FE FB Etilde Btilde Ttilde ↔
      (predictorMatrixQ0OfTemp vol dt aii α₀ β₀ S z Ttilde cB *ᵥ Sum.elim Etilde Btilde =
          Sum.elim FE FB ∧
        ∀ c, Ttilde c = Btilde c ^ ((1 : ℝ) / 4)) := by
  rfl

/-- Componentwise block-row equivalence for `IsDiscretePredictorStageQ0` in terms of
`predictorBlock11..22`. -/
theorem isDiscretePredictorStageQ0_iff_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ) (z cB FE FB Etilde Btilde Ttilde : ι → ℝ) :
    IsDiscretePredictorStageQ0 vol dt aii α₀ β₀ S z cB FE FB Etilde Btilde Ttilde ↔
      (predictorBlock11 vol dt aii α₀ S (fun c ↦ absorptionCrossSection (z c) (Ttilde c)) *ᵥ
          Etilde +
        predictorBlock12 vol aii (fun c ↦ absorptionCrossSection (z c) (Ttilde c)) *ᵥ
          Btilde = FE ∧
      predictorBlock21 vol aii cB *ᵥ Etilde +
        predictorBlock22 vol dt aii β₀ S cB *ᵥ Btilde = FB ∧
      ∀ c, Ttilde c = Btilde c ^ ((1 : ℝ) / 4)) := by
  rw [isDiscretePredictorStageQ0_iff, predictorMatrixQ0OfTemp_def, predictorMatrixQ0_def,
    fromBlocks_mulVec_sumElim]
  constructor
  · rintro ⟨h, hT⟩
    exact ⟨funext fun c ↦ congrFun h (Sum.inl c), funext fun c ↦ congrFun h (Sum.inr c), hT⟩
  · rintro ⟨h1, h2, hT⟩
    refine ⟨?_, hT⟩
    ext (c | c)
    · exact congrFun h1 c
    · exact congrFun h2 c

/-- Fully-discrete $\mathcal{Q}^0$ predictor Picard iteration step updating
`(E^{i,l+1}, B^{i,l+1})` from the frozen cross-section at `T^{i,l} = (B^{i,l})^{1/4}`. -/
def IsDiscretePredictorPicardStepQ0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ)
    (z cB FE FB Bl Enext Bnext : ι → ℝ) : Prop :=
  predictorMatrixQ0OfTemp vol dt aii α₀ β₀ S z (fun c ↦ Bl c ^ ((1 : ℝ) / 4)) cB *ᵥ
      Sum.elim Enext Bnext =
    Sum.elim FE FB

/-- Definitional unfolding of `IsDiscretePredictorPicardStepQ0`. -/
theorem isDiscretePredictorPicardStepQ0_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ)
    (z cB FE FB Bl Enext Bnext : ι → ℝ) :
    IsDiscretePredictorPicardStepQ0 vol dt aii α₀ β₀ S z cB FE FB Bl Enext Bnext ↔
      predictorMatrixQ0OfTemp vol dt aii α₀ β₀ S z (fun c ↦ Bl c ^ ((1 : ℝ) / 4)) cB *ᵥ
          Sum.elim Enext Bnext =
        Sum.elim FE FB := by
  rfl

/-- Fixed-point equivalence for the discrete $\mathcal{Q}^0$ predictor Picard iteration. -/
theorem isDiscretePredictorPicardStepQ0_fixed_point_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {z cB FE FB E B : ι → ℝ} :
    IsDiscretePredictorPicardStepQ0 vol dt aii α₀ β₀ S z cB FE FB B E B ↔
      IsDiscretePredictorStageQ0 vol dt aii α₀ β₀ S z cB FE FB E B
        (fun c ↦ B c ^ ((1 : ℝ) / 4)) := by
  rw [isDiscretePredictorPicardStepQ0_iff, isDiscretePredictorStageQ0_iff]
  exact ⟨fun h ↦ ⟨h, fun _ ↦ rfl⟩, fun h ↦ h.1⟩

/-- Existence, uniqueness, and nonnegativity preservation for a single step of the discrete
$\mathcal{Q}^0$ predictor Picard iteration when `Bl > 0` and `FE, FB ≥ 0`. -/
theorem existsUnique_nonneg_predictorPicardStepQ0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {z cB FE FB Bl : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKZ : (-S).IsZMatrix) (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hz : ∀ c, 0 ≤ z c) (hBl : ∀ c, 0 < Bl c) (hcB : ∀ c, 0 ≤ cB c)
    (hFE : ∀ c, 0 ≤ FE c) (hFB : ∀ c, 0 ≤ FB c) :
    ∃! U : ι ⊕ ι → ℝ,
      IsDiscretePredictorPicardStepQ0 vol dt aii α₀ β₀ S z cB FE FB Bl
        (fun c ↦ U (Sum.inl c)) (fun c ↦ U (Sum.inr c)) ∧
      ∀ k, 0 ≤ U k := by
  have hT : ∀ c, 0 < Bl c ^ ((1 : ℝ) / 4) := fun c ↦ Real.rpow_pos_of_pos (hBl c) _
  have hmono := (predictorMatrixQ0OfTemp_isNonsingularMMatrix hvol hdt haii hα₀ hβ₀
    hKZ hKdiag hKdom hz hT hcB).2
  obtain ⟨U, hU, huniq⟩ := hmono.existsUnique_mulVec_eq (Sum.elim FE FB)
  have hF : ∀ k, 0 ≤ Sum.elim FE FB k := fun k ↦ by cases k <;> simp [hFE, hFB]
  have hUnn : ∀ k, 0 ≤ U k := hmono.nonneg_of_mulVec_eq hU hF
  have helim : Sum.elim (fun c ↦ U (Sum.inl c)) (fun c ↦ U (Sum.inr c)) = U := by
    ext k; cases k <;> rfl
  refine ⟨U, ⟨?_, hUnn⟩, ?_⟩
  · rw [isDiscretePredictorPicardStepQ0_iff, helim]
    exact hU
  · rintro V ⟨hV, _⟩
    rw [isDiscretePredictorPicardStepQ0_iff] at hV
    have hV' : Sum.elim (fun c ↦ V (Sum.inl c)) (fun c ↦ V (Sum.inr c)) = V := by
      ext k; cases k <;> rfl
    rw [hV'] at hV
    exact huniq V hV

/-- Fully-discrete $\mathcal{Q}^0$ corrector stage equations solving linearly for `Q^{(i)}` and
nonlinearly for `(E^{(i)}, T^{(i)})` with `B^{(i)} = (T^{(i)})^4`. -/
def IsDiscreteCorrectorStageQ0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (σPred FE Qn rhsQ E Q T : ι → ℝ) : Prop :=
  correctorEMatrixQ0 vol dt aii α₀ S σPred *ᵥ E +
      predictorBlock12 vol aii σPred *ᵥ (fun c ↦ (T c) ^ 4) = FE ∧
    correctorQMatrixQ0 vol dt aii γ₀ S *ᵥ Q =
      (1 / dt) • (massMatrixQ0 ι vol *ᵥ Qn) + rhsQ ∧
    ∀ c, T c = Q c - E c

/-- Definitional unfolding of `IsDiscreteCorrectorStageQ0`. -/
theorem isDiscreteCorrectorStageQ0_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (σPred FE Qn rhsQ E Q T : ι → ℝ) :
    IsDiscreteCorrectorStageQ0 vol dt aii α₀ γ₀ S σPred FE Qn rhsQ E Q T ↔
      (correctorEMatrixQ0 vol dt aii α₀ S σPred *ᵥ E +
          predictorBlock12 vol aii σPred *ᵥ (fun c ↦ (T c) ^ 4) = FE ∧
        correctorQMatrixQ0 vol dt aii γ₀ S *ᵥ Q =
          (1 / dt) • (massMatrixQ0 ι vol *ᵥ Qn) + rhsQ ∧
        ∀ c, T c = Q c - E c) := by
  rfl

/-- Fully-discrete $\mathcal{Q}^0$ corrector Picard iteration step updating `E^{i,l+1}` linearly
from `B^{i,l}` and setting `B^{i,l+1} = (Q^{(i)} - E^{i,l+1})^4`. -/
def IsDiscreteCorrectorPicardStepQ0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ : ℝ) (S : Matrix ι ι ℝ)
    (σPred FE QStage Bl Enext Bnext : ι → ℝ) : Prop :=
  correctorEMatrixQ0 vol dt aii α₀ S σPred *ᵥ Enext =
      -(predictorBlock12 vol aii σPred *ᵥ Bl) + FE ∧
    ∀ c, Bnext c = (QStage c - Enext c) ^ 4

/-- Definitional unfolding of `IsDiscreteCorrectorPicardStepQ0`. -/
theorem isDiscreteCorrectorPicardStepQ0_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ : ℝ) (S : Matrix ι ι ℝ)
    (σPred FE QStage Bl Enext Bnext : ι → ℝ) :
    IsDiscreteCorrectorPicardStepQ0 vol dt aii α₀ S σPred FE QStage Bl Enext Bnext ↔
      (correctorEMatrixQ0 vol dt aii α₀ S σPred *ᵥ Enext =
          -(predictorBlock12 vol aii σPred *ᵥ Bl) + FE ∧
        ∀ c, Bnext c = (QStage c - Enext c) ^ 4) := by
  rfl

/-- Fixed-point equivalence for the discrete $\mathcal{Q}^0$ corrector Picard iteration. -/
theorem isDiscreteCorrectorPicardStepQ0_fixed_point_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ γ₀ : ℝ} {S : Matrix ι ι ℝ}
    {σPred FE Qn rhsQ E Q : ι → ℝ}
    (hQ : correctorQMatrixQ0 vol dt aii γ₀ S *ᵥ Q =
      (1 / dt) • (massMatrixQ0 ι vol *ᵥ Qn) + rhsQ) :
    IsDiscreteCorrectorPicardStepQ0 vol dt aii α₀ S σPred FE Q (fun c ↦ (Q c - E c) ^ 4)
        E (fun c ↦ (Q c - E c) ^ 4) ↔
      IsDiscreteCorrectorStageQ0 vol dt aii α₀ γ₀ S σPred FE Qn rhsQ E Q (fun c ↦ Q c - E c) := by
  rw [isDiscreteCorrectorPicardStepQ0_iff, isDiscreteCorrectorStageQ0_iff]
  constructor
  · rintro ⟨hE, _⟩
    refine ⟨?_, hQ, fun _ ↦ rfl⟩
    ext c
    have hc := congrFun hE c
    simp only [Pi.add_apply, Pi.neg_apply] at hc ⊢
    linarith
  · rintro ⟨hE, _, _⟩
    refine ⟨?_, fun _ ↦ rfl⟩
    ext c
    have hc := congrFun hE c
    simp only [Pi.add_apply, Pi.neg_apply] at hc ⊢
    linarith

/-- Existence, uniqueness, and nonnegativity preservation for the linear radiation-energy solve in
a single step of the discrete $\mathcal{Q}^0$ corrector Picard iteration: for any `Bl, FE : ι → ℝ`
there exists a unique solution `Enext`, and if `0 ≤ Bl` and `0 ≤ FE` then `0 ≤ Enext`. -/
theorem existsUnique_correctorPicardEStepQ0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ : ℝ} {S : Matrix ι ι ℝ} {σPred : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀)
    (hKZ : (-S).IsZMatrix) (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hσ : ∀ c, 0 ≤ σPred c) (Bl FE : ι → ℝ) :
    (∃! Enext : ι → ℝ,
      correctorEMatrixQ0 vol dt aii α₀ S σPred *ᵥ Enext =
        -(predictorBlock12 vol aii σPred *ᵥ Bl) + FE) ∧
    (∀ Enext : ι → ℝ,
      correctorEMatrixQ0 vol dt aii α₀ S σPred *ᵥ Enext =
        -(predictorBlock12 vol aii σPred *ᵥ Bl) + FE →
      (∀ c, 0 ≤ Bl c) → (∀ c, 0 ≤ FE c) → ∀ c, 0 ≤ Enext c) := by
  have hmono := (correctorEMatrixQ0_isNonsingularMMatrix hvol hdt haii hα₀
    hKZ hKdiag hKdom hσ).2
  refine ⟨hmono.existsUnique_mulVec_eq (-(predictorBlock12 vol aii σPred *ᵥ Bl) + FE),
    fun Enext hE hBl hFE ↦ hmono.nonneg_of_mulVec_eq hE fun c ↦ ?_⟩
  rw [Pi.add_apply, Pi.neg_apply, predictorBlock12_def, absorptionMatrixQ0_def,
    Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, neg_mul, neg_neg]
  exact add_nonneg (mul_nonneg haii (mul_nonneg (mul_nonneg hvol.le (hσ c)) (hBl c))) (hFE c)

end StageAndPicardSystems

/-! ### First-Order IMEX-LDG Scheme and High-Order Globally Stiffly Accurate Readout -/

section FirstOrderAndHighOrderReadout

private lemma predictorStage_rearranged_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ)
    (σ cB En Bn rhsE rhsB Etilde Btilde : ι → ℝ) :
    (predictorBlock11 vol dt aii α₀ S σ *ᵥ Etilde + predictorBlock12 vol aii σ *ᵥ Btilde =
        (1 / dt) • (massMatrixQ0 ι vol *ᵥ En) + rhsE ∧
      predictorBlock21 vol aii cB *ᵥ Etilde + predictorBlock22 vol dt aii β₀ S cB *ᵥ Btilde =
        (1 / dt) • (massMatrixQ0 ι vol *ᵥ Bn) + rhsB) ↔
      ((1 / dt) • (massMatrixQ0 ι vol *ᵥ (Etilde - En)) =
          rhsE + aii • (α₀ • (S *ᵥ Etilde) + absorptionMatrixQ0 vol σ *ᵥ (Btilde - Etilde)) ∧
        (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Btilde - Bn)) =
          rhsB + aii • (β₀ • (S *ᵥ Btilde) +
            Matrix.diagonal (fun c ↦ vol * cB c) *ᵥ (Etilde - Btilde))) := by
  rw [predictorBlock11_def, predictorBlock12_def, predictorBlock21_def, predictorBlock22_def]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec,
    Matrix.mulVec_sub, smul_sub, smul_add, smul_smul, neg_smul, funext_iff,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun c ↦ by linarith [h1 c], fun c ↦ by linarith [h2 c]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun c ↦ by linarith [h1 c], fun c ↦ by linarith [h2 c]⟩⟩

private lemma correctorStage_rearranged_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt aii α₀ γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (σPred En Qn rhsE rhsQ E Q : ι → ℝ) :
    (correctorEMatrixQ0 vol dt aii α₀ S σPred *ᵥ E +
        predictorBlock12 vol aii σPred *ᵥ (fun c ↦ (Q c - E c) ^ 4) =
          (1 / dt) • (massMatrixQ0 ι vol *ᵥ En) + rhsE ∧
      correctorQMatrixQ0 vol dt aii γ₀ S *ᵥ Q =
        (1 / dt) • (massMatrixQ0 ι vol *ᵥ Qn) + rhsQ) ↔
      ((1 / dt) • (massMatrixQ0 ι vol *ᵥ (E - En)) =
          rhsE + aii • (α₀ • (S *ᵥ E) +
            absorptionMatrixQ0 vol σPred *ᵥ ((fun c ↦ (Q c - E c) ^ 4) - E)) ∧
        (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Q - Qn)) =
          rhsQ + aii • (γ₀ • (S *ᵥ Q))) := by
  rw [correctorEMatrixQ0_def, predictorBlock11_def, predictorBlock12_def, correctorQMatrixQ0_def]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec,
    Matrix.mulVec_sub, smul_sub, smul_add, smul_smul, neg_smul, funext_iff,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun c ↦ by linarith [h1 c], fun c ↦ by linarith [h2 c]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun c ↦ by linarith [h1 c], fun c ↦ by linarith [h2 c]⟩⟩

private lemma fin2_filter_lt_one :
    Finset.univ.filter (· < (1 : Fin 2)) = {(0 : Fin 2)} := by
  ext j
  fin_cases j <;> simp

/-- Fully-discrete first-order $\mathcal{Q}^0$ IMEX-LDG predictor step after auxiliary LDG
gradient elimination (`S_h *ᵥ u`). -/
def IsDiscreteFirstOrderPredictorQ0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt α₀ β₀ : ℝ) (S : Matrix ι ι ℝ)
    (z cB fluxVecG fluxVecH En Bn Etilde Btilde Ttilde : ι → ℝ) : Prop :=
  (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Etilde - En)) =
      fluxVecG - α₀ • (S *ᵥ En) + α₀ • (S *ᵥ Etilde) +
        absorptionMatrixQ0 vol (fun c ↦ absorptionCrossSection (z c) (Ttilde c)) *ᵥ
          (Btilde - Etilde) ∧
    (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Btilde - Bn)) =
      fluxVecH - β₀ • (S *ᵥ Bn) + β₀ • (S *ᵥ Btilde) +
        Matrix.diagonal (fun c ↦ vol * cB c) *ᵥ (Etilde - Btilde) ∧
    ∀ c, Ttilde c = Btilde c ^ ((1 : ℝ) / 4)

/-- Definitional unfolding of `IsDiscreteFirstOrderPredictorQ0`. -/
theorem isDiscreteFirstOrderPredictorQ0_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt α₀ β₀ : ℝ) (S : Matrix ι ι ℝ)
    (z cB fluxVecG fluxVecH En Bn Etilde Btilde Ttilde : ι → ℝ) :
    IsDiscreteFirstOrderPredictorQ0 vol dt α₀ β₀ S z cB fluxVecG fluxVecH
        En Bn Etilde Btilde Ttilde ↔
      ((1 / dt) • (massMatrixQ0 ι vol *ᵥ (Etilde - En)) =
          fluxVecG - α₀ • (S *ᵥ En) + α₀ • (S *ᵥ Etilde) +
            absorptionMatrixQ0 vol (fun c ↦ absorptionCrossSection (z c) (Ttilde c)) *ᵥ
              (Btilde - Etilde) ∧
        (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Btilde - Bn)) =
          fluxVecH - β₀ • (S *ᵥ Bn) + β₀ • (S *ᵥ Btilde) +
            Matrix.diagonal (fun c ↦ vol * cB c) *ᵥ (Etilde - Btilde) ∧
        ∀ c, Ttilde c = Btilde c ^ ((1 : ℝ) / 4)) := by
  rfl

/-- Equivalence between the first-order $\mathcal{Q}^0$ IMEX-LDG predictor step
`IsDiscreteFirstOrderPredictorQ0` and stage `1` of `imexOrder1Tableau` in
`IsDiscretePredictorStageQ0`. -/
theorem isDiscreteFirstOrderPredictorQ0_iff_stage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt α₀ β₀ : ℝ) (S : Matrix ι ι ℝ)
    (z cB fluxVecG fluxVecH En Bn Etilde Btilde Ttilde : ι → ℝ) :
    IsDiscreteFirstOrderPredictorQ0 vol dt α₀ β₀ S z cB fluxVecG fluxVecH
        En Bn Etilde Btilde Ttilde ↔
      IsDiscretePredictorStageQ0 vol dt (imexOrder1Tableau.implicit.matrix 1 1) α₀ β₀ S z cB
        (discretePredictorFE imexOrder1Tableau vol dt α₀ S En (fun _ ↦ fluxVecG)
          (fun _ c ↦ absorptionCrossSection (z c) (Ttilde c)) (fun _ ↦ En) (fun _ ↦ Bn) 1)
        (discretePredictorFB imexOrder1Tableau vol dt β₀ S Bn (fun _ ↦ fluxVecH) cB
          (fun _ ↦ En) (fun _ ↦ Bn) 1)
        Etilde Btilde Ttilde := by
  have hrhsE : discretePredictorRhsE imexOrder1Tableau vol α₀ S (fun _ ↦ fluxVecG)
      (fun _ c ↦ absorptionCrossSection (z c) (Ttilde c)) (fun _ ↦ En) (fun _ ↦ Bn) 1 =
      fluxVecG - α₀ • (S *ᵥ En) := by
    rw [discretePredictorRhsE_def, fin2_filter_lt_one, Finset.sum_singleton, imexOrder1Tableau_def,
      ars111Tableau_explicit_matrix_one_zero, ars111Tableau_implicit_matrix_one_zero,
      one_smul, zero_smul, add_zero]
  have hrhsB : discretePredictorRhsB imexOrder1Tableau vol β₀ S (fun _ ↦ fluxVecH) cB
      (fun _ ↦ En) (fun _ ↦ Bn) 1 = fluxVecH - β₀ • (S *ᵥ Bn) := by
    rw [discretePredictorRhsB_def, fin2_filter_lt_one, Finset.sum_singleton, imexOrder1Tableau_def,
      ars111Tableau_explicit_matrix_one_zero, ars111Tableau_implicit_matrix_one_zero,
      one_smul, zero_smul, add_zero]
  have haii : imexOrder1Tableau.implicit.matrix 1 1 = 1 := by
    rw [imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_one]
  rw [isDiscretePredictorStageQ0_iff_blocks, discretePredictorFE_def, discretePredictorFB_def,
    hrhsE, hrhsB, haii, ← and_assoc, predictorStage_rearranged_iff, one_smul, one_smul,
    ← add_assoc, ← add_assoc, and_assoc, isDiscreteFirstOrderPredictorQ0_iff]

/-- Fully-discrete first-order $\mathcal{Q}^0$ IMEX-LDG corrector step after auxiliary LDG
gradient elimination (`S_h *ᵥ u`). -/
def IsDiscreteFirstOrderCorrectorQ0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt α₀ γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (σPred fluxVecG fluxVecQ En Qn Enext Qnext Tnext : ι → ℝ) : Prop :=
  (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Enext - En)) =
      fluxVecG - α₀ • (S *ᵥ En) + α₀ • (S *ᵥ Enext) +
        absorptionMatrixQ0 vol σPred *ᵥ ((fun c ↦ (Tnext c) ^ 4) - Enext) ∧
    (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Qnext - Qn)) =
      fluxVecQ - γ₀ • (S *ᵥ Qn) + γ₀ • (S *ᵥ Qnext) ∧
    ∀ c, Tnext c = Qnext c - Enext c

/-- Definitional unfolding of `IsDiscreteFirstOrderCorrectorQ0`. -/
theorem isDiscreteFirstOrderCorrectorQ0_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt α₀ γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (σPred fluxVecG fluxVecQ En Qn Enext Qnext Tnext : ι → ℝ) :
    IsDiscreteFirstOrderCorrectorQ0 vol dt α₀ γ₀ S σPred fluxVecG fluxVecQ
        En Qn Enext Qnext Tnext ↔
      ((1 / dt) • (massMatrixQ0 ι vol *ᵥ (Enext - En)) =
          fluxVecG - α₀ • (S *ᵥ En) + α₀ • (S *ᵥ Enext) +
            absorptionMatrixQ0 vol σPred *ᵥ ((fun c ↦ (Tnext c) ^ 4) - Enext) ∧
        (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Qnext - Qn)) =
          fluxVecQ - γ₀ • (S *ᵥ Qn) + γ₀ • (S *ᵥ Qnext) ∧
        ∀ c, Tnext c = Qnext c - Enext c) := by
  rfl

/-- Equivalence between the first-order $\mathcal{Q}^0$ IMEX-LDG corrector step
`IsDiscreteFirstOrderCorrectorQ0` and stage `1` of `imexOrder1Tableau` in
`IsDiscreteCorrectorStageQ0`. -/
theorem isDiscreteFirstOrderCorrectorQ0_iff_stage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol dt α₀ γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (σPred fluxVecG fluxVecQ En Qn Enext Qnext Tnext : ι → ℝ) :
    IsDiscreteFirstOrderCorrectorQ0 vol dt α₀ γ₀ S σPred fluxVecG fluxVecQ
        En Qn Enext Qnext Tnext ↔
      IsDiscreteCorrectorStageQ0 vol dt (imexOrder1Tableau.implicit.matrix 1 1) α₀ γ₀ S σPred
        (discretePredictorFE imexOrder1Tableau vol dt α₀ S En (fun _ ↦ fluxVecG)
          (fun _ ↦ σPred) (fun _ ↦ En) (fun _ c ↦ (Tnext c) ^ 4) 1)
        Qn
        (discreteCorrectorRhsQ imexOrder1Tableau γ₀ S (fun _ ↦ fluxVecQ) (fun _ ↦ Qn) 1)
        Enext Qnext Tnext := by
  have hrhsE : discretePredictorRhsE imexOrder1Tableau vol α₀ S (fun _ ↦ fluxVecG)
      (fun _ ↦ σPred) (fun _ ↦ En) (fun _ c ↦ (Tnext c) ^ 4) 1 =
      fluxVecG - α₀ • (S *ᵥ En) := by
    rw [discretePredictorRhsE_def, fin2_filter_lt_one, Finset.sum_singleton, imexOrder1Tableau_def,
      ars111Tableau_explicit_matrix_one_zero, ars111Tableau_implicit_matrix_one_zero,
      one_smul, zero_smul, add_zero]
  have hrhsQ : discreteCorrectorRhsQ imexOrder1Tableau γ₀ S (fun _ ↦ fluxVecQ) (fun _ ↦ Qn) 1 =
      fluxVecQ - γ₀ • (S *ᵥ Qn) := by
    rw [discreteCorrectorRhsQ_def, fin2_filter_lt_one, Finset.sum_singleton, imexOrder1Tableau_def,
      ars111Tableau_explicit_matrix_one_zero, ars111Tableau_implicit_matrix_one_zero,
      one_smul, zero_smul, add_zero]
  have haii : imexOrder1Tableau.implicit.matrix 1 1 = 1 := by
    rw [imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_one]
  rw [isDiscreteCorrectorStageQ0_iff, discretePredictorFE_def, hrhsE, hrhsQ, haii,
    isDiscreteFirstOrderCorrectorQ0_iff]
  constructor
  · rintro ⟨hE, hQ, hT⟩
    have hT4 : (fun c ↦ (Tnext c) ^ 4) = (fun c ↦ (Qnext c - Enext c) ^ 4) :=
      funext fun c ↦ by rw [hT c]
    rw [hT4] at hE ⊢
    have h := (correctorStage_rearranged_iff vol dt 1 α₀ γ₀ S σPred En Qn
      (fluxVecG - α₀ • (S *ᵥ En)) (fluxVecQ - γ₀ • (S *ᵥ Qn)) Enext Qnext).mpr
      ⟨by simpa [one_smul, add_assoc] using hE, by simpa [one_smul] using hQ⟩
    exact ⟨h.1, h.2, hT⟩
  · rintro ⟨hE, hQ, hT⟩
    have hT4 : (fun c ↦ (Tnext c) ^ 4) = (fun c ↦ (Qnext c - Enext c) ^ 4) :=
      funext fun c ↦ by rw [hT c]
    rw [hT4] at hE ⊢
    have h := (correctorStage_rearranged_iff vol dt 1 α₀ γ₀ S σPred En Qn
      (fluxVecG - α₀ • (S *ᵥ En)) (fluxVecQ - γ₀ • (S *ᵥ Qn)) Enext Qnext).mp ⟨hE, hQ⟩
    exact ⟨by simpa [one_smul, add_assoc] using h.1, by simpa [one_smul] using h.2, hT⟩

/-- High-order cumulative multi-stage $\mathcal{Q}^0$ IMEX-LDG corrector update for
`(Enext, Qnext, Tnext)` across all `s` stages. -/
def IsDiscreteHighOrderCorrectorQ0 {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol dt α₀ γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (fluxVecG fluxVecQ σStage EStage QStage TStage : Fin s → ι → ℝ)
    (En Qn Enext Qnext Tnext : ι → ℝ) : Prop :=
  (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Enext - En)) =
      ∑ j : Fin s, (tab.explicit.weights j • (fluxVecG j - α₀ • (S *ᵥ EStage j)) +
        tab.implicit.weights j •
          (α₀ • (S *ᵥ EStage j) +
            absorptionMatrixQ0 vol (σStage j) *ᵥ
              ((fun c ↦ (TStage j c) ^ 4) - EStage j))) ∧
    (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Qnext - Qn)) =
      ∑ j : Fin s, (tab.explicit.weights j • (fluxVecQ j - γ₀ • (S *ᵥ QStage j)) +
        tab.implicit.weights j • (γ₀ • (S *ᵥ QStage j))) ∧
    ∀ c, Tnext c = Qnext c - Enext c

/-- Definitional unfolding of `IsDiscreteHighOrderCorrectorQ0`. -/
theorem isDiscreteHighOrderCorrectorQ0_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (vol dt α₀ γ₀ : ℝ) (S : Matrix ι ι ℝ)
    (fluxVecG fluxVecQ σStage EStage QStage TStage : Fin s → ι → ℝ)
    (En Qn Enext Qnext Tnext : ι → ℝ) :
    IsDiscreteHighOrderCorrectorQ0 tab vol dt α₀ γ₀ S fluxVecG fluxVecQ σStage
        EStage QStage TStage En Qn Enext Qnext Tnext ↔
      ((1 / dt) • (massMatrixQ0 ι vol *ᵥ (Enext - En)) =
          ∑ j : Fin s, (tab.explicit.weights j • (fluxVecG j - α₀ • (S *ᵥ EStage j)) +
            tab.implicit.weights j •
              (α₀ • (S *ᵥ EStage j) +
                absorptionMatrixQ0 vol (σStage j) *ᵥ
                  ((fun c ↦ (TStage j c) ^ 4) - EStage j))) ∧
        (1 / dt) • (massMatrixQ0 ι vol *ᵥ (Qnext - Qn)) =
          ∑ j : Fin s, (tab.explicit.weights j • (fluxVecQ j - γ₀ • (S *ᵥ QStage j)) +
            tab.implicit.weights j • (γ₀ • (S *ᵥ QStage j))) ∧
        ∀ c, Tnext c = Qnext c - Enext c) := by
  rfl

private lemma sum_filter_lt_last_add_last_vec {E : Type*} [AddCommMonoid E] {m : ℕ}
    (f g : Fin (m + 1) → E) (hf : f (Fin.last m) = 0) :
    (∑ j ∈ Finset.univ.filter (· < Fin.last m), (f j + g j)) + g (Fin.last m) =
      ∑ j : Fin (m + 1), (f j + g j) := by
  have hnotmem : Fin.last m ∉ Finset.univ.filter (· < Fin.last m) := by simp
  have hins : insert (Fin.last m) (Finset.univ.filter (· < Fin.last m)) = Finset.univ := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (lt_or_eq_of_le (Fin.le_last j)).symm
  have hlast : g (Fin.last m) = f (Fin.last m) + g (Fin.last m) := by rw [hf, zero_add]
  conv_rhs => rw [← hins]
  rw [Finset.sum_insert hnotmem, ← hlast, add_comm]

/-- For any DIRK–explicit, globally stiffly accurate `(m + 1)`-stage IMEX Butcher tableau, if
the final stage `Fin.last m` satisfies `IsDiscreteCorrectorStageQ0` with `discretePredictorFE` and
`discreteCorrectorRhsQ`, then `(EStage (Fin.last m), QStage (Fin.last m), TStage (Fin.last m))`
satisfies the cumulative update `IsDiscreteHighOrderCorrectorQ0`. -/
theorem isDiscreteHighOrderCorrectorQ0_of_isGloballyStifflyAccurate
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {tab : IMEXButcherTableau (m + 1)}
    {vol dt α₀ γ₀ : ℝ} {S : Matrix ι ι ℝ}
    {fluxVecG fluxVecQ σStage EStage QStage TStage : Fin (m + 1) → ι → ℝ}
    {En Qn : ι → ℝ}
    (hDIRK : tab.IsDIRKExplicit)
    (hGSA : IsGloballyStifflyAccurate tab)
    (hstage : IsDiscreteCorrectorStageQ0 vol dt
      (tab.implicit.matrix (Fin.last m) (Fin.last m)) α₀ γ₀ S
      (σStage (Fin.last m))
      (discretePredictorFE tab vol dt α₀ S En fluxVecG σStage EStage
        (fun j c ↦ (TStage j c) ^ 4) (Fin.last m))
      Qn
      (discreteCorrectorRhsQ tab γ₀ S fluxVecQ QStage (Fin.last m))
      (EStage (Fin.last m)) (QStage (Fin.last m)) (TStage (Fin.last m))) :
    IsDiscreteHighOrderCorrectorQ0 tab vol dt α₀ γ₀ S fluxVecG fluxVecQ σStage
      EStage QStage TStage En Qn
      (EStage (Fin.last m)) (QStage (Fin.last m)) (TStage (Fin.last m)) := by
  have hSA := (isGloballyStifflyAccurate_iff.mp hGSA).1
  have hSAi :=
    ButcherTableau.isStifflyAccurate_iff.mp (IMEXButcherTableau.isStifflyAccurate_iff.mp hSA).1
  have hSAe :=
    ButcherTableau.isStifflyAccurate_iff.mp (IMEXButcherTableau.isStifflyAccurate_iff.mp hSA).2
  have hb := explicit_weights_last_eq_zero_of_isDIRKExplicit_of_isStifflyAccurate hDIRK hSA
  rw [isDiscreteCorrectorStageQ0_iff, discretePredictorFE_def] at hstage
  rcases hstage with ⟨hE, hQ, hT⟩
  have hT4 : (fun c ↦ (TStage (Fin.last m) c) ^ 4) =
      (fun c ↦ (QStage (Fin.last m) c - EStage (Fin.last m) c) ^ 4) :=
    funext fun c ↦ by rw [hT c]
  have hre := (correctorStage_rearranged_iff vol dt
    (tab.implicit.matrix (Fin.last m) (Fin.last m)) α₀ γ₀ S (σStage (Fin.last m)) En Qn
    (discretePredictorRhsE tab vol α₀ S fluxVecG σStage EStage
      (fun j c ↦ (TStage j c) ^ 4) (Fin.last m))
    (discreteCorrectorRhsQ tab γ₀ S fluxVecQ QStage (Fin.last m))
    (EStage (Fin.last m)) (QStage (Fin.last m))).mp ⟨by rwa [← hT4], hQ⟩
  rcases hre with ⟨hE_re, hQ_re⟩
  rw [← hT4] at hE_re
  rw [isDiscreteHighOrderCorrectorQ0_iff]
  refine ⟨?_, ?_, hT⟩
  · rw [discretePredictorRhsE_def] at hE_re
    simp only [hSAe, hSAi] at hE_re
    rwa [sum_filter_lt_last_add_last_vec
      (fun j ↦ tab.explicit.weights j • (fluxVecG j - α₀ • (S *ᵥ EStage j)))
      (fun j ↦ tab.implicit.weights j • (α₀ • (S *ᵥ EStage j) +
        absorptionMatrixQ0 vol (σStage j) *ᵥ ((fun c ↦ (TStage j c) ^ 4) - EStage j)))
      (by rw [hb, zero_smul])] at hE_re
  · rw [discreteCorrectorRhsQ_def] at hQ_re
    simp only [hSAe, hSAi] at hQ_re
    rwa [sum_filter_lt_last_add_last_vec
      (fun j ↦ tab.explicit.weights j • (fluxVecQ j - γ₀ • (S *ᵥ QStage j)))
      (fun j ↦ tab.implicit.weights j • (γ₀ • (S *ᵥ QStage j)))
      (by rw [hb, zero_smul])] at hQ_re

end FirstOrderAndHighOrderReadout

/-! ### General $\mathcal{Q}^{\mathbf{k}}$ Variational IMEX-LDG Schemes and $\mathcal{Q}^0$
Bridges -/

section GeneralQkVariationalSchemes

/-- Vector `L^2(\Omega)` inner product `(\mathbf{p}_h, \pmb{\upsilon})` on
$\mathbf{W}_h^{(k_1, k_2)} = W_h^{(k_1, k_2)} \times W_h^{(k_1, k_2)}$. -/
noncomputable def vecL2InnerQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (p υ : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) : ℝ :=
  l2InnerQk hx hy (fun c ↦ (p c).1) (fun c ↦ (υ c).1) +
    l2InnerQk hx hy (fun c ↦ (p c).2) (fun c ↦ (υ c).2)

/-- Definitional unfolding of `vecL2InnerQk`. -/
theorem vecL2InnerQk_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (p υ : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    vecL2InnerQk hx hy p υ =
      l2InnerQk hx hy (fun c ↦ (p c).1) (fun c ↦ (υ c).1) +
        l2InnerQk hx hy (fun c ↦ (p c).2) (fun c ↦ (υ c).2) := by
  rfl

/-- Weighted `L^2(\Omega)` reaction pairing `(w_h u_h, \mu_h)` on $W_h^{(k_1, k_2)}$. -/
noncomputable def l2InnerQkWeighted {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (w : ι → ℝ × ℝ → ℝ) (u μ : ι → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ c : ι, ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
    w c (ξ, η) * evalLocalQk hx hy (u c) (ξ, η) * evalLocalQk hx hy (μ c) (ξ, η)

/-- Definitional unfolding of `l2InnerQkWeighted`. -/
theorem l2InnerQkWeighted_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (w : ι → ℝ × ℝ → ℝ) (u μ : ι → QkCellCoeff k₁ k₂) :
    l2InnerQkWeighted hx hy w u μ =
      ∑ c : ι, ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        w c (ξ, η) * evalLocalQk hx hy (u c) (ξ, η) * evalLocalQk hx hy (μ c) (ξ, η) := by
  rfl

/-- Weighted `L^2(\Omega)` corrector radiation-material exchange pairing
`(w_h (T_h^4 - E_h), \mu_h)` on $W_h^{(k_1, k_2)}$. -/
noncomputable def l2InnerQkWeightedDiffPow4 {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    (hx hy : ℝ) (w : ι → ℝ × ℝ → ℝ) (T E μ : ι → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ c : ι, ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
    w c (ξ, η) * ((evalLocalQk hx hy (T c) (ξ, η)) ^ 4 -
      evalLocalQk hx hy (E c) (ξ, η)) * evalLocalQk hx hy (μ c) (ξ, η)

/-- Definitional unfolding of `l2InnerQkWeightedDiffPow4`. -/
theorem l2InnerQkWeightedDiffPow4_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    (hx hy : ℝ) (w : ι → ℝ × ℝ → ℝ) (T E μ : ι → QkCellCoeff k₁ k₂) :
    l2InnerQkWeightedDiffPow4 hx hy w T E μ =
      ∑ c : ι, ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        w c (ξ, η) * ((evalLocalQk hx hy (T c) (ξ, η)) ^ 4 -
          evalLocalQk hx hy (E c) (ξ, η)) * evalLocalQk hx hy (μ c) (ξ, η) := by
  rfl

/-- `L^2(\Omega)` pairing `(\tilde{B}_h^{1/4}, \zeta)` used in the predictor `L^2`-projection
Eq. (3.1c) and Eq. (3.4c). -/
noncomputable def l2FourthRootPairingQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (B ζ : ι → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ c : ι, ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
    (evalLocalQk hx hy (B c) (ξ, η)) ^ ((1 : ℝ) / 4) * evalLocalQk hx hy (ζ c) (ξ, η)

/-- Definitional unfolding of `l2FourthRootPairingQk`. -/
theorem l2FourthRootPairingQk_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (B ζ : ι → QkCellCoeff k₁ k₂) :
    l2FourthRootPairingQk hx hy B ζ =
      ∑ c : ι, ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        (evalLocalQk hx hy (B c) (ξ, η)) ^ ((1 : ℝ) / 4) * evalLocalQk hx hy (ζ c) (ξ, η) := by
  rfl

/-- Variational stage-history functional `\mathrm{RHS}_E^{(i)}(\mu)` on $W_h^{(k_1, k_2)}$. -/
noncomputable def variationalPredictorRhsEQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} {s : ℕ}
    (tab : IMEXButcherTableau s) (hx hy : ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (α₀ : ℝ) (opG : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (σStage : Fin s → ι → ℝ × ℝ → ℝ) (EStage BStage : Fin s → ι → QkCellCoeff k₁ k₂)
    (pStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) (i : Fin s)
    (μ : ι → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i),
    (tab.explicit.matrix i j * (opG j μ - α₀ * ldgL (pStage j) μ) +
      tab.implicit.matrix i j *
        (α₀ * ldgL (pStage j) μ +
          l2InnerQkWeighted hx hy (σStage j) (fun c mn ↦ BStage j c mn - EStage j c mn) μ))

/-- Definitional unfolding of `variationalPredictorRhsEQk`. -/
theorem variationalPredictorRhsEQk_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} {s : ℕ}
    (tab : IMEXButcherTableau s) (hx hy : ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (α₀ : ℝ) (opG : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (σStage : Fin s → ι → ℝ × ℝ → ℝ) (EStage BStage : Fin s → ι → QkCellCoeff k₁ k₂)
    (pStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) (i : Fin s)
    (μ : ι → QkCellCoeff k₁ k₂) :
    variationalPredictorRhsEQk tab hx hy ldgL α₀ opG σStage EStage BStage pStage i μ =
      ∑ j ∈ Finset.univ.filter (· < i),
        (tab.explicit.matrix i j * (opG j μ - α₀ * ldgL (pStage j) μ) +
          tab.implicit.matrix i j *
            (α₀ * ldgL (pStage j) μ +
              l2InnerQkWeighted hx hy (σStage j)
                (fun c mn ↦ BStage j c mn - EStage j c mn) μ)) := by
  rfl

/-- Variational stage-history functional `\mathrm{RHS}_B^{(i)}(\nu)` on $W_h^{(k_1, k_2)}$. -/
noncomputable def variationalPredictorRhsBQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} {s : ℕ}
    (tab : IMEXButcherTableau s) (hx hy : ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (β₀ : ℝ) (opH : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ) (cB : ι → ℝ)
    (EStage BStage : Fin s → ι → QkCellCoeff k₁ k₂)
    (qStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) (i : Fin s)
    (ν : ι → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i),
    (tab.explicit.matrix i j * (opH j ν - β₀ * ldgL (qStage j) ν) +
      tab.implicit.matrix i j *
        (β₀ * ldgL (qStage j) ν +
          l2InnerQk hx hy (fun c mn ↦ cB c * (EStage j c mn - BStage j c mn)) ν))

/-- Definitional unfolding of `variationalPredictorRhsBQk`. -/
theorem variationalPredictorRhsBQk_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} {s : ℕ}
    (tab : IMEXButcherTableau s) (hx hy : ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (β₀ : ℝ) (opH : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ) (cB : ι → ℝ)
    (EStage BStage : Fin s → ι → QkCellCoeff k₁ k₂)
    (qStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) (i : Fin s)
    (ν : ι → QkCellCoeff k₁ k₂) :
    variationalPredictorRhsBQk tab hx hy ldgL β₀ opH cB EStage BStage qStage i ν =
      ∑ j ∈ Finset.univ.filter (· < i),
        (tab.explicit.matrix i j * (opH j ν - β₀ * ldgL (qStage j) ν) +
          tab.implicit.matrix i j *
            (β₀ * ldgL (qStage j) ν +
              l2InnerQk hx hy (fun c mn ↦ cB c * (EStage j c mn - BStage j c mn)) ν)) := by
  rfl

/-- Variational stage-history functional `\mathrm{RHS}_Q^{(i)}(\phi)` on $W_h^{(k_1, k_2)}$. -/
noncomputable def variationalCorrectorRhsQQk {ι : Type*} {k₁ k₂ : Fin 3} {s : ℕ}
    (tab : IMEXButcherTableau s)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (γ₀ : ℝ) (opE : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (wStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) (i : Fin s)
    (φ : ι → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i),
    (tab.explicit.matrix i j * (opE j φ - γ₀ * ldgL (wStage j) φ) +
      tab.implicit.matrix i j * (γ₀ * ldgL (wStage j) φ))

/-- Definitional unfolding of `variationalCorrectorRhsQQk`. -/
theorem variationalCorrectorRhsQQk_def {ι : Type*} {k₁ k₂ : Fin 3} {s : ℕ}
    (tab : IMEXButcherTableau s)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (γ₀ : ℝ) (opE : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (wStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) (i : Fin s)
    (φ : ι → QkCellCoeff k₁ k₂) :
    variationalCorrectorRhsQQk tab ldgL γ₀ opE wStage i φ =
      ∑ j ∈ Finset.univ.filter (· < i),
        (tab.explicit.matrix i j * (opE j φ - γ₀ * ldgL (wStage j) φ) +
          tab.implicit.matrix i j * (γ₀ * ldgL (wStage j) φ)) := by
  rfl

/-- General $\mathcal{Q}^{\mathbf{k}}$ (`k₁, k₂ : Fin 3`) variational predictor stage system
matching Eq. (3.4a–e) (`main.tex:560-571`). -/
def IsVariationalPredictorStageQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt aii α₀ β₀ : ℝ) (z cB : ι → ℝ)
    (rhsE rhsB : (ι → QkCellCoeff k₁ k₂) → ℝ)
    (En Bn Etilde Btilde Ttilde : ι → QkCellCoeff k₁ k₂)
    (ptilde qtilde : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) : Prop :=
  (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Etilde c mn - En c mn) μ =
    rhsE μ + aii * (α₀ * ldgL ptilde μ + l2InnerQkWeighted hx hy
      (fun c q ↦ absorptionCrossSection (z c) (evalLocalQk hx hy (Ttilde c) q))
      (fun c mn ↦ Btilde c mn - Etilde c mn) μ)) ∧
  (∀ ν, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Btilde c mn - Bn c mn) ν =
    rhsB ν + aii * (β₀ * ldgL qtilde ν +
      l2InnerQk hx hy (fun c mn ↦ cB c * (Etilde c mn - Btilde c mn)) ν)) ∧
  (∀ ζ, l2InnerQk hx hy Ttilde ζ = l2FourthRootPairingQk hx hy Btilde ζ) ∧
  (∀ υ, vecL2InnerQk hx hy ptilde υ = ldgK Etilde υ) ∧
  (∀ ξ, vecL2InnerQk hx hy qtilde ξ = ldgK Btilde ξ)

/-- Definitional unfolding of `IsVariationalPredictorStageQk`. -/
theorem isVariationalPredictorStageQk_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt aii α₀ β₀ : ℝ) (z cB : ι → ℝ) (rhsE rhsB : (ι → QkCellCoeff k₁ k₂) → ℝ)
    (En Bn Etilde Btilde Ttilde : ι → QkCellCoeff k₁ k₂)
    (ptilde qtilde : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    IsVariationalPredictorStageQk hx hy ldgK ldgL dt aii α₀ β₀ z cB rhsE rhsB En Bn Etilde
        Btilde Ttilde ptilde qtilde ↔
      (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Etilde c mn - En c mn) μ =
        rhsE μ + aii * (α₀ * ldgL ptilde μ + l2InnerQkWeighted hx hy
          (fun c q ↦ absorptionCrossSection (z c) (evalLocalQk hx hy (Ttilde c) q))
          (fun c mn ↦ Btilde c mn - Etilde c mn) μ)) ∧
      (∀ ν, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Btilde c mn - Bn c mn) ν =
        rhsB ν + aii * (β₀ * ldgL qtilde ν +
          l2InnerQk hx hy (fun c mn ↦ cB c * (Etilde c mn - Btilde c mn)) ν)) ∧
      (∀ ζ, l2InnerQk hx hy Ttilde ζ = l2FourthRootPairingQk hx hy Btilde ζ) ∧
      (∀ υ, vecL2InnerQk hx hy ptilde υ = ldgK Etilde υ) ∧
      (∀ ξ, vecL2InnerQk hx hy qtilde ξ = ldgK Btilde ξ) := by
  rfl

/-- General $\mathcal{Q}^{\mathbf{k}}$ (`k₁, k₂ : Fin 3`) variational corrector stage system
matching Eq. (3.5a–e) (`main.tex:575-586`). -/
def IsVariationalCorrectorStageQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt aii α₀ γ₀ : ℝ) (σPred : ι → ℝ × ℝ → ℝ)
    (rhsE rhsQ : (ι → QkCellCoeff k₁ k₂) → ℝ)
    (En Qn E Q T : ι → QkCellCoeff k₁ k₂)
    (p w : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) : Prop :=
  (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ E c mn - En c mn) μ =
    rhsE μ + aii * (α₀ * ldgL p μ + l2InnerQkWeightedDiffPow4 hx hy σPred T E μ)) ∧
  (∀ φ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Q c mn - Qn c mn) φ =
    rhsQ φ + aii * (γ₀ * ldgL w φ)) ∧
  (T = fun c mn ↦ Q c mn - E c mn) ∧
  (∀ υ, vecL2InnerQk hx hy p υ = ldgK E υ) ∧
  (∀ η, vecL2InnerQk hx hy w η = ldgK Q η)

/-- Definitional unfolding of `IsVariationalCorrectorStageQk`. -/
theorem isVariationalCorrectorStageQk_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt aii α₀ γ₀ : ℝ) (σPred : ι → ℝ × ℝ → ℝ) (rhsE rhsQ : (ι → QkCellCoeff k₁ k₂) → ℝ)
    (En Qn E Q T : ι → QkCellCoeff k₁ k₂)
    (p w : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    IsVariationalCorrectorStageQk hx hy ldgK ldgL dt aii α₀ γ₀ σPred rhsE rhsQ En Qn E Q T p w ↔
      (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ E c mn - En c mn) μ =
        rhsE μ + aii * (α₀ * ldgL p μ + l2InnerQkWeightedDiffPow4 hx hy σPred T E μ)) ∧
      (∀ φ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Q c mn - Qn c mn) φ =
        rhsQ φ + aii * (γ₀ * ldgL w φ)) ∧
      (T = fun c mn ↦ Q c mn - E c mn) ∧
      (∀ υ, vecL2InnerQk hx hy p υ = ldgK E υ) ∧
      (∀ η, vecL2InnerQk hx hy w η = ldgK Q η) := by
  rfl

/-- First-order $\mathcal{Q}^{\mathbf{k}}$ variational IMEX-LDG predictor scheme Eq. (3.1a–e)
(`main.tex:459-471`). -/
def IsVariationalFirstOrderPredictorQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt α₀ β₀ : ℝ) (z cB : ι → ℝ)
    (opG opH : (ι → QkCellCoeff k₁ k₂) → ℝ)
    (En Bn : ι → QkCellCoeff k₁ k₂)
    (pn qn : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (Etilde Btilde Ttilde : ι → QkCellCoeff k₁ k₂)
    (ptilde qtilde : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) : Prop :=
  (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Etilde c mn - En c mn) μ =
    opG μ - α₀ * ldgL pn μ + α₀ * ldgL ptilde μ + l2InnerQkWeighted hx hy
      (fun c q ↦ absorptionCrossSection (z c) (evalLocalQk hx hy (Ttilde c) q))
      (fun c mn ↦ Btilde c mn - Etilde c mn) μ) ∧
  (∀ ν, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Btilde c mn - Bn c mn) ν =
    opH ν - β₀ * ldgL qn ν + β₀ * ldgL qtilde ν +
      l2InnerQk hx hy (fun c mn ↦ cB c * (Etilde c mn - Btilde c mn)) ν) ∧
  (∀ ζ, l2InnerQk hx hy Ttilde ζ = l2FourthRootPairingQk hx hy Btilde ζ) ∧
  (∀ υ, vecL2InnerQk hx hy ptilde υ = ldgK Etilde υ) ∧
  (∀ ξ, vecL2InnerQk hx hy qtilde ξ = ldgK Btilde ξ)

/-- First-order $\mathcal{Q}^{\mathbf{k}}$ variational IMEX-LDG corrector scheme Eq. (3.2a–e)
(`main.tex:489-501`). -/
def IsVariationalFirstOrderCorrectorQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt α₀ γ₀ : ℝ) (σPred : ι → ℝ × ℝ → ℝ)
    (opG opE : (ι → QkCellCoeff k₁ k₂) → ℝ)
    (En Qn : ι → QkCellCoeff k₁ k₂)
    (pn wn : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (Enext Qnext Tnext : ι → QkCellCoeff k₁ k₂)
    (pnext wnext : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) : Prop :=
  (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Enext c mn - En c mn) μ =
    opG μ - α₀ * ldgL pn μ + α₀ * ldgL pnext μ +
      l2InnerQkWeightedDiffPow4 hx hy σPred Tnext Enext μ) ∧
  (∀ φ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Qnext c mn - Qn c mn) φ =
    opE φ - γ₀ * ldgL wn φ + γ₀ * ldgL wnext φ) ∧
  (Tnext = fun c mn ↦ Qnext c mn - Enext c mn) ∧
  (∀ υ, vecL2InnerQk hx hy pnext υ = ldgK Enext υ) ∧
  (∀ η, vecL2InnerQk hx hy wnext η = ldgK Qnext η)

/-- Equivalence between `IsVariationalFirstOrderPredictorQk` and stage `1` of
`imexOrder1Tableau` in `IsVariationalPredictorStageQk`. -/
theorem isVariationalFirstOrderPredictorQk_iff_stage {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt α₀ β₀ : ℝ) (z cB : ι → ℝ)
    (opG opH : (ι → QkCellCoeff k₁ k₂) → ℝ)
    (En Bn : ι → QkCellCoeff k₁ k₂)
    (pn qn : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (Etilde Btilde Ttilde : ι → QkCellCoeff k₁ k₂)
    (ptilde qtilde : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    IsVariationalFirstOrderPredictorQk hx hy ldgK ldgL dt α₀ β₀ z cB opG opH En Bn pn qn
        Etilde Btilde Ttilde ptilde qtilde ↔
      IsVariationalPredictorStageQk hx hy ldgK ldgL dt (imexOrder1Tableau.implicit.matrix 1 1)
        α₀ β₀ z cB
        (variationalPredictorRhsEQk imexOrder1Tableau hx hy ldgL α₀ (fun _ ↦ opG)
          (fun _ _ _ ↦ 0) (fun _ ↦ En) (fun _ ↦ Bn) (fun _ ↦ pn) 1)
        (variationalPredictorRhsBQk imexOrder1Tableau hx hy ldgL β₀ (fun _ ↦ opH)
          cB (fun _ ↦ En) (fun _ ↦ Bn) (fun _ ↦ qn) 1)
        En Bn Etilde Btilde Ttilde ptilde qtilde := by
  have himp0 : imexOrder1Tableau.implicit.matrix 1 0 = 0 := by
    rw [imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_zero]
  have hexp0 : imexOrder1Tableau.explicit.matrix 1 0 = 1 := by
    rw [imexOrder1Tableau_def, ars111Tableau_explicit_matrix_one_zero]
  have haii : imexOrder1Tableau.implicit.matrix 1 1 = 1 := by
    rw [imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_one]
  simp only [IsVariationalFirstOrderPredictorQk, IsVariationalPredictorStageQk,
    variationalPredictorRhsEQk, variationalPredictorRhsBQk, fin2_filter_lt_one,
    Finset.sum_singleton, himp0, hexp0, haii, zero_mul, one_mul, add_zero]
  constructor <;> rintro ⟨hE, hB, hT, hp, hq⟩ <;> refine ⟨fun μ ↦ ?_, fun ν ↦ ?_, hT, hp, hq⟩
  · rw [hE μ]; ring
  · rw [hB ν]; ring
  · rw [hE μ]; ring
  · rw [hB ν]; ring

/-- Equivalence between `IsVariationalFirstOrderCorrectorQk` and stage `1` of
`imexOrder1Tableau` in `IsVariationalCorrectorStageQk`. -/
theorem isVariationalFirstOrderCorrectorQk_iff_stage {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt α₀ γ₀ : ℝ) (σPred : ι → ℝ × ℝ → ℝ)
    (opG opE : (ι → QkCellCoeff k₁ k₂) → ℝ)
    (En Qn : ι → QkCellCoeff k₁ k₂)
    (pn wn : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (Enext Qnext Tnext : ι → QkCellCoeff k₁ k₂)
    (pnext wnext : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    IsVariationalFirstOrderCorrectorQk hx hy ldgK ldgL dt α₀ γ₀ σPred opG opE En Qn pn wn
        Enext Qnext Tnext pnext wnext ↔
      IsVariationalCorrectorStageQk hx hy ldgK ldgL dt (imexOrder1Tableau.implicit.matrix 1 1)
        α₀ γ₀ σPred
        (variationalPredictorRhsEQk imexOrder1Tableau hx hy ldgL α₀ (fun _ ↦ opG)
          (fun _ _ _ ↦ 0) (fun _ ↦ En) (fun _ ↦ En) (fun _ ↦ pn) 1)
        (variationalCorrectorRhsQQk imexOrder1Tableau ldgL γ₀ (fun _ ↦ opE) (fun _ ↦ wn) 1)
        En Qn Enext Qnext Tnext pnext wnext := by
  have himp0 : imexOrder1Tableau.implicit.matrix 1 0 = 0 := by
    rw [imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_zero]
  have hexp0 : imexOrder1Tableau.explicit.matrix 1 0 = 1 := by
    rw [imexOrder1Tableau_def, ars111Tableau_explicit_matrix_one_zero]
  have haii : imexOrder1Tableau.implicit.matrix 1 1 = 1 := by
    rw [imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_one]
  simp only [IsVariationalFirstOrderCorrectorQk, IsVariationalCorrectorStageQk,
    variationalPredictorRhsEQk, variationalCorrectorRhsQQk, fin2_filter_lt_one,
    Finset.sum_singleton, himp0, hexp0, haii, zero_mul, one_mul, add_zero]
  constructor <;> rintro ⟨hE, hQ, hT, hp, hw⟩ <;> refine ⟨fun μ ↦ ?_, hQ, hT, hp, hw⟩
  · rw [hE μ]; ring
  · rw [hE μ]; ring

/-- High-order cumulative multi-stage $\mathcal{Q}^{\mathbf{k}}$ variational IMEX-LDG corrector
readout Eq. (3.3a–e) (`main.tex:545-556`). -/
def IsVariationalHighOrderCorrectorQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} {s : ℕ}
    (tab : IMEXButcherTableau s) (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt α₀ γ₀ : ℝ)
    (opG opE : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (σStage : Fin s → ι → ℝ × ℝ → ℝ)
    (EStage TStage : Fin s → ι → QkCellCoeff k₁ k₂)
    (pStage wStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (En Qn Enext Qnext Tnext : ι → QkCellCoeff k₁ k₂)
    (pnext wnext : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) : Prop :=
  (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Enext c mn - En c mn) μ =
    ∑ j : Fin s, (tab.explicit.weights j * (opG j μ - α₀ * ldgL (pStage j) μ) +
      tab.implicit.weights j *
        (α₀ * ldgL (pStage j) μ +
          l2InnerQkWeightedDiffPow4 hx hy (σStage j) (TStage j) (EStage j) μ))) ∧
  (∀ φ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Qnext c mn - Qn c mn) φ =
    ∑ j : Fin s, (tab.explicit.weights j * (opE j φ - γ₀ * ldgL (wStage j) φ) +
      tab.implicit.weights j * (γ₀ * ldgL (wStage j) φ))) ∧
  (Tnext = fun c mn ↦ Qnext c mn - Enext c mn) ∧
  (∀ υ, vecL2InnerQk hx hy pnext υ = ldgK Enext υ) ∧
  (∀ η, vecL2InnerQk hx hy wnext η = ldgK Qnext η)

/-- Definitional unfolding of `IsVariationalHighOrderCorrectorQk`. -/
theorem isVariationalHighOrderCorrectorQk_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} {s : ℕ}
    (tab : IMEXButcherTableau s) (hx hy : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (dt α₀ γ₀ : ℝ) (opG opE : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (σStage : Fin s → ι → ℝ × ℝ → ℝ) (EStage TStage : Fin s → ι → QkCellCoeff k₁ k₂)
    (pStage wStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (En Qn Enext Qnext Tnext : ι → QkCellCoeff k₁ k₂)
    (pnext wnext : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    IsVariationalHighOrderCorrectorQk tab hx hy ldgK ldgL dt α₀ γ₀ opG opE σStage
        EStage TStage pStage wStage En Qn Enext Qnext Tnext pnext wnext ↔
      (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Enext c mn - En c mn) μ =
        ∑ j : Fin s, (tab.explicit.weights j * (opG j μ - α₀ * ldgL (pStage j) μ) +
          tab.implicit.weights j *
            (α₀ * ldgL (pStage j) μ +
              l2InnerQkWeightedDiffPow4 hx hy (σStage j) (TStage j) (EStage j) μ))) ∧
      (∀ φ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ Qnext c mn - Qn c mn) φ =
        ∑ j : Fin s, (tab.explicit.weights j * (opE j φ - γ₀ * ldgL (wStage j) φ) +
          tab.implicit.weights j * (γ₀ * ldgL (wStage j) φ))) ∧
      (Tnext = fun c mn ↦ Qnext c mn - Enext c mn) ∧
      (∀ υ, vecL2InnerQk hx hy pnext υ = ldgK Enext υ) ∧
      (∀ η, vecL2InnerQk hx hy wnext η = ldgK Qnext η) := by
  rfl

private lemma sum_filter_lt_last_add_last_real {m : ℕ} (f g : Fin (m + 1) → ℝ)
    (hf : f (Fin.last m) = 0) :
    (∑ j ∈ Finset.univ.filter (· < Fin.last m), (f j + g j)) + g (Fin.last m) =
      ∑ j : Fin (m + 1), (f j + g j) :=
  sum_filter_lt_last_add_last_vec f g hf

/-- For any DIRK–explicit, globally stiffly accurate `(m + 1)`-stage IMEX Butcher tableau, if the
final stage `Fin.last m` satisfies `IsVariationalCorrectorStageQk`, then the final stage readout
satisfies `IsVariationalHighOrderCorrectorQk` (`y_{n+1} = Y^{(s)}`). -/
theorem isVariationalHighOrderCorrectorQk_of_isGloballyStifflyAccurate
    {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} {m : ℕ} {tab : IMEXButcherTableau (m + 1)}
    (hx hy dt α₀ γ₀ : ℝ)
    (ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (opG opE : Fin (m + 1) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (σStage : Fin (m + 1) → ι → ℝ × ℝ → ℝ)
    (EStage BStage QStage TStage : Fin (m + 1) → ι → QkCellCoeff k₁ k₂)
    (pStage wStage : Fin (m + 1) → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (En Qn : ι → QkCellCoeff k₁ k₂)
    (hB_prev : ∀ j ∈ Finset.univ.filter (· < Fin.last m), ∀ μ,
      l2InnerQkWeighted hx hy (σStage j) (fun c mn ↦ BStage j c mn - EStage j c mn) μ =
        l2InnerQkWeightedDiffPow4 hx hy (σStage j) (TStage j) (EStage j) μ)
    (hDIRK : tab.IsDIRKExplicit)
    (hGSA : IsGloballyStifflyAccurate tab)
    (hstage : IsVariationalCorrectorStageQk hx hy ldgK ldgL dt
      (tab.implicit.matrix (Fin.last m) (Fin.last m)) α₀ γ₀ (σStage (Fin.last m))
      (variationalPredictorRhsEQk tab hx hy ldgL α₀ opG σStage EStage BStage pStage (Fin.last m))
      (variationalCorrectorRhsQQk tab ldgL γ₀ opE wStage (Fin.last m))
      En Qn (EStage (Fin.last m)) (QStage (Fin.last m)) (TStage (Fin.last m))
      (pStage (Fin.last m)) (wStage (Fin.last m))) :
    IsVariationalHighOrderCorrectorQk tab hx hy ldgK ldgL dt α₀ γ₀ opG opE σStage
      EStage TStage pStage wStage En Qn
      (EStage (Fin.last m)) (QStage (Fin.last m)) (TStage (Fin.last m))
      (pStage (Fin.last m)) (wStage (Fin.last m)) := by
  have hSA := (isGloballyStifflyAccurate_iff.mp hGSA).1
  have hSAi :=
    ButcherTableau.isStifflyAccurate_iff.mp (IMEXButcherTableau.isStifflyAccurate_iff.mp hSA).1
  have hSAe :=
    ButcherTableau.isStifflyAccurate_iff.mp (IMEXButcherTableau.isStifflyAccurate_iff.mp hSA).2
  have hb := explicit_weights_last_eq_zero_of_isDIRKExplicit_of_isStifflyAccurate hDIRK hSA
  rcases hstage with ⟨hE, hQ, hT, hp, hw⟩
  refine ⟨fun μ ↦ ?_, fun φ ↦ ?_, hT, hp, hw⟩
  · have hμ := hE μ
    rw [variationalPredictorRhsEQk_def] at hμ
    simp only [hSAe, hSAi] at hμ
    rw [hμ]
    have hcongr : ∑ j ∈ Finset.univ.filter (· < Fin.last m),
        (tab.explicit.weights j * (opG j μ - α₀ * ldgL (pStage j) μ) +
          tab.implicit.weights j * (α₀ * ldgL (pStage j) μ +
            l2InnerQkWeighted hx hy (σStage j)
              (fun c mn ↦ BStage j c mn - EStage j c mn) μ)) =
        ∑ j ∈ Finset.univ.filter (· < Fin.last m),
          (tab.explicit.weights j * (opG j μ - α₀ * ldgL (pStage j) μ) +
            tab.implicit.weights j * (α₀ * ldgL (pStage j) μ +
              l2InnerQkWeightedDiffPow4 hx hy (σStage j) (TStage j) (EStage j) μ)) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hB_prev j hj μ]
    rw [hcongr]
    exact sum_filter_lt_last_add_last_real
      (fun j ↦ tab.explicit.weights j * (opG j μ - α₀ * ldgL (pStage j) μ))
      (fun j ↦ tab.implicit.weights j * (α₀ * ldgL (pStage j) μ +
        l2InnerQkWeightedDiffPow4 hx hy (σStage j) (TStage j) (EStage j) μ))
      (by rw [hb, zero_mul])
  · have hφ := hQ φ
    rw [variationalCorrectorRhsQQk_def] at hφ
    simp only [hSAe, hSAi] at hφ
    rw [hφ]
    exact sum_filter_lt_last_add_last_real
      (fun j ↦ tab.explicit.weights j * (opE j φ - γ₀ * ldgL (wStage j) φ))
      (fun j ↦ tab.implicit.weights j * (γ₀ * ldgL (wStage j) φ))
      (by rw [hb, zero_mul])

/-- 2D periodic explicit radiation flux operator `\mathcal{G}_h(\mu)` on $W_h^{(k_1, k_2)}$. -/
noncomputable def periodic2DQkOpG {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3}
    (hx hy : ℝ) (Dr : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgCPeriodic2DQk hx hy Dr p μ

/-- 2D periodic explicit material conduction operator `\mathcal{H}_h(\nu)` on
$W_h^{(k_1, k_2)}$. -/
noncomputable def periodic2DQkOpH {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3}
    (hx hy κ : ℝ) (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (r : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (ν : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgDPeriodic2DQk hx hy κ T r ν

/-- 2D periodic explicit total-energy flux operator `\mathcal{E}_h(\phi)` on
$W_h^{(k_1, k_2)}$. -/
noncomputable def periodic2DQkOpE {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3}
    (hx hy κ : ℝ) (Dr : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (r p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (φ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgFPeriodic2DQk hx hy κ T r φ + ldgCPeriodic2DQk hx hy Dr p φ

/-- 2D homogeneous Neumann explicit radiation flux operator `\mathcal{G}_h(\mu)` on
$W_h^{(k_1, k_2)}$. -/
noncomputable def neumann2DQkOpG {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (Dr : Fin Nx × Fin Ny → ℝ × ℝ → ℝ)
    (p : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgCNeumann2DQk hx hy Dr p μ

/-- 2D homogeneous Neumann explicit material conduction operator `\mathcal{H}_h(\nu)` on
$W_h^{(k_1, k_2)}$. -/
noncomputable def neumann2DQkOpH {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (r : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (ν : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgDNeumann2DQk hx hy κ T r ν

/-- 2D homogeneous Neumann explicit total-energy flux operator `\mathcal{E}_h(\phi)` on
$W_h^{(k_1, k_2)}$. -/
noncomputable def neumann2DQkOpE {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (Dr : Fin Nx × Fin Ny → ℝ × ℝ → ℝ)
    (T : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (r p : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (φ : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgFNeumann2DQk hx hy κ T r φ + ldgCNeumann2DQk hx hy Dr p φ

/-- Definitional unfolding of `periodic2DQkOpG`. -/
theorem periodic2DQkOpG_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (Dr : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) :
    periodic2DQkOpG hx hy Dr p μ = ldgCPeriodic2DQk hx hy Dr p μ := by
  rfl

/-- Definitional unfolding of `periodic2DQkOpH`. -/
theorem periodic2DQkOpH_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (r : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (ν : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) :
    periodic2DQkOpH hx hy κ T r ν = ldgDPeriodic2DQk hx hy κ T r ν := by
  rfl

/-- Definitional unfolding of `periodic2DQkOpE`. -/
theorem periodic2DQkOpE_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (Dr : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (r p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (φ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) :
    periodic2DQkOpE hx hy κ Dr T r p φ =
      ldgFPeriodic2DQk hx hy κ T r φ + ldgCPeriodic2DQk hx hy Dr p φ := by
  rfl

/-- `periodic2DQkOpE` vanishes against the global constant `1`. -/
@[simp]
theorem periodic2DQkOpE_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3}
    (hx hy κ : ℝ) (Dr : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (r p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    periodic2DQkOpE hx hy κ Dr T r p (fun _ ↦ constQkCellCoeff 1) = 0 := by
  rw [periodic2DQkOpE_def, ldgFPeriodic2DQk_const_one, ldgCPeriodic2DQk_const_one, add_zero]

/-- `neumann2DQkOpE` vanishes against the global constant `1`. -/
@[simp]
theorem neumann2DQkOpE_const_one {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (Dr : Fin Nx × Fin Ny → ℝ × ℝ → ℝ) (T : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (r p : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    neumann2DQkOpE hx hy κ Dr T r p (fun _ ↦ constQkCellCoeff 1) = 0 := by
  rw [neumann2DQkOpE, ldgFNeumann2DQk_const_one, ldgCNeumann2DQk_const_one, add_zero]

private def singleQ0 {ι : Type*} [DecidableEq ι] (c : ι) : ι → QkCellCoeff 0 0 :=
  Pi.single c (constQkCellCoeff 1)

private lemma singleQ0_apply {ι : Type*} [DecidableEq ι] (c c' : ι) :
    singleQ0 c c' (0, 0) = if c' = c then 1 else 0 := by
  by_cases h : c' = c
  · subst h; simp [singleQ0, constQkCellCoeff_apply]
  · simp [singleQ0, h]

private lemma l2InnerQk_q0_eq {ι : Type*} [Fintype ι] {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (u v : ι → QkCellCoeff 0 0) :
    l2InnerQk hx hy u v = ∑ c : ι, (hx * hy) * u c (0, 0) * v c (0, 0) := by
  rw [l2InnerQk_eq_sum_coeff hhx hhy]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  change ∑ m : Fin 1, ∑ n : Fin 1,
    u c (m, n) * v c (m, n) *
      (cellNormSq1D hx ⟨m.1, by omega⟩ * cellNormSq1D hy ⟨n.1, by omega⟩) =
    hx * hy * u c (0, 0) * v c (0, 0)
  have hx0 : cellNormSq1D hx ⟨(0 : Fin 1).1, by omega⟩ = hx := cellNormSq1D_zero hx
  have hy0 : cellNormSq1D hy ⟨(0 : Fin 1).1, by omega⟩ = hy := cellNormSq1D_zero hy
  simp only [Fin.sum_univ_one]
  rw [hx0, hy0]
  ring

private lemma l2InnerQk_q0_single {ι : Type*} [Fintype ι] [DecidableEq ι] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (u : ι → QkCellCoeff 0 0) (c : ι) :
    l2InnerQk hx hy u (singleQ0 c) = hx * hy * u c (0, 0) := by
  rw [l2InnerQk_q0_eq hhx hhy]
  simp [singleQ0_apply]

private lemma integral_rect_q0_single {ι : Type*} [Fintype ι] [DecidableEq ι] (hx hy : ℝ)
    (f : ι → ℝ) (c : ι) :
    (∑ c' : ι, ∫ _ξ in (-hx / 2)..(hx / 2), ∫ _η in (-hy / 2)..(hy / 2),
        f c' * singleQ0 c c' (0, 0)) = hx * hy * f c := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, singleQ0_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma dotProduct_singleQ0 {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) (v : ι → ℝ) :
    dotProduct (fun c' ↦ singleQ0 c c' (0, 0)) v = v c := by
  rw [dotProduct]
  simp [singleQ0_apply]

private lemma ldgLPeriodic2DQk_of_vecEq_q0 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) {u : ZMod Nx × ZMod Ny → QkCellCoeff 0 0}
    {p : ZMod Nx × ZMod Ny → QkCellCoeff 0 0 × QkCellCoeff 0 0}
    (hp : ∀ υ, vecL2InnerQk hx hy p υ = ldgKPeriodic2DQk hx hy u υ)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff 0 0) :
    ldgLPeriodic2DQk hx hy p μ = dotProduct (fun c ↦ μ c (0, 0))
      (stiffnessQ0Periodic2D Nx Ny hx hy *ᵥ (fun c ↦ u c (0, 0))) := by
  have hp1 : ∀ c : ZMod Nx × ZMod Ny, hx * hy * ((p c).1 (0, 0)) =
      ldgKPeriodic2D hx hy (fun c' ↦ u c' (0, 0)) (Pi.single (M := fun _ ↦ ℝ × ℝ) c (1, 0)) := by
    intro c
    have h := hp (fun c' ↦ (singleQ0 c c', 0))
    rw [vecL2InnerQk_def, l2InnerQk_q0_single hhx hhy, l2InnerQk_q0_eq hhx hhy,
      ldgKPeriodic2DQk_q0_eq] at h
    have hzero : (∑ c' : ZMod Nx × ZMod Ny, hx * hy * (p c').2 (0, 0) * (0 : ℝ)) = 0 := by simp
    have hpi : (fun c' ↦ (singleQ0 c c' (0, 0), (0 : ℝ))) =
        Pi.single (M := fun _ ↦ ℝ × ℝ) c (1, 0) := by
      ext c' <;> by_cases hc : c' = c <;> simp [hc, singleQ0_apply]
    simpa [hzero, hpi] using h
  have hp2 : ∀ c : ZMod Nx × ZMod Ny, hx * hy * ((p c).2 (0, 0)) =
      ldgKPeriodic2D hx hy (fun c' ↦ u c' (0, 0)) (Pi.single (M := fun _ ↦ ℝ × ℝ) c (0, 1)) := by
    intro c
    have h := hp (fun c' ↦ (0, singleQ0 c c'))
    rw [vecL2InnerQk_def, l2InnerQk_q0_eq hhx hhy, l2InnerQk_q0_single hhx hhy,
      ldgKPeriodic2DQk_q0_eq] at h
    have hzero : (∑ c' : ZMod Nx × ZMod Ny, hx * hy * (p c').1 (0, 0) * (0 : ℝ)) = 0 := by simp
    have hpi : (fun c' ↦ ((0 : ℝ), singleQ0 c c' (0, 0))) =
        Pi.single (M := fun _ ↦ ℝ × ℝ) c (0, 1) := by
      ext c' <;> by_cases hc : c' = c <;> simp [hc, singleQ0_apply]
    simpa [hzero, hpi] using h
  rw [ldgLPeriodic2DQk_q0_eq]
  exact ldgLPeriodic2D_of_grad_eq_mulVec hhx hhy hp1 hp2

/-- Bridge from the general $\mathcal{Q}^{\mathbf{k}}$ variational predictor stage at
`(k₁, k₂) = (0, 0)` on a 2D periodic grid to `IsDiscretePredictorStageQ0` with eliminated LDG
gradients `stiffnessQ0Periodic2D`. -/
theorem isDiscretePredictorStageQ0_of_variationalPeriodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {hx hy dt aii α₀ β₀ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {z cB : ZMod Nx × ZMod Ny → ℝ}
    {rhsE rhsB : (ZMod Nx × ZMod Ny → QkCellCoeff 0 0) → ℝ}
    {FE FB : ZMod Nx × ZMod Ny → ℝ}
    {En Bn Etilde Btilde Ttilde : ZMod Nx × ZMod Ny → QkCellCoeff 0 0}
    {ptilde qtilde : ZMod Nx × ZMod Ny → QkCellCoeff 0 0 × QkCellCoeff 0 0}
    (hFE : ∀ c, rhsE (Pi.single c (constQkCellCoeff 1)) +
        (1 / dt) * ((hx * hy) * En c (0, 0)) = FE c)
    (hFB : ∀ c, rhsB (Pi.single c (constQkCellCoeff 1)) +
        (1 / dt) * ((hx * hy) * Bn c (0, 0)) = FB c)
    (hvar : IsVariationalPredictorStageQk hx hy
      (ldgKPeriodic2DQk hx hy) (ldgLPeriodic2DQk hx hy) dt aii α₀ β₀ z cB rhsE rhsB
      En Bn Etilde Btilde Ttilde ptilde qtilde) :
    IsDiscretePredictorStageQ0 (hx * hy) dt aii α₀ β₀
      (stiffnessQ0Periodic2D Nx Ny hx hy) z cB FE FB
      (fun c ↦ Etilde c (0, 0)) (fun c ↦ Btilde c (0, 0)) (fun c ↦ Ttilde c (0, 0)) := by
  rcases hvar with ⟨hE, hB, hT, hp, hq⟩
  have hvol : hx * hy ≠ 0 := mul_ne_zero hhx.ne' hhy.ne'
  have hpL := ldgLPeriodic2DQk_of_vecEq_q0 hhx hhy hp
  have hqL := ldgLPeriodic2DQk_of_vecEq_q0 hhx hhy hq
  have hT_q0 : ∀ c, Ttilde c (0, 0) = Btilde c (0, 0) ^ ((1 : ℝ) / 4) := fun c ↦ by
    have hc := hT (singleQ0 c)
    rw [l2InnerQk_q0_single hhx hhy, l2FourthRootPairingQk_def] at hc
    simp only [evalLocalQk_q0] at hc
    rw [integral_rect_q0_single hx hy (fun c' ↦ Btilde c' (0, 0) ^ ((1 : ℝ) / 4)) c] at hc
    exact mul_left_cancel₀ hvol hc
  rw [isDiscretePredictorStageQ0_iff_blocks]
  refine ⟨?_, ?_, hT_q0⟩
  · ext c
    have hc := hE (singleQ0 c)
    rw [l2InnerQk_q0_single hhx hhy, hpL, dotProduct_singleQ0, l2InnerQkWeighted_def] at hc
    simp only [evalLocalQk_q0] at hc
    rw [integral_rect_q0_single hx hy (fun c' ↦ absorptionCrossSection (z c') (Ttilde c' (0, 0)) *
      (Btilde c' (0, 0) - Etilde c' (0, 0))) c] at hc
    have hFEc : rhsE (singleQ0 c) + (1 / dt) * ((hx * hy) * En c (0, 0)) = FE c := hFE c
    rw [← hFEc]
    rw [predictorBlock11_def, predictorBlock12_def, massMatrixQ0_def, absorptionMatrixQ0_def]
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hc]
  · ext c
    have hc := hB (singleQ0 c)
    rw [l2InnerQk_q0_single hhx hhy, hqL, dotProduct_singleQ0, l2InnerQk_q0_single hhx hhy] at hc
    have hFBc : rhsB (singleQ0 c) + (1 / dt) * ((hx * hy) * Bn c (0, 0)) = FB c := hFB c
    rw [← hFBc]
    rw [predictorBlock21_def, predictorBlock22_def, massMatrixQ0_def]
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hc]

/-- Bridge from the general $\mathcal{Q}^{\mathbf{k}}$ variational corrector stage at
`(k₁, k₂) = (0, 0)` on a 2D periodic grid to `IsDiscreteCorrectorStageQ0` with eliminated LDG
gradients `stiffnessQ0Periodic2D`. -/
theorem isDiscreteCorrectorStageQ0_of_variationalPeriodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {hx hy dt aii α₀ γ₀ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {σPred : ZMod Nx × ZMod Ny → ℝ}
    {rhsE rhsQ : (ZMod Nx × ZMod Ny → QkCellCoeff 0 0) → ℝ}
    {FE rhsQVec : ZMod Nx × ZMod Ny → ℝ}
    {En Qn E Q T : ZMod Nx × ZMod Ny → QkCellCoeff 0 0}
    {p w : ZMod Nx × ZMod Ny → QkCellCoeff 0 0 × QkCellCoeff 0 0}
    (hFE : ∀ c, rhsE (Pi.single c (constQkCellCoeff 1)) +
        (1 / dt) * ((hx * hy) * En c (0, 0)) = FE c)
    (hrhsQ : ∀ c, rhsQ (Pi.single c (constQkCellCoeff 1)) = rhsQVec c)
    (hvar : IsVariationalCorrectorStageQk hx hy
      (ldgKPeriodic2DQk hx hy) (ldgLPeriodic2DQk hx hy) dt aii α₀ γ₀
      (fun c _ ↦ σPred c) rhsE rhsQ En Qn E Q T p w) :
    IsDiscreteCorrectorStageQ0 (hx * hy) dt aii α₀ γ₀
      (stiffnessQ0Periodic2D Nx Ny hx hy) σPred FE (fun c ↦ Qn c (0, 0)) rhsQVec
      (fun c ↦ E c (0, 0)) (fun c ↦ Q c (0, 0)) (fun c ↦ T c (0, 0)) := by
  rcases hvar with ⟨hE, hQ, hT, hp, hw⟩
  have hpL := ldgLPeriodic2DQk_of_vecEq_q0 hhx hhy hp
  have hwL := ldgLPeriodic2DQk_of_vecEq_q0 hhx hhy hw
  rw [isDiscreteCorrectorStageQ0_iff]
  refine ⟨?_, ?_, fun c ↦ by rw [hT]⟩
  · ext c
    have hc := hE (singleQ0 c)
    rw [l2InnerQk_q0_single hhx hhy, hpL, dotProduct_singleQ0, l2InnerQkWeightedDiffPow4_def] at hc
    simp only [evalLocalQk_q0] at hc
    rw [integral_rect_q0_single hx hy (fun c' ↦ σPred c' * (T c' (0, 0) ^ 4 - E c' (0, 0))) c]
      at hc
    have hFEc : rhsE (singleQ0 c) + (1 / dt) * ((hx * hy) * En c (0, 0)) = FE c := hFE c
    rw [← hFEc]
    rw [correctorEMatrixQ0_def, predictorBlock11_def, predictorBlock12_def, massMatrixQ0_def,
      absorptionMatrixQ0_def]
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hc]
  · ext c
    have hc := hQ (singleQ0 c)
    rw [l2InnerQk_q0_single hhx hhy, hwL, dotProduct_singleQ0] at hc
    have hrhsQc : rhsQ (singleQ0 c) = rhsQVec c := hrhsQ c
    rw [Pi.add_apply, ← hrhsQc]
    rw [correctorQMatrixQ0_def, massMatrixQ0_def]
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_eq_mul]
    linarith [hc]

end GeneralQkVariationalSchemes

end Papers.arxiv_2401_15941
