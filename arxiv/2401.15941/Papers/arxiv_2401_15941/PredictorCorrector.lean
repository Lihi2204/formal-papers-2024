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
# Fully-Discrete $\mathcal{Q}^0$ Predictor-Corrector Systems, Schur Elimination, and Readout

Formalization under standard Lean axioms of the Gauss elimination Schur-complement reduction,
explicit discrete stage-history vectors,
fully-discrete $\mathcal{Q}^0$ predictor and corrector stage equations and Picard iterations,
first-order IMEX-LDG scheme, and
high-order globally stiffly accurate cumulative readout from
Sections 3.2–3.4 of Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- **Schur elimination**: `blockSystem_iff_schurElimination`.
- **Explicit discrete stage-history vectors**: `discretePredictorRhsE`, `discretePredictorRhsB`,
  `discretePredictorFE`, `discretePredictorFB`, `discreteCorrectorRhsQ`.
- **Discrete predictor and corrector stage equations and Picard iterations**:
  `IsDiscretePredictorStageQ0`, `isDiscretePredictorStageQ0_iff_blocks`,
  `IsDiscretePredictorPicardStepQ0`, `isDiscretePredictorPicardStepQ0_fixed_point_iff`,
  `existsUnique_nonneg_predictorPicardStepQ0`, `IsDiscreteCorrectorStageQ0`,
  `IsDiscreteCorrectorPicardStepQ0`, `isDiscreteCorrectorPicardStepQ0_fixed_point_iff`,
  `existsUnique_correctorPicardEStepQ0`.
- **First-order IMEX-LDG scheme and high-order cumulative readout**:
  `IsDiscreteFirstOrderPredictorQ0`, `isDiscreteFirstOrderPredictorQ0_iff_stage`,
  `IsDiscreteFirstOrderCorrectorQ0`, `isDiscreteFirstOrderCorrectorQ0_iff_stage`,
  `IsDiscreteHighOrderCorrectorQ0`, `isDiscreteHighOrderCorrectorQ0_of_isGloballyStifflyAccurate`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - ,  (lines 459–501):
    `IsDiscreteFirstOrderPredictorQ0`, `isDiscreteFirstOrderPredictorQ0_iff_stage`,
    `IsDiscreteFirstOrderCorrectorQ0`, `isDiscreteFirstOrderCorrectorQ0_iff_stage`.
  -  (lines 545–556): `IsDiscreteHighOrderCorrectorQ0`,
    `isDiscreteHighOrderCorrectorQ0_of_isGloballyStifflyAccurate`.
  - , , ,
    ,  (lines 560–670):
    `discretePredictorRhsE`, `discretePredictorRhsB`, `discretePredictorFE`,
    `discretePredictorFB`, `discreteCorrectorRhsQ`, `IsDiscretePredictorStageQ0`,
    `isDiscretePredictorStageQ0_iff_blocks`, `IsDiscreteCorrectorStageQ0`.
  - , ,
    (lines 671–711): `blockSystem_iff_schurElimination`, `IsDiscretePredictorPicardStepQ0`,
    `isDiscretePredictorPicardStepQ0_fixed_point_iff`,
    `existsUnique_nonneg_predictorPicardStepQ0`, `IsDiscreteCorrectorPicardStepQ0`,
    `isDiscreteCorrectorPicardStepQ0_fixed_point_iff`, `existsUnique_correctorPicardEStepQ0`.

## Formalization Notes

- `\eqref{full_PDE_final_1st}` and `\eqref{full_PDE_immediate}` write $z^3(B - E)$ in the
  predictor `B`-equation instead of $4 z^3(E - B)$ from `\eqref{RDE_2D}`, while
  `\eqref{Simplified form_2}` writes $-a_{ii} Z_h$ on the left-hand side with $Z_h$ entries
  $z^3$. Both `cB = 4 z^3` and `cB = z^3` with the sign $(E - B)$ matching
  `\eqref{Simplified form_2}` are supported via `cB`.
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

end Papers.arxiv_2401_15941
