module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ramadan, Mihai Anitescu,
   "Dampening parameter distributional shifts under robust control and gain scheduling",
   arXiv:2411.16566 (v1), https://arxiv.org/abs/2411.16566. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16566.JeffreysDivergence
public import Papers.arxiv_2411_16566.RobustLQR

/-!
# Data-Conforming Robust LQR SDP, Corollaries, and Non-Zero Mean Extension

Formalization of the Data-Conforming Robust LQR semi-definite program, Corollary 1, Corollary 2,
and Remark 2 from Section 4.1 of Ramadan and Anitescu, *"Dampening parameter distributional shifts
under robust control and gain scheduling"* (`arXiv:2411.16566v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Precision and cross-gain epigraph LMIs**
  (`\eqref{eq:state-input-data-conforming Robust LQR problem}`): `precisionEpigraphLMI`,
  `posSemidef_precisionEpigraphLMI_iff`, `crossGainEpigraphLMI`,
  `posSemidef_crossGainEpigraphLMI_iff`, `crossGainQuad_eq_of_gain`.
- **Data-conforming Robust LQR specification, feasibility, and objective**
  (`\eqref{eq:state-input-data-conforming Robust LQR problem}`): `DataConformingLQRSpec`,
  `DataConformingLQRSpec.gammaData`, `IsValidDataConformingLQRSpec`,
  `IsValidDataConformingLQRSpec.posDef_S_data`, `DataConformingLQRPoint`,
  `IsDataConformingLQRFeasible`, `dataConformingObjective`, `relaxedDataConformingObjective`,
  `dataConformingObjective_ge_relaxed`, `dataConformingObjective_eq_relaxed`,
  `dataConformingObjective_eq_relaxed_iff`, `trace_jeffreys_eq_relaxed_add_residual`.
- **Vertex Gramian and state-input covariance dominance** (Section 4.1, Corollary 1):
  `corollary1_lyapunov_ineq`, `corollary1_lyapunov_ineq_uncertaintySet`,
  `corollary1_gramian_upper_bound`, `corollary1_gramian_upper_bound_of_posDef_noise`,
  `corollary1_gramian_upper_bound_of_isStabilizable`, `designCov_mono_left`,
  `corollary1_designCov_upper_bound`.
- **Feasibility preservation under data-conforming regularization** (Section 4.1, Corollary 2):
  `liftRobustToDataConforming`, `isDataConformingLQRFeasible_liftRobustToDataConforming`,
  `dataConformingObjective_liftRobustToDataConforming`, `corollary2_feasibility_transfer`.
- **Non-zero mean quadratic cost expansion and certainty-equivalence equilibrium**
  (Section 4.1, Remark 2): `shiftedQuadraticForm`, `shiftedQuadraticForm_eq_decomposition`,
  `shiftedQuadraticForm_symm_fluct`, `IsCertaintyEquivalenceMeanEq`,
  `certaintyEquivalenceMeanEq_iff_sub_mulVec`, `certaintyEquivalenceMeanEq_iff_eq_inv_mulVec`.
- **Non-vacuity witness**: `exists_validDataConformingLQRSpec_and_feasible`.

## Source correspondence

- `\eqref{eq:state-input-data-conforming Robust LQR problem}` in
  `main.tex`: `precisionEpigraphLMI`,
  `posSemidef_precisionEpigraphLMI_iff`, `crossGainEpigraphLMI`,
  `posSemidef_crossGainEpigraphLMI_iff`, `crossGainQuad_eq_of_gain`, `DataConformingLQRSpec`,
  `DataConformingLQRSpec.gammaData`, `IsValidDataConformingLQRSpec`, `DataConformingLQRPoint`,
  `IsDataConformingLQRFeasible`, `dataConformingObjective`, `dataConformingObjective_ge_relaxed`,
  `dataConformingObjective_eq_relaxed`.
- Section 4.1, Corollary 1 in `main.tex`:
  `corollary1_lyapunov_ineq`, `corollary1_lyapunov_ineq_uncertaintySet`,
  `corollary1_gramian_upper_bound`, `corollary1_gramian_upper_bound_of_posDef_noise`,
  `corollary1_gramian_upper_bound_of_isStabilizable`, `corollary1_designCov_upper_bound`.
- Section 4.1, Corollary 2 in `main.tex`:
  `liftRobustToDataConforming`, `isDataConformingLQRFeasible_liftRobustToDataConforming`,
  `corollary2_feasibility_transfer`.
- Section 4.1, Remark 2 in `main.tex`:
  `shiftedQuadraticForm`, `shiftedQuadraticForm_eq_decomposition`,
  `shiftedQuadraticForm_symm_fluct`, `IsCertaintyEquivalenceMeanEq`,
  `certaintyEquivalenceMeanEq_iff_sub_mulVec`, `certaintyEquivalenceMeanEq_iff_eq_inv_mulVec`.
-/

@[expose] public section

namespace Papers.arxiv_2411_16566

open Filter Matrix
open scoped MatrixOrder Topology

/-! ### 1. Precision and Cross-Gain Epigraph LMIs -/

section EpigraphLMIs

private lemma fromBlocks_posSemidef_iff_of_isSymm
    {m k : Type*} [Finite m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (B : Matrix m k ℝ)
    {D : Matrix k k ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ := hD.isUnit.invertible
  have hB : Bᴴ = Bᵀ := rfl
  have hHerm_lhs : (Matrix.fromBlocks A B Bᵀ D).IsHermitian := by
    rw [← hB, Matrix.isHermitian_fromBlocks_iff]
    exact ⟨Matrix.isHermitian_iff_isSymm.mpr hA, rfl, (conjTranspose_conjTranspose B).symm,
      hD.isHermitian⟩
  have hHerm_rhs : (A - B * D⁻¹ * Bᵀ).IsHermitian := by
    refine Matrix.isHermitian_iff_isSymm.mpr (hA.sub ?_)
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hD.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    and_iff_right hHerm_lhs, and_iff_right hHerm_rhs]
  constructor
  · intro h u
    have hu := h (Sum.elim u (-((D⁻¹ * Bᴴ) *ᵥ u)))
    rw [← hB, star_trivial, dotProduct_mulVec] at hu
    have hschur := Matrix.schur_complement_eq₂₂ A B u (-((D⁻¹ * Bᴴ) *ᵥ u)) hD.isHermitian
    simp only [star_trivial] at hschur
    rw [hschur, add_neg_cancel, dotProduct_zero, zero_add, ← dotProduct_mulVec, hB] at hu
    simpa using hu
  · intro h z
    rw [← Sum.elim_comp_inl_inr z, ← hB, star_trivial, dotProduct_mulVec]
    have hschur := Matrix.schur_complement_eq₂₂ A B (z ∘ Sum.inl) (z ∘ Sum.inr) hD.isHermitian
    simp only [star_trivial] at hschur
    rw [hschur, ← dotProduct_mulVec, ← dotProduct_mulVec, hB]
    have h1 : 0 ≤ ((D⁻¹ * Bᵀ) *ᵥ (z ∘ Sum.inl) + z ∘ Sum.inr) ⬝ᵥ
        (D *ᵥ ((D⁻¹ * Bᵀ) *ᵥ (z ∘ Sum.inl) + z ∘ Sum.inr)) := by
      rw [← star_trivial ((D⁻¹ * Bᵀ) *ᵥ (z ∘ Sum.inl) + z ∘ Sum.inr)]
      exact hD.posSemidef.dotProduct_mulVec_nonneg _
    have h2 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ (z ∘ Sum.inl)) := by
      rw [← star_trivial (z ∘ Sum.inl)]
      exact h (z ∘ Sum.inl)
    exact add_nonneg h1 h2

private lemma isSymm_topLeft_of_posSemidef_fromBlocks
    {m k : Type*}
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {C : Matrix k m ℝ} {D : Matrix k k ℝ}
    (h : (Matrix.fromBlocks A B C D).PosSemidef) :
    A.IsSymm := by
  ext i j
  have hij := congrFun (congrFun h.isHermitian (Sum.inl j)) (Sum.inl i)
  simpa using hij.symm

/-- Epigraph LMI block matrix `[Z₃, I; I, Σ]` enforcing `Σ⁻¹ ≤ Z₃`. -/
def precisionEpigraphLMI {rx : ℕ} (Z₃ «Σ» : Matrix (Fin rx) (Fin rx) ℝ) :
    Matrix (Fin rx ⊕ Fin rx) (Fin rx ⊕ Fin rx) ℝ :=
  Matrix.fromBlocks Z₃ 1 1 «Σ»

/-- Definitional unfolding of `precisionEpigraphLMI`. -/
theorem precisionEpigraphLMI_def {rx : ℕ} (Z₃ «Σ» : Matrix (Fin rx) (Fin rx) ℝ) :
    precisionEpigraphLMI Z₃ «Σ» = Matrix.fromBlocks Z₃ 1 1 «Σ» := rfl

/-- Evaluation equation for `precisionEpigraphLMI`. -/
@[simp, grind =]
theorem precisionEpigraphLMI_eq {rx : ℕ} (Z₃ «Σ» : Matrix (Fin rx) (Fin rx) ℝ) :
    precisionEpigraphLMI Z₃ «Σ» = Matrix.fromBlocks Z₃ 1 1 «Σ» := rfl

/-- Schur complement equivalence between `(precisionEpigraphLMI Z₃ Σ).PosSemidef` and
`Σ⁻¹ ≤ Z₃` when `Σ ≻ 0` and `Z₃` is symmetric. -/
theorem posSemidef_precisionEpigraphLMI_iff {rx : ℕ}
    {Z₃ «Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    (hSigma : «Σ».PosDef) (hZ₃ : Z₃.IsSymm) :
    (precisionEpigraphLMI Z₃ «Σ»).PosSemidef ↔ «Σ»⁻¹ ≤ Z₃ := by
  have h1 : (1 : Matrix (Fin rx) (Fin rx) ℝ)ᵀ = 1 := Matrix.transpose_one
  rw [precisionEpigraphLMI_eq]
  nth_rw 2 [← h1]
  rw [fromBlocks_posSemidef_iff_of_isSymm hZ₃ 1 hSigma, h1, one_mul, mul_one, Matrix.le_iff]

/-- Epigraph LMI block matrix for the cross-gain quadratic term
`(L - H_{data}ᵀ Σ_{data}⁻¹ Σ) Σ⁻¹ (L - H_{data}ᵀ Σ_{data}⁻¹ Σ)ᵀ ≤ Z₂`. -/
noncomputable def crossGainEpigraphLMI {rx ru : ℕ}
    (Z₂ : Matrix (Fin ru) (Fin ru) ℝ) (S_data : Matrix (Fin rx) (Fin rx) ℝ)
    (H_data : Matrix (Fin rx) (Fin ru) ℝ) («Σ» : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) :
    Matrix (Fin ru ⊕ Fin rx) (Fin ru ⊕ Fin rx) ℝ :=
  let D := L - H_dataᵀ * S_data⁻¹ * «Σ»
  Matrix.fromBlocks Z₂ D Dᵀ «Σ»

/-- Definitional unfolding of `crossGainEpigraphLMI`. -/
theorem crossGainEpigraphLMI_def {rx ru : ℕ}
    (Z₂ : Matrix (Fin ru) (Fin ru) ℝ) (S_data : Matrix (Fin rx) (Fin rx) ℝ)
    (H_data : Matrix (Fin rx) (Fin ru) ℝ) («Σ» : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) :
    crossGainEpigraphLMI Z₂ S_data H_data «Σ» L =
      Matrix.fromBlocks Z₂ (L - H_dataᵀ * S_data⁻¹ * «Σ»)
        (L - H_dataᵀ * S_data⁻¹ * «Σ»)ᵀ «Σ» := rfl

/-- Evaluation equation for `crossGainEpigraphLMI`. -/
@[simp, grind =]
theorem crossGainEpigraphLMI_eq {rx ru : ℕ}
    (Z₂ : Matrix (Fin ru) (Fin ru) ℝ) (S_data : Matrix (Fin rx) (Fin rx) ℝ)
    (H_data : Matrix (Fin rx) (Fin ru) ℝ) («Σ» : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) :
    crossGainEpigraphLMI Z₂ S_data H_data «Σ» L =
      Matrix.fromBlocks Z₂ (L - H_dataᵀ * S_data⁻¹ * «Σ»)
        (L - H_dataᵀ * S_data⁻¹ * «Σ»)ᵀ «Σ» := rfl

/-- Schur complement equivalence between `(crossGainEpigraphLMI Z₂ S_data H_data Σ L).PosSemidef`
and `(L - H_dataᵀ * S_data⁻¹ * Σ) * Σ⁻¹ * (L - H_dataᵀ * S_data⁻¹ * Σ)ᵀ ≤ Z₂` when `Σ ≻ 0` and
`Z₂` is symmetric. -/
theorem posSemidef_crossGainEpigraphLMI_iff {rx ru : ℕ}
    {Z₂ : Matrix (Fin ru) (Fin ru) ℝ} {S_data : Matrix (Fin rx) (Fin rx) ℝ}
    {H_data : Matrix (Fin rx) (Fin ru) ℝ} {«Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    {L : Matrix (Fin ru) (Fin rx) ℝ}
    (hSigma : «Σ».PosDef) (hZ₂ : Z₂.IsSymm) :
    (crossGainEpigraphLMI Z₂ S_data H_data «Σ» L).PosSemidef ↔
      (L - H_dataᵀ * S_data⁻¹ * «Σ») * «Σ»⁻¹ *
        (L - H_dataᵀ * S_data⁻¹ * «Σ»)ᵀ ≤ Z₂ := by
  rw [crossGainEpigraphLMI_eq,
    fromBlocks_posSemidef_iff_of_isSymm hZ₂ (L - H_dataᵀ * S_data⁻¹ * «Σ») hSigma,
    Matrix.le_iff]

/-- Change-of-variables identity `K = L * Σ⁻¹` for the cross-gain quadratic form when `Σ ≻ 0`. -/
theorem crossGainQuad_eq_of_gain {rx ru : ℕ}
    {S_data : Matrix (Fin rx) (Fin rx) ℝ} {H_data : Matrix (Fin rx) (Fin ru) ℝ}
    {«Σ» : Matrix (Fin rx) (Fin rx) ℝ} {L : Matrix (Fin ru) (Fin rx) ℝ}
    (hSigma : «Σ».PosDef) :
    (L - H_dataᵀ * S_data⁻¹ * «Σ») * «Σ»⁻¹ * (L - H_dataᵀ * S_data⁻¹ * «Σ»)ᵀ =
      (L * «Σ»⁻¹ - H_dataᵀ * S_data⁻¹) * «Σ» * (L * «Σ»⁻¹ - H_dataᵀ * S_data⁻¹)ᵀ := by
  have hdet : IsUnit «Σ».det := IsUnit.mk0 «Σ».det hSigma.det_pos.ne'
  have hinv_mul : «Σ»⁻¹ * «Σ» = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmul_inv : «Σ» * «Σ»⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hSigmaSymm : «Σ»ᵀ = «Σ» := hSigma.isHermitian.isSymm.eq
  have hfac : L - H_dataᵀ * S_data⁻¹ * «Σ» = (L * «Σ»⁻¹ - H_dataᵀ * S_data⁻¹) * «Σ» := by
    rw [Matrix.sub_mul, Matrix.mul_assoc L «Σ»⁻¹ «Σ», hinv_mul, Matrix.mul_one]
  rw [hfac, Matrix.transpose_mul, hSigmaSymm,
    Matrix.mul_assoc (L * «Σ»⁻¹ - H_dataᵀ * S_data⁻¹) «Σ» «Σ»⁻¹, hmul_inv, Matrix.mul_one,
    ← Matrix.mul_assoc]

end EpigraphLMIs

/-! ### 2. Data-Conforming Robust LQR Problem Specification, Feasibility, and Objective -/

section DataConformingProblem

/-- Problem data for the Data-Conforming Robust LQR semi-definite program, augmenting
`RobustLQRSpec` with empirical state-input covariance blocks `(Σ_{data}, H_{data}, M_{data})`
and Jeffreys divergence regularization weight `γ`. -/
@[ext]
structure DataConformingLQRSpec (rx ru n : ℕ) extends RobustLQRSpec rx ru n where
  /-- Sample state covariance block `Σ_{data}`. -/
  S_data : Matrix (Fin rx) (Fin rx) ℝ
  /-- Sample state-input cross-covariance block `H_{data}`. -/
  H_data : Matrix (Fin rx) (Fin ru) ℝ
  /-- Sample input covariance block `M_{data}`. -/
  M_data : Matrix (Fin ru) (Fin ru) ℝ
  /-- Nonnegative regularization weight `γ` on the relaxed Jeffreys divergence penalty. -/
  γ : ℝ

/-- Empirical joint state-input covariance matrix
`Γ_{data} = [Σ_{data}, H_{data}; H_{data}ᵀ, M_{data}]`. -/
def DataConformingLQRSpec.gammaData {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) :
    Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ :=
  Matrix.fromBlocks spec.S_data spec.H_data spec.H_dataᵀ spec.M_data

/-- Definitional unfolding of `DataConformingLQRSpec.gammaData`. -/
theorem DataConformingLQRSpec.gammaData_def {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) :
    spec.gammaData = Matrix.fromBlocks spec.S_data spec.H_data spec.H_dataᵀ spec.M_data := rfl

/-- Evaluation equation for `DataConformingLQRSpec.gammaData`. -/
@[simp, grind =]
theorem DataConformingLQRSpec.gammaData_eq {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) :
    spec.gammaData = Matrix.fromBlocks spec.S_data spec.H_data spec.H_dataᵀ spec.M_data := rfl

/-- Standing validity assumptions on a `DataConformingLQRSpec`: valid Robust LQR data
(`Q ⪰ 0, R ≻ 0, V ≻ 0, W ⪰ 0`), positive definite empirical covariance `Γ_{data} ≻ 0`, and
nonnegative regularization weight `0 ≤ γ`. -/
def IsValidDataConformingLQRSpec {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) : Prop :=
  IsValidRobustLQRSpec spec.toRobustLQRSpec ∧ spec.gammaData.PosDef ∧ 0 ≤ spec.γ

/-- Definitional unfolding of `IsValidDataConformingLQRSpec`. -/
theorem isValidDataConformingLQRSpec_def {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) :
    IsValidDataConformingLQRSpec spec =
      (IsValidRobustLQRSpec spec.toRobustLQRSpec ∧ spec.gammaData.PosDef ∧ 0 ≤ spec.γ) := rfl

/-- Characterization of `IsValidDataConformingLQRSpec`. -/
@[simp, grind =]
theorem isValidDataConformingLQRSpec_iff {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} :
    IsValidDataConformingLQRSpec spec ↔
      IsValidRobustLQRSpec spec.toRobustLQRSpec ∧ spec.gammaData.PosDef ∧ 0 ≤ spec.γ :=
  Iff.rfl

private lemma posDef_topLeft_of_fromBlocks {m k : Type*} [Finite m] [Finite k]
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {D : Matrix k k ℝ}
    (h : (Matrix.fromBlocks A B Bᵀ D).PosDef) :
    A.PosDef := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype k := Fintype.ofFinite k
  have hAsymm : A.IsSymm := isSymm_topLeft_of_posSemidef_fromBlocks h.posSemidef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hAsymm)
    fun x hx ↦ ?_
  let z : m ⊕ k → ℝ := Sum.elim x 0
  have hz : z ≠ 0 := fun hz0 ↦ hx (funext fun i ↦ congr_fun hz0 (Sum.inl i))
  have hpos := h.dotProduct_mulVec_pos hz
  have hmul : Matrix.fromBlocks A B Bᵀ D *ᵥ z = Sum.elim (A *ᵥ x) (Bᵀ *ᵥ x) := by
    ext idx
    rcases idx with i | j <;> simp [z, Matrix.fromBlocks_mulVec]
  have hdot : star z ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D *ᵥ z) = star x ⬝ᵥ (A *ᵥ x) := by
    rw [hmul]
    simp [z, dotProduct]
  rwa [hdot] at hpos

/-- Positive definiteness of `spec.S_data` extracted from `spec.gammaData.PosDef` in a valid
`DataConformingLQRSpec`. -/
theorem IsValidDataConformingLQRSpec.posDef_S_data {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n}
    (hspec : IsValidDataConformingLQRSpec spec) :
    spec.S_data.PosDef := by
  obtain ⟨-, hGamma, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  rw [DataConformingLQRSpec.gammaData_eq] at hGamma
  exact posDef_topLeft_of_fromBlocks hGamma

/-- Decision variables `(Σ, L, Z₀, Z₁, Z₂, Z₃)` of the Data-Conforming Robust LQR SDP. -/
@[ext]
structure DataConformingLQRPoint (rx ru : ℕ) extends RobustLQRPoint rx ru where
  /-- Epigraph slack matrix `Z₁ ≥ Γ_{des}`. -/
  Z₁ : Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ
  /-- Epigraph slack matrix
  `Z₂ ≥ (K - H_{data}ᵀ Σ_{data}⁻¹) Σ (K - H_{data}ᵀ Σ_{data}⁻¹)ᵀ`. -/
  Z₂ : Matrix (Fin ru) (Fin ru) ℝ
  /-- Epigraph slack matrix `Z₃ ≥ Σ⁻¹`. -/
  Z₃ : Matrix (Fin rx) (Fin rx) ℝ

/-- Feasibility predicate for `pt = (Σ, L, Z₀, Z₁, Z₂, Z₃)` in the Data-Conforming Robust LQR
SDP. -/
def IsDataConformingLQRFeasible {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : DataConformingLQRPoint rx ru) : Prop :=
  IsRobustLQRFeasible spec.toRobustLQRSpec pt.toRobustLQRPoint ∧
    (designCovEpigraphLMI pt.Z₁ spec.V pt.«Σ» pt.L).PosSemidef ∧
    (precisionEpigraphLMI pt.Z₃ pt.«Σ»).PosSemidef ∧
    (crossGainEpigraphLMI pt.Z₂ spec.S_data spec.H_data pt.«Σ» pt.L).PosSemidef

/-- Definitional unfolding of `IsDataConformingLQRFeasible`. -/
theorem isDataConformingLQRFeasible_def {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : DataConformingLQRPoint rx ru) :
    IsDataConformingLQRFeasible spec pt =
      (IsRobustLQRFeasible spec.toRobustLQRSpec pt.toRobustLQRPoint ∧
        (designCovEpigraphLMI pt.Z₁ spec.V pt.«Σ» pt.L).PosSemidef ∧
        (precisionEpigraphLMI pt.Z₃ pt.«Σ»).PosSemidef ∧
        (crossGainEpigraphLMI pt.Z₂ spec.S_data spec.H_data pt.«Σ» pt.L).PosSemidef) := rfl

/-- Characterization of `IsDataConformingLQRFeasible`. -/
@[simp, grind =]
theorem isDataConformingLQRFeasible_iff {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru} :
    IsDataConformingLQRFeasible spec pt ↔
      IsRobustLQRFeasible spec.toRobustLQRSpec pt.toRobustLQRPoint ∧
        (designCovEpigraphLMI pt.Z₁ spec.V pt.«Σ» pt.L).PosSemidef ∧
        (precisionEpigraphLMI pt.Z₃ pt.«Σ»).PosSemidef ∧
        (crossGainEpigraphLMI pt.Z₂ spec.S_data spec.H_data pt.«Σ» pt.L).PosSemidef :=
  Iff.rfl

/-- Symmetry of `Z₁` extracted from `(designCovEpigraphLMI Z₁ V Σ L).PosSemidef` when `V` is
symmetric. -/
theorem isSymm_of_designCovEpigraphLMI {rx ru : ℕ}
    {Z₁ : Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {«Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    {L : Matrix (Fin ru) (Fin rx) ℝ}
    (hV : V.IsSymm) (hLMI : (designCovEpigraphLMI Z₁ V «Σ» L).PosSemidef) :
    Z₁.IsSymm := by
  ext i j
  have hij := congrFun (congrFun hLMI.isHermitian (Sum.inl j)) (Sum.inl i)
  have hsub : Z₁ i j - noiseBlock rx V i j = Z₁ j i - noiseBlock rx V j i := by
    simpa [designCovEpigraphLMI_apply_inl_inl] using hij
  have hnb : noiseBlock rx V i j = noiseBlock rx V j i := by
    rcases i with i | i <;> rcases j with j | j
    · simp
    · simp
    · simp
    · simpa using hV.apply j i
  rw [Matrix.transpose_apply]
  linarith

/-- Symmetry of `Z₃` extracted from `(precisionEpigraphLMI Z₃ Σ).PosSemidef`. -/
theorem isSymm_of_precisionEpigraphLMI {rx : ℕ}
    {Z₃ «Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    (hLMI : (precisionEpigraphLMI Z₃ «Σ»).PosSemidef) :
    Z₃.IsSymm := by
  rw [precisionEpigraphLMI_eq] at hLMI
  exact isSymm_topLeft_of_posSemidef_fromBlocks hLMI

/-- Symmetry of `Z₂` extracted from `(crossGainEpigraphLMI Z₂ S_data H_data Σ L).PosSemidef`. -/
theorem isSymm_of_crossGainEpigraphLMI {rx ru : ℕ}
    {Z₂ : Matrix (Fin ru) (Fin ru) ℝ} {S_data : Matrix (Fin rx) (Fin rx) ℝ}
    {H_data : Matrix (Fin rx) (Fin ru) ℝ} {«Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    {L : Matrix (Fin ru) (Fin rx) ℝ}
    (hLMI : (crossGainEpigraphLMI Z₂ S_data H_data «Σ» L).PosSemidef) :
    Z₂.IsSymm := by
  rw [crossGainEpigraphLMI_eq] at hLMI
  exact isSymm_topLeft_of_posSemidef_fromBlocks hLMI

/-- Symmetry of `pt.Z₁` for any feasible point `pt` of a valid `DataConformingLQRSpec`. -/
theorem IsDataConformingLQRFeasible.isSymm_Z₁ {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt) :
    pt.Z₁.IsSymm := by
  obtain ⟨⟨-, -, hV, -⟩, -, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  obtain ⟨-, hEpi₁, -, -⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  exact isSymm_of_designCovEpigraphLMI hV.isHermitian.isSymm hEpi₁

/-- Symmetry of `pt.Z₂` for any feasible point `pt` of a `DataConformingLQRSpec`. -/
theorem IsDataConformingLQRFeasible.isSymm_Z₂ {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hfeas : IsDataConformingLQRFeasible spec pt) :
    pt.Z₂.IsSymm := by
  obtain ⟨-, -, -, hEpi₂⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  exact isSymm_of_crossGainEpigraphLMI hEpi₂

/-- Symmetry of `pt.Z₃` for any feasible point `pt` of a `DataConformingLQRSpec`. -/
theorem IsDataConformingLQRFeasible.isSymm_Z₃ {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hfeas : IsDataConformingLQRFeasible spec pt) :
    pt.Z₃.IsSymm := by
  obtain ⟨-, -, hEpi₃, -⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  exact isSymm_of_precisionEpigraphLMI hEpi₃

/-- Loewner lower bound `designCov pt.Σ pt.gain spec.V ≤ pt.Z₁` for any feasible point `pt`
of a valid `DataConformingLQRSpec`. -/
theorem IsDataConformingLQRFeasible.designCov_le_Z₁ {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt) :
    designCov pt.«Σ» pt.gain spec.V ≤ pt.Z₁ := by
  have hZ₁ : pt.Z₁.IsSymm := hfeas.isSymm_Z₁ hspec
  obtain ⟨⟨-, -, hV, -⟩, -, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  obtain ⟨⟨hSigma, -, -⟩, hEpi₁, -, -⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  rw [RobustLQRPoint.gain_eq]
  exact (posSemidef_designCovEpigraphLMI_iff pt.L hSigma hV.isHermitian.isSymm hZ₁).mp hEpi₁

/-- Loewner lower bound `pt.Σ⁻¹ ≤ pt.Z₃` for any feasible point `pt` of a
`DataConformingLQRSpec`. -/
theorem IsDataConformingLQRFeasible.inv_sigma_le_Z₃ {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hfeas : IsDataConformingLQRFeasible spec pt) :
    pt.«Σ»⁻¹ ≤ pt.Z₃ := by
  have hZ₃ : pt.Z₃.IsSymm := hfeas.isSymm_Z₃
  obtain ⟨⟨hSigma, -, -⟩, -, hEpi₃, -⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  exact (posSemidef_precisionEpigraphLMI_iff hSigma hZ₃).mp hEpi₃

/-- Loewner lower bound
`(pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.Σ *`
`(pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ ≤ pt.Z₂` for any feasible point `pt` of a
`DataConformingLQRSpec`. -/
theorem IsDataConformingLQRFeasible.crossGainQuad_le_Z₂ {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hfeas : IsDataConformingLQRFeasible spec pt) :
    (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
        (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ ≤ pt.Z₂ := by
  have hZ₂ : pt.Z₂.IsSymm := hfeas.isSymm_Z₂
  obtain ⟨⟨hSigma, -, -⟩, -, -, hEpi₂⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  rw [RobustLQRPoint.gain_eq, ← crossGainQuad_eq_of_gain hSigma]
  exact (posSemidef_crossGainEpigraphLMI_iff hSigma hZ₂).mp hEpi₂

/-- Linear SDP objective of the Data-Conforming Robust LQR problem:
`robustLQRObjective spec.toRobustLQRSpec pt.toRobustLQRPoint +`
`γ * (tr(Γ_{data}⁻¹ Z₁) + tr(V⁻¹ Z₂) + tr(Σ_{data} Z₃))`. -/
noncomputable def dataConformingObjective {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : DataConformingLQRPoint rx ru) : ℝ :=
  robustLQRObjective spec.toRobustLQRSpec pt.toRobustLQRPoint +
    spec.γ * ((spec.gammaData⁻¹ * pt.Z₁).trace + (spec.V⁻¹ * pt.Z₂).trace +
      (spec.S_data * pt.Z₃).trace)

/-- Definitional unfolding of `dataConformingObjective`. -/
theorem dataConformingObjective_def {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : DataConformingLQRPoint rx ru) :
    dataConformingObjective spec pt =
      robustLQRObjective spec.toRobustLQRSpec pt.toRobustLQRPoint +
        spec.γ * ((spec.gammaData⁻¹ * pt.Z₁).trace + (spec.V⁻¹ * pt.Z₂).trace +
          (spec.S_data * pt.Z₃).trace) := rfl

/-- Evaluation equation for `dataConformingObjective`. -/
@[simp, grind =]
theorem dataConformingObjective_eq {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : DataConformingLQRPoint rx ru) :
    dataConformingObjective spec pt =
      robustLQRObjective spec.toRobustLQRSpec pt.toRobustLQRPoint +
        spec.γ * ((spec.gammaData⁻¹ * pt.Z₁).trace + (spec.V⁻¹ * pt.Z₂).trace +
          (spec.S_data * pt.Z₃).trace) := rfl

/-- Relaxed Jeffreys-regularized Robust LQR objective obtained by substituting the exact Schur
complement lower bounds for `Z₁`, `Z₂`, and `Z₃` in terms of `pt = (Σ, L, Z₀)` and
`K = pt.gain`. -/
noncomputable def relaxedDataConformingObjective {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : RobustLQRPoint rx ru) : ℝ :=
  robustLQRObjective spec.toRobustLQRSpec pt +
    spec.γ * ((spec.gammaData⁻¹ * designCov pt.«Σ» pt.gain spec.V).trace +
      (spec.V⁻¹ * ((pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
        (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ)).trace +
      (spec.S_data * pt.«Σ»⁻¹).trace)

/-- Definitional unfolding of `relaxedDataConformingObjective`. -/
theorem relaxedDataConformingObjective_def {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : RobustLQRPoint rx ru) :
    relaxedDataConformingObjective spec pt =
      robustLQRObjective spec.toRobustLQRSpec pt +
        spec.γ * ((spec.gammaData⁻¹ * designCov pt.«Σ» pt.gain spec.V).trace +
          (spec.V⁻¹ * ((pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
            (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ)).trace +
          (spec.S_data * pt.«Σ»⁻¹).trace) := rfl

/-- Evaluation equation for `relaxedDataConformingObjective`. -/
@[simp, grind =]
theorem relaxedDataConformingObjective_eq {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : RobustLQRPoint rx ru) :
    relaxedDataConformingObjective spec pt =
      robustLQRObjective spec.toRobustLQRSpec pt +
        spec.γ * ((spec.gammaData⁻¹ * designCov pt.«Σ» pt.gain spec.V).trace +
          (spec.V⁻¹ * ((pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
            (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ)).trace +
          (spec.S_data * pt.«Σ»⁻¹).trace) := rfl

/-- Epigraph upper bound: for any feasible point `pt` of a valid `DataConformingLQRSpec`,
`dataConformingObjective spec pt` upper-bounds
`relaxedDataConformingObjective spec pt.toRobustLQRPoint`. -/
theorem dataConformingObjective_ge_relaxed {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt) :
    relaxedDataConformingObjective spec pt.toRobustLQRPoint ≤
      dataConformingObjective spec pt := by
  have hSd : spec.S_data.PosDef := hspec.posDef_S_data
  have h1 : designCov pt.«Σ» pt.gain spec.V ≤ pt.Z₁ := hfeas.designCov_le_Z₁ hspec
  have h2 : (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
      (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ ≤ pt.Z₂ := hfeas.crossGainQuad_le_Z₂
  have h3 : pt.«Σ»⁻¹ ≤ pt.Z₃ := hfeas.inv_sigma_le_Z₃
  obtain ⟨⟨-, -, hV, -⟩, hGamma, hγ⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  have htr1 : (spec.gammaData⁻¹ * designCov pt.«Σ» pt.gain spec.V).trace ≤
      (spec.gammaData⁻¹ * pt.Z₁).trace :=
    trace_mul_le_trace_mul_of_le hGamma.inv.posSemidef h1
  have htr2 : (spec.V⁻¹ * ((pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
      (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ)).trace ≤ (spec.V⁻¹ * pt.Z₂).trace :=
    trace_mul_le_trace_mul_of_le hV.inv.posSemidef h2
  have htr3 : (spec.S_data * pt.«Σ»⁻¹).trace ≤ (spec.S_data * pt.Z₃).trace :=
    trace_mul_le_trace_mul_of_le hSd.posSemidef h3
  rw [relaxedDataConformingObjective_eq, dataConformingObjective_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (add_le_add htr1 htr2) htr3) hγ)

/-- Exact equality between `dataConformingObjective` and `relaxedDataConformingObjective` when
all three epigraph slack variables `Z₁`, `Z₂`, and `Z₃` attain their Schur lower bounds. -/
theorem dataConformingObjective_eq_relaxed {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : DataConformingLQRPoint rx ru)
    (hZ₁ : pt.Z₁ = designCov pt.«Σ» pt.gain spec.V)
    (hZ₂ : pt.Z₂ = (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
      (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ)
    (hZ₃ : pt.Z₃ = pt.«Σ»⁻¹) :
    dataConformingObjective spec pt =
      relaxedDataConformingObjective spec pt.toRobustLQRPoint := by
  rw [dataConformingObjective_eq, relaxedDataConformingObjective_eq, hZ₁, hZ₂, hZ₃]

private lemma eq_of_posDef_of_le_of_trace_eq {m : Type*} [Fintype m]
    {A B C : Matrix m m ℝ} (hA : A.PosDef) (hBC : B ≤ C)
    (htr : (A * B).trace = (A * C).trace) :
    B = C := by
  classical
  have hD : (C - B).PosSemidef := Matrix.le_iff.mp hBC
  let S : Matrix m m ℝ := CFC.sqrt A
  let R : Matrix m m ℝ := CFC.sqrt (C - B)
  have hS_sq : S * S = A := by simpa [S, sq] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hR_sq : R * R = C - B := by simpa [R, sq] using CFC.sq_sqrt (C - B) hD.nonneg
  have hS_herm : Sᴴ = S := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hR_herm : Rᴴ = R := (CFC.sqrt_nonneg (C - B)).posSemidef.isHermitian
  have hSR_tr : ((S * R)ᴴ * (S * R)).trace = 0 := by
    calc ((S * R)ᴴ * (S * R)).trace
        = (R * S * (S * R)).trace := by rw [Matrix.conjTranspose_mul, hS_herm, hR_herm]
      _ = (R * (S * S) * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * A * R).trace := by rw [hS_sq]
      _ = (R * (R * A)).trace := Matrix.trace_mul_comm (R * A) R
      _ = ((R * R) * A).trace := by rw [← Matrix.mul_assoc]
      _ = (A * (R * R)).trace := Matrix.trace_mul_comm (R * R) A
      _ = (A * (C - B)).trace := by rw [hR_sq]
      _ = (A * C).trace - (A * B).trace := by rw [Matrix.mul_sub, Matrix.trace_sub]
      _ = 0 := sub_eq_zero.mpr htr.symm
  have hSR : S * R = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hSR_tr
  have hAR : A * R = 0 := by
    calc A * R
        = S * S * R := by rw [hS_sq]
      _ = S * (S * R) := Matrix.mul_assoc S S R
      _ = 0 := by rw [hSR, mul_zero]
  have hdet : IsUnit A.det := IsUnit.mk0 A.det hA.det_pos.ne'
  have hR0 : R = 0 := by
    calc R
        = 1 * R := (one_mul R).symm
      _ = (A⁻¹ * A) * R := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = A⁻¹ * (A * R) := Matrix.mul_assoc A⁻¹ A R
      _ = 0 := by rw [hAR, mul_zero]
  have hCB0 : C - B = 0 := by rw [← hR_sq, hR0, zero_mul]
  exact (sub_eq_zero.mp hCB0).symm

/-- When `0 < spec.γ`, a feasible point `pt` achieves the relaxed Jeffreys objective if and
only if all three epigraph constraints are active (`Z₁, Z₂, Z₃` equal their Schur lower
bounds). -/
theorem dataConformingObjective_eq_relaxed_iff {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt)
    (hγ : 0 < spec.γ) :
    dataConformingObjective spec pt =
        relaxedDataConformingObjective spec pt.toRobustLQRPoint ↔
      pt.Z₁ = designCov pt.«Σ» pt.gain spec.V ∧
        pt.Z₂ = (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
          (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ ∧
        pt.Z₃ = pt.«Σ»⁻¹ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ dataConformingObjective_eq_relaxed spec pt h1 h2 h3⟩
  have hSd : spec.S_data.PosDef := hspec.posDef_S_data
  have hle1 : designCov pt.«Σ» pt.gain spec.V ≤ pt.Z₁ := hfeas.designCov_le_Z₁ hspec
  have hle2 : (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
      (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ ≤ pt.Z₂ := hfeas.crossGainQuad_le_Z₂
  have hle3 : pt.«Σ»⁻¹ ≤ pt.Z₃ := hfeas.inv_sigma_le_Z₃
  obtain ⟨⟨-, -, hV, -⟩, hGamma, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  have htr1 : (spec.gammaData⁻¹ * designCov pt.«Σ» pt.gain spec.V).trace ≤
      (spec.gammaData⁻¹ * pt.Z₁).trace :=
    trace_mul_le_trace_mul_of_le hGamma.inv.posSemidef hle1
  have htr2 : (spec.V⁻¹ * ((pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
      (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ)).trace ≤ (spec.V⁻¹ * pt.Z₂).trace :=
    trace_mul_le_trace_mul_of_le hV.inv.posSemidef hle2
  have htr3 : (spec.S_data * pt.«Σ»⁻¹).trace ≤ (spec.S_data * pt.Z₃).trace :=
    trace_mul_le_trace_mul_of_le hSd.posSemidef hle3
  rw [dataConformingObjective_eq, relaxedDataConformingObjective_eq] at heq
  have hmul : spec.γ * ((spec.gammaData⁻¹ * pt.Z₁).trace + (spec.V⁻¹ * pt.Z₂).trace +
      (spec.S_data * pt.Z₃).trace) =
      spec.γ * ((spec.gammaData⁻¹ * designCov pt.«Σ» pt.gain spec.V).trace +
        (spec.V⁻¹ * ((pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
          (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ)).trace +
        (spec.S_data * pt.«Σ»⁻¹).trace) := by
    linarith
  have hsum := mul_left_cancel₀ hγ.ne' hmul
  have heq1 : (spec.gammaData⁻¹ * designCov pt.«Σ» pt.gain spec.V).trace =
      (spec.gammaData⁻¹ * pt.Z₁).trace := by linarith
  have heq2 : (spec.V⁻¹ * ((pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * pt.«Σ» *
      (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ)).trace =
      (spec.V⁻¹ * pt.Z₂).trace := by linarith
  have heq3 : (spec.S_data * pt.«Σ»⁻¹).trace = (spec.S_data * pt.Z₃).trace := by linarith
  exact ⟨(eq_of_posDef_of_le_of_trace_eq hGamma.inv hle1 heq1).symm,
    (eq_of_posDef_of_le_of_trace_eq hV.inv hle2 heq2).symm,
    (eq_of_posDef_of_le_of_trace_eq hSd hle3 heq3).symm⟩

/-- Exact relation between the full Jeffreys divergence trace penalty
`tr(Γ_{data}⁻¹ Γ_{des} + Γ_{data} Γ_{des}⁻¹)` and the relaxed trace penalty in
`relaxedDataConformingObjective`, showing the `Σ_{data} ↦ Σ` approximation in the cross-gain
term and the constant residual `tr(V⁻¹ (M_{data} - H_{data}ᵀ Σ_{data}⁻¹ H_{data}))`. -/
theorem trace_jeffreys_eq_relaxed_add_residual {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : RobustLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec) (hSigma : pt.«Σ».PosDef) :
    (spec.gammaData⁻¹ * designCov pt.«Σ» pt.gain spec.V +
        spec.gammaData * (designCov pt.«Σ» pt.gain spec.V)⁻¹).trace =
      ((spec.gammaData⁻¹ * designCov pt.«Σ» pt.gain spec.V).trace +
        (spec.V⁻¹ * (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹) * spec.S_data *
          (pt.gain - spec.H_dataᵀ * spec.S_data⁻¹)ᵀ).trace +
        (spec.S_data * pt.«Σ»⁻¹).trace) +
      (spec.V⁻¹ * (spec.M_data - spec.H_dataᵀ * spec.S_data⁻¹ * spec.H_data)).trace := by
  have hSd : spec.S_data.PosDef := hspec.posDef_S_data
  obtain ⟨⟨-, -, hV, -⟩, -, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  rw [Matrix.trace_add, DataConformingLQRSpec.gammaData_eq,
    trace_gammaData_mul_inv_designCov_eq hSd hSigma hV spec.H_data spec.M_data pt.gain]
  ring

end DataConformingProblem

/-! ### 3. Vertex Gramian and State-Input Covariance Dominance (Corollary 1) -/

section Corollary1

/-- Closed-loop Lyapunov inequality satisfied at every vertex `i` by any feasible point `pt` of a
valid `DataConformingLQRSpec`. -/
theorem corollary1_lyapunov_ineq {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt) (i : Fin n) :
    (spec.sys.A i + spec.sys.B i * pt.gain) * pt.«Σ» *
        (spec.sys.A i + spec.sys.B i * pt.gain)ᵀ +
      spec.sys.B i * spec.V * (spec.sys.B i)ᵀ + spec.W ≤ pt.«Σ» := by
  obtain ⟨⟨-, -, hV, hW⟩, -, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  obtain ⟨⟨hSigma, -, hLMI⟩, -, -, -⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  rw [RobustLQRPoint.gain_eq]
  exact (posSemidef_lyapunovLMI_iff hSigma hV.isHermitian.isSymm
    hW.isHermitian.isSymm).mp (hLMI i)

/-- Closed-loop Lyapunov inequality satisfied uniformly across the entire polytopic uncertainty
set `spec.sys.uncertaintySet` by any feasible point `pt` of a valid `DataConformingLQRSpec`. -/
theorem corollary1_lyapunov_ineq_uncertaintySet {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt)
    {A : Matrix (Fin rx) (Fin rx) ℝ} {B : Matrix (Fin rx) (Fin ru) ℝ}
    (hAB : (A, B) ∈ spec.sys.uncertaintySet) :
    (A + B * pt.gain) * pt.«Σ» * (A + B * pt.gain)ᵀ + B * spec.V * Bᵀ + spec.W ≤ pt.«Σ» := by
  obtain ⟨⟨-, -, hV, hW⟩, -, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  obtain ⟨⟨hSigma, -, hLMI⟩, -, -, -⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  have hConv := posSemidef_lyapunovLMI_convexHull hSigma hV.posSemidef
    hW.isHermitian.isSymm hLMI hAB
  rw [RobustLQRPoint.gain_eq]
  exact (posSemidef_lyapunovLMI_iff hSigma hV.isHermitian.isSymm
    hW.isHermitian.isSymm).mp hConv

/-- Vertex controllability Gramian dominance: for any feasible point `pt` of a valid
`DataConformingLQRSpec` and any vertex `i` that is closed-loop Schur stable under `pt.gain`,
the actual vertex Gramian `vertexGramian (spec.sys.A i) (spec.sys.B i) pt.gain spec.V spec.W` is
bounded above in the Loewner order by `pt.Σ`. -/
theorem corollary1_gramian_upper_bound {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    {i : Fin n}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt)
    (hK : (spec.sys.A i + spec.sys.B i * pt.gain).IsSchurStable) :
    vertexGramian (spec.sys.A i) (spec.sys.B i) pt.gain spec.V spec.W ≤ pt.«Σ» := by
  obtain ⟨⟨-, -, hV, hW⟩, -, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  obtain ⟨⟨hSigma, -, hLMI⟩, -, -, -⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  rw [RobustLQRPoint.gain_eq] at hK ⊢
  exact vertexGramian_le_of_posSemidef_lyapunovLMI hSigma hV.isHermitian.isSymm
    hW.isHermitian.isSymm hK (hLMI i)

/-- Unconditional closed-loop Schur stability and vertex Gramian upper bound when `spec.W ≻ 0`. -/
theorem corollary1_gramian_upper_bound_of_posDef_noise {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt)
    (hW : spec.W.PosDef) (i : Fin n) :
    (spec.sys.A i + spec.sys.B i * pt.gain).IsSchurStable ∧
      vertexGramian (spec.sys.A i) (spec.sys.B i) pt.gain spec.V spec.W ≤ pt.«Σ» := by
  obtain ⟨⟨-, -, hV, -⟩, -, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  obtain ⟨⟨hSigma, -, hLMI⟩, -, -, -⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  have hK : (spec.sys.A i + spec.sys.B i * pt.gain).IsSchurStable := by
    rw [RobustLQRPoint.gain_eq]
    exact isSchurStable_of_posSemidef_lyapunovLMI hSigma hV.posSemidef hW (hLMI i)
  exact ⟨hK, corollary1_gramian_upper_bound hspec hfeas hK⟩

/-- Unconditional closed-loop Schur stability and vertex Gramian upper bound when vertex `i`
is stabilizable. -/
theorem corollary1_gramian_upper_bound_of_isStabilizable {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt)
    (i : Fin n) (hStab : Matrix.IsStabilizable (spec.sys.A i) (-spec.sys.B i)) :
    (spec.sys.A i + spec.sys.B i * pt.gain).IsSchurStable ∧
      vertexGramian (spec.sys.A i) (spec.sys.B i) pt.gain spec.V spec.W ≤ pt.«Σ» := by
  obtain ⟨⟨-, -, hV, hW⟩, -, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  obtain ⟨⟨hSigma, -, hLMI⟩, -, -, -⟩ := isDataConformingLQRFeasible_iff.mp hfeas
  have hK : (spec.sys.A i + spec.sys.B i * pt.gain).IsSchurStable := by
    rw [RobustLQRPoint.gain_eq]
    exact isSchurStable_of_posSemidef_lyapunovLMI_of_isStabilizable hSigma hV hW hStab (hLMI i)
  exact ⟨hK, corollary1_gramian_upper_bound hspec hfeas hK⟩

/-- Loewner monotonicity of `S ↦ designCov S K V`. -/
theorem designCov_mono_left {rx ru : ℕ} (K : Matrix (Fin ru) (Fin rx) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ) {S₁ S₂ : Matrix (Fin rx) (Fin rx) ℝ}
    (hS : S₁ ≤ S₂) :
    designCov S₁ K V ≤ designCov S₂ K V := by
  have hfactor : stateInputCol 1 K * (S₂ - S₁) * (stateInputCol 1 K)ᵀ =
      Matrix.fromBlocks (S₂ - S₁) ((S₂ - S₁) * Kᵀ) (K * (S₂ - S₁)) (K * (S₂ - S₁) * Kᵀ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.mul_apply, Matrix.one_apply]
  have hsub_blocks : ∀ (A₁ A₂ : Matrix (Fin rx) (Fin rx) ℝ)
      (B₁ B₂ : Matrix (Fin rx) (Fin ru) ℝ) (C₁ C₂ : Matrix (Fin ru) (Fin rx) ℝ)
      (D₁ D₂ : Matrix (Fin ru) (Fin ru) ℝ),
      Matrix.fromBlocks A₂ B₂ C₂ D₂ - Matrix.fromBlocks A₁ B₁ C₁ D₁ =
        Matrix.fromBlocks (A₂ - A₁) (B₂ - B₁) (C₂ - C₁) (D₂ - D₁) := by
    intro A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have hdiff : designCov S₂ K V - designCov S₁ K V =
      stateInputCol 1 K * (S₂ - S₁) * (stateInputCol 1 K)ᵀ := by
    rw [hfactor, designCov_def, designCov_def, hsub_blocks, Matrix.fromBlocks_inj]
    refine ⟨rfl, (Matrix.sub_mul S₂ S₁ Kᵀ).symm, (Matrix.mul_sub K S₂ S₁).symm, ?_⟩
    rw [add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [Matrix.le_iff, hdiff]
  have hpsd : (S₂ - S₁).PosSemidef := Matrix.le_iff.mp hS
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpsd.mul_mul_conjTranspose_same (stateInputCol 1 K)

/-- State-input covariance concentration (`Γ_{true} ≤ Γ_{des}`): under closed-loop Schur
stability at vertex `i`, the true closed-loop state-input covariance
`designCov (vertexGramian (spec.sys.A i) (spec.sys.B i) pt.gain spec.V spec.W) pt.gain spec.V`
is dominated in the Loewner order by `designCov pt.Σ pt.gain spec.V`. -/
theorem corollary1_designCov_upper_bound {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : DataConformingLQRPoint rx ru}
    {i : Fin n}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsDataConformingLQRFeasible spec pt)
    (hK : (spec.sys.A i + spec.sys.B i * pt.gain).IsSchurStable) :
    designCov (vertexGramian (spec.sys.A i) (spec.sys.B i) pt.gain spec.V spec.W)
        pt.gain spec.V ≤
      designCov pt.«Σ» pt.gain spec.V :=
  designCov_mono_left pt.gain spec.V (corollary1_gramian_upper_bound hspec hfeas hK)

end Corollary1

/-! ### 4. Feasibility Preservation Under Data-Conforming Regularization (Corollary 2) -/

section Corollary2

/-- Canonical lift of a Robust LQR point `pt = (Σ, L, Z₀)` to a Data-Conforming Robust LQR
point by setting `Z₁`, `Z₂`, and `Z₃` to their exact Schur complement lower bounds. -/
noncomputable def liftRobustToDataConforming {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : RobustLQRPoint rx ru) :
    DataConformingLQRPoint rx ru where
  toRobustLQRPoint := pt
  Z₁ := designCov pt.«Σ» pt.gain spec.V
  Z₂ := (pt.L - spec.H_dataᵀ * spec.S_data⁻¹ * pt.«Σ») * pt.«Σ»⁻¹ *
    (pt.L - spec.H_dataᵀ * spec.S_data⁻¹ * pt.«Σ»)ᵀ
  Z₃ := pt.«Σ»⁻¹

/-- Definitional unfolding of `liftRobustToDataConforming`. -/
theorem liftRobustToDataConforming_def {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : RobustLQRPoint rx ru) :
    liftRobustToDataConforming spec pt =
      { toRobustLQRPoint := pt
        Z₁ := designCov pt.«Σ» pt.gain spec.V
        Z₂ := (pt.L - spec.H_dataᵀ * spec.S_data⁻¹ * pt.«Σ») * pt.«Σ»⁻¹ *
          (pt.L - spec.H_dataᵀ * spec.S_data⁻¹ * pt.«Σ»)ᵀ
        Z₃ := pt.«Σ»⁻¹ } := rfl

@[simp, grind =]
theorem liftRobustToDataConforming_toRobustLQRPoint {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : RobustLQRPoint rx ru) :
    (liftRobustToDataConforming spec pt).toRobustLQRPoint = pt := rfl

@[simp, grind =]
theorem liftRobustToDataConforming_Z₁ {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : RobustLQRPoint rx ru) :
    (liftRobustToDataConforming spec pt).Z₁ = designCov pt.«Σ» pt.gain spec.V := rfl

@[simp, grind =]
theorem liftRobustToDataConforming_Z₂ {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : RobustLQRPoint rx ru) :
    (liftRobustToDataConforming spec pt).Z₂ =
      (pt.L - spec.H_dataᵀ * spec.S_data⁻¹ * pt.«Σ») * pt.«Σ»⁻¹ *
        (pt.L - spec.H_dataᵀ * spec.S_data⁻¹ * pt.«Σ»)ᵀ := rfl

@[simp, grind =]
theorem liftRobustToDataConforming_Z₃ {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) (pt : RobustLQRPoint rx ru) :
    (liftRobustToDataConforming spec pt).Z₃ = pt.«Σ»⁻¹ := rfl

/-- Any feasible point `pt` of the underlying Robust LQR problem lifts via
`liftRobustToDataConforming spec pt` to a feasible point of the Data-Conforming Robust LQR SDP. -/
theorem isDataConformingLQRFeasible_liftRobustToDataConforming {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n} {pt : RobustLQRPoint rx ru}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hfeas : IsRobustLQRFeasible spec.toRobustLQRSpec pt) :
    IsDataConformingLQRFeasible spec (liftRobustToDataConforming spec pt) := by
  obtain ⟨⟨-, -, hV, -⟩, -, -⟩ := isValidDataConformingLQRSpec_iff.mp hspec
  obtain ⟨hSigma, -, -⟩ := isRobustLQRFeasible_iff.mp hfeas
  have hSigmaSymm : pt.«Σ».IsSymm := hSigma.isHermitian.isSymm
  have hSigmaInvSymm : (pt.«Σ»⁻¹).IsSymm := hSigma.inv.isHermitian.isSymm
  have hZ₁Symm : (designCov pt.«Σ» pt.gain spec.V).IsSymm :=
    isSymm_designCov pt.gain hSigmaSymm hV.isHermitian.isSymm
  let D : Matrix (Fin ru) (Fin rx) ℝ := pt.L - spec.H_dataᵀ * spec.S_data⁻¹ * pt.«Σ»
  have hZ₂Symm : (D * pt.«Σ»⁻¹ * Dᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSigmaInvSymm.eq, Matrix.mul_assoc]
  have hSig : (liftRobustToDataConforming spec pt).«Σ» = pt.«Σ» := rfl
  have hL : (liftRobustToDataConforming spec pt).L = pt.L := rfl
  refine ⟨hfeas, ?_, ?_, ?_⟩
  · rw [liftRobustToDataConforming_Z₁, hSig, hL,
      posSemidef_designCovEpigraphLMI_iff pt.L hSigma hV.isHermitian.isSymm hZ₁Symm,
      ← RobustLQRPoint.gain_eq]
  · rw [liftRobustToDataConforming_Z₃, hSig,
      posSemidef_precisionEpigraphLMI_iff hSigma hSigmaInvSymm]
  · rw [liftRobustToDataConforming_Z₂, hSig, hL,
      posSemidef_crossGainEpigraphLMI_iff hSigma hZ₂Symm]

/-- `liftRobustToDataConforming spec pt` attains exact equality with
`relaxedDataConformingObjective spec pt`. -/
theorem dataConformingObjective_liftRobustToDataConforming {rx ru n : ℕ}
    (spec : DataConformingLQRSpec rx ru n) {pt : RobustLQRPoint rx ru}
    (hfeas : IsRobustLQRFeasible spec.toRobustLQRSpec pt) :
    dataConformingObjective spec (liftRobustToDataConforming spec pt) =
      relaxedDataConformingObjective spec pt := by
  obtain ⟨hSigma, -, -⟩ := isRobustLQRFeasible_iff.mp hfeas
  refine dataConformingObjective_eq_relaxed spec (liftRobustToDataConforming spec pt) rfl ?_ rfl
  rw [liftRobustToDataConforming_Z₂, crossGainQuad_eq_of_gain hSigma]
  simp [RobustLQRPoint.gain_eq]

/-- Feasibility transfer: if the underlying Robust LQR problem is feasible, then the
Data-Conforming Robust LQR problem is feasible as well. -/
theorem corollary2_feasibility_transfer {rx ru n : ℕ}
    {spec : DataConformingLQRSpec rx ru n}
    (hspec : IsValidDataConformingLQRSpec spec)
    (hex : ∃ pt : RobustLQRPoint rx ru, IsRobustLQRFeasible spec.toRobustLQRSpec pt) :
    ∃ pt' : DataConformingLQRPoint rx ru, IsDataConformingLQRFeasible spec pt' :=
  let ⟨pt, hfeas⟩ := hex
  ⟨liftRobustToDataConforming spec pt,
    isDataConformingLQRFeasible_liftRobustToDataConforming hspec hfeas⟩

end Corollary2

/-! ### 5. Non-Zero Mean Quadratic Cost Expansion and Certainty-Equivalence Mean (Remark 2) -/

section Remark2

/-- Stage quadratic cost `(xBar + dx)ᵀ Q (xBar + dx) + (uBar + K dx + dv)ᵀ R (uBar + K dx + dv)`
for a state-input pair decomposed into mean `(xBar, uBar)` and zero-mean fluctuations
`(dx, K dx + dv)`. -/
def shiftedQuadraticForm {rx ru : ℕ} (Q : Matrix (Fin rx) (Fin rx) ℝ)
    (R : Matrix (Fin ru) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    (dx : Fin rx → ℝ) (dv : Fin ru → ℝ) (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) : ℝ :=
  (xBar + dx) ⬝ᵥ (Q *ᵥ (xBar + dx)) +
    (uBar + K *ᵥ dx + dv) ⬝ᵥ (R *ᵥ (uBar + K *ᵥ dx + dv))

/-- Definitional unfolding of `shiftedQuadraticForm`. -/
theorem shiftedQuadraticForm_def {rx ru : ℕ} (Q : Matrix (Fin rx) (Fin rx) ℝ)
    (R : Matrix (Fin ru) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    (dx : Fin rx → ℝ) (dv : Fin ru → ℝ) (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) :
    shiftedQuadraticForm Q R K dx dv xBar uBar =
      (xBar + dx) ⬝ᵥ (Q *ᵥ (xBar + dx)) +
        (uBar + K *ᵥ dx + dv) ⬝ᵥ (R *ᵥ (uBar + K *ᵥ dx + dv)) := rfl

/-- Evaluation equation for `shiftedQuadraticForm`. -/
@[simp, grind =]
theorem shiftedQuadraticForm_eq {rx ru : ℕ} (Q : Matrix (Fin rx) (Fin rx) ℝ)
    (R : Matrix (Fin ru) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    (dx : Fin rx → ℝ) (dv : Fin ru → ℝ) (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) :
    shiftedQuadraticForm Q R K dx dv xBar uBar =
      (xBar + dx) ⬝ᵥ (Q *ᵥ (xBar + dx)) +
        (uBar + K *ᵥ dx + dv) ⬝ᵥ (R *ᵥ (uBar + K *ᵥ dx + dv)) := rfl

private lemma quad_add_of_isSymm {m : Type*} [Fintype m]
    {M : Matrix m m ℝ} (hM : M.IsSymm) (a b : m → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) =
      b ⬝ᵥ (M *ᵥ b) + 2 * ((M *ᵥ a) ⬝ᵥ b) + a ⬝ᵥ (M *ᵥ a) := by
  have hcomm : b ⬝ᵥ (M *ᵥ a) = (M *ᵥ a) ⬝ᵥ b := dotProduct_comm b (M *ᵥ a)
  have hsymm : a ⬝ᵥ (M *ᵥ b) = (M *ᵥ a) ⬝ᵥ b := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcomm, hsymm]
  ring

/-- Expansion of `shiftedQuadraticForm` for symmetric weights `Q` and `R` into zero-mean
quadratic terms, cross terms linear in `(dx, dv)`, and mean quadratic terms
`xBar ⬝ᵥ (Q *ᵥ xBar) + uBar ⬝ᵥ (R *ᵥ uBar)`. -/
theorem shiftedQuadraticForm_eq_decomposition {rx ru : ℕ}
    {Q : Matrix (Fin rx) (Fin rx) ℝ} {R : Matrix (Fin ru) (Fin ru) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (K : Matrix (Fin ru) (Fin rx) ℝ)
    (dx : Fin rx → ℝ) (dv : Fin ru → ℝ) (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) :
    shiftedQuadraticForm Q R K dx dv xBar uBar =
      (dx ⬝ᵥ (Q *ᵥ dx) + (K *ᵥ dx + dv) ⬝ᵥ (R *ᵥ (K *ᵥ dx + dv))) +
        2 * ((Q *ᵥ xBar + Kᵀ *ᵥ (R *ᵥ uBar)) ⬝ᵥ dx + (R *ᵥ uBar) ⬝ᵥ dv) +
        (xBar ⬝ᵥ (Q *ᵥ xBar) + uBar ⬝ᵥ (R *ᵥ uBar)) := by
  have hAssoc : uBar + K *ᵥ dx + dv = uBar + (K *ᵥ dx + dv) := add_assoc uBar (K *ᵥ dx) dv
  have hCross : (R *ᵥ uBar) ⬝ᵥ (K *ᵥ dx + dv) =
      (Kᵀ *ᵥ (R *ᵥ uBar)) ⬝ᵥ dx + (R *ᵥ uBar) ⬝ᵥ dv := by
    rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [shiftedQuadraticForm_eq, hAssoc, quad_add_of_isSymm hQ xBar dx,
    quad_add_of_isSymm hR uBar (K *ᵥ dx + dv), hCross, add_dotProduct, add_dotProduct]
  ring

/-- Antithetic fluctuation cancellation: averaging `shiftedQuadraticForm` over `(dx, dv)` and
`(-dx, -dv)` eliminates the linear cross terms identically, leaving the sum of the zero-mean
quadratic cost and the mean quadratic cost. -/
theorem shiftedQuadraticForm_symm_fluct {rx ru : ℕ}
    (Q : Matrix (Fin rx) (Fin rx) ℝ) (R : Matrix (Fin ru) (Fin ru) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ)
    (dx : Fin rx → ℝ) (dv : Fin ru → ℝ) (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) :
    (shiftedQuadraticForm Q R K dx dv xBar uBar +
        shiftedQuadraticForm Q R K (-dx) (-dv) xBar uBar) / 2 =
      (dx ⬝ᵥ (Q *ᵥ dx) + (K *ᵥ dx + dv) ⬝ᵥ (R *ᵥ (K *ᵥ dx + dv))) +
        (xBar ⬝ᵥ (Q *ᵥ xBar) + uBar ⬝ᵥ (R *ᵥ uBar)) := by
  have h1 : uBar + K *ᵥ (-dx) + (-dv) = uBar - (K *ᵥ dx + dv) := by
    rw [Matrix.mulVec_neg]
    abel
  have h2 : uBar + K *ᵥ dx + dv = uBar + (K *ᵥ dx + dv) := add_assoc uBar (K *ᵥ dx) dv
  rw [shiftedQuadraticForm_eq, shiftedQuadraticForm_eq, h1, h2]
  simp only [← sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  ring

/-- Certainty-equivalence steady-state mean equilibrium relation
`xBar = (A + B K) *ᵥ xBar + B *ᵥ uBar` for non-zero mean state-input distributions. -/
def IsCertaintyEquivalenceMeanEq {rx ru : ℕ} (A : Matrix (Fin rx) (Fin rx) ℝ)
    (B : Matrix (Fin rx) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) : Prop :=
  xBar = (A + B * K) *ᵥ xBar + B *ᵥ uBar

/-- Definitional unfolding of `IsCertaintyEquivalenceMeanEq`. -/
theorem isCertaintyEquivalenceMeanEq_def {rx ru : ℕ} (A : Matrix (Fin rx) (Fin rx) ℝ)
    (B : Matrix (Fin rx) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) :
    IsCertaintyEquivalenceMeanEq A B K xBar uBar =
      (xBar = (A + B * K) *ᵥ xBar + B *ᵥ uBar) := rfl

/-- Characterization of `IsCertaintyEquivalenceMeanEq`. -/
@[simp, grind =]
theorem isCertaintyEquivalenceMeanEq_iff {rx ru : ℕ} (A : Matrix (Fin rx) (Fin rx) ℝ)
    (B : Matrix (Fin rx) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) :
    IsCertaintyEquivalenceMeanEq A B K xBar uBar ↔
      xBar = (A + B * K) *ᵥ xBar + B *ᵥ uBar :=
  Iff.rfl

/-- Linear system reformulation `(1 - (A + B * K)) *ᵥ xBar = B *ᵥ uBar` of the
certainty-equivalence mean equilibrium condition. -/
theorem certaintyEquivalenceMeanEq_iff_sub_mulVec {rx ru : ℕ}
    (A : Matrix (Fin rx) (Fin rx) ℝ) (B : Matrix (Fin rx) (Fin ru) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) :
    IsCertaintyEquivalenceMeanEq A B K xBar uBar ↔
      (1 - (A + B * K)) *ᵥ xBar = B *ᵥ uBar := by
  rw [isCertaintyEquivalenceMeanEq_iff, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_iff_eq_add', eq_comm]

private lemma isUnit_det_one_sub_of_isSchurStable {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSchurStable) :
    IsUnit (1 - M).det := by
  classical
  have hinj : Function.Injective (1 - M).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hMv : M *ᵥ v = v := by
      have hv' : v - M *ᵥ v = 0 := by
        simpa [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec] using hv
      exact (sub_eq_zero.mp hv').symm
    have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hMv, ih]
    ext i
    have htend0 : Tendsto (fun k : ℕ ↦ ((M ^ k) *ᵥ v) i) atTop (𝓝 0) := by
      have hM' : Tendsto (fun k : ℕ ↦ M ^ k) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp hM
      have hentry : ∀ j : Fin m, Tendsto (fun k : ℕ ↦ (M ^ k) i j) atTop (𝓝 0) := fun j ↦ by
        simpa using (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM') i)) j
      have hsum : ∀ s : Finset (Fin m),
          Tendsto (fun k : ℕ ↦ ∑ j ∈ s, (M ^ k) i j * v j) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simpa [Finset.sum_insert ha] using ((hentry a).mul_const (v a)).add ih
      simpa [Matrix.mulVec, dotProduct] using hsum Finset.univ
    have htendv : Tendsto (fun k : ℕ ↦ ((M ^ k) *ᵥ v) i) atTop (𝓝 (v i)) :=
      tendsto_const_nhds.congr fun k ↦ (congr_fun (hpow k) i).symm
    exact tendsto_nhds_unique htendv htend0
  have hsurj : Function.Surjective (1 - M).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  choose cols hcols using fun j : Fin m ↦ hsurj (Pi.single j 1)
  let N : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ cols j i
  have hmul : (1 - M) * N = 1 := by
    ext i j
    have hij := congr_fun (hcols j) i
    calc ((1 - M) * N) i j
        = ∑ k : Fin m, (1 - M) i k * cols j k := by simp [N, Matrix.mul_apply]
      _ = (1 - M).mulVecLin (cols j) i := rfl
      _ = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
          rw [hij, Pi.single_apply]
          simp [Matrix.one_apply]
  exact IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

/-- Explicit equilibrium state solution `xBar = (1 - (A + B * K))⁻¹ *ᵥ (B *ᵥ uBar)` whenever
`A + B * K` is Schur stable. -/
theorem certaintyEquivalenceMeanEq_iff_eq_inv_mulVec {rx ru : ℕ}
    {A : Matrix (Fin rx) (Fin rx) ℝ} (B : Matrix (Fin rx) (Fin ru) ℝ)
    {K : Matrix (Fin ru) (Fin rx) ℝ}
    (hK : (A + B * K).IsSchurStable)
    (xBar : Fin rx → ℝ) (uBar : Fin ru → ℝ) :
    IsCertaintyEquivalenceMeanEq A B K xBar uBar ↔
      xBar = (1 - (A + B * K))⁻¹ *ᵥ (B *ᵥ uBar) := by
  rw [certaintyEquivalenceMeanEq_iff_sub_mulVec]
  have hdet : IsUnit (1 - (A + B * K)).det := isUnit_det_one_sub_of_isSchurStable hK
  constructor
  · intro h
    calc xBar
        = 1 *ᵥ xBar := (Matrix.one_mulVec xBar).symm
      _ = ((1 - (A + B * K))⁻¹ * (1 - (A + B * K))) *ᵥ xBar := by
          rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (1 - (A + B * K))⁻¹ *ᵥ ((1 - (A + B * K)) *ᵥ xBar) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (1 - (A + B * K))⁻¹ *ᵥ (B *ᵥ uBar) := by rw [h]
  · intro h
    calc (1 - (A + B * K)) *ᵥ xBar
        = (1 - (A + B * K)) *ᵥ ((1 - (A + B * K))⁻¹ *ᵥ (B *ᵥ uBar)) := by rw [h]
      _ = ((1 - (A + B * K)) * (1 - (A + B * K))⁻¹) *ᵥ (B *ᵥ uBar) :=
          Matrix.mulVec_mulVec _ _ _
      _ = 1 *ᵥ (B *ᵥ uBar) := by rw [Matrix.mul_nonsing_inv _ hdet]
      _ = B *ᵥ uBar := Matrix.one_mulVec _

end Remark2

/-! ### 6. Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness on a non-degenerate two-state, single-input, two-vertex polytopic
system with non-diagonal dynamics and non-zero empirical cross-covariance `H_{data}`: there exist a
valid `DataConformingLQRSpec 2 1 2` and a feasible `DataConformingLQRPoint 2 1` whose recovered
gain quadratically stabilizes the polytopic system and achieves exact relaxed-objective
equality. -/
theorem exists_validDataConformingLQRSpec_and_feasible :
    ∃ (spec : DataConformingLQRSpec 2 1 2) (pt : DataConformingLQRPoint 2 1),
      IsValidDataConformingLQRSpec spec ∧
        IsDataConformingLQRFeasible spec pt ∧
        IsQuadraticallyStabilizing spec.sys pt.gain 1 ((1 / 2 : ℝ) • 1) ∧
        dataConformingObjective spec pt =
          relaxedDataConformingObjective spec pt.toRobustLQRPoint := by
  let sys : PolytopicSystem 2 1 2 :=
    { A := fun k ↦ Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 / 2 : ℝ) else if k = 0 then 1 / 4 else -(1 / 4))
        else (if j = 0 then 0 else 1 / 2)
      B := fun _ ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (0 : ℝ) else 1 }
  let H_data : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (0 : ℝ) else 1 / 4
  let spec : DataConformingLQRSpec 2 1 2 :=
    { sys := sys
      Q := 1
      R := 1
      V := (1 / 4 : ℝ) • 1
      W := (1 / 4 : ℝ) • 1
      S_data := 1
      H_data := H_data
      M_data := 1
      γ := 1 }
  let pt₀ : RobustLQRPoint 2 1 :=
    { «Σ» := 1
      L := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (0 : ℝ) else -(1 / 2)
      Z₀ := (1 / 4 : ℝ) • 1 }
  have hV_pos : spec.V.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hW_pos : spec.W.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hRobSpec : IsValidRobustLQRSpec spec.toRobustLQRSpec :=
    ⟨Matrix.PosSemidef.one, Matrix.PosDef.one, hV_pos, hW_pos.posSemidef⟩
  have hGamma : spec.gammaData.PosDef := by
    have hSymm : spec.gammaData.IsSymm := by
      change (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) H_data H_dataᵀ
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm
      rw [Matrix.IsSymm, Matrix.fromBlocks_transpose]
      simp only [Matrix.transpose_one, Matrix.transpose_transpose]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun z hz ↦ ?_
    have hz_eq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
    rw [hz_eq, star_trivial, DataConformingLQRSpec.gammaData_eq, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hdot : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) ⬝ᵥ
        Sum.elim (spec.S_data *ᵥ (z ∘ Sum.inl) + spec.H_data *ᵥ (z ∘ Sum.inr))
          (spec.H_dataᵀ *ᵥ (z ∘ Sum.inl) + spec.M_data *ᵥ (z ∘ Sum.inr)) =
        (z (Sum.inl 0)) ^ 2 + (z (Sum.inl 1) + (1 / 4 : ℝ) * z (Sum.inr 0)) ^ 2 +
          (15 / 16 : ℝ) * (z (Sum.inr 0)) ^ 2 := by
      simp [spec, H_data, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hdot]
    have hsq2 : 0 ≤ (15 / 16 : ℝ) * (z (Sum.inr 0)) ^ 2 := by positivity
    by_cases hy : z (Sum.inr 0) = 0
    · have hx01 : z (Sum.inl 0) ≠ 0 ∨ z (Sum.inl 1) ≠ 0 := by
        by_contra hne
        push Not at hne
        apply hz
        ext idx
        rcases idx with i | j
        · fin_cases i <;> simp [hne.1, hne.2]
        · fin_cases j; exact hy
      rcases hx01 with h0 | h1
      · have hsq0 : 0 < (z (Sum.inl 0)) ^ 2 := sq_pos_of_ne_zero h0
        have hsq1 : 0 ≤ (z (Sum.inl 1) + (1 / 4 : ℝ) * z (Sum.inr 0)) ^ 2 := sq_nonneg _
        linarith
      · have hsq0 : 0 ≤ (z (Sum.inl 0)) ^ 2 := sq_nonneg _
        have hsq1 : 0 < (z (Sum.inl 1) + (1 / 4 : ℝ) * z (Sum.inr 0)) ^ 2 := by
          simpa [hy] using sq_pos_of_ne_zero h1
        linarith
    · have hsq0 : 0 ≤ (z (Sum.inl 0)) ^ 2 := sq_nonneg _
      have hsq1 : 0 ≤ (z (Sum.inl 1) + (1 / 4 : ℝ) * z (Sum.inr 0)) ^ 2 := sq_nonneg _
      have hsqy : 0 < (15 / 16 : ℝ) * (z (Sum.inr 0)) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero hy)
      linarith
  have hspec : IsValidDataConformingLQRSpec spec := ⟨hRobSpec, hGamma, zero_le_one⟩
  have hEpi₀ : (costEpigraphLMI pt₀.Z₀ pt₀.L pt₀.«Σ»).PosSemidef := by
    have hZ₀_symm : pt₀.Z₀.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (hV_pos.posSemidef.isHermitian)
    rw [posSemidef_costEpigraphLMI_iff Matrix.PosDef.one hZ₀_symm, Matrix.le_iff]
    have hzero : pt₀.Z₀ - (pt₀.L * pt₀.«Σ»⁻¹) * pt₀.«Σ» * (pt₀.L * pt₀.«Σ»⁻¹)ᵀ = 0 := by
      ext r c
      fin_cases r; fin_cases c
      simp [pt₀, Matrix.mul_apply, Function.swap]
      norm_num
    rw [hzero]
    exact Matrix.PosSemidef.zero
  have hLMI : ∀ i : Fin 2,
      (lyapunovLMI (spec.sys.A i) (spec.sys.B i) spec.V spec.W pt₀.«Σ» pt₀.L).PosSemidef := by
    intro i
    rw [posSemidef_lyapunovLMI_iff Matrix.PosDef.one
      (Matrix.isHermitian_iff_isSymm.mp hV_pos.isHermitian)
      (Matrix.isHermitian_iff_isSymm.mp hW_pos.isHermitian), Matrix.le_iff]
    have hsub : pt₀.«Σ» - ((spec.sys.A i + spec.sys.B i * (pt₀.L * pt₀.«Σ»⁻¹)) * pt₀.«Σ» *
        (spec.sys.A i + spec.sys.B i * (pt₀.L * pt₀.«Σ»⁻¹))ᵀ +
        spec.sys.B i * spec.V * (spec.sys.B i)ᵀ + spec.W) =
        Matrix.diagonal ![7 / 16, 1 / 2] := by
      fin_cases i <;>
      · ext r c
        fin_cases r <;> fin_cases c <;>
          simp [spec, sys, pt₀, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
        all_goals norm_num
    rw [hsub]
    exact Matrix.PosSemidef.diagonal fun r ↦ by fin_cases r <;> norm_num
  have hRobFeas : IsRobustLQRFeasible spec.toRobustLQRSpec pt₀ :=
    ⟨Matrix.PosDef.one, hEpi₀, hLMI⟩
  let pt := liftRobustToDataConforming spec pt₀
  have hFeas : IsDataConformingLQRFeasible spec pt :=
    isDataConformingLQRFeasible_liftRobustToDataConforming hspec hRobFeas
  have hQuad : IsQuadraticallyStabilizing spec.sys pt.gain 1 ((1 / 2 : ℝ) • 1) := by
    refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), fun i ↦ ?_⟩
    rw [Matrix.le_iff]
    let X : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then (1 / 2 : ℝ) else if i = 0 then -(1 / 4) else 1 / 4
    have hdecomp : (1 - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
        (spec.sys.A i + spec.sys.B i * pt.gain)ᵀ * 1 *
          (spec.sys.A i + spec.sys.B i * pt.gain) =
        Xᴴ * X + Matrix.diagonal ![0, 3 / 8] := by
      fin_cases i <;>
      · ext r c
        fin_cases r <;> fin_cases c <;>
          simp [X, pt, pt₀, spec, sys, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
        all_goals norm_num
    rw [hdecomp]
    exact (Matrix.posSemidef_conjTranspose_mul_self X).add
      (Matrix.PosSemidef.diagonal fun r ↦ by fin_cases r <;> norm_num)
  exact ⟨spec, pt, hspec, hFeas, hQuad,
    dataConformingObjective_liftRobustToDataConforming spec hRobFeas⟩

end NonVacuity

end Papers.arxiv_2411_16566
