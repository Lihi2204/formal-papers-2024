module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2412_18950.SpodFrtoOptimality
public import Papers.arxiv_2412_18950.SpodFotrOptimality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# sPOD-Galerkin FRTO/FOTR Non-Commutativity, Witnesses, and Section 3.2 Counterexamples

Formalization of canonical `C²` isometric rotation sPOD carriers, Section 3.2 source-discrepancy
counterexamples, a non-degenerate intended-domain FRTO optimality witness, and the Remark 3.3
structural comparison and bidirectional non-commutativity between the first-reduce-then-optimize
(FRTO) and first-optimize-then-reduce (FOTR) sPOD-Galerkin frameworks in Breiten, Burela, and
Schulze (`arXiv:2412.18950v1`, lines 428–517).

## Main declarations

- Canonical `C²` isometric rotation carriers: `spodRotT`, `spodRotDT`, `spodRotDDT`, `spodRotU`,
  `hasDerivAt_spodRotT`, `hasDerivAt_spodRotDT`, `spodRotT_transpose_mul_self`,
  `spodRotU_transpose_mul_self`, `spodRot_spodM1`, `spodRot_spodM2`, `spodRot_spodN`,
  `spodRot3T`, `spodRot3DT`, `spodRot3DDT`, `spodRot3U`, `hasDerivAt_spodRot3T`,
  `hasDerivAt_spodRot3DT`, `spodRot3T_transpose_mul_self`, `spodRot3U_transpose_mul_self`.
- Section 3.2 source-discrepancy counterexamples: `spodFrtoE12Printed`,
  `spodFrtoE12_undotted_z_counterexample`, `spodFrto_eq19_and_line428_typo_counterexample`,
  `spodFrto_two_frame_init_counterexample`.
- Non-degenerate FRTO optimality witness: `exists_nontrivial_spodFrtoOptimality_witness`.
- Remark 3.3 structural comparison & bidirectional non-commutativity:
  `isSpodFrtoAdjointODEAt_smul_of_eq_qd`, `isSpodFrtoAdjointODEAt_add_of_eq_qd`,
  `spodFotr_massMatrix_toBlocks₂₂_smul`, `spodFrtoE21_sub_control`,
  `isSpodFrtoAdjointTerminal_iff_eq_zero_of_posDef`, `spodFrtoGrad_sub_spodFotrGrad`,
  `spod_fotr_not_frto_witness`, `spod_frto_not_fotr_witness`, `spod_frto_fotr_noncommutativity`.

## Source correspondence

Anchored to `template.tex` (`arXiv:2412.18950v1`, lines 428–517):
- Section 3.2 (`\label{eq_def:OC_FRTO_sPODG_1}`–`\label{eq_def:OC_FRTO_sPODG_5}`):
  `exists_nontrivial_spodFrtoOptimality_witness`.
- Section 3.2 source-discrepancy counterexamples (lines 428, 444, 460, 482): demonstrates on
  genuine isometric sPOD carriers that (1) replacing `\dot{z}_s` by un-dotted `z_s` in the fifth
  term `- D_sᵀ M_{2,s} (D'_s z_s)` of `E_{12}` (line 460) violates Lagrangian amplitude
  stationarity (`spodFrtoE12_undotted_z_counterexample`); (2) replacing `\dot{a}_s` by un-dotted
  `a_s` in `((D_sᵀ)' a_s) M_{2,s} D_s` or `\dot{z}_s` by `\dot{a}_s` in `(N'_s \dot{a}_s) D_s` in
  `\label{eq_def:sPOD_galerkin_linear_adjoint_2}` (line 444), as well as the `-` sign on
  `\langle \dot{a}_{sa}, M_{1,s} h \rangle` in line 428, disagree with the true FRTO directional
  derivatives (`spodFrto_eq19_and_line428_typo_counterexample`); and (3) for `K = 2` frames,
  `a_s(0) = V_s(z_s(0))ᵀ q₀` in `\label{eq_def:OC_FRTO_sPODG_2}` (line 482) violates the
  multi-frame Gram condition `IsSpodGalerkinInit` (`spodFrto_two_frame_init_counterexample`).
- Remark 3.3 (lines 510–517): `isSpodFrtoAdjointODEAt_smul_of_eq_qd`,
  `isSpodFrtoAdjointODEAt_add_of_eq_qd`, `spodFotr_massMatrix_toBlocks₂₂_smul`,
  `spodFrtoE21_sub_control`, `isSpodFrtoAdjointTerminal_iff_eq_zero_of_posDef`,
  `spodFrtoGrad_sub_spodFotrGrad`, `spod_fotr_not_frto_witness`, `spod_frto_not_fotr_witness`,
  `spod_frto_fotr_noncommutativity`.
-/

public section

namespace Papers.arxiv_2412_18950

open MeasureTheory Set Filter
open scoped Matrix BigOperators Topology

/-! ### 1. Canonical `C²` Isometric Planar and 3D Rotation sPOD Carriers -/

/-- Single-frame (`κ = Fin 1`) planar orthogonal rotation family
`spodRotT _ z = [[cos z, -sin z], [sin z, cos z]]` on `ℝ²`. -/
noncomputable def spodRotT (_ : Fin 1) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos z, -Real.sin z], ![Real.sin z, Real.cos z]]

/-- First shift derivative `spodRotDT _ z = [[-sin z, -cos z], [cos z, -sin z]]` of `spodRotT`. -/
noncomputable def spodRotDT (_ : Fin 1) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-Real.sin z, -Real.cos z], ![Real.cos z, -Real.sin z]]

/-- Second shift derivative `spodRotDDT _ z = [[-cos z, sin z], [-sin z, -cos z]]` of `spodRotT`. -/
noncomputable def spodRotDDT (_ : Fin 1) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-Real.cos z, Real.sin z], ![-Real.sin z, -Real.cos z]]

/-- Unit reference mode `spodRotU _ = [1, 0]ᵀ` in `ℝ^{2 × 1}` for the planar rotation carrier. -/
def spodRotU (_ : Fin 1) : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]

/-- Entrywise first shift-derivative certificate `HasDerivAt` for `spodRotT`. -/
theorem hasDerivAt_spodRotT (k : Fin 1) (z : ℝ) (x y : Fin 2) :
    HasDerivAt (fun s ↦ spodRotT k s x y) (spodRotDT k z x y) z := by
  fin_cases x <;> fin_cases y <;>
    first | exact Real.hasDerivAt_cos z | exact Real.hasDerivAt_sin z |
      exact (Real.hasDerivAt_sin z).neg

/-- Entrywise second shift-derivative certificate `HasDerivAt` for `spodRotDT`. -/
theorem hasDerivAt_spodRotDT (k : Fin 1) (z : ℝ) (x y : Fin 2) :
    HasDerivAt (fun s ↦ spodRotDT k s x y) (spodRotDDT k z x y) z := by
  fin_cases x <;> fin_cases y <;>
    first | exact Real.hasDerivAt_cos z | exact (Real.hasDerivAt_sin z).neg |
      exact (Real.hasDerivAt_cos z).neg.congr_deriv (neg_neg _)

/-- `spodRotT k z` is an orthogonal/isometric transformation on `ℝ²` for every `k` and `z`. -/
@[simp] theorem spodRotT_transpose_mul_self (k : Fin 1) (z : ℝ) :
    (spodRotT k z)ᵀ * spodRotT k z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spodRotT, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.cos_sq_add_sin_sq z]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq z]

/-- Orthonormality `(spodRotU k)ᵀ * spodRotU k = 1` of the planar reference mode. -/
@[simp] theorem spodRotU_transpose_mul_self (k : Fin 1) : (spodRotU k)ᵀ * spodRotU k = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [spodRotU, Matrix.mul_apply, Fin.sum_univ_two]

/-- Unit state mass matrix `M_{1,s}(V(z)) = 1` on the planar rotation sPOD carrier. -/
@[simp] theorem spodRot_spodM1 (z : Fin 1 → ℝ) :
    spodM1 (spodBasisMatrix spodRotT spodRotU z) = 1 :=
  spodM1_eq_one_of_subsingleton spodRotT spodRotU z
    (fun k ↦ spodRotT_transpose_mul_self k (z k)) spodRotU_transpose_mul_self

/-- Unit derivative mass matrix `M_{2,s}(W(z)) = 1` on the planar rotation sPOD carrier. -/
@[simp] theorem spodRot_spodM2 (z : Fin 1 → ℝ) :
    spodM2 (spodDerivBasisMatrix spodRotDT spodRotU z) = 1 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; fin_cases k₁; fin_cases i₁; fin_cases k₂; fin_cases i₂
  simp [spodM2_apply, spodDerivBasisMatrix_apply, spodRotDT, spodRotU, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  nlinarith [Real.sin_sq_add_cos_sq (z 0)]

/-- Orthogonality `N_s(V(z), W(z)) = 0` between shifted mode and tangent vector on `spodRotT`. -/
@[simp] theorem spodRot_spodN (z : Fin 1 → ℝ) :
    spodN (spodBasisMatrix spodRotT spodRotU z)
      (spodDerivBasisMatrix spodRotDT spodRotU z) = 0 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; fin_cases k₁; fin_cases i₁; fin_cases k₂; fin_cases i₂
  simp [spodN_apply, spodBasisMatrix_apply, spodDerivBasisMatrix_apply, spodRotT, spodRotDT,
    spodRotU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma spodRot_M1DerivTensor (z : Fin 1 → ℝ) :
    spodM1DerivTensor (spodBasisMatrix spodRotT spodRotU z)
      (spodDerivBasisMatrix spodRotDT spodRotU z) = 0 := by
  ext i j k; rw [spodM1DerivTensor_eq_of_spodN, spodRot_spodN]; simp

private lemma spodRot_M2DerivTensor (z : Fin 1 → ℝ) :
    spodM2DerivTensor (spodDerivBasisMatrix spodRotDT spodRotU z)
      (spodSecondDerivBasisMatrix spodRotDDT spodRotU z) = 0 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ k₃; fin_cases k₁; fin_cases i₁; fin_cases k₂; fin_cases i₂; fin_cases k₃
  simp [spodM2DerivTensor_apply, spodBilinDerivTensor_apply, Matrix.mul_apply, Fin.sum_univ_two,
    spodDerivBasisMatrix_apply, spodSecondDerivBasisMatrix_apply, spodRotDT, spodRotDDT, spodRotU,
    Matrix.mulVec, dotProduct]

private lemma spodRot_NDerivTensor (z : Fin 1 → ℝ) :
    spodNDerivTensor (spodBasisMatrix spodRotT spodRotU z)
      (spodDerivBasisMatrix spodRotDT spodRotU z)
      (spodSecondDerivBasisMatrix spodRotDDT spodRotU z) = 0 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ k₃; fin_cases k₁; fin_cases i₁; fin_cases k₂; fin_cases i₂; fin_cases k₃
  simp [spodNDerivTensor_apply, spodBilinDerivTensor_apply, Matrix.mul_apply, Fin.sum_univ_two,
    spodBasisMatrix_apply, spodDerivBasisMatrix_apply, spodSecondDerivBasisMatrix_apply, spodRotT,
    spodRotDT, spodRotDDT, spodRotU, Matrix.mulVec, dotProduct]

private lemma spodRot_NTransposeDerivTensor (z : Fin 1 → ℝ) :
    spodNTransposeDerivTensor (spodBasisMatrix spodRotT spodRotU z)
      (spodDerivBasisMatrix spodRotDT spodRotU z)
      (spodSecondDerivBasisMatrix spodRotDDT spodRotU z) = 0 := by
  rw [spodNTransposeDerivTensor_eq_transpose, spodRot_NDerivTensor]; rfl

/-- Single-frame (`κ = Fin 1`) 3D orthogonal rotation family rotating coordinates `(0, 1)` and
fixing coordinate `2` on `ℝ³`. -/
noncomputable def spodRot3T (_ : Fin 1) (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos z, -Real.sin z, 0], ![Real.sin z, Real.cos z, 0], ![0, 0, 1]]

/-- First shift derivative of `spodRot3T` on `ℝ³`. -/
noncomputable def spodRot3DT (_ : Fin 1) (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-Real.sin z, -Real.cos z, 0], ![Real.cos z, -Real.sin z, 0], ![0, 0, 0]]

/-- Second shift derivative of `spodRot3T` on `ℝ³`. -/
noncomputable def spodRot3DDT (_ : Fin 1) (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-Real.cos z, Real.sin z, 0], ![-Real.sin z, -Real.cos z, 0], ![0, 0, 0]]

/-- Unit reference mode `spodRot3U _ = [3/5, 0, 4/5]ᵀ` in `ℝ^{3 × 1}` for the 3D rotation carrier.
-/
noncomputable def spodRot3U (_ : Fin 1) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![3 / 5], ![0], ![4 / 5]]

/-- Entrywise first shift-derivative certificate `HasDerivAt` for `spodRot3T`. -/
theorem hasDerivAt_spodRot3T (k : Fin 1) (z : ℝ) (x y : Fin 3) :
    HasDerivAt (fun s ↦ spodRot3T k s x y) (spodRot3DT k z x y) z := by
  fin_cases x <;> fin_cases y <;>
    first | exact Real.hasDerivAt_cos z | exact Real.hasDerivAt_sin z |
      exact (Real.hasDerivAt_sin z).neg | exact hasDerivAt_const z _

/-- Entrywise second shift-derivative certificate `HasDerivAt` for `spodRot3DT`. -/
theorem hasDerivAt_spodRot3DT (k : Fin 1) (z : ℝ) (x y : Fin 3) :
    HasDerivAt (fun s ↦ spodRot3DT k s x y) (spodRot3DDT k z x y) z := by
  fin_cases x <;> fin_cases y <;>
    first | exact Real.hasDerivAt_cos z | exact (Real.hasDerivAt_sin z).neg |
      exact (Real.hasDerivAt_cos z).neg.congr_deriv (neg_neg _) | exact hasDerivAt_const z _

/-- `spodRot3T k z` is an orthogonal/isometric transformation on `ℝ³` for every `k` and `z`. -/
@[simp] theorem spodRot3T_transpose_mul_self (k : Fin 1) (z : ℝ) :
    (spodRot3T k z)ᵀ * spodRot3T k z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spodRot3T, Matrix.mul_apply, Fin.sum_univ_three]
  · nlinarith [Real.cos_sq_add_sin_sq z]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq z]

/-- Orthonormality `(spodRot3U k)ᵀ * spodRot3U k = 1` of the 3D reference mode `[3/5, 0, 4/5]ᵀ`. -/
@[simp] theorem spodRot3U_transpose_mul_self (k : Fin 1) : (spodRot3U k)ᵀ * spodRot3U k = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp [spodRot3U, Matrix.mul_apply, Fin.sum_univ_three]; norm_num

private lemma spodRot3_spodM1 (z : Fin 1 → ℝ) :
    spodM1 (spodBasisMatrix spodRot3T spodRot3U z) = 1 :=
  spodM1_eq_one_of_subsingleton spodRot3T spodRot3U z
    (fun k ↦ spodRot3T_transpose_mul_self k (z k)) spodRot3U_transpose_mul_self

private lemma spodRot3_spodN (z : Fin 1 → ℝ) :
    spodN (spodBasisMatrix spodRot3T spodRot3U z)
      (spodDerivBasisMatrix spodRot3DT spodRot3U z) = 0 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; fin_cases k₁; fin_cases i₁; fin_cases k₂; fin_cases i₂
  simp [spodN_apply, spodBasisMatrix_apply, spodDerivBasisMatrix_apply, spodRot3T, spodRot3DT,
    spodRot3U, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma spodRot3_spodM2_entry (z : Fin 1 → ℝ) :
    spodM2 (spodDerivBasisMatrix spodRot3DT spodRot3U z) ⟨0, 0⟩ ⟨0, 0⟩ = 9 / 25 := by
  simp [spodM2_apply, spodDerivBasisMatrix_apply, spodRot3DT, spodRot3U, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq (z 0)]

private lemma spodRot3_M1DerivTensor (z : Fin 1 → ℝ) :
    spodM1DerivTensor (spodBasisMatrix spodRot3T spodRot3U z)
      (spodDerivBasisMatrix spodRot3DT spodRot3U z) = 0 := by
  ext i j k; rw [spodM1DerivTensor_eq_of_spodN, spodRot3_spodN]; simp

private lemma spodRot3_M2DerivTensor (z : Fin 1 → ℝ) :
    spodM2DerivTensor (spodDerivBasisMatrix spodRot3DT spodRot3U z)
      (spodSecondDerivBasisMatrix spodRot3DDT spodRot3U z) = 0 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ k₃; fin_cases k₁; fin_cases i₁; fin_cases k₂; fin_cases i₂; fin_cases k₃
  simp [spodM2DerivTensor_apply, spodBilinDerivTensor_apply, Matrix.mul_apply, Fin.sum_univ_three,
    spodDerivBasisMatrix_apply, spodSecondDerivBasisMatrix_apply, spodRot3DT, spodRot3DDT,
    spodRot3U, Matrix.mulVec, dotProduct]

private lemma spodRot3_NDerivTensor (z : Fin 1 → ℝ) :
    spodNDerivTensor (spodBasisMatrix spodRot3T spodRot3U z)
      (spodDerivBasisMatrix spodRot3DT spodRot3U z)
      (spodSecondDerivBasisMatrix spodRot3DDT spodRot3U z) = 0 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ k₃; fin_cases k₁; fin_cases i₁; fin_cases k₂; fin_cases i₂; fin_cases k₃
  simp [spodNDerivTensor_apply, spodBilinDerivTensor_apply, Matrix.mul_apply, Fin.sum_univ_three,
    spodBasisMatrix_apply, spodDerivBasisMatrix_apply, spodSecondDerivBasisMatrix_apply, spodRot3T,
    spodRot3DT, spodRot3DDT, spodRot3U, Matrix.mulVec, dotProduct]

private lemma spodRot3_NTransposeDerivTensor (z : Fin 1 → ℝ) :
    spodNTransposeDerivTensor (spodBasisMatrix spodRot3T spodRot3U z)
      (spodDerivBasisMatrix spodRot3DT spodRot3U z)
      (spodSecondDerivBasisMatrix spodRot3DDT spodRot3U z) = 0 := by
  rw [spodNTransposeDerivTensor_eq_transpose, spodRot3_NDerivTensor]; rfl

private lemma single_mode_spodMassMatrix_posDef {m : Type*} [Fintype m]
    {V W : Matrix m (Sigma fun _ : Fin 1 ↦ Fin 1) ℝ}
    {a : Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ}
    (hM1 : spodM1 V = 1) (hN : spodN V W = 0)
    (hM2 : 0 < spodM2 W ⟨0, 0⟩ ⟨0, 0⟩) (ha : a ⟨0, 0⟩ ≠ 0) :
    (spodMassMatrix V W a).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (spodMassMatrix_isSymm V W a), fun v hv ↦ ?_⟩
  have hval : dotProduct (star v) (spodMassMatrix V W a *ᵥ v) =
      v (Sum.inl ⟨0, 0⟩) ^ 2 + spodM2 W ⟨0, 0⟩ ⟨0, 0⟩ * (a ⟨0, 0⟩ * v (Sum.inr 0)) ^ 2 := by
    simp [star_trivial, spodMassMatrix_def, hM1, hN, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_sigma, Matrix.mulVec, Matrix.mul_apply, spodAmpBlockDiag_apply]; ring
  rw [hval]
  by_cases hv1 : v (Sum.inl ⟨0, 0⟩) = 0
  · have hv2 : v (Sum.inr 0) ≠ 0 := fun hv2 ↦ hv (by
      ext (⟨k, i⟩ | k)
      · obtain rfl := Subsingleton.elim k 0; obtain rfl := Subsingleton.elim i 0; exact hv1
      · obtain rfl := Subsingleton.elim k 0; exact hv2)
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha hv2)]
  · linarith [sq_pos_of_ne_zero hv1, mul_nonneg hM2.le (sq_nonneg (a ⟨0, 0⟩ * v (Sum.inr 0)))]

private lemma spodRot_posDef (z : Fin 1 → ℝ) {a : Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ}
    (ha : a ⟨0, 0⟩ ≠ 0) :
    (spodMassMatrix (spodBasisMatrix spodRotT spodRotU z)
      (spodDerivBasisMatrix spodRotDT spodRotU z) a).PosDef :=
  single_mode_spodMassMatrix_posDef (spodRot_spodM1 z) (spodRot_spodN z)
    (by rw [spodRot_spodM2]; norm_num) ha

private lemma spodRot3_posDef (z : Fin 1 → ℝ) {a : Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ}
    (ha : a ⟨0, 0⟩ ≠ 0) :
    (spodMassMatrix (spodBasisMatrix spodRot3T spodRot3U z)
      (spodDerivBasisMatrix spodRot3DT spodRot3U z) a).PosDef :=
  single_mode_spodMassMatrix_posDef (spodRot3_spodM1 z) (spodRot3_spodN z)
    (by rw [spodRot3_spodM2_entry]; norm_num) ha

private lemma isSpodFrtoAdjointTerminal_of_zero {m κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ) {a_sa : Sigma ρ → ℝ} {z_sa : κ → ℝ}
    (ha : a_sa = 0) (hz : z_sa = 0) :
    IsSpodFrtoAdjointTerminal T_bar dT_bar U a_s z_s a_sa z_sa := by
  have he : Sum.elim a_sa z_sa = 0 := by ext (_ | _) <;> simp [ha, hz]
  rw [isSpodFrtoAdjointTerminal_iff, he, Matrix.mulVec_zero]

private lemma quad_integral_zero_one (a b c : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t + c * t ^ 2) = a + b / 2 + c / 3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ a * t + b / 2 * t ^ 2 + c / 3 * t ^ 3)
    (f' := fun t : ℝ ↦ a + b * t + c * t ^ 2)
    (fun t _ ↦ (((((hasDerivAt_id t).const_mul a).fun_add
      ((hasDerivAt_pow 2 t).const_mul (b / 2))).fun_add
      ((hasDerivAt_pow 3 t).const_mul (c / 3))).congr_deriv (by ring)))
    ((by fun_prop : Continuous fun t : ℝ ↦ a + b * t + c * t ^ 2).intervalIntegrable 0 1)
  rw [h]; ring

private lemma spodRot_const_state_sol {n_c : Type*} [Fintype n_c]
    (B : Matrix (Fin 2) n_c ℝ) (z₀ : Fin 1 → ℝ) :
    IsSpodGalerkinSol spodRotT spodRotDT spodRotU 0 B ![Real.cos (z₀ 0), Real.sin (z₀ 0)] z₀
      0 1 (fun _ _ ↦ 1) (fun _ ↦ z₀) := by
  refine isSpodGalerkinSol_of_hasDerivAt 0 0 (fun t _ ↦ hasDerivAt_const t _)
    (fun t _ ↦ hasDerivAt_const t _) (fun _ _ ↦ ?_) ?_
  · rw [isSpodGalerkinODEAt_iff]; simp [spodA1_def, spodA2_def]
  · rw [isSpodGalerkinInit_iff]; refine ⟨?_, rfl⟩
    ext ⟨k, i⟩; fin_cases k; fin_cases i
    simp [spodBasisMatrix_apply, spodRotT, spodRotU, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Fin.sum_univ_two]

/-! ### 2. Section 3.2 Source-Discrepancy Counterexamples -/

/-- Printed line 460 formula for `E_{12}`, identical to `spodFrtoE12` except using un-dotted `z_s`
in place of `dz_s` in the fifth term `- D_sᵀ M_{2,s} (D'_s z_s)`. -/
def spodFrtoE12Printed {m n_c κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ) : Matrix κ (Sigma ρ) ℝ :=
  let D := spodAmpBlockDiag a_s; let N := spodN V_s W_s
  spodTensorContractParam spodAmpTransposeDerivTensor da_s * Nᵀ +
    Dᵀ * spodTensorContractParam (spodNTransposeDerivTensor V_s W_s X_s) dz_s -
    spodTensorContractMid spodAmpTransposeDerivTensor (Nᵀ *ᵥ da_s) -
    spodTensorContractMid spodAmpTransposeDerivTensor (spodM2 W_s *ᵥ (D *ᵥ dz_s)) -
    Dᵀ * spodM2 W_s * spodTensorContractMid (spodAmpDerivTensor (ρ := ρ)) z_s +
    spodTensorContractMid spodAmpTransposeDerivTensor (spodA2 A V_s W_s *ᵥ a_s) +
    Dᵀ * spodA2 A V_s W_s + spodTensorContractMid spodAmpTransposeDerivTensor (W_sᵀ *ᵥ (B *ᵥ u))

/-- **Line 460 un-dotted `z_s` counterexample (`E_{12}`)**: on `(spodRotT, spodRotDT, spodRotDDT,
spodRotU)` with nonzero constant shift `z_s t = ![1]` (`dz_s = 0`), `spodFrtoE12 = 0` and the true
`IsSpodFrtoAdjointSol` makes `D_{a_s} L = 0`, whereas `spodFrtoE12Printed = -1 ≠ spodFrtoE12` and
the solution `(a_sa_p, z_sa)` of the printed adjoint terminal-value problem has directional
derivative `1 / 6 ≠ 0` along `h t = fun _ ↦ t` (`h 0 = 0`). -/
theorem spodFrtoE12_undotted_z_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1; let B₀ : Matrix (Fin 2) (Fin 1) ℝ := 0
    let z₀ : Fin 1 → ℝ := ![1]; let q₀ : Fin 2 → ℝ := ![Real.cos 1, Real.sin 1]
    let a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun _ _ ↦ 1
    let z_s : ℝ → Fin 1 → ℝ := fun _ ↦ z₀; let u : ℝ → Fin 1 → ℝ := 0
    let V₀ := spodBasisMatrix spodRotT spodRotU z₀
    let W₀ := spodDerivBasisMatrix spodRotDT spodRotU z₀
    let X₀ := spodSecondDerivBasisMatrix spodRotDDT spodRotU z₀
    let q_d : ℝ → Fin 2 → ℝ := fun _ ↦ V₀ *ᵥ (fun _ ↦ 1) - W₀ *ᵥ (fun _ ↦ 1)
    let a_sa : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := 0
    let z_sa : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 - t
    let a_sa_p : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ -(1 - t) ^ 2 / 2
    let h : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ t
    let dh : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun _ _ ↦ 1
    IsSpodGalerkinSol spodRotT spodRotDT spodRotU 0 B₀ q₀ z₀ u 1 a_s z_s ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (spodMassMatrix V₀ W₀ (a_s t)).PosDef) ∧
      spodFrtoE12 V₀ W₀ X₀ 0 B₀ 0 (a_s 0) 0 0 = 0 ∧
      spodFrtoE12Printed V₀ W₀ X₀ 0 B₀ 0 (a_s 0) 0 z₀ 0 0 ⟨0, 0⟩ = -1 ∧
      spodFrtoE12Printed V₀ W₀ X₀ 0 B₀ 0 (a_s 0) 0 z₀ 0 ≠
        spodFrtoE12 V₀ W₀ X₀ 0 B₀ 0 (a_s 0) 0 0 ∧
      IsSpodFrtoAdjointSol C spodRotT spodRotDT spodRotDDT spodRotU 0 B₀ q_d u 1
        a_s z_s a_sa z_sa ∧
      h 0 = 0 ∧ (∀ t, HasDerivAt h (dh t) t) ∧
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d 1 1
        (a_s + ε • h) (0 + ε • dh) z_s 0 u a_sa z_sa) 0 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (spodM1 V₀)ᵀ *ᵥ deriv a_sa_p t + (spodN V₀ W₀ * spodAmpBlockDiag (a_s t)) *ᵥ deriv z_sa t +
          (spodFrtoE11 V₀ W₀ 0 0)ᵀ *ᵥ a_sa_p t +
          (spodFrtoE12Printed V₀ W₀ X₀ 0 B₀ 0 (a_s t) 0 z₀ 0)ᵀ *ᵥ z_sa t +
          V₀ᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (spodLift V₀ (a_s t) - q_d t))) = 0 ∧
        IsSpodFrtoAdjoint2At C spodRotT spodRotDT spodRotDDT spodRotU 0 B₀ (q_d t) 0
          (a_s t) 0 z₀ 0 (a_sa_p t) (deriv a_sa_p t) (z_sa t) (deriv z_sa t)) ∧
      IsSpodFrtoAdjointTerminal spodRotT spodRotDT spodRotU (a_s 1) (z_s 1) (a_sa_p 1) (z_sa 1) ∧
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d 1 1
        (a_s + ε • h) (0 + ε • dh) z_s 0 u a_sa_p z_sa) (1 / 6) 0 ∧
      ¬ HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d 1 1
        (a_s + ε • h) (0 + ε • dh) z_s 0 u a_sa_p z_sa) 0 0 := by
  intro C B₀ z₀ q₀ a_s z_s u V₀ W₀ X₀ q_d a_sa z_sa a_sa_p h dh
  have hE12 : spodFrtoE12 V₀ W₀ X₀ 0 B₀ 0 (a_s 0) 0 0 = 0 := by
    ext k ⟨k', i'⟩; fin_cases k; fin_cases k'; fin_cases i'
    simp [spodFrtoE12_def, V₀, W₀, X₀, B₀, spodA2_def]
  have hE12P : spodFrtoE12Printed V₀ W₀ X₀ 0 B₀ 0 (a_s 0) 0 z₀ 0 0 ⟨0, 0⟩ = -1 := by
    simp [spodFrtoE12Printed, V₀, W₀, X₀, B₀, z₀, a_s, spodA2_def, Matrix.mul_apply,
      Fintype.sum_sigma, spodAmpBlockDiag_apply, spodTensorContractMid_apply,
      spodAmpDerivTensor_apply, Finset.filter_singleton]
  have hE12_ne : spodFrtoE12Printed V₀ W₀ X₀ 0 B₀ 0 (a_s 0) 0 z₀ 0 ≠
      spodFrtoE12 V₀ W₀ X₀ 0 B₀ 0 (a_s 0) 0 0 := fun heq ↦ by
    have := congrFun (congrFun heq 0) ⟨0, 0⟩; rw [hE12P, hE12] at this; norm_num at this
  have hV_tr : ∀ t, V₀ᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (spodLift V₀ (a_s t) - q_d t))) = 0 := fun t ↦ by
    ext ⟨k, i⟩; fin_cases k; fin_cases i
    simp [C, V₀, W₀, z₀, q_d, a_s, spodLift_def, spodBasisMatrix_apply, spodDerivBasisMatrix_apply,
      spodRotT, spodRotDT, spodRotU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hzsa_d : ∀ t, HasDerivAt z_sa (fun _ ↦ -1) t := fun t ↦
    hasDerivAt_pi.mpr fun _ ↦
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hasap_d : ∀ t, HasDerivAt a_sa_p (fun _ ↦ 1 - t) t := fun t ↦
    hasDerivAt_pi.mpr fun _ ↦
      ((((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_pow 2).fun_neg).div_const
        2).congr_deriv (by dsimp; ring))
  have hadj2 : ∀ (a_sa' da_sa' : Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (t : ℝ),
      IsSpodFrtoAdjoint2At C spodRotT spodRotDT spodRotDDT spodRotU 0 B₀ (q_d t) 0
        (a_s t) 0 z₀ 0 a_sa' da_sa' (z_sa t) (fun _ ↦ -1) := fun a_sa' da_sa' t ↦ by
    rw [isSpodFrtoAdjoint2At_iff, spodFrtoAdjoint2Lhs_def]
    ext k; fin_cases k
    simp [C, V₀, W₀, z₀, q_d, B₀, a_s, spodFrtoE21_def, spodFrtoE22_def, spodRot_NDerivTensor,
      spodRot_NTransposeDerivTensor, spodRot_M2DerivTensor, spodA1DerivTensor_def,
      spodA2DerivTensor_def, spodBilinDerivTensor_apply, spodLift_def,
      spodTensorContractMid_spodBasisDerivTensor, spodBasisMatrix_apply,
      spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, spodRotT, spodRotDT, spodRotU,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]
    nlinarith [Real.sin_sq_add_cos_sq 1]
  have hadj : IsSpodFrtoAdjointSol C spodRotT spodRotDT spodRotDDT spodRotU 0 B₀ q_d u 1
      a_s z_s a_sa z_sa := by
    refine isSpodFrtoAdjointSol_of_hasDerivAt 0 0 0 (fun _ _ ↦ -1)
      (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ hasDerivAt_const t _)
      (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ hzsa_d t) (fun t _ ↦ ?_)
      (isSpodFrtoAdjointTerminal_of_zero _ _ _ _ _ rfl (by ext k; simp [z_sa]))
    rw [isSpodFrtoAdjointODEAt_iff_components]; refine ⟨?_, hadj2 _ _ t⟩
    rw [isSpodFrtoAdjoint1At_iff, spodFrtoAdjoint1Lhs_def]
    change (spodM1 V₀)ᵀ *ᵥ 0 + (spodN V₀ W₀ * spodAmpBlockDiag (a_s t)) *ᵥ (fun _ ↦ -1) +
      (spodFrtoE11 V₀ W₀ 0 0)ᵀ *ᵥ 0 + (spodFrtoE12 V₀ W₀ X₀ 0 B₀ 0 (a_s 0) 0 0)ᵀ *ᵥ z_sa t +
      V₀ᵀ *ᵥ (Cᵀ *ᵥ (C *ᵥ (spodLift V₀ (a_s t) - q_d t))) = 0
    rw [hE12, hV_tr t]; simp [V₀, W₀]
  have hL_eval : ∀ (a_sa' : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (c₀ c₁ c₂ ε : ℝ),
      (∀ t, a_sa' t ⟨0, 0⟩ = c₀ + c₁ * t + c₂ * t ^ 2) →
      spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d 1 1
        (a_s + ε • h) (0 + ε • dh) z_s 0 u a_sa' z_sa =
        1 / 2 + ε ^ 2 / 6 - ε * (c₀ + c₁ / 2 + c₂ / 3) := fun a_sa' c₀ c₁ c₂ ε hc ↦ by
    rw [spodFrtoLagrangian_def, spodCost_apply,
      intervalIntegral.integral_congr (g := fun t ↦ 1 + 0 * t + ε ^ 2 * t ^ 2) (fun t _ ↦ by
        simp [C, V₀, W₀, q_d, a_s, z_s, z₀, h, u, spodLift_def, spodBasisMatrix_apply,
          spodDerivBasisMatrix_apply, spodRotT, spodRotDT, spodRotU, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]; nlinarith [Real.cos_sq_add_sin_sq 1]),
      quad_integral_zero_one,
      intervalIntegral.integral_congr (g := fun t ↦ ε * c₀ + (ε * c₁) * t + (ε * c₂) * t ^ 2)
        (fun t _ ↦ by
          dsimp only; simp [dh, z_s, B₀, u, spodA1_def, spodA2_def, dotProduct, Fintype.sum_sigma,
            hc t]; ring),
      quad_integral_zero_one]; ring
  have hd_true : HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀
      q_d 1 1 (a_s + ε • h) (0 + ε • dh) z_s 0 u a_sa z_sa) 0 0 := by
    have heq : ∀ ε : ℝ, spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d 1 1
        (a_s + ε • h) (0 + ε • dh) z_s 0 u a_sa z_sa = 1 / 2 + ε ^ 2 / 6 := fun ε ↦ by
      rw [hL_eval a_sa 0 0 0 ε (fun _ ↦ by simp [a_sa])]; ring
    simp_rw [heq]
    exact ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const 6)).congr_deriv (by norm_num)
  have hd_print : HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀
      q_d 1 1 (a_s + ε • h) (0 + ε • dh) z_s 0 u a_sa_p z_sa) (1 / 6) 0 := by
    have heq : ∀ ε : ℝ, spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d 1 1
        (a_s + ε • h) (0 + ε • dh) z_s 0 u a_sa_p z_sa = 1 / 2 + ε ^ 2 / 6 + ε / 6 := fun ε ↦ by
      rw [hL_eval a_sa_p (-1 / 2) 1 (-1 / 2) ε (fun t ↦ by dsimp [a_sa_p]; ring)]; ring
    simp_rw [heq]
    exact (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const 6)).fun_add
      ((hasDerivAt_id (0 : ℝ)).div_const 6)).congr_deriv (by norm_num)
  refine ⟨spodRot_const_state_sol B₀ z₀, fun t _ ↦ spodRot_posDef z₀ (by simp [a_s]),
    hE12, hE12P, hE12_ne, hadj, by ext idx; simp [h],
    fun t ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id t, hd_true, ?_,
    isSpodFrtoAdjointTerminal_of_zero _ _ _ _ _ (by ext idx; simp [a_sa_p])
      (by ext k; simp [z_sa]),
    hd_print, fun h0 ↦ by have := h0.unique hd_print; norm_num at this⟩
  intro t _
  rw [(hasap_d t).deriv, (hzsa_d t).deriv, hV_tr t]
  refine ⟨?_, hadj2 _ _ t⟩
  ext ⟨k, i⟩; fin_cases k; fin_cases i
  have hp : spodFrtoE12Printed V₀ W₀ X₀ 0 B₀ 0 (a_s t) 0 z₀ 0 0 ⟨0, 0⟩ = -1 := hE12P
  simp [V₀, W₀, hp, spodFrtoE11_def, spodRot_M1DerivTensor, spodA1_def, z_sa, Matrix.mulVec,
    dotProduct]

/-- **Eq. `(19)` (line 444) and line 428 source-typo counterexamples**:
1. On `(spodRotT, spodRotDT, spodRotDDT, spodRotU)`, replacing `\dot{a}_s` by un-dotted `a_s` in
   `((D_sᵀ)' a_s) M_{2,s} D_s` of Eq. `(19)` produces the backward terminal-value solution
   `z_sa_p t = ![exp(1 - t) - 1]`, whose shift directional derivative at `ε = 0` along
   `h_z t = ![t]` (`h_z 0 = 0`) is `5 / 2 - exp 1 < 0`.
2. On the exact primal-dual trajectory `(a_s = 1, z_s = 0, a_sa₁ t = ![1 - t], z_sa = 0)` for
   `q_d₀ = 0`, `D_{a_s} L = 0`, whereas the printed line 428 expression with
   `- ⟨\dot{a}_{sa}, M_{1,s} h⟩` evaluates to `1 ≠ 0`.
3. On the genuine `C²` affine-scaling carrier `T_aff _ z = [[1 + z, 0], [0, 1]]`,
   `(N'_s \dot{a}_s) D_s ≠ (N'_s \dot{z}_s) D_s` along `a_aff t = ![1 + t], z_s = 0`. -/
theorem spodFrto_eq19_and_line428_typo_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1; let B₀ : Matrix (Fin 2) (Fin 1) ℝ := 0
    let q₀ : Fin 2 → ℝ := ![1, 0]; let z₀ : Fin 1 → ℝ := 0
    let a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun _ _ ↦ 1
    let z_s : ℝ → Fin 1 → ℝ := fun _ ↦ z₀; let u : ℝ → Fin 1 → ℝ := 0
    let V₀ := spodBasisMatrix spodRotT spodRotU z₀
    let W₀ := spodDerivBasisMatrix spodRotDT spodRotU z₀
    let q_d : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, -1]
    let z_sa_p : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (1 - t) - 1
    let h_z : ℝ → Fin 1 → ℝ := fun t _ ↦ t; let dh_z : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let q_d₀ : ℝ → Fin 2 → ℝ := 0
    let a_sa₁ : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ 1 - t
    let h_a : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ t
    let dh_a : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun _ _ ↦ 1
    let T_aff : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ z ↦ Matrix.of ![![1 + z, 0], ![0, 1]]
    let dT_aff : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ Matrix.of ![![1, 0], ![0, 0]]
    let ddT_aff : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let a_aff : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ 1 + t
    IsSpodGalerkinSol spodRotT spodRotDT spodRotU 0 B₀ q₀ z₀ u 1 a_s z_s ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        let D := spodAmpBlockDiag (a_s t)
        IsSpodFrtoAdjoint1At C spodRotT spodRotDT spodRotDDT spodRotU 0 B₀ (q_d t) 0
          (a_s t) 0 z₀ 0 0 0 (z_sa_p t) (deriv z_sa_p t) ∧
        (Dᵀ * (spodM2 W₀)ᵀ * D) *ᵥ deriv z_sa_p t +
          (spodTensorContractParam spodAmpTransposeDerivTensor (a_s t) * spodM2 W₀ * D)ᵀ *ᵥ
            z_sa_p t +
          (C * spodTensorContractMid (spodBasisDerivTensor W₀) (a_s t))ᵀ *ᵥ
            (C *ᵥ (spodLift V₀ (a_s t) - q_d t)) = 0) ∧
      IsSpodFrtoAdjointTerminal spodRotT spodRotDT spodRotU (a_s 1) (z_s 1) 0 (z_sa_p 1) ∧
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d 1 1
        a_s 0 (z_s + ε • h_z) (0 + ε • dh_z) u 0 z_sa_p) (5 / 2 - Real.exp 1) 0 ∧
      5 / 2 - Real.exp 1 < 0 ∧
      ¬ HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d 1 1
        a_s 0 (z_s + ε • h_z) (0 + ε • dh_z) u 0 z_sa_p) 0 0 ∧
      IsSpodFrtoAdjointSol C spodRotT spodRotDT spodRotDDT spodRotU 0 B₀ q_d₀ u 1
        a_s z_s a_sa₁ 0 ∧
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d₀ 1 1
        (a_s + ε • h_a) (0 + ε • dh_a) z_s 0 u a_sa₁ 0) 0 0 ∧
      (∫ t in (0 : ℝ)..1,
        (dotProduct (C *ᵥ (spodLift V₀ (a_s t) - q_d₀ t)) (C *ᵥ (V₀ *ᵥ h_a t)) -
          dotProduct (deriv a_sa₁ t) (spodM1 V₀ *ᵥ h_a t))) = 1 ∧
      (∀ k z x y, HasDerivAt (fun s ↦ T_aff k s x y) (dT_aff k z x y) z ∧
        HasDerivAt (fun s ↦ dT_aff k s x y) (ddT_aff k z x y) z) ∧
      spodTensorContractParam
        (spodNDerivTensor (spodBasisMatrix T_aff spodRotU z₀)
          (spodDerivBasisMatrix dT_aff spodRotU z₀)
          (spodSecondDerivBasisMatrix ddT_aff spodRotU z₀)) (deriv z_s 0) *
        spodAmpBlockDiag (a_aff 0) = 0 ∧
      spodTensorContractParam
        (spodNDerivTensor (spodBasisMatrix T_aff spodRotU z₀)
          (spodDerivBasisMatrix dT_aff spodRotU z₀)
          (spodSecondDerivBasisMatrix ddT_aff spodRotU z₀)) (fun k ↦ deriv a_aff 0 ⟨k, 0⟩) *
        spodAmpBlockDiag (a_aff 0) ≠ 0 := by
  intro C B₀ q₀ z₀ a_s z_s u V₀ W₀ q_d z_sa_p h_z dh_z q_d₀ a_sa₁ h_a dh_a
    T_aff dT_aff ddT_aff a_aff
  have hsol : IsSpodGalerkinSol spodRotT spodRotDT spodRotU 0 B₀ q₀ z₀ u 1 a_s z_s := by
    have hq : ![Real.cos (z₀ 0), Real.sin (z₀ 0)] = q₀ := by ext i; fin_cases i <;> simp [z₀, q₀]
    simpa only [hq] using spodRot_const_state_sol B₀ z₀
  have hzsap_d : ∀ t, HasDerivAt z_sa_p (fun _ ↦ -Real.exp (1 - t)) t := fun t ↦
    hasDerivAt_pi.mpr fun _ ↦
      ((((Real.hasDerivAt_exp (1 - t)).comp t
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))).fun_sub
        (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring))
  have heq19 : ∀ t ∈ Icc (0 : ℝ) 1,
      let D := spodAmpBlockDiag (a_s t)
      IsSpodFrtoAdjoint1At C spodRotT spodRotDT spodRotDDT spodRotU 0 B₀ (q_d t) 0
        (a_s t) 0 z₀ 0 0 0 (z_sa_p t) (deriv z_sa_p t) ∧
      (Dᵀ * (spodM2 W₀)ᵀ * D) *ᵥ deriv z_sa_p t +
        (spodTensorContractParam spodAmpTransposeDerivTensor (a_s t) * spodM2 W₀ * D)ᵀ *ᵥ
          z_sa_p t +
        (C * spodTensorContractMid (spodBasisDerivTensor W₀) (a_s t))ᵀ *ᵥ
          (C *ᵥ (spodLift V₀ (a_s t) - q_d t)) = 0 := fun t _ ↦ by
    rw [(hzsap_d t).deriv]; refine ⟨?_, ?_⟩
    · rw [isSpodFrtoAdjoint1At_iff, spodFrtoAdjoint1Lhs_def]; ext ⟨k, i⟩; fin_cases k; fin_cases i
      simp [C, B₀, z₀, q_d, a_s, spodFrtoE12_def, spodLift_def, spodBasisMatrix_apply,
        spodRotT, spodRotU, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail, dotProduct,
        Fin.sum_univ_two, spodA2_def]
    · ext k; fin_cases k
      simp [C, V₀, W₀, z₀, q_d, a_s, z_sa_p, spodLift_def,
        spodTensorContractMid_spodBasisDerivTensor, spodBasisMatrix_apply,
        spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, spodRotT, spodRotDT, spodRotU,
        Matrix.mulVec, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail, dotProduct,
        Fintype.sum_sigma, Fin.sum_univ_two]; ring
  have hexp_int : ∫ t in (0 : ℝ)..1, (Real.exp (1 - t) - 1) = Real.exp 1 - 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -Real.exp (1 - t) - t) (f' := fun t : ℝ ↦ Real.exp (1 - t) - 1)
      (fun t _ ↦ (((((Real.hasDerivAt_exp (1 - t)).comp t
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))).fun_neg).fun_sub
        (hasDerivAt_id t))).congr_deriv (by ring))
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (1 - t) - 1).intervalIntegrable 0 1)
    rw [hftc]; norm_num; ring
  have hLz_eq : ∀ ε : ℝ, spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d 1 1
      a_s 0 (z_s + ε • h_z) (0 + ε • dh_z) u 0 z_sa_p =
      (∫ t in (0 : ℝ)..1, (3 / 2 - Real.cos (ε * t) + Real.sin (ε * t))) -
        ε * (Real.exp 1 - 2) := fun ε ↦ by
    have hI1 : spodCost C spodRotT spodRotU q_d 1 1 a_s (z_s + ε • h_z) u =
        ∫ t in (0 : ℝ)..1, (3 / 2 - Real.cos (ε * t) + Real.sin (ε * t)) := by
      rw [spodCost_apply, intervalIntegral.integral_congr
        (g := fun t ↦ 2 * (3 / 2 - Real.cos (ε * t) + Real.sin (ε * t))) (fun t _ ↦ by
          simp [C, z_s, z₀, h_z, a_s, q_d, u, spodLift_def, spodBasisMatrix_apply, spodRotT,
            spodRotU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          nlinarith [Real.cos_sq_add_sin_sq (ε * t)]),
        intervalIntegral.integral_const_mul]; ring
    rw [spodFrtoLagrangian_def, hI1]; congr 1
    rw [intervalIntegral.integral_congr (g := fun t ↦ ε * (Real.exp (1 - t) - 1)) (fun t _ ↦ by
        dsimp only
        simp [z_sa_p, dh_z, a_s, B₀, u, spodA1_def, spodA2_def, dotProduct, Matrix.mulVec,
          Matrix.mul_apply, Fintype.sum_sigma, spodAmpBlockDiag_apply]; ring),
      intervalIntegral.integral_const_mul, hexp_int]
  have hd_cost : HasDerivAt
      (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1, (3 / 2 - Real.cos (ε * t) + Real.sin (ε * t)))
      (1 / 2) 0 := by
    let F : ℝ → ℝ → ℝ := fun ε t ↦ 3 / 2 - Real.cos (ε * t) + Real.sin (ε * t)
    let F' : ℝ → ℝ → ℝ := fun ε t ↦ (Real.sin (ε * t) + Real.cos (ε * t)) * t
    have hF_cont : ∀ ε : ℝ, Continuous (F ε) := fun ε ↦ by dsimp [F]; fun_prop
    have hF'_cont : Continuous (F' 0) := by dsimp [F']; fun_prop
    have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 1) (F := F) (F' := F') (x₀ := 0) (s := univ)
      (bound := fun _ ↦ (2 : ℝ)) univ_mem
      (Eventually.of_forall fun ε ↦ (hF_cont ε).aestronglyMeasurable)
      ((hF_cont 0).intervalIntegrable 0 1) hF'_cont.aestronglyMeasurable
      (ae_of_all _ fun t ht ε _ ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have hsc : |Real.sin (ε * t) + Real.cos (ε * t)| ≤ 2 :=
          (abs_add_le _ _).trans (by
            linarith [Real.abs_sin_le_one (ε * t), Real.abs_cos_le_one (ε * t)])
        rw [Real.norm_eq_abs]; dsimp [F']; rw [abs_mul]
        exact (mul_le_mul hsc ht_abs (abs_nonneg t) (by norm_num)).trans_eq (mul_one 2))
      intervalIntegrable_const
      (ae_of_all _ fun t _ ε _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ x * t) t ε :=
          ((hasDerivAt_id ε).mul_const t).congr_deriv (one_mul t)
        exact (((hasDerivAt_const ε (3 / 2 : ℝ)).fun_sub hlin.cos).fun_add hlin.sin).congr_deriv
          (by dsimp [F']; ring))).2
    have hF'0 : (∫ t in (0 : ℝ)..1, F' 0 t) = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ 0 + 1 * t + 0 * t ^ 2)
        (fun t _ ↦ by simp [F']), quad_integral_zero_one]; norm_num
    rwa [hF'0] at hdom
  have hd_Lz : HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀
      q_d 1 1 a_s 0 (z_s + ε • h_z) (0 + ε • dh_z) u 0 z_sa_p) (5 / 2 - Real.exp 1) 0 := by
    simp_rw [hLz_eq]
    exact (hd_cost.fun_sub (((hasDerivAt_id (0 : ℝ)).mul_const (Real.exp 1 - 2)).congr_deriv
      (one_mul _))).congr_deriv (by ring)
  have hexp_gt : 5 / 2 - Real.exp 1 < 0 := by
    have hpow : (7 / 6 : ℝ) ^ 6 < Real.exp (1 / 6) ^ 6 :=
      pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (by norm_num : (1 / 6 : ℝ) ≠ 0)])
        (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, show (6 : ℕ) * (1 / 6 : ℝ) = 1 by norm_num] at hpow
    linarith [show (5 / 2 : ℝ) < (7 / 6 : ℝ) ^ 6 by norm_num]
  have hasa1_d : ∀ t, HasDerivAt a_sa₁ (fun _ ↦ -1) t := fun t ↦
    hasDerivAt_pi.mpr fun _ ↦
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hadj₀ : IsSpodFrtoAdjointSol C spodRotT spodRotDT spodRotDDT spodRotU 0 B₀ q_d₀ u 1
      a_s z_s a_sa₁ 0 := by
    refine isSpodFrtoAdjointSol_of_hasDerivAt 0 (fun _ _ ↦ -1) 0 0
      (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ hasDerivAt_const t _)
      (fun t _ ↦ hasa1_d t) (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ ?_)
      (isSpodFrtoAdjointTerminal_of_zero _ _ _ _ _ (by ext idx; simp [a_sa₁]) rfl)
    rw [isSpodFrtoAdjointODEAt_iff_components]; refine ⟨?_, ?_⟩
    · rw [isSpodFrtoAdjoint1At_iff, spodFrtoAdjoint1Lhs_def]; ext ⟨k, i⟩; fin_cases k; fin_cases i
      simp [C, B₀, z₀, q_d₀, a_s, z_s, spodFrtoE11_def, spodRot_M1DerivTensor, spodA1_def,
        spodLift_def, spodBasisMatrix_apply, spodRotT, spodRotU, Matrix.mulVec, Matrix.mul_apply,
        dotProduct, Fin.sum_univ_two]
    · rw [isSpodFrtoAdjoint2At_iff, spodFrtoAdjoint2Lhs_def]; ext k; fin_cases k
      simp [C, B₀, z₀, q_d₀, a_s, z_s, u, spodFrtoE21_def, spodRot_NDerivTensor,
        spodRot_M1DerivTensor, spodA1DerivTensor_def, spodBilinDerivTensor_apply, spodLift_def,
        spodTensorContractMid_spodBasisDerivTensor, spodBasisMatrix_apply,
        spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, spodRotT, spodRotDT, spodRotU,
        Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]
  have hd_La : HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀
      q_d₀ 1 1 (a_s + ε • h_a) (0 + ε • dh_a) z_s 0 u a_sa₁ 0) 0 0 := by
    have hLa : ∀ ε : ℝ, spodFrtoLagrangian C spodRotT spodRotDT spodRotU 0 B₀ q_d₀ 1 1
        (a_s + ε • h_a) (0 + ε • dh_a) z_s 0 u a_sa₁ 0 = 1 / 2 + ε ^ 2 / 6 := fun ε ↦ by
      rw [spodFrtoLagrangian_def, spodCost_apply,
        intervalIntegral.integral_congr (g := fun t ↦ 1 + (2 * ε) * t + ε ^ 2 * t ^ 2)
          (fun t _ ↦ by
            simp [C, z_s, z₀, a_s, h_a, q_d₀, u, spodLift_def, spodBasisMatrix_apply, spodRotT,
              spodRotU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring),
        quad_integral_zero_one,
        intervalIntegral.integral_congr (g := fun t ↦ ε + (-ε) * t + 0 * t ^ 2) (fun t _ ↦ by
          dsimp only; simp [a_sa₁, dh_a, z_s, B₀, u, spodA1_def, spodA2_def, dotProduct]; ring),
        quad_integral_zero_one]; ring
    simp_rw [hLa]
    exact ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const 6)).congr_deriv (by norm_num)
  have hline428 : (∫ t in (0 : ℝ)..1,
      (dotProduct (C *ᵥ (spodLift V₀ (a_s t) - q_d₀ t)) (C *ᵥ (V₀ *ᵥ h_a t)) -
        dotProduct (deriv a_sa₁ t) (spodM1 V₀ *ᵥ h_a t))) = 1 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ 0 + 2 * t + 0 * t ^ 2) (fun t _ ↦ by
      rw [(hasa1_d t).deriv]
      simp [C, V₀, z₀, a_s, q_d₀, h_a, spodLift_def, spodBasisMatrix_apply, spodRotT, spodRotU,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring), quad_integral_zero_one]; norm_num
  have hT_aff : ∀ k z x y, HasDerivAt (fun s ↦ T_aff k s x y) (dT_aff k z x y) z ∧
      HasDerivAt (fun s ↦ dT_aff k s x y) (ddT_aff k z x y) z := by
    intro k z x y; fin_cases k; fin_cases x <;> fin_cases y <;> dsimp [T_aff, dT_aff, ddT_aff]
    · exact ⟨((hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id z)).congr_deriv (zero_add 1),
        hasDerivAt_const z (1 : ℝ)⟩
    · exact ⟨hasDerivAt_const z (0 : ℝ), hasDerivAt_const z (0 : ℝ)⟩
    · exact ⟨hasDerivAt_const z (0 : ℝ), hasDerivAt_const z (0 : ℝ)⟩
    · exact ⟨hasDerivAt_const z (1 : ℝ), hasDerivAt_const z (0 : ℝ)⟩
  have hdz0 : deriv z_s 0 = 0 := (hasDerivAt_const (0 : ℝ) z₀).deriv
  have hda_aff : deriv a_aff 0 = fun _ ↦ 1 :=
    (hasDerivAt_pi.mpr fun _ ↦
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id 0)).congr_deriv
        (zero_add 1)).deriv
  refine ⟨hsol, heq19, isSpodFrtoAdjointTerminal_of_zero _ _ _ _ _ rfl (by ext k; simp [z_sa_p]),
    hd_Lz, hexp_gt, fun h0 ↦ by have := h0.unique hd_Lz; linarith, hadj₀, hd_La, hline428,
    hT_aff, by rw [hdz0]; simp, ?_⟩
  have h1 : (spodTensorContractParam
      (spodNDerivTensor (spodBasisMatrix T_aff spodRotU z₀)
        (spodDerivBasisMatrix dT_aff spodRotU z₀)
        (spodSecondDerivBasisMatrix ddT_aff spodRotU z₀)) (fun k ↦ deriv a_aff 0 ⟨k, 0⟩) *
      spodAmpBlockDiag (a_aff 0)) ⟨0, 0⟩ 0 = 1 := by
    rw [hda_aff, Matrix.mul_apply, Fintype.sum_sigma]
    simp [T_aff, dT_aff, ddT_aff, a_aff, z₀, spodNDerivTensor_apply, spodBilinDerivTensor_apply,
      spodBasisMatrix_apply, spodDerivBasisMatrix_apply, spodSecondDerivBasisMatrix_apply,
      spodTensorContractParam_apply, spodRotU, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, spodAmpBlockDiag_apply]
  intro h0; have := congrFun (congrFun h0 ⟨0, 0⟩) 0; rw [h1] at this; norm_num at this

/-- **Multi-frame (`K = 2`) FRTO initial-condition discrepancy counterexample** on
`(spodTwoFrameT, spodTwoFrameU)`: the Gram-projected initial state achieves `spodCost = 0` and
solves `IsSpodFrtoOptimality`, whereas `a_print 0 = V_s(z₀)ᵀ *ᵥ q₀` violates `IsSpodGalerkinInit`,
fails `IsSpodFrtoOptimality` for every adjoint pair, and incurs `0 < spodCost`. -/
theorem spodFrto_two_frame_init_counterexample (z₀ : Fin 2 → ℝ) {μ t_f : ℝ}
    (hμ : 0 < μ) (htf : 0 < t_f) :
    let dT₀ : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let ddT₀ : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let B₀ : Matrix (Fin 2) (Fin 1) ℝ := 0; let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₀ := spodBasisMatrix spodTwoFrameT spodTwoFrameU z₀
    let q₀ : Fin 2 → ℝ := ![1, 0]; let q_d : ℝ → Fin 2 → ℝ := fun _ ↦ q₀
    let a_opt : ℝ → Sigma (fun _ : Fin 2 ↦ Fin 1) → ℝ := fun _ idx ↦ if idx.1 = 0 then 1 else 0
    let z_opt : ℝ → Fin 2 → ℝ := fun _ ↦ z₀
    let a_print : ℝ → Sigma (fun _ : Fin 2 ↦ Fin 1) → ℝ := fun _ ↦ V₀ᵀ *ᵥ q₀
    (∀ (k : Fin 2) (z : ℝ) (x y : Fin 2),
        HasDerivAt (fun s ↦ spodTwoFrameT k s x y) (dT₀ k z x y) z ∧
          HasDerivAt (fun s ↦ dT₀ k s x y) (ddT₀ k z x y) z) ∧
      IsSpodFrtoOptimality C spodTwoFrameT dT₀ ddT₀ spodTwoFrameU 0 B₀ q₀ z₀ q_d μ t_f
        a_opt z_opt 0 0 0 ∧
      spodCost C spodTwoFrameT spodTwoFrameU q_d μ t_f a_opt z_opt (0 : ℝ → Fin 1 → ℝ) = 0 ∧
      a_print 0 = (spodBasisMatrix spodTwoFrameT spodTwoFrameU (z_opt 0))ᵀ *ᵥ q₀ ∧
      ¬ IsSpodGalerkinInit spodTwoFrameT spodTwoFrameU q₀ z₀ (a_print 0) (z_opt 0) ∧
      (¬ ∃ a_sa' z_sa', IsSpodFrtoOptimality C spodTwoFrameT dT₀ ddT₀ spodTwoFrameU 0 B₀ q₀ z₀
          q_d μ t_f a_print z_opt 0 a_sa' z_sa') ∧
      (∀ u' : ℝ → Fin 1 → ℝ, ContinuousOn u' (Icc 0 t_f) →
        0 < spodCost C spodTwoFrameT spodTwoFrameU q_d μ t_f a_print z_opt u') := by
  intro dT₀ ddT₀ B₀ C V₀ q₀ q_d a_opt z_opt a_print
  obtain ⟨hdT, hfotr, hcost0, _, hprint_eq, hnot_init, _, hcost_pos⟩ :=
    spodFotr_two_frame_init_counterexample z₀ hμ htf
  obtain ⟨_, _, _, _, _, _, _, hVa, _⟩ := two_frame_gram_non_orthonormal_witness z₀
  have hV_const : ∀ z, spodBasisMatrix spodTwoFrameT spodTwoFrameU z = V₀ :=
    fun _ ↦ by ext x idx; simp [V₀, spodBasisMatrix_apply, spodTwoFrameT_apply]
  have hadj : IsSpodFrtoAdjointSol C spodTwoFrameT dT₀ ddT₀ spodTwoFrameU 0 B₀ q_d 0 t_f
      a_opt z_opt 0 0 := by
    refine isSpodFrtoAdjointSol_of_hasDerivAt 0 0 0 0
      (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ hasDerivAt_const t _)
      (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ ?_)
      (isSpodFrtoAdjointTerminal_of_zero _ _ _ _ _ rfl rfl)
    rw [isSpodFrtoAdjointODEAt_iff_components]
    have htr : spodLift (spodBasisMatrix spodTwoFrameT spodTwoFrameU (z_opt t)) (a_opt t) -
        q_d t = 0 := by
      have ha_eq : a_opt t = fun idx ↦ if idx.1 = 0 then 1 else 0 := rfl
      rw [hV_const, spodLift_def, ha_eq, hVa]; exact sub_self q₀
    exact ⟨by rw [isSpodFrtoAdjoint1At_iff, spodFrtoAdjoint1Lhs_def]; dsimp only; rw [htr]; simp,
      by rw [isSpodFrtoAdjoint2At_iff, spodFrtoAdjoint2Lhs_def]; dsimp only; rw [htr]; simp⟩
  refine ⟨fun k z x y ↦ ⟨hdT k z x y, hasDerivAt_const z 0⟩,
    ⟨hfotr.1, hadj, fun _ _ ↦ by simp [B₀]⟩, hcost0, hprint_eq, hnot_init,
    fun ⟨_, _, h⟩ ↦ hnot_init h.1.2, hcost_pos⟩

/-! ### 3. Non-Degenerate Intended-Domain FRTO Optimality Witness -/

/-- **Non-degenerate intended-domain FRTO witness**: on the genuine `C²` planar-rotation carrier
`(spodRotT, spodRotDT, spodRotDDT, spodRotU)`, there exist non-trivial system matrices
(`B ≠ 0`, `C ≠ 0`, `q₀ ≠ 0`, `0 < t_f`, `0 < μ`) and trajectories non-vanishing on `[0, t_f]`
(`u`, `a_s`, `a_sa`, `z_sa`, `q_d`, `z_s`, and `deriv z_s 0 ≠ 0`) satisfying
`IsSpodFrtoOptimality` with `PosDef` state `spodMassMatrix` everywhere on `[0, t_f]`. -/
theorem exists_nontrivial_spodFrtoOptimality_witness :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ) (q₀ : Fin 2 → ℝ) (z₀ : Fin 1 → ℝ)
      (q_d : ℝ → Fin 2 → ℝ) (μ t_f : ℝ)
      (a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (z_s : ℝ → Fin 1 → ℝ)
      (u : ℝ → Fin 2 → ℝ)
      (a_sa : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (z_sa : ℝ → Fin 1 → ℝ),
      B ≠ 0 ∧ C ≠ 0 ∧ q₀ ≠ 0 ∧ 0 < t_f ∧ 0 < μ ∧
        (∃ t ∈ Icc 0 t_f, u t ≠ 0 ∧ a_s t ≠ 0 ∧ a_sa t ≠ 0 ∧ z_sa t ≠ 0 ∧ q_d t ≠ 0) ∧
        (∃ t ∈ Icc 0 t_f, z_s t ≠ 0) ∧
        deriv z_s 0 ≠ 0 ∧
        IsSpodFrtoOptimality C spodRotT spodRotDT spodRotDDT spodRotU A B q₀ z₀ q_d μ t_f
          a_s z_s u a_sa z_sa ∧
        (∀ t ∈ Icc 0 t_f, (spodMassMatrix (spodBasisMatrix spodRotT spodRotU (z_s t))
          (spodDerivBasisMatrix spodRotDT spodRotU (z_s t)) (a_s t)).PosDef) := by
  let α : ℝ → ℝ := fun t ↦ 2 - t + t ^ 2 / 2; let ζ : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t
  let a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ α t
  let z_s : ℝ → Fin 1 → ℝ := fun t _ ↦ ζ t
  let a_sa : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ 1 - t
  let z_sa : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 - t
  let u : ℝ → Fin 2 → ℝ := fun t ↦
    (t - 1) • (spodBasisMatrix spodRotT spodRotU (z_s t) *ᵥ fun _ ↦ 1) +
      (α t * (t - 1)) • (spodDerivBasisMatrix spodRotDT spodRotU (z_s t) *ᵥ fun _ ↦ 1)
  let q_d : ℝ → Fin 2 → ℝ := fun t ↦
    spodLift (spodBasisMatrix spodRotT spodRotU (z_s t)) (a_s t) +
      (-1 + α t * (1 - t) ^ 2) • (spodBasisMatrix spodRotT spodRotU (z_s t) *ᵥ fun _ ↦ 1) +
      (-α t - 2 * (1 - t) ^ 2) • (spodDerivBasisMatrix spodRotDT spodRotU (z_s t) *ᵥ fun _ ↦ 1)
  have ha_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a_s (fun _ ↦ t - 1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦
      (((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)).fun_add
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
  have hz_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z_s (fun _ ↦ t - 1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦
      (((hasDerivAt_pow 2 t).div_const 2).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hasa_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a_sa (fun _ ↦ -1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hzsa_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z_sa (fun _ ↦ -1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hstate : IsSpodGalerkinSol spodRotT spodRotDT spodRotU 0 1 ![2, 0] 0 u 1 a_s z_s := by
    refine isSpodGalerkinSol_of_hasDerivAt (fun t _ ↦ t - 1) (fun t _ ↦ t - 1) ha_d hz_d
      (fun t _ ↦ ?_) ?_
    · rw [isSpodGalerkinODEAt_iff_residual_orthogonal]
      have hres : spodResidual (spodBasisMatrix spodRotT spodRotU (z_s t))
          (spodDerivBasisMatrix spodRotDT spodRotU (z_s t)) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (u t) (a_s t) (fun _ ↦ t - 1) (fun _ ↦ t - 1) = 0 := by
        ext x; fin_cases x <;>
          simp [spodResidual_apply, u, a_s, z_s, α, ζ, spodBasisMatrix_apply,
            spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, spodRotT, spodRotDT, spodRotU,
            Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] <;>
          ring
      simp [hres]
    · rw [isSpodGalerkinInit_iff]; refine ⟨?_, by ext k; simp [z_s, ζ]⟩
      ext ⟨k, i⟩; fin_cases k; fin_cases i
      simp [a_s, z_s, α, ζ, spodBasisMatrix_apply, spodRotT, spodRotU, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hadj : IsSpodFrtoAdjointSol (1 : Matrix (Fin 2) (Fin 2) ℝ) spodRotT spodRotDT spodRotDDT
      spodRotU 0 1 q_d u 1 a_s z_s a_sa z_sa := by
    refine isSpodFrtoAdjointSol_of_hasDerivAt (fun t _ ↦ t - 1) (fun _ _ ↦ -1)
      (fun t _ ↦ t - 1) (fun _ _ ↦ -1) ha_d hz_d hasa_d hzsa_d (fun t _ ↦ ?_)
      (isSpodFrtoAdjointTerminal_of_zero _ _ _ _ _ (by ext idx; simp [a_sa])
        (by ext k; simp [z_sa]))
    rw [isSpodFrtoAdjointODEAt_iff_components]
    have hsc := Real.cos_sq_add_sin_sq (ζ t)
    refine ⟨?_, ?_⟩
    · rw [isSpodFrtoAdjoint1At_iff, spodFrtoAdjoint1Lhs_def]; ext ⟨k, i⟩; fin_cases k; fin_cases i
      simp [spodFrtoE11_def, spodFrtoE12_def, spodRot_M1DerivTensor, spodRot_NTransposeDerivTensor,
        spodA1_def, spodA2_def, u, q_d, a_s, z_s, a_sa, z_sa, α, spodLift_def,
        spodBasisMatrix_apply, spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, spodRotT,
        spodRotDT, spodRotU, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sigma,
        Fin.sum_univ_two]
      have hc2 : Real.cos (ζ t) ^ 2 = 1 - Real.sin (ζ t) ^ 2 := by linarith [hsc]
      ring_nf; rw [hc2]; ring
    · rw [isSpodFrtoAdjoint2At_iff, spodFrtoAdjoint2Lhs_def]; ext k; fin_cases k
      simp [spodFrtoE21_def, spodFrtoE22_def, spodRot_NDerivTensor, spodRot_NTransposeDerivTensor,
        spodRot_M1DerivTensor, spodRot_M2DerivTensor, spodA1DerivTensor_def, spodA2DerivTensor_def,
        spodBilinDerivTensor_apply, spodTensorContractMid_spodBasisDerivTensor,
        spodTensorContractMid_spodBasisTransposeDerivTensor,
        spodTensorContractMid_spodDerivBasisTransposeDerivTensor,
        u, q_d, a_s, z_s, a_sa, z_sa, α, ζ, spodLift_def, spodBasisMatrix_apply,
        spodDerivBasisMatrix_apply, spodSecondDerivBasisMatrix_apply, spodAmpBlockDiag_apply,
        spodRotT, spodRotDT, spodRotDDT, spodRotU, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Fintype.sum_sigma, Fin.sum_univ_two]
      nlinarith
  have hgrad : ∀ t ∈ Icc (0 : ℝ) 1,
      spodFrtoGrad spodRotT spodRotDT spodRotU 1 1 a_s z_s u a_sa z_sa t = 0 := fun t _ ↦ by
    ext x; fin_cases x <;>
      simp [spodFrtoGrad_apply, u, a_s, z_s, a_sa, z_sa, α, ζ, spodBasisMatrix_apply,
        spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, spodRotT, spodRotDT, spodRotU,
        Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] <;> ring
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h; have h0 := congrFun (congrFun h 0) 0; simp at h0
  refine ⟨0, 1, 1, ![2, 0], 0, q_d, 1, 1, a_s, z_s, u, a_sa, z_sa,
    hone, hone, ?_, one_pos, one_pos,
    ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_, ⟨hstate, hadj, hgrad⟩,
    fun t _ ↦ spodRot_posDef (z_s t) (by have := sq_nonneg (t - 1); dsimp [a_s, α]; linarith)⟩
  · intro h0; have h0' : (2 : ℝ) = 0 := congrFun h0 0; norm_num at h0'
  · intro hu; have h0 := congrFun hu 0
    simp [u, z_s, α, ζ, spodBasisMatrix_apply, spodDerivBasisMatrix_apply, spodRotT, spodRotDT,
      spodRotU, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  · intro ha; have h0 : (2 - 0 + 0 ^ 2 / 2 : ℝ) = 0 := congrFun ha ⟨0, 0⟩; norm_num at h0
  · intro ha; have h0 := congrFun ha ⟨0, 0⟩; simp [a_sa] at h0
  · intro hz; have h0 := congrFun hz 0; simp [z_sa] at h0
  · intro hq; have h0 := congrFun hq 0
    simp [q_d, a_s, z_s, α, ζ, spodLift_apply, spodBasisMatrix_apply,
      spodDerivBasisMatrix_apply, spodRotT, spodRotDT, spodRotU, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h0
    norm_num at h0
  · intro hz; have h0 : (1 ^ 2 / 2 - 1 : ℝ) = 0 := congrFun hz 0; norm_num at h0
  · rw [(hz_d 0 ⟨le_rfl, zero_le_one⟩).deriv]; intro h0; have := congrFun h0 0; norm_num at this

/-! ### 4. Remark 3.3: Structural Comparison and FRTO/FOTR Non-Commutativity -/

section StructuralComparison

variable {m n_c p κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)]
  [DecidableEq κ] [∀ k, DecidableEq (ρ k)]

/-- **Remark 3.3 homogeneity of the FRTO adjoint ODE**: when the observed state tracking residual
vanishes, `IsSpodFrtoAdjointODEAt` is linear (homogeneous) under scalar multiplication of
`(a_sa, da_sa, z_sa, dz_sa)`. -/
theorem isSpodFrtoAdjointODEAt_smul_of_eq_qd
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    {q_d : m → ℝ} {u : n_c → ℝ} {a_s da_s : Sigma ρ → ℝ} {z_s dz_s : κ → ℝ}
    {a_sa da_sa : Sigma ρ → ℝ} {z_sa dz_sa : κ → ℝ} (c : ℝ)
    (htrack : C *ᵥ (spodLift (spodBasisMatrix T_bar U z_s) a_s - q_d) = 0)
    (hode : IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
      a_sa da_sa z_sa dz_sa) :
    IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
      (c • a_sa) (c • da_sa) (c • z_sa) (c • dz_sa) := by
  rw [isSpodFrtoAdjointODEAt_iff_spodMassMatrix] at hode ⊢
  have hs1 : Sum.elim (c • da_sa) (c • dz_sa) = c • Sum.elim da_sa dz_sa := by ext (_ | _) <;> rfl
  have hs2 : Sum.elim (c • a_sa) (c • z_sa) = c • Sum.elim a_sa z_sa := by ext (_ | _) <;> rfl
  have hz : Sum.elim (0 : Sigma ρ → ℝ) (0 : κ → ℝ) = 0 := by ext (_ | _) <;> rfl
  simp only [htrack, Matrix.mulVec_zero, hz, sub_zero] at hode ⊢
  rw [hs1, hs2, Matrix.mulVec_smul, hode, Matrix.mulVec_smul, smul_neg]

/-- **Remark 3.3 superposition of the FRTO adjoint ODE**: when the observed state tracking residual
vanishes, `IsSpodFrtoAdjointODEAt` is closed under vector addition of adjoint states. -/
theorem isSpodFrtoAdjointODEAt_add_of_eq_qd
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    {q_d : m → ℝ} {u : n_c → ℝ} {a_s da_s : Sigma ρ → ℝ} {z_s dz_s : κ → ℝ}
    {a_sa₁ da_sa₁ a_sa₂ da_sa₂ : Sigma ρ → ℝ} {z_sa₁ dz_sa₁ z_sa₂ dz_sa₂ : κ → ℝ}
    (htrack : C *ᵥ (spodLift (spodBasisMatrix T_bar U z_s) a_s - q_d) = 0)
    (h₁ : IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
      a_sa₁ da_sa₁ z_sa₁ dz_sa₁)
    (h₂ : IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
      a_sa₂ da_sa₂ z_sa₂ dz_sa₂) :
    IsSpodFrtoAdjointODEAt C T_bar dT_bar ddT_bar U A B q_d u a_s da_s z_s dz_s
      (a_sa₁ + a_sa₂) (da_sa₁ + da_sa₂) (z_sa₁ + z_sa₂) (dz_sa₁ + dz_sa₂) := by
  rw [isSpodFrtoAdjointODEAt_iff_spodMassMatrix] at h₁ h₂ ⊢
  have hs1 : Sum.elim (da_sa₁ + da_sa₂) (dz_sa₁ + dz_sa₂) =
      Sum.elim da_sa₁ dz_sa₁ + Sum.elim da_sa₂ dz_sa₂ := by ext (_ | _) <;> rfl
  have hs2 : Sum.elim (a_sa₁ + a_sa₂) (z_sa₁ + z_sa₂) =
      Sum.elim a_sa₁ z_sa₁ + Sum.elim a_sa₂ z_sa₂ := by ext (_ | _) <;> rfl
  have hz : Sum.elim (0 : Sigma ρ → ℝ) (0 : κ → ℝ) = 0 := by ext (_ | _) <;> rfl
  simp only [htrack, Matrix.mulVec_zero, hz, sub_zero] at h₁ h₂ ⊢
  rw [hs1, hs2, Matrix.mulVec_add, h₁, h₂, Matrix.mulVec_add, neg_add]

omit [∀ k, DecidableEq (ρ k)] in
/-- **Remark 3.3 quadratic nonlinearity of the FOTR adjoint mass matrix**: scaling `a_sa` by `c`
scales the `(2, 2)` shift block of `spodMassMatrix` by `c ^ 2` rather than linearly. -/
theorem spodFotr_massMatrix_toBlocks₂₂_smul
    (V_sa W_sa : Matrix m (Sigma ρ) ℝ) (a_sa : Sigma ρ → ℝ) (c : ℝ) :
    (spodMassMatrix V_sa W_sa (c • a_sa)).toBlocks₂₂ =
      (c ^ 2) • (spodMassMatrix V_sa W_sa a_sa).toBlocks₂₂ := by
  rw [spodMassMatrix_toBlocks₂₂, spodMassMatrix_toBlocks₂₂, spodAmpBlockDiag_smul,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]

/-- **Remark 3.3 item (1) — explicit control dependence in FRTO**: `spodFrtoE21` depends affinely on
the control input `u` via `D_s(W_sᵀ B u)`, whereas `IsSpodFotrAdjointODEAt` is independent of
`u`. -/
theorem spodFrtoE21_sub_control
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u₁ u₂ : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    spodFrtoE21 V_s W_s X_s A B u₁ a_s da_s dz_s -
      spodFrtoE21 V_s W_s X_s A B u₂ a_s da_s dz_s =
      spodAmpBlockDiag (W_sᵀ *ᵥ (B *ᵥ (u₁ - u₂))) := by
  simp only [spodFrtoE21_def, add_sub_add_left_eq_sub,
    spodTensorContractMid_spodBasisTransposeDerivTensor]
  ext idx k; simp only [Matrix.sub_apply, spodAmpBlockDiag_apply, Matrix.mulVec_sub, Pi.sub_apply]
  split_ifs <;> ring

omit [∀ k, DecidableEq (ρ k)] in
/-- **Remark 3.3 item (2) — FRTO terminal condition**: whenever the terminal state `spodMassMatrix`
is `PosDef`, `IsSpodFrtoAdjointTerminal` uniquely forces both `a_sa = 0` and `z_sa = 0` (in contrast
to FOTR terminal-shift freedom `zero_amp_isSpodFotrAdjointSol_of_exact_tracking`). -/
theorem isSpodFrtoAdjointTerminal_iff_eq_zero_of_posDef
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    {a_s : Sigma ρ → ℝ} {z_s : κ → ℝ} (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ)
    (hPD : (spodMassMatrix (spodBasisMatrix T_bar U z_s)
      (spodDerivBasisMatrix dT_bar U z_s) a_s).PosDef) :
    IsSpodFrtoAdjointTerminal T_bar dT_bar U a_s z_s a_sa z_sa ↔ a_sa = 0 ∧ z_sa = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hz⟩ ↦ isSpodFrtoAdjointTerminal_of_zero _ _ _ _ _ ha hz⟩
  rw [isSpodFrtoAdjointTerminal_iff, (spodM1_isSymm _).eq, (spodM2_isSymm _).eq,
    ← spodMassMatrix_def] at h
  have h0 : Sum.elim a_sa z_sa = 0 := hPD.mulVec_injective (by rw [h, Matrix.mulVec_zero])
  exact ⟨funext fun i ↦ congrFun h0 (Sum.inl i), funext fun k ↦ congrFun h0 (Sum.inr k)⟩

omit [Fintype n_c] [∀ k, DecidableEq (ρ k)] in
/-- **Remark 3.3 item (3) — control-gradient discrepancy**: when evaluated on aligned primal/adjoint
bases and shifts, `spodFrtoGrad` differs from `spodFotrGrad` by the extra shift-adjoint coupling
term `Bᵀ *ᵥ (W_s(z_s t) *ᵥ (D_s(a_s t) *ᵥ z_sa t))`. -/
theorem spodFrtoGrad_sub_spodFotrGrad
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (B : Matrix m n_c ℝ) (μ : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (u : ℝ → n_c → ℝ) (a_sa : ℝ → Sigma ρ → ℝ) (z_sa : ℝ → κ → ℝ) (t : ℝ) :
    spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t -
      spodFotrGrad B μ u T_bar U a_sa z_s t =
      Bᵀ *ᵥ (spodDerivBasisMatrix dT_bar U (z_s t) *ᵥ (spodAmpBlockDiag (a_s t) *ᵥ z_sa t)) := by
  rw [spodFrtoGrad_apply, spodFotrGrad_apply]; exact add_sub_cancel_left _ _

end StructuralComparison

/-- **Remark 3.3 Direction 1 (`FOTR ∧ ¬ FRTO`)**: on `(spodRotT, spodRotDT, spodRotDDT, spodRotU)`
with identical state and adjoint bases, there exists a primal-control trajectory `(a_s, z_s, u)`
with `PosDef` state `spodMassMatrix` on `[0, 1]` that satisfies `IsSpodFotrOptimality` yet admits
**no** adjoint pair `(a_sa', z_sa')` satisfying `IsSpodFrtoOptimality`. -/
theorem spod_fotr_not_frto_witness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let q₀ : Fin 2 → ℝ := ![1, 0]; let z₀ : Fin 1 → ℝ := 0
    let q_d : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, -1]
    let a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun _ _ ↦ 1
    let z_s : ℝ → Fin 1 → ℝ := 0; let u : ℝ → Fin 1 → ℝ := 0
    (∀ t ∈ Icc (0 : ℝ) 1, (spodMassMatrix (spodBasisMatrix spodRotT spodRotU (z_s t))
      (spodDerivBasisMatrix spodRotDT spodRotU (z_s t)) (a_s t)).PosDef) ∧
      IsSpodFotrOptimality spodRotT spodRotDT spodRotU spodRotT spodRotDT spodRotU
        0 B C q₀ z₀ q_d 1 1 a_s z_s 0 0 u ∧
      ¬ ∃ a_sa' z_sa', IsSpodFrtoOptimality C spodRotT spodRotDT spodRotDDT spodRotU
        0 B q₀ z₀ q_d 1 1 a_s z_s u a_sa' z_sa' := by
  intro B C q₀ z₀ q_d a_s z_s u
  have hstate : IsSpodGalerkinSol spodRotT spodRotDT spodRotU 0 B q₀ z₀ u 1 a_s z_s := by
    have hq : ![Real.cos (z₀ 0), Real.sin (z₀ 0)] = q₀ := by ext i; fin_cases i <;> simp [z₀, q₀]
    have hz_eq : (fun _ : ℝ ↦ z₀) = z_s := rfl
    rw [← hq, ← hz_eq]; exact spodRot_const_state_sol B z₀
  have hadj_fotr : IsSpodFotrAdjointSol spodRotT spodRotU spodRotT spodRotDT spodRotU
      0 C q_d 1 a_s z_s 0 0 := by
    refine isSpodFotrAdjointSol_of_hasDerivAt 0 0 (fun t _ ↦ hasDerivAt_const t _)
      (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ ?_) rfl
    rw [isSpodFotrAdjointODEAt_iff]; refine ⟨?_, by simp⟩
    ext ⟨k, i⟩; fin_cases k; fin_cases i
    simp [C, q_d, a_s, z_s, spodA1_def, spodLift_def, spodBasisMatrix_apply, spodRotT, spodRotU,
      Matrix.mulVec, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_two]
  refine ⟨fun t _ ↦ spodRot_posDef (z_s t) (by simp [a_s]),
    ⟨hstate, hadj_fotr, fun t _ ↦ by simp [spodFotrGrad_apply, u]⟩, ?_⟩
  rintro ⟨a_sa', z_sa', _, hadj, hgrad⟩
  have hz0 : ∀ t ∈ Icc (0 : ℝ) 1, z_sa' t = 0 := fun t ht ↦ by
    ext k; fin_cases k
    have hg := congrFun (hgrad t ht) 0
    simpa [spodFrtoGrad_apply, B, u, a_s, z_s, spodBasisMatrix_apply, spodDerivBasisMatrix_apply,
      spodAmpBlockDiag_apply, spodRotT, spodRotDT, spodRotU, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] using hg
  have hev : z_sa' =ᶠ[𝓝 (1 / 2 : ℝ)] 0 :=
    eventually_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) hz0
  have hdz_half : deriv z_sa' (1 / 2 : ℝ) = 0 :=
    (hev.hasDerivAt_iff.mpr (hasDerivAt_const (1 / 2 : ℝ) 0)).deriv
  have ht_half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrow2 := ((isSpodFrtoAdjointODEAt_iff_components _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    (hadj.1 (1 / 2) ht_half).2.2).2
  have hdz_s : deriv z_s (1 / 2 : ℝ) = 0 := deriv_const (1 / 2 : ℝ) (0 : Fin 1 → ℝ)
  rw [isSpodFrtoAdjoint2At_iff, spodFrtoAdjoint2Lhs_def, hdz_half, hz0 (1 / 2) ht_half,
    (hasDerivAt_const (1 / 2 : ℝ) (fun _ : Sigma (fun _ : Fin 1 ↦ Fin 1) ↦ (1 : ℝ))).deriv,
    hdz_s] at hrow2
  have hc := congrFun hrow2 0
  simp [C, B, u, a_s, z_s, q_d, spodFrtoE21_def, spodRot_NDerivTensor, spodRot_M1DerivTensor,
    spodA1DerivTensor_def, spodBilinDerivTensor_apply, spodLift_def,
    spodTensorContractMid_spodBasisDerivTensor, spodBasisMatrix_apply, spodDerivBasisMatrix_apply,
    spodAmpBlockDiag_apply, spodRotT, spodRotDT, spodRotU, Matrix.mulVec, Matrix.mul_apply,
    Matrix.vecHead, Matrix.vecTail, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] at hc

/-- **Remark 3.3 Direction 2 (`FRTO ∧ ¬ FOTR`)**: on `(spodRot3T, spodRot3DT, spodRot3DDT,
spodRot3U)` with identical state and adjoint bases, there exists a primal-control trajectory
`(a_s, z_s, u)` with `PosDef` state `spodMassMatrix` on `[0, 1]` that satisfies
`IsSpodFrtoOptimality` yet admits **no** adjoint pair `(a_sa', z_sa')` satisfying
`IsSpodFotrOptimality`. -/
theorem spod_frto_not_fotr_witness :
    let B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![5 / 4]]
    let C : Matrix (Fin 3) (Fin 3) ℝ := 1
    let q₀ : Fin 3 → ℝ := ![3 / 5, 0, 4 / 5]; let z₀ : Fin 1 → ℝ := 0
    let α : ℝ → ℝ := fun t ↦ 1 + t - t ^ 2 / 2
    let a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ α t
    let z_s : ℝ → Fin 1 → ℝ := 0; let u : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 - t
    let β : ℝ → ℝ := fun t ↦ (6 / 5) * (1 - t) ^ 2 - (3 / 5) * α t
    let q_d : ℝ → Fin 3 → ℝ :=
      fun t ↦ spodLift (spodBasisMatrix spodRot3T spodRot3U 0) (a_s t) - ![0, β t, -5 / 4]
    let a_sa : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun t _ ↦ t - 1
    let z_sa : ℝ → Fin 1 → ℝ := fun t _ ↦ t - 1
    (∀ t ∈ Icc (0 : ℝ) 1, (spodMassMatrix (spodBasisMatrix spodRot3T spodRot3U (z_s t))
      (spodDerivBasisMatrix spodRot3DT spodRot3U (z_s t)) (a_s t)).PosDef) ∧
      IsSpodFrtoOptimality C spodRot3T spodRot3DT spodRot3DDT spodRot3U
        0 B q₀ z₀ q_d 1 1 a_s z_s u a_sa z_sa ∧
      ¬ ∃ a_sa' z_sa', IsSpodFotrOptimality spodRot3T spodRot3DT spodRot3U
        spodRot3T spodRot3DT spodRot3U 0 B C q₀ z₀ q_d 1 1 a_s z_s a_sa' z_sa' u := by
  intro B C q₀ z₀ α a_s z_s u β q_d a_sa z_sa
  have ha_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a_s (fun _ ↦ 1 - t) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦
      (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).fun_sub
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
  have hasa_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a_sa (fun _ ↦ 1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦
      ((hasDerivAt_id t).fun_sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
  have hzsa_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z_sa (fun _ ↦ 1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦
      ((hasDerivAt_id t).fun_sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
  have hstate : IsSpodGalerkinSol spodRot3T spodRot3DT spodRot3U 0 B q₀ z₀ u 1 a_s z_s := by
    refine isSpodGalerkinSol_of_hasDerivAt (fun t _ ↦ 1 - t) 0 ha_d
      (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ ?_) ?_
    · rw [isSpodGalerkinODEAt_iff]; refine ⟨?_, ?_⟩
      · ext ⟨k, i⟩; fin_cases k; fin_cases i
        simp [spodRot3_spodM1, spodRot3_spodN, spodA1_def, B, u, z_s, spodBasisMatrix_apply,
          spodRot3T, spodRot3U, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      · ext k; fin_cases k
        simp [spodRot3_spodN, spodA2_def, B, u, z_s, spodDerivBasisMatrix_apply,
          spodAmpBlockDiag_apply, spodRot3DT, spodRot3U, Matrix.mulVec, Matrix.mul_apply,
          dotProduct, Fintype.sum_sigma, Fin.sum_univ_three]
    · rw [isSpodGalerkinInit_iff]; refine ⟨?_, rfl⟩
      ext ⟨k, i⟩; fin_cases k; fin_cases i
      simp [a_s, α, z_s, q₀, spodBasisMatrix_apply, spodRot3T, spodRot3U,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hadj : IsSpodFrtoAdjointSol C spodRot3T spodRot3DT spodRot3DDT spodRot3U 0 B q_d u 1
      a_s z_s a_sa z_sa := by
    refine isSpodFrtoAdjointSol_of_hasDerivAt (fun t _ ↦ 1 - t) (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
      ha_d (fun t _ ↦ hasDerivAt_const t _) hasa_d hzsa_d (fun t _ ↦ ?_)
      (isSpodFrtoAdjointTerminal_of_zero _ _ _ _ _ (by ext idx; simp [a_sa])
        (by ext k; simp [z_sa]))
    rw [isSpodFrtoAdjointODEAt_iff_components]; refine ⟨?_, ?_⟩
    · rw [isSpodFrtoAdjoint1At_iff, spodFrtoAdjoint1Lhs_def]; ext ⟨k, i⟩; fin_cases k; fin_cases i
      simp [C, B, u, q_d, a_s, z_s, a_sa, z_sa, spodRot3_spodM1, spodRot3_spodN, spodFrtoE11_def,
        spodFrtoE12_def, spodRot3_M1DerivTensor, spodRot3_NTransposeDerivTensor, spodA1_def,
        spodA2_def, spodBasisMatrix_apply, spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply,
        spodRot3T, spodRot3DT, spodRot3U, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [isSpodFrtoAdjoint2At_iff, spodFrtoAdjoint2Lhs_def]; ext k; fin_cases k
      simp [C, B, u, q_d, a_s, z_s, a_sa, z_sa, α, β, spodRot3_spodN,
        spodFrtoE21_def, spodFrtoE22_def, spodRot3_NDerivTensor, spodRot3_NTransposeDerivTensor,
        spodRot3_M1DerivTensor, spodRot3_M2DerivTensor, spodA1DerivTensor_def,
        spodA2DerivTensor_def, spodBilinDerivTensor_apply,
        spodTensorContractMid_spodBasisDerivTensor,
        spodTensorContractMid_spodBasisTransposeDerivTensor,
        spodTensorContractMid_spodDerivBasisTransposeDerivTensor, spodDerivBasisMatrix_apply,
        spodSecondDerivBasisMatrix_apply, spodAmpBlockDiag_apply, spodRot3DT, spodRot3DDT,
        spodRot3U, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sigma,
        Fin.sum_univ_three]; ring
  have hgrad : ∀ t ∈ Icc (0 : ℝ) 1,
      spodFrtoGrad spodRot3T spodRot3DT spodRot3U B 1 a_s z_s u a_sa z_sa t = 0 := fun t _ ↦ by
    ext k; fin_cases k
    simp [spodFrtoGrad_apply, B, u, a_s, z_s, a_sa, z_sa, spodBasisMatrix_apply,
      spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, spodRot3T, spodRot3DT, spodRot3U,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sigma, Fin.sum_univ_three]
  have hPD : ∀ t ∈ Icc (0 : ℝ) 1, (spodMassMatrix (spodBasisMatrix spodRot3T spodRot3U (z_s t))
      (spodDerivBasisMatrix spodRot3DT spodRot3U (z_s t)) (a_s t)).PosDef := fun t ht ↦
    spodRot3_posDef (z_s t) (by
      have := sq_nonneg (1 - t); dsimp [a_s, α]; nlinarith [ht.1, ht.2])
  refine ⟨hPD, ⟨hstate, hadj, hgrad⟩, ?_⟩
  rintro ⟨a_sa', z_sa', _, hadj', hgrad'⟩
  have ha_eq : ∀ t ∈ Icc (0 : ℝ) 1, a_sa' t ⟨0, 0⟩ = t - 1 := fun t ht ↦ by
    have hg := congrFun (hgrad' t ht) 0
    simp [spodFotrGrad_apply, B, u, spodBasisMatrix_apply, spodRot3T, spodRot3U, Matrix.mulVec,
      Matrix.mul_apply, dotProduct, Fintype.sum_sigma, Fin.sum_univ_three] at hg
    linarith
  have hda_eq : ∀ t ∈ Ioo (0 : ℝ) 1, deriv a_sa' t ⟨0, 0⟩ = 1 := fun t ht ↦ by
    have hev : (fun s ↦ a_sa' s ⟨0, 0⟩) =ᶠ[𝓝 t] fun s ↦ s - 1 :=
      eventually_of_mem (Icc_mem_nhds ht.1 ht.2) ha_eq
    have hd1 : HasDerivAt (fun s ↦ a_sa' s ⟨0, 0⟩) 1 t :=
      hev.hasDerivAt_iff.mpr (((hasDerivAt_id t).fun_sub
        (hasDerivAt_const t (1 : ℝ))).congr_deriv (sub_zero 1))
    have hd2 : HasDerivAt (fun s ↦ a_sa' s ⟨0, 0⟩) (deriv a_sa' t ⟨0, 0⟩) t :=
      hasDerivAt_pi.mp (hadj'.1 t (Ioo_subset_Icc_self ht)).1.hasDerivAt ⟨0, 0⟩
    exact hd2.unique hd1
  have hsin0 : ∀ t ∈ Ioo (3 / 8 : ℝ) 1, Real.sin (z_sa' t 0) = 0 := fun t ht ↦ by
    have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hrow1 := congrFun (((isSpodFotrAdjointODEAt_iff _ _ _ _ _ _ _ _ _ _ _).mp
      (hadj'.1 t (Ioo_subset_Icc_self ht_oo)).2.2).1) ⟨0, 0⟩
    simp only [spodRot3_spodM1, spodRot3_spodN, Matrix.one_mulVec, Matrix.zero_mul,
      Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, hda_eq t ht_oo] at hrow1
    have hβ_neg : β t < 0 := by
      have hsq : (1 - t) ^ 2 < (5 / 8) ^ 2 := by nlinarith [ht.1, ht.2]
      dsimp [β, α]; nlinarith [ht.1, ht.2]
    suffices Real.sin (z_sa' t 0) = 0 ∨ β t = 0 from this.resolve_right hβ_neg.ne
    simpa [C, z_s, q_d, spodA1_def, spodBasisMatrix_apply, spodRot3T, spodRot3U, Matrix.mulVec,
      Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_three] using hrow1
  have ht_half : (1 / 2 : ℝ) ∈ Ioo (3 / 8 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcos_ne : Real.cos (z_sa' (1 / 2) 0) ≠ 0 := fun hc0 ↦ by
    have hsc := Real.sin_sq_add_cos_sq (z_sa' (1 / 2) 0)
    rw [hsin0 (1 / 2) ht_half, hc0] at hsc; norm_num at hsc
  have hdz_half : deriv z_sa' (1 / 2) 0 = 0 := by
    have hev : (fun s ↦ Real.sin (z_sa' s 0)) =ᶠ[𝓝 (1 / 2 : ℝ)] 0 :=
      eventually_of_mem (Ioo_mem_nhds ht_half.1 ht_half.2) hsin0
    have hd0 : HasDerivAt (fun s ↦ Real.sin (z_sa' s 0)) 0 (1 / 2) :=
      hev.hasDerivAt_iff.mpr (hasDerivAt_const (1 / 2 : ℝ) 0)
    have hz_diff := hasDerivAt_pi.mp
      (hadj'.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2.1.hasDerivAt 0
    have hdc : HasDerivAt (fun s ↦ Real.sin (z_sa' s 0))
        (Real.cos (z_sa' (1 / 2) 0) * deriv z_sa' (1 / 2) 0) (1 / 2) :=
      hz_diff.sin
    exact (mul_eq_zero.mp (hdc.unique hd0)).resolve_left hcos_ne
  have hrow2 := congrFun (((isSpodFotrAdjointODEAt_iff _ _ _ _ _ _ _ _ _ _ _).mp
    (hadj'.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2.2).2) 0
  have hdz_vec : deriv z_sa' (1 / 2) = 0 := by ext k; fin_cases k; exact hdz_half
  have ha_vec : a_sa' (1 / 2) = fun _ ↦ -1 / 2 := by
    ext ⟨k, i⟩; fin_cases k; fin_cases i; dsimp
    linarith [ha_eq (1 / 2) ⟨by norm_num, by norm_num⟩]
  have hqd_half : q_d (1 / 2) =
      spodLift (spodBasisMatrix spodRot3T spodRot3U 0) (a_s (1 / 2)) -
        ![0, -21 / 40, -5 / 4] := by
    have hβ_half : β (1 / 2) = -21 / 40 := by dsimp [β, α]; norm_num
    dsimp only [q_d]; rw [hβ_half]
  rw [hdz_vec, ha_vec, hqd_half] at hrow2
  suffices Real.cos (z_sa' 2⁻¹ 0) = 0 by rw [one_div] at hcos_ne; exact hcos_ne this
  simpa [spodRot3_spodN, spodFotrA2_def, spodA2_def, C, z_s, spodLift_def,
    spodDerivBasisMatrix_apply, spodAmpBlockDiag_apply, spodRot3DT, spodRot3U, Matrix.mulVec,
    Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fintype.sum_sigma,
    Fin.sum_univ_three] using hrow2

/-- **Headline Remark 3.3 Theorem — Bidirectional Non-Commutativity of FRTO and FOTR**: for the
sPOD-Galerkin method (`C²` isometric shift families, orthonormal per-frame modes, identical state
and adjoint bases, and strictly `PosDef` state `spodMassMatrix` on `[0, t_f]`), neither
`IsSpodFotrOptimality` implies solvability of `IsSpodFrtoOptimality` nor does `IsSpodFrtoOptimality`
imply solvability of `IsSpodFotrOptimality`. -/
theorem spod_frto_fotr_noncommutativity :
    (∃ (B : Matrix (Fin 2) (Fin 1) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
        (q₀ : Fin 2 → ℝ) (z₀ : Fin 1 → ℝ) (q_d : ℝ → Fin 2 → ℝ)
        (a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (z_s : ℝ → Fin 1 → ℝ)
        (u : ℝ → Fin 1 → ℝ)
        (a_sa : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (z_sa : ℝ → Fin 1 → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, (spodMassMatrix (spodBasisMatrix spodRotT spodRotU (z_s t))
        (spodDerivBasisMatrix spodRotDT spodRotU (z_s t)) (a_s t)).PosDef) ∧
        IsSpodFotrOptimality spodRotT spodRotDT spodRotU spodRotT spodRotDT spodRotU
          0 B C q₀ z₀ q_d 1 1 a_s z_s a_sa z_sa u ∧
        ¬ ∃ a_sa' z_sa', IsSpodFrtoOptimality C spodRotT spodRotDT spodRotDDT spodRotU
          0 B q₀ z₀ q_d 1 1 a_s z_s u a_sa' z_sa') ∧
    (∃ (B : Matrix (Fin 3) (Fin 1) ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
        (q₀ : Fin 3 → ℝ) (z₀ : Fin 1 → ℝ) (q_d : ℝ → Fin 3 → ℝ)
        (a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (z_s : ℝ → Fin 1 → ℝ)
        (u : ℝ → Fin 1 → ℝ)
        (a_sa : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ) (z_sa : ℝ → Fin 1 → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, (spodMassMatrix (spodBasisMatrix spodRot3T spodRot3U (z_s t))
        (spodDerivBasisMatrix spodRot3DT spodRot3U (z_s t)) (a_s t)).PosDef) ∧
        IsSpodFrtoOptimality C spodRot3T spodRot3DT spodRot3DDT spodRot3U
          0 B q₀ z₀ q_d 1 1 a_s z_s u a_sa z_sa ∧
        ¬ ∃ a_sa' z_sa', IsSpodFotrOptimality spodRot3T spodRot3DT spodRot3U
          spodRot3T spodRot3DT spodRot3U 0 B C q₀ z₀ q_d 1 1 a_s z_s a_sa' z_sa' u) := by
  obtain ⟨hPD₁, hfotr₁, hnfrto₁⟩ := spod_fotr_not_frto_witness
  obtain ⟨hPD₂, hfrto₂, hnfotr₂⟩ := spod_frto_not_fotr_witness
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, hPD₁, hfotr₁, hnfrto₁⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, hPD₂, hfrto₂, hnfotr₂⟩⟩

end Papers.arxiv_2412_18950
