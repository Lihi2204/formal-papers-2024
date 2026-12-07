module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanz Martin Cheng, Tapio Helin,
   Ville-Petteri Manninen, Timo Holopainen, Juha Jokinen, Samu Sorvari, Andreas Rupp, "Recovery
   of transversely-isotropic elastic material parameters in induction motor rotors",
   arXiv:2405.06388 (v1), https://arxiv.org/abs/2405.06388v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06388.ConstitutiveModel
public import Papers.arxiv_2405_06388.EnsembleKalman

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Identifiability Dichotomy and Rotor Ensemble Kalman Recovery Bridge

Connects the five-parameter transversely isotropic constitutive elasticity model directly to the
least-squares, maximum-likelihood, and ensemble Kalman inversion spectral recovery algorithms in
standard Lean axioms.

## Main declarations

- **Closed-form transversely isotropic stiffness and exact five-parameter identifiability**:
  `Papers.arxiv_2405_06388.AdmissibleTransIsoSet`,
  `Papers.arxiv_2405_06388.transIsoDenom`,
  `Papers.arxiv_2405_06388.transIsoNormalStiffBlock`,
  `Papers.arxiv_2405_06388.transIsoStiffnessVoigt_eq_orthotropicBlockMatrix`,
  `Papers.arxiv_2405_06388.transIsoStiffnessVoigt_entries`,
  `Papers.arxiv_2405_06388.recoverTransIsoParams`,
  `Papers.arxiv_2405_06388.recoverTransIsoParams_transIsoStiffnessVoigt`,
  `Papers.arxiv_2405_06388.injOn_transIsoStiffnessVoigt_admissibleTransIsoSet`.
- **Modal Rayleigh-quotient forward map, mode-count dichotomy, and Poisson-ratio sensitivity**:
  `Papers.arxiv_2405_06388.modalRayleighForward`,
  `Papers.arxiv_2405_06388.modalRayleighForward_pos`,
  `Papers.arxiv_2405_06388.rigid_modes_unidentifiable`,
  `Papers.arxiv_2405_06388.out_of_plane_shear_unidentifiable`,
  `Papers.arxiv_2405_06388.four_mode_linearized_nullspace`,
  `Papers.arxiv_2405_06388.sevenModeStrains`,
  `Papers.arxiv_2405_06388.six_bending_modes_not_injOn_admissibleTransIsoSet`,
  `Papers.arxiv_2405_06388.injOn_modalRayleighForward_sevenModeStrains`,
  `Papers.arxiv_2405_06388.unique_isMinOn_leastSquaresCost_sevenModeStrains_groundTruthParams`,
  `Papers.arxiv_2405_06388.poisson_ratio_stiffness_sensitivity_bound`.
- **60-member benchmark rotor ensemble and unified end-to-end spectral EKI bridge**:
  `Papers.arxiv_2405_06388.benchmarkEnsemble60`,
  `Papers.arxiv_2405_06388.benchmarkEnsemble60_bounds_and_admissible`,
  `Papers.arxiv_2405_06388.ensembleMean_benchmarkEnsemble60`,
  `Papers.arxiv_2405_06388.ensembleSpan_benchmarkEnsemble60`,
  `Papers.arxiv_2405_06388.posDef_sampleCovPP_benchmarkEnsemble60`,
  `Papers.arxiv_2405_06388.rotor_benchmark_sixty_seven_end_to_end_bridge`.

## Source correspondence

- `ElectricEngine.tex` (`arXiv:2405.06388v1`, Sections 2.2–2.3, Eq. (2.12)):
  stiffness matrix inversion of the five-parameter transversely isotropic compliance model,
  three-component rotor Rayleigh-quotient eigenvalue map, uninformative six zero-strain rigid-body
  modes, and weak eigenvalue dependence on $\nu_{xz}$.
- `numerical_methods.tex` (`arXiv:2405.06388v1`, Sections 3–4):
  mode-count identifiability comparing two bending pairs ($N = 4$) against three bending pairs plus
  one torsional mode ($N = 7$), initialization of $J = 60$ ensemble members inside
  $(0.5\mathbf{p}_{\mathrm{true}}, 1.5\mathbf{p}_{\mathrm{true}})$ with $\alpha = 1$, and noisy
  spectral parameter recovery.

## Formalization Notes

- `modalRayleighForward` and `sevenModeStrains` model the Section 4 spectral forward map via
  frozen-strain Rayleigh quotients rather than proprietary COMSOL finite-element meshes; the source
  preprint states no formal PDE spectral-uniqueness or EKI convergence theorems.
- `benchmarkEnsemble60` samples $60$ symmetric perturbations inside
  $[0.9\mathbf{p}_{\mathrm{true}}, 1.1\mathbf{p}_{\mathrm{true}}] \subset
  (0.5\mathbf{p}_{\mathrm{true}}, 1.5\mathbf{p}_{\mathrm{true}})$ because the full coordinate
  hyperrectangle $(0.5\mathbf{p}_{\mathrm{true}}, 1.5\mathbf{p}_{\mathrm{true}})$ contains
  non-positive-semidefinite parameter vectors violating Eq. (4.1) (for example, when
  $E_x = 1.4 p_{\mathrm{true},0}$ and $G_{xy} = 0.6 p_{\mathrm{true},2}$).
-/

public section

namespace Papers.arxiv_2405_06388

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: Closed-Form Transversely Isotropic Stiffness and Parameter Recovery -/

/-- Physical admissibility region consisting of five-parameter vectors with positive Young's and
shear moduli and strictly positive-definite compliance matrix `transIsoComplianceVoigt`. -/
def AdmissibleTransIsoSet : Set TransIsoParams :=
  {p | HasPositiveModuli p ∧ (transIsoComplianceVoigt p).PosDef}
/-- Definitional unfolding of `AdmissibleTransIsoSet`. -/
theorem admissibleTransIsoSet_def :
    AdmissibleTransIsoSet = {p | HasPositiveModuli p ∧ (transIsoComplianceVoigt p).PosDef} := by
  rfl
/-- Membership characterization for `AdmissibleTransIsoSet`. -/
@[simp, grind =] theorem mem_admissibleTransIsoSet_iff {p : TransIsoParams} :
    p ∈ AdmissibleTransIsoSet ↔ HasPositiveModuli p ∧ (transIsoComplianceVoigt p).PosDef := by
  rfl
/-- Every parameter vector with positive moduli satisfying `SatisfiesStrictPaperConstraint`
belongs to `AdmissibleTransIsoSet`. -/
theorem subset_admissibleTransIsoSet_of_satisfiesStrictPaperConstraint :
    {p : TransIsoParams | HasPositiveModuli p ∧ SatisfiesStrictPaperConstraint p} ⊆
      AdmissibleTransIsoSet := fun _ ⟨hp, hc⟩ ↦
  ⟨hp, posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint hp hc⟩
/-- The benchmark rotor parameter vector `groundTruthParams` lies in `AdmissibleTransIsoSet`. -/
theorem groundTruthParams_mem_admissibleTransIsoSet :
    groundTruthParams ∈ AdmissibleTransIsoSet :=
  ⟨hasPositiveModuli_groundTruthParams, posDef_transIsoComplianceVoigt_groundTruthParams⟩
/-- Every `p ∈ AdmissibleTransIsoSet` has a strictly positive-definite stiffness matrix
`transIsoStiffnessVoigt p`. -/
theorem posDef_transIsoStiffnessVoigt_of_mem_admissibleTransIsoSet {p : TransIsoParams}
    (hp : p ∈ AdmissibleTransIsoSet) : (transIsoStiffnessVoigt p).PosDef := by
  rw [transIsoStiffnessVoigt_def]; exact hp.2.inv

/-- Characteristic denominator `D(p) = 4 * G_{xy} * (E_x - ν_{xz}^2 * E_z) - E_x^2` governing
inversion of the transversely isotropic normal compliance block. -/
def transIsoDenom (p : TransIsoParams) : ℝ :=
  4 * p 2 * (p 0 - (p 4) ^ 2 * p 1) - (p 0) ^ 2
/-- Definitional unfolding of `transIsoDenom p`. -/
theorem transIsoDenom_def (p : TransIsoParams) :
    transIsoDenom p = 4 * p 2 * (p 0 - (p 4) ^ 2 * p 1) - (p 0) ^ 2 := by rfl
/-- Under `HasPositiveModuli p`, `(transIsoComplianceVoigt p).PosDef` holds if and only if
`0 < transIsoDenom p`. -/
theorem posDef_transIsoComplianceVoigt_iff_transIsoDenom_pos {p : TransIsoParams}
    (hp : HasPositiveModuli p) :
    (transIsoComplianceVoigt p).PosDef ↔ 0 < transIsoDenom p := by
  rw [posDef_transIsoComplianceVoigt_iff hp, transIsoDenom_def]
  constructor <;> intro h <;> linarith
/-- Strict positivity of `transIsoDenom p` on `AdmissibleTransIsoSet`. -/
theorem transIsoDenom_pos_of_mem_admissibleTransIsoSet {p : TransIsoParams}
    (hp : p ∈ AdmissibleTransIsoSet) : 0 < transIsoDenom p :=
  (posDef_transIsoComplianceVoigt_iff_transIsoDenom_pos hp.1).mp hp.2

/-- Closed-form `3 × 3` normal stiffness subblock inverse to `transIsoNormalBlock p`. -/
noncomputable def transIsoNormalStiffBlock (p : TransIsoParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := transIsoDenom p
  let c00 := 4 * (p 2) ^ 2 * (p 0 - (p 4) ^ 2 * p 1) / D
  let c01 := 2 * p 2 * ((p 0) ^ 2 - 2 * p 0 * p 2 + 2 * p 2 * (p 4) ^ 2 * p 1) / D
  let c02 := 2 * p 0 * p 1 * p 2 * p 4 / D
  let c22 := p 0 * p 1 * (4 * p 2 - p 0) / D
  Matrix.of ![![c00, c01, c02], ![c01, c00, c02], ![c02, c02, c22]]
/-- Definitional unfolding of `transIsoNormalStiffBlock p`. -/
theorem transIsoNormalStiffBlock_def (p : TransIsoParams) :
    transIsoNormalStiffBlock p =
      let D := transIsoDenom p
      let c00 := 4 * (p 2) ^ 2 * (p 0 - (p 4) ^ 2 * p 1) / D
      let c01 := 2 * p 2 * ((p 0) ^ 2 - 2 * p 0 * p 2 + 2 * p 2 * (p 4) ^ 2 * p 1) / D
      let c02 := 2 * p 0 * p 1 * p 2 * p 4 / D
      let c22 := p 0 * p 1 * (4 * p 2 - p 0) / D
      Matrix.of ![![c00, c01, c02], ![c01, c00, c02], ![c02, c02, c22]] := by rfl
/-- Symmetry of `transIsoNormalStiffBlock p`. -/
@[simp] theorem isSymm_transIsoNormalStiffBlock (p : TransIsoParams) :
    (transIsoNormalStiffBlock p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact matrix-product identity `transIsoNormalBlock p * transIsoNormalStiffBlock p = 1` on
`AdmissibleTransIsoSet`. -/
theorem transIsoNormalBlock_mul_transIsoNormalStiffBlock {p : TransIsoParams}
    (hp : p ∈ AdmissibleTransIsoSet) :
    transIsoNormalBlock p * transIsoNormalStiffBlock p = 1 := by
  rcases hasPositiveModuli_iff.mp hp.1 with ⟨hp0, hp1, hp2, _⟩
  have hD : transIsoDenom p ≠ 0 := (transIsoDenom_pos_of_mem_admissibleTransIsoSet hp).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [transIsoNormalBlock_def, transIsoNormalStiffBlock_def, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    (apply eq_of_sub_eq_zero; norm_num; field_simp [hp0.ne', hp1.ne', hp2.ne', hD];
      rw [transIsoDenom_def]; ring)

/-- On `AdmissibleTransIsoSet`, `(transIsoNormalBlock p)⁻¹ = transIsoNormalStiffBlock p`. -/
theorem inv_transIsoNormalBlock {p : TransIsoParams} (hp : p ∈ AdmissibleTransIsoSet) :
    (transIsoNormalBlock p)⁻¹ = transIsoNormalStiffBlock p := by
  have hN_pos : (transIsoNormalBlock p).PosDef := by
    have h := hp.2
    rw [transIsoComplianceVoigt_def, Elasticity.posDef_orthotropicBlockMatrix_iff] at h
    exact h.1
  have hdet : IsUnit (transIsoNormalBlock p).det := (isUnit_iff_isUnit_det _).mp hN_pos.isUnit
  have hmul := transIsoNormalBlock_mul_transIsoNormalStiffBlock hp
  calc (transIsoNormalBlock p)⁻¹
      = (transIsoNormalBlock p)⁻¹ * (transIsoNormalBlock p * transIsoNormalStiffBlock p) := by
          rw [hmul, Matrix.mul_one]
    _ = ((transIsoNormalBlock p)⁻¹ * transIsoNormalBlock p) * transIsoNormalStiffBlock p :=
          (Matrix.mul_assoc _ _ _).symm
    _ = transIsoNormalStiffBlock p := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Closed-form block-diagonal representation of `transIsoStiffnessVoigt p` on
`AdmissibleTransIsoSet`. -/
theorem transIsoStiffnessVoigt_eq_orthotropicBlockMatrix {p : TransIsoParams}
    (hp : p ∈ AdmissibleTransIsoSet) :
    transIsoStiffnessVoigt p =
      Elasticity.orthotropicBlockMatrix (transIsoNormalStiffBlock p)
        (2 * p 3) (2 * p 3) (2 * p 2) := by
  rcases hasPositiveModuli_iff.mp hp.1 with ⟨_, _, hp2, hp3⟩
  have hN_pos : (transIsoNormalBlock p).PosDef := by
    have h := hp.2
    rw [transIsoComplianceVoigt_def, Elasticity.posDef_orthotropicBlockMatrix_iff] at h
    exact h.1
  have hd3 : (1 / (2 * p 3) : ℝ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hp3.ne')
  have hd2 : (1 / (2 * p 2) : ℝ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hp2.ne')
  rw [transIsoStiffnessVoigt_def, transIsoComplianceVoigt_def,
    orthotropicBlockMatrix_inv hN_pos.isUnit hd3 hd3 hd2, inv_transIsoNormalBlock hp,
    one_div, inv_inv, one_div, inv_inv]

/-- Closed-form shear and normal entries of `transIsoStiffnessVoigt p` for
`p ∈ AdmissibleTransIsoSet`. -/
theorem transIsoStiffnessVoigt_entries {p : TransIsoParams} (hp : p ∈ AdmissibleTransIsoSet) :
    let C := transIsoStiffnessVoigt p
    let D := transIsoDenom p
    C 0 0 = 4 * (p 2) ^ 2 * (p 0 - (p 4) ^ 2 * p 1) / D ∧
    C 1 1 = 4 * (p 2) ^ 2 * (p 0 - (p 4) ^ 2 * p 1) / D ∧
    C 0 1 = 2 * p 2 * ((p 0) ^ 2 - 2 * p 0 * p 2 + 2 * p 2 * (p 4) ^ 2 * p 1) / D ∧
    C 0 2 = 2 * p 0 * p 1 * p 2 * p 4 / D ∧
    C 1 2 = 2 * p 0 * p 1 * p 2 * p 4 / D ∧
    C 2 2 = p 0 * p 1 * (4 * p 2 - p 0) / D ∧
    C 3 3 = 2 * p 3 ∧ C 4 4 = 2 * p 3 ∧ C 5 5 = 2 * p 2 ∧ C 0 0 - C 0 1 = 2 * p 2 := by
  intro C D
  have hD : D ≠ 0 := (transIsoDenom_pos_of_mem_admissibleTransIsoSet hp).ne'
  have hC : C = Elasticity.orthotropicBlockMatrix (transIsoNormalStiffBlock p)
      (2 * p 3) (2 * p 3) (2 * p 2) := transIsoStiffnessVoigt_eq_orthotropicBlockMatrix hp
  have h00 : C 0 0 = 4 * (p 2) ^ 2 * (p 0 - (p 4) ^ 2 * p 1) / D := by
    rw [hC]; simp [Elasticity.orthotropicBlockMatrix_def, transIsoNormalStiffBlock_def, D]
  have h11 : C 1 1 = 4 * (p 2) ^ 2 * (p 0 - (p 4) ^ 2 * p 1) / D := by
    rw [hC]; simp [Elasticity.orthotropicBlockMatrix_def, transIsoNormalStiffBlock_def, D]
  have h01 : C 0 1 = 2 * p 2 * ((p 0) ^ 2 - 2 * p 0 * p 2 + 2 * p 2 * (p 4) ^ 2 * p 1) / D := by
    rw [hC]; simp [Elasticity.orthotropicBlockMatrix_def, transIsoNormalStiffBlock_def, D]
  have h02 : C 0 2 = 2 * p 0 * p 1 * p 2 * p 4 / D := by
    rw [hC]; simp [Elasticity.orthotropicBlockMatrix_def, transIsoNormalStiffBlock_def, D]
  have h12 : C 1 2 = 2 * p 0 * p 1 * p 2 * p 4 / D := by
    rw [hC]; simp [Elasticity.orthotropicBlockMatrix_def, transIsoNormalStiffBlock_def, D]
  have h22 : C 2 2 = p 0 * p 1 * (4 * p 2 - p 0) / D := by
    rw [hC]; simp [Elasticity.orthotropicBlockMatrix_def, transIsoNormalStiffBlock_def, D]
  have h33 : C 3 3 = 2 * p 3 := by rw [hC]; simp
  have h44 : C 4 4 = 2 * p 3 := by rw [hC]; simp
  have h55 : C 5 5 = 2 * p 2 := by rw [hC]; simp
  refine ⟨h00, h11, h01, h02, h12, h22, h33, h44, h55, ?_⟩
  rw [h00, h01]; apply eq_of_sub_eq_zero; field_simp [hD]; dsimp [D]; rw [transIsoDenom_def]; ring

/-- Explicit algebraic left-inverse map reconstructing `![E_x, E_z, G_{xy}, G_{xz}, ν_{xz}]`
directly from five entries `(C 0 0, C 0 1, C 0 2, C 2 2, C 3 3)` of a transversely isotropic
stiffness matrix `C`. -/
noncomputable def recoverTransIsoParams (C : Matrix (Fin 6) (Fin 6) ℝ) : TransIsoParams :=
  let d := C 0 0 - C 0 1
  let s := C 0 0 + C 0 1
  let q := s * C 2 2 - 2 * (C 0 2) ^ 2
  let m := C 0 0 * C 2 2 - (C 0 2) ^ 2
  ![d * q / m, q / s, d / 2, C 3 3 / 2, d * C 0 2 / m]
/-- Definitional unfolding of `recoverTransIsoParams C`. -/
theorem recoverTransIsoParams_def (C : Matrix (Fin 6) (Fin 6) ℝ) :
    recoverTransIsoParams C =
      let d := C 0 0 - C 0 1
      let s := C 0 0 + C 0 1
      let q := s * C 2 2 - 2 * (C 0 2) ^ 2
      let m := C 0 0 * C 2 2 - (C 0 2) ^ 2
      ![d * q / m, q / s, d / 2, C 3 3 / 2, d * C 0 2 / m] := by rfl
/-- `recoverTransIsoParams C` depends only on `(C 0 0, C 0 1, C 0 2, C 2 2, C 3 3)`. -/
theorem recoverTransIsoParams_congr {C₁ C₂ : Matrix (Fin 6) (Fin 6) ℝ}
    (h00 : C₁ 0 0 = C₂ 0 0) (h01 : C₁ 0 1 = C₂ 0 1) (h02 : C₁ 0 2 = C₂ 0 2)
    (h22 : C₁ 2 2 = C₂ 2 2) (h33 : C₁ 3 3 = C₂ 3 3) :
    recoverTransIsoParams C₁ = recoverTransIsoParams C₂ := by
  simp only [recoverTransIsoParams_def, h00, h01, h02, h22, h33]

/-- Exact left-inverse theorem: `recoverTransIsoParams (transIsoStiffnessVoigt p) = p` for every
`p ∈ AdmissibleTransIsoSet`. -/
@[simp, grind =] theorem recoverTransIsoParams_transIsoStiffnessVoigt {p : TransIsoParams}
    (hp : p ∈ AdmissibleTransIsoSet) :
    recoverTransIsoParams (transIsoStiffnessVoigt p) = p := by
  rcases hasPositiveModuli_iff.mp hp.1 with ⟨hp0, hp1, hp2, _⟩
  have hD : transIsoDenom p ≠ 0 := (transIsoDenom_pos_of_mem_admissibleTransIsoSet hp).ne'
  obtain ⟨h00, _, h01, h02, _, h22, h33, _, _, hdiff⟩ := transIsoStiffnessVoigt_entries hp
  have hs : transIsoStiffnessVoigt p 0 0 + transIsoStiffnessVoigt p 0 1 =
      2 * (p 0) ^ 2 * p 2 / transIsoDenom p := by
    rw [h00, h01]; field_simp [hD]; ring
  have hq : (transIsoStiffnessVoigt p 0 0 + transIsoStiffnessVoigt p 0 1) *
        transIsoStiffnessVoigt p 2 2 - 2 * (transIsoStiffnessVoigt p 0 2) ^ 2 =
      2 * (p 0) ^ 2 * p 1 * p 2 / transIsoDenom p := by
    rw [hs, h22, h02]; apply eq_of_sub_eq_zero; field_simp [hD]; rw [transIsoDenom_def]; ring
  have hm : transIsoStiffnessVoigt p 0 0 * transIsoStiffnessVoigt p 2 2 -
        (transIsoStiffnessVoigt p 0 2) ^ 2 =
      4 * p 0 * p 1 * (p 2) ^ 2 / transIsoDenom p := by
    rw [h00, h22, h02]; apply eq_of_sub_eq_zero; field_simp [hD]; rw [transIsoDenom_def]; ring
  rw [recoverTransIsoParams_def]; dsimp only; rw [hq, hs, hm, hdiff, h02, h33]
  ext k; fin_cases k <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    field_simp [hp0.ne', hp1.ne', hp2.ne', hD]
  all_goals ring

/-- Compliance-entry characterization of `recoverTransIsoParams (transIsoStiffnessVoigt p)` via
`((C⁻¹ 0 0)⁻¹, (C⁻¹ 2 2)⁻¹, C 5 5 / 2, C 3 3 / 2, -C⁻¹ 0 2 / C⁻¹ 0 0)`. -/
theorem recoverTransIsoParams_eq_compliance_formula {p : TransIsoParams}
    (hp : p ∈ AdmissibleTransIsoSet) :
    let C := transIsoStiffnessVoigt p
    recoverTransIsoParams C =
      ![(C⁻¹ 0 0)⁻¹, (C⁻¹ 2 2)⁻¹, C 5 5 / 2, C 3 3 / 2, -C⁻¹ 0 2 / C⁻¹ 0 0] := by
  intro C
  rcases hasPositiveModuli_iff.mp hp.1 with ⟨hp0, _, _, _⟩
  have hCinv : C⁻¹ = transIsoComplianceVoigt p := by
    dsimp only [C]; rw [transIsoStiffnessVoigt_def]
    exact Matrix.nonsing_inv_nonsing_inv (transIsoComplianceVoigt p)
      ((isUnit_iff_isUnit_det _).mp hp.2.isUnit)
  obtain ⟨_, _, _, _, _, _, h33, _, h55, _⟩ := transIsoStiffnessVoigt_entries hp
  have hS00 : transIsoComplianceVoigt p 0 0 = 1 / p 0 := by
    simp [transIsoComplianceVoigt_def, Elasticity.orthotropicBlockMatrix_def,
      transIsoNormalBlock_def]
  have hS22 : transIsoComplianceVoigt p 2 2 = 1 / p 1 := by
    simp [transIsoComplianceVoigt_def, Elasticity.orthotropicBlockMatrix_def,
      transIsoNormalBlock_def]
  have hS02 : transIsoComplianceVoigt p 0 2 = -p 4 / p 0 := by
    simp [transIsoComplianceVoigt_def, Elasticity.orthotropicBlockMatrix_def,
      transIsoNormalBlock_def]
  rw [hCinv, hS00, hS22, hS02]; dsimp only [C]
  rw [recoverTransIsoParams_transIsoStiffnessVoigt hp, h33, h55]
  ext k; fin_cases k <;> simp [hp0.ne']

/-- Exact injectivity of the transversely isotropic stiffness map `transIsoStiffnessVoigt` on
`AdmissibleTransIsoSet`. -/
theorem injOn_transIsoStiffnessVoigt_admissibleTransIsoSet :
    Set.InjOn transIsoStiffnessVoigt AdmissibleTransIsoSet := fun p hp q hq hEq ↦ by
  rw [← recoverTransIsoParams_transIsoStiffnessVoigt hp, hEq,
    recoverTransIsoParams_transIsoStiffnessVoigt hq]

/-! ### Section 2: Modal Rayleigh-Quotient Spectral Forward Map and Identifiability Dichotomy -/

/-- `N`-mode rotor Rayleigh-quotient spectral forward operator mapping `p : TransIsoParams` to
the modal eigenvalues `(bgEnergy m + ⟪C(p) coreStrain m, coreStrain m⟫_ℝ) / massNorm m`, where
`bgEnergy m` is the isotropic copper/steel background strain energy and `coreStrain m` is the
effective symmetric strain tensor in the transversely isotropic laminated core. -/
noncomputable def modalRayleighForward {N : ℕ} (bgEnergy : Fin N → ℝ)
    (coreStrain : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (massNorm : Fin N → ℝ)
    (p : TransIsoParams) : Fin N → ℝ :=
  fun m ↦
    (bgEnergy m + ⟪applyVoigtOperator (transIsoStiffnessVoigt p) (coreStrain m), coreStrain m⟫_ℝ) /
      massNorm m
/-- Definitional unfolding of `modalRayleighForward`. -/
theorem modalRayleighForward_def {N : ℕ} (bgEnergy : Fin N → ℝ)
    (coreStrain : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (massNorm : Fin N → ℝ)
    (p : TransIsoParams) :
    modalRayleighForward bgEnergy coreStrain massNorm p =
      fun m ↦
        (bgEnergy m +
            ⟪applyVoigtOperator (transIsoStiffnessVoigt p) (coreStrain m), coreStrain m⟫_ℝ) /
          massNorm m := by rfl
/-- Evaluation of `modalRayleighForward` at mode index `m : Fin N`. -/
@[simp, grind =] theorem modalRayleighForward_apply {N : ℕ} (bgEnergy : Fin N → ℝ)
    (coreStrain : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (massNorm : Fin N → ℝ)
    (p : TransIsoParams) (m : Fin N) :
    modalRayleighForward bgEnergy coreStrain massNorm p m =
      (bgEnergy m +
          ⟪applyVoigtOperator (transIsoStiffnessVoigt p) (coreStrain m), coreStrain m⟫_ℝ) /
        massNorm m := by rfl

/-- Explicit Voigt quadratic expansion of the core strain-energy pairing
`⟪applyVoigtOperator (transIsoStiffnessVoigt p) ε, ε⟫_ℝ` for `p ∈ AdmissibleTransIsoSet` and
symmetric `ε`. -/
theorem core_strain_energy_eq_stiffness_quad {p : TransIsoParams}
    (hp : p ∈ AdmissibleTransIsoSet) {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    ⟪applyVoigtOperator (transIsoStiffnessVoigt p) ε, ε⟫_ℝ =
      transIsoStiffnessVoigt p 0 0 *
          ((Elasticity.voigtVec ε 0) ^ 2 + (Elasticity.voigtVec ε 1) ^ 2) +
        2 * transIsoStiffnessVoigt p 0 1 * Elasticity.voigtVec ε 0 * Elasticity.voigtVec ε 1 +
        2 * transIsoStiffnessVoigt p 0 2 *
          (Elasticity.voigtVec ε 0 + Elasticity.voigtVec ε 1) * Elasticity.voigtVec ε 2 +
        transIsoStiffnessVoigt p 2 2 * (Elasticity.voigtVec ε 2) ^ 2 +
        2 * transIsoStiffnessVoigt p 3 3 *
          ((Elasticity.voigtVec ε 3) ^ 2 + (Elasticity.voigtVec ε 4) ^ 2) +
        2 * (transIsoStiffnessVoigt p 0 0 - transIsoStiffnessVoigt p 0 1) *
          (Elasticity.voigtVec ε 5) ^ 2 := by
  obtain ⟨h00, _, h01, h02, _, h22, h33, _, _, hdiff⟩ := transIsoStiffnessVoigt_entries hp
  rw [real_inner_comm]
  conv_lhs => rw [transIsoStiffnessVoigt_eq_orthotropicBlockMatrix hp]
  rw [frobenius_inner_applyVoigtOperator_orthotropicBlockMatrix _ _ _ _ hε ε]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Function.comp_apply,
    transIsoNormalStiffBlock_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  rw [hdiff, h33, h00, h01, h02, h22]
  ring

private lemma core_strain_energy_pos_of_ne_zero {p : TransIsoParams}
    (hp : p ∈ AdmissibleTransIsoSet) {ε : Matrix (Fin 3) (Fin 3) ℝ}
    (hε : ε.IsSymm) (hε0 : ε ≠ 0) :
    0 < ⟪applyVoigtOperator (transIsoStiffnessVoigt p) ε, ε⟫_ℝ := by
  have hpos_comp : (Elasticity.orthotropicBlockMatrix (transIsoNormalBlock p)
      (1 / (2 * p 3)) (1 / (2 * p 3)) (1 / (2 * p 2))).PosDef := by
    simpa [transIsoComplianceVoigt_def] using hp.2
  rw [real_inner_comm, transIsoStiffnessVoigt_def, transIsoComplianceVoigt_def]
  exact (stiffness_work_pos_of_posDef_orthotropicBlockMatrix hpos_comp).2 ε hε hε0

private lemma core_strain_energy_nonneg {p : TransIsoParams}
    (hp : p ∈ AdmissibleTransIsoSet) {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    0 ≤ ⟪applyVoigtOperator (transIsoStiffnessVoigt p) ε, ε⟫_ℝ := by
  by_cases hε0 : ε = 0
  · subst hε0; simp
  · exact (core_strain_energy_pos_of_ne_zero hp hε hε0).le

/-- Strict positivity of every non-rigid modal eigenvalue: whenever `p ∈ AdmissibleTransIsoSet`,
`0 ≤ bgEnergy m`, `0 < massNorm m`, `(coreStrain m).IsSymm`, and either `coreStrain m ≠ 0` or
`0 < bgEnergy m`, the Rayleigh-quotient eigenvalue is strictly positive. -/
theorem modalRayleighForward_pos {N : ℕ} {bgEnergy : Fin N → ℝ}
    {coreStrain : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {massNorm : Fin N → ℝ}
    {p : TransIsoParams} (hp : p ∈ AdmissibleTransIsoSet) {m : Fin N}
    (hbg : 0 ≤ bgEnergy m) (hmass : 0 < massNorm m) (hsymm : (coreStrain m).IsSymm)
    (hact : coreStrain m ≠ 0 ∨ 0 < bgEnergy m) :
    0 < modalRayleighForward bgEnergy coreStrain massNorm p m := by
  rw [modalRayleighForward_apply]
  rcases hact with hne | hbg_pos
  · exact div_pos (add_pos_of_nonneg_of_pos hbg (core_strain_energy_pos_of_ne_zero hp hsymm hne))
      hmass
  · exact div_pos (add_pos_of_pos_of_nonneg hbg_pos (core_strain_energy_nonneg hp hsymm)) hmass

/-- Rigid-mode unidentifiability: when background and core modal strains vanish identically (such
as the six zero-strain rigid-body motions of an unconstrained rotor), `modalRayleighForward` is
identically zero, all ensemble observation covariances vanish, `ekiStep` and `ekiTrajectory`
leave every ensemble member fixed, and `leastSquaresCost` is constant across `TransIsoParams`. -/
theorem rigid_modes_unidentifiable {N J : ℕ} (massNorm : Fin N → ℝ) :
    let fRigid := modalRayleighForward (0 : Fin N → ℝ) 0 massNorm
    (∀ p : TransIsoParams, fRigid p = 0) ∧
    (∀ ens : Fin J → TransIsoParams, sampleCovGG (fRigid ∘ ens) = 0) ∧
    (∀ ens : Fin J → TransIsoParams, sampleCovPG ens (fRigid ∘ ens) = 0) ∧
    (∀ (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (Λδ : Fin N → ℝ) (η : Fin J → Fin N → ℝ)
        (ens : Fin J → TransIsoParams), ekiStep fRigid Γ α Λδ η ens = ens) ∧
    (∀ (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λδ : Fin N → ℝ)
        (η : ℕ → Fin J → Fin N → ℝ) (ens₀ : Fin J → TransIsoParams) (n : ℕ),
        ekiTrajectory fRigid Γ α Λδ η ens₀ n = ens₀) ∧
    (∀ (Λ : Fin N → ℝ) (p q : TransIsoParams),
      leastSquaresCost fRigid Λ p = leastSquaresCost fRigid Λ q) := by
  intro fRigid
  have hf0 : ∀ p : TransIsoParams, fRigid p = 0 := fun p ↦ by
    ext m; simp [fRigid]
  have hcomp0 : ∀ ens : Fin J → TransIsoParams, fRigid ∘ ens = 0 := fun ens ↦ by
    ext j m; simp [hf0]
  have hGG : ∀ ens : Fin J → TransIsoParams, sampleCovGG (fRigid ∘ ens) = 0 := fun ens ↦ by
    ext i k; rw [hcomp0, sampleCovGG_apply]; simp
  have hPG : ∀ ens : Fin J → TransIsoParams, sampleCovPG ens (fRigid ∘ ens) = 0 := fun ens ↦ by
    ext i k; rw [hcomp0, sampleCovPG_apply]; simp
  have hStep : ∀ (Γ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (Λδ : Fin N → ℝ)
      (η : Fin J → Fin N → ℝ) (ens : Fin J → TransIsoParams),
      ekiStep fRigid Γ α Λδ η ens = ens := fun Γ α Λδ η ens ↦ by
    ext j i; rw [ekiStep_apply, hPG]; simp
  refine ⟨hf0, hGG, hPG, hStep, ?_, fun Λ p q ↦ by
    rw [leastSquaresCost_def, leastSquaresCost_def, hf0 p, hf0 q]⟩
  intro Γ α Λδ η ens₀ n
  induction n with
  | zero => exact ekiTrajectory_zero _ _ _ _ _ _
  | succ n ih => rw [ekiTrajectory_succ, ih, hStep]

/-- Out-of-plane shear modulus ($G_{xz} = p_3$) unidentifiability: if every observed mode has
symmetric core strain with vanishing `yz` and `xz` shear components, then `modalRayleighForward`
is completely independent of `p 3`, and doubling `p 3` yields a distinct admissible parameter
vector with the exact same modal spectrum. -/
theorem out_of_plane_shear_unidentifiable {N : ℕ} (bgEnergy : Fin N → ℝ)
    (coreStrain : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (massNorm : Fin N → ℝ)
    (hsymm : ∀ m : Fin N, (coreStrain m).IsSymm)
    (hshear : ∀ m : Fin N, coreStrain m 1 2 = 0 ∧ coreStrain m 0 2 = 0) :
    (∀ ⦃p q : TransIsoParams⦄, p ∈ AdmissibleTransIsoSet → q ∈ AdmissibleTransIsoSet →
      p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → p 4 = q 4 →
      modalRayleighForward bgEnergy coreStrain massNorm p =
        modalRayleighForward bgEnergy coreStrain massNorm q) ∧
    (∀ p ∈ AdmissibleTransIsoSet,
      ∃ q ∈ AdmissibleTransIsoSet, q ≠ p ∧ q 3 ≠ p 3 ∧
        modalRayleighForward bgEnergy coreStrain massNorm q =
          modalRayleighForward bgEnergy coreStrain massNorm p) := by
  have hinv : ∀ ⦃p q : TransIsoParams⦄, p ∈ AdmissibleTransIsoSet → q ∈ AdmissibleTransIsoSet →
      p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → p 4 = q 4 →
      modalRayleighForward bgEnergy coreStrain massNorm p =
        modalRayleighForward bgEnergy coreStrain massNorm q := by
    intro p q hp hq h0 h1 h2 h4
    have hD : transIsoDenom p = transIsoDenom q := by
      simp only [transIsoDenom_def, h0, h1, h2, h4]
    obtain ⟨hp00, _, hp01, hp02, _, hp22, _, _, _, _⟩ := transIsoStiffnessVoigt_entries hp
    obtain ⟨hq00, _, hq01, hq02, _, hq22, _, _, _, _⟩ := transIsoStiffnessVoigt_entries hq
    have hc00 : transIsoStiffnessVoigt p 0 0 = transIsoStiffnessVoigt q 0 0 := by
      rw [hp00, hq00]; simp only [h0, h1, h2, h4, hD]
    have hc01 : transIsoStiffnessVoigt p 0 1 = transIsoStiffnessVoigt q 0 1 := by
      rw [hp01, hq01]; simp only [h0, h1, h2, h4, hD]
    have hc02 : transIsoStiffnessVoigt p 0 2 = transIsoStiffnessVoigt q 0 2 := by
      rw [hp02, hq02]; simp only [h0, h1, h2, h4, hD]
    have hc22 : transIsoStiffnessVoigt p 2 2 = transIsoStiffnessVoigt q 2 2 := by
      rw [hp22, hq22]; simp only [h0, h1, h2, hD]
    ext m
    rw [modalRayleighForward_apply, modalRayleighForward_apply,
      core_strain_energy_eq_stiffness_quad hp (hsymm m),
      core_strain_energy_eq_stiffness_quad hq (hsymm m)]
    have hu3 : Elasticity.voigtVec (coreStrain m) 3 = 0 := by
      rw [Elasticity.voigtVec_apply, Elasticity.voigtIdx_three]; exact (hshear m).1
    have hu4 : Elasticity.voigtVec (coreStrain m) 4 = 0 := by
      rw [Elasticity.voigtVec_apply, Elasticity.voigtIdx_four]; exact (hshear m).2
    rw [hu3, hu4, hc00, hc01, hc02, hc22]
    ring
  refine ⟨hinv, fun p hp ↦ ?_⟩
  rcases hasPositiveModuli_iff.mp hp.1 with ⟨hp0, hp1, hp2, hp3⟩
  let q : TransIsoParams := ![p 0, p 1, p 2, 2 * p 3, p 4]
  have hq_mod : HasPositiveModuli q := by
    rw [hasPositiveModuli_iff]
    exact ⟨hp0, hp1, hp2, by change 0 < 2 * p 3; positivity⟩
  have hq_adm : q ∈ AdmissibleTransIsoSet := by
    refine ⟨hq_mod, (posDef_transIsoComplianceVoigt_iff_transIsoDenom_pos hq_mod).mpr ?_⟩
    have hD := transIsoDenom_pos_of_mem_admissibleTransIsoSet hp
    simpa [transIsoDenom_def, q] using hD
  have hq3_ne : q 3 ≠ p 3 := by
    change 2 * p 3 ≠ p 3; linarith
  exact ⟨q, hq_adm, fun hqp ↦ hq3_ne (congrFun hqp 3), hq3_ne,
    hinv hq_adm hp rfl rfl rfl rfl⟩

/-- Four-mode linearized nullspace theorem: for any `4 × 5` sensitivity matrix `Dfn` (modeling
two bending mode pairs attempting to recover five elastic constants), there exists a nonzero
parameter perturbation `δp ≠ 0` in the kernel of `Dfn`, producing a full line `pTrue + t • δp` of
exact zero-cost least-squares minimizers through `pTrue`. -/
theorem four_mode_linearized_nullspace (Dfn : Matrix (Fin 4) (Fin 5) ℝ) :
    ∃ δp : TransIsoParams, δp ≠ 0 ∧ Dfn *ᵥ δp = 0 ∧
      ∀ (fn : Fin 4 → ℝ) (pTrue : TransIsoParams) (t : ℝ),
        leastSquaresCost (fun p ↦ fn + Dfn *ᵥ (p - pTrue)) fn (pTrue + t • δp) = 0 := by
  have hker_ne_bot : LinearMap.ker Dfn.mulVecLin ≠ ⊥ := by
    intro hbot
    have hinj := LinearMap.ker_eq_bot.mp hbot
    have hdim := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hdim
    omega
  obtain ⟨δp, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hmul : Dfn *ᵥ δp = 0 := LinearMap.mem_ker.mp hmem
  refine ⟨δp, hne, hmul, fun fn pTrue t ↦ ?_⟩
  rw [leastSquaresCost_eq_zero_iff, add_sub_cancel_left, mulVec_smul, hmul, smul_zero, add_zero]

/-- Concrete 7-mode rotor strain family consisting of three `xz`/`yz` bending mode pairs (`0..5`)
with isotropic transverse dilation and flexural shear plus one pure `xy` torsional shear mode
(`6`). -/
def sevenModeStrains : Fin 7 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Elasticity.voigtToMatrix ![0, 0, 1, 0, 1, 0]
  | 1 => Elasticity.voigtToMatrix ![0, 0, 1, 2, 0, 0]
  | 2 => Elasticity.voigtToMatrix ![1, 1, 1, 0, 1, 0]
  | 3 => Elasticity.voigtToMatrix ![1, 1, -1, 1, 0, 0]
  | 4 => Elasticity.voigtToMatrix ![2, 2, 1, 0, 1, 0]
  | 5 => Elasticity.voigtToMatrix ![2, 2, -1, 1, 0, 0]
  | 6 => Elasticity.voigtToMatrix ![0, 0, 0, 0, 0, 1]
/-- Every strain tensor in `sevenModeStrains` is symmetric. -/
@[simp] theorem isSymm_sevenModeStrains (m : Fin 7) : (sevenModeStrains m).IsSymm := by
  fin_cases m <;> exact Elasticity.isSymm_voigtToMatrix _
/-- Every strain tensor in `sevenModeStrains` is nonzero. -/
theorem sevenModeStrains_ne_zero (m : Fin 7) : sevenModeStrains m ≠ 0 := by
  intro h0
  have hv := congrArg Elasticity.voigtVec h0; rw [Elasticity.voigtVec_zero] at hv
  fin_cases m <;> simp only [sevenModeStrains, Elasticity.voigtVec_voigtToMatrix] at hv <;>
    first | exact one_ne_zero (congrFun hv 2) | exact one_ne_zero (congrFun hv 0) |
      exact two_ne_zero (congrFun hv 0) | exact one_ne_zero (congrFun hv 5)

/-- Without the torsional mode, the six bending modes (`0..5`) of `sevenModeStrains` cannot
simultaneously distinguish all five parameters `(E_x, E_z, G_{xy}, G_{xz}, ν_{xz})` on
`AdmissibleTransIsoSet`: there exist distinct admissible parameters producing identical
eigenvalues across all six bending modes. -/
theorem six_bending_modes_not_injOn_admissibleTransIsoSet (bgEnergy : Fin 6 → ℝ)
    (massNorm : Fin 6 → ℝ) :
    let sixBending : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun m ↦ sevenModeStrains ⟨m.val, by omega⟩
    ¬ Set.InjOn (modalRayleighForward bgEnergy sixBending massNorm) AdmissibleTransIsoSet := by
  intro sixBending hinj
  let p : TransIsoParams := ![3 / 2, 1, 1 / 2, 1, 0]
  let q : TransIsoParams := ![12 / 5, 1, 1, 1, 0]
  have hp : p ∈ AdmissibleTransIsoSet := by
    have hmod : HasPositiveModuli p := by rw [hasPositiveModuli_iff]; norm_num [p]
    refine ⟨hmod, (posDef_transIsoComplianceVoigt_iff_transIsoDenom_pos hmod).mpr ?_⟩
    norm_num [transIsoDenom_def, p]
  have hq : q ∈ AdmissibleTransIsoSet := by
    have hmod : HasPositiveModuli q := by rw [hasPositiveModuli_iff]; norm_num [q]
    refine ⟨hmod, (posDef_transIsoComplianceVoigt_iff_transIsoDenom_pos hmod).mpr ?_⟩
    norm_num [transIsoDenom_def, q]
  have hpq_ne : p ≠ q := by
    intro h; have h0 := congrFun h 0; norm_num [p, q] at h0
  apply hpq_ne (hinj hp hq ?_)
  obtain ⟨hp00, _, hp01, hp02, _, hp22, hp33, _, _, _⟩ := transIsoStiffnessVoigt_entries hp
  obtain ⟨hq00, _, hq01, hq02, _, hq22, hq33, _, _, _⟩ := transIsoStiffnessVoigt_entries hq
  have hsum : transIsoStiffnessVoigt p 0 0 + transIsoStiffnessVoigt p 0 1 =
      transIsoStiffnessVoigt q 0 0 + transIsoStiffnessVoigt q 0 1 := by
    rw [hp00, hp01, hq00, hq01]; norm_num [transIsoDenom_def, p, q]
  have hc02 : transIsoStiffnessVoigt p 0 2 = transIsoStiffnessVoigt q 0 2 := by
    rw [hp02, hq02]; norm_num [transIsoDenom_def, p, q]
  have hc22 : transIsoStiffnessVoigt p 2 2 = transIsoStiffnessVoigt q 2 2 := by
    rw [hp22, hq22]; norm_num [transIsoDenom_def, p, q]
  have hc33 : transIsoStiffnessVoigt p 3 3 = transIsoStiffnessVoigt q 3 3 := by
    rw [hp33, hq33]; norm_num [p, q]
  ext m
  have hsymm : (sixBending m).IsSymm := isSymm_sevenModeStrains ⟨m.val, by omega⟩
  rw [modalRayleighForward_apply, modalRayleighForward_apply,
    core_strain_energy_eq_stiffness_quad hp hsymm,
    core_strain_energy_eq_stiffness_quad hq hsymm]
  congr 1; congr 1
  fin_cases m <;>
    simp only [sixBending, sevenModeStrains, Elasticity.voigtVec_voigtToMatrix,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;>
    norm_num <;> linarith [hsum, hc02, hc22, hc33]

/-- Full 5-parameter identifiability with three bending pairs plus one torsional mode (`N = 7`):
for any background energy vector `bgEnergy : Fin 7 → ℝ` and nonzero modal mass normalizations
`massNorm : Fin 7 → ℝ`, `modalRayleighForward bgEnergy sevenModeStrains massNorm` is injective on
`AdmissibleTransIsoSet`. -/
theorem injOn_modalRayleighForward_sevenModeStrains (bgEnergy : Fin 7 → ℝ)
    {massNorm : Fin 7 → ℝ} (hmass : ∀ m : Fin 7, massNorm m ≠ 0) :
    Set.InjOn (modalRayleighForward bgEnergy sevenModeStrains massNorm) AdmissibleTransIsoSet := by
  intro p hp q hq hEq
  set Cp := transIsoStiffnessVoigt p
  set Cq := transIsoStiffnessVoigt q
  have hE : ∀ m : Fin 7,
      ⟪applyVoigtOperator Cp (sevenModeStrains m), sevenModeStrains m⟫_ℝ =
        ⟪applyVoigtOperator Cq (sevenModeStrains m), sevenModeStrains m⟫_ℝ := fun m ↦ by
    have hm := congrFun hEq m
    rw [modalRayleighForward_apply, modalRayleighForward_apply, div_left_inj₀ (hmass m)] at hm
    linarith
  have h0 := hE 0; have h1 := hE 1; have h2 := hE 2; have h3 := hE 3; have h6 := hE 6
  rw [core_strain_energy_eq_stiffness_quad hp (isSymm_sevenModeStrains 0),
    core_strain_energy_eq_stiffness_quad hq (isSymm_sevenModeStrains 0)] at h0
  rw [core_strain_energy_eq_stiffness_quad hp (isSymm_sevenModeStrains 1),
    core_strain_energy_eq_stiffness_quad hq (isSymm_sevenModeStrains 1)] at h1
  rw [core_strain_energy_eq_stiffness_quad hp (isSymm_sevenModeStrains 2),
    core_strain_energy_eq_stiffness_quad hq (isSymm_sevenModeStrains 2)] at h2
  rw [core_strain_energy_eq_stiffness_quad hp (isSymm_sevenModeStrains 3),
    core_strain_energy_eq_stiffness_quad hq (isSymm_sevenModeStrains 3)] at h3
  rw [core_strain_energy_eq_stiffness_quad hp (isSymm_sevenModeStrains 6),
    core_strain_energy_eq_stiffness_quad hq (isSymm_sevenModeStrains 6)] at h6
  simp only [sevenModeStrains, Elasticity.voigtVec_voigtToMatrix, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at h0 h1 h2 h3 h6
  norm_num at h0 h1 h2 h3 h6
  have hc33 : Cp 3 3 = Cq 3 3 := by linarith
  have hc22 : Cp 2 2 = Cq 2 2 := by linarith
  have hc02 : Cp 0 2 = Cq 0 2 := by linarith
  have hc00 : Cp 0 0 = Cq 0 0 := by linarith
  have hc01 : Cp 0 1 = Cq 0 1 := by linarith
  rw [← recoverTransIsoParams_transIsoStiffnessVoigt hp,
    ← recoverTransIsoParams_transIsoStiffnessVoigt hq]
  exact recoverTransIsoParams_congr hc00 hc01 hc02 hc22 hc33

/-- Unique global least-squares parameter identifiability at `groundTruthParams` on
`AdmissibleTransIsoSet` under the 7-mode rotor forward map (`3` bending pairs + `1` torsional
mode) with unit mass normalization. -/
theorem unique_isMinOn_leastSquaresCost_sevenModeStrains_groundTruthParams
    (bgEnergy : Fin 7 → ℝ) :
    let f₇ := modalRayleighForward bgEnergy sevenModeStrains (fun _ ↦ 1)
    IsMinOn (leastSquaresCost f₇ (f₇ groundTruthParams)) AdmissibleTransIsoSet
        groundTruthParams ∧
      ∀ p ∈ AdmissibleTransIsoSet,
        IsMinOn (leastSquaresCost f₇ (f₇ groundTruthParams)) AdmissibleTransIsoSet p →
          p = groundTruthParams :=
  unique_isMinOn_leastSquaresCost_of_injOn
    (injOn_modalRayleighForward_sevenModeStrains bgEnergy (fun _ ↦ one_ne_zero))
    groundTruthParams_mem_admissibleTransIsoSet

/-- Reference benchmark parameter vector `![2e11, 2e8, 7.6923e10, 5e8, 0]` obtained from
`groundTruthParams` by setting the out-of-plane Poisson ratio $\nu_{xz}$ to zero. -/
noncomputable def groundTruthZeroPoisson : TransIsoParams := ![2e11, 2e8, 7.6923e10, 5e8, 0]
/-- Definitional unfolding of `groundTruthZeroPoisson`. -/
theorem groundTruthZeroPoisson_def :
    groundTruthZeroPoisson = ![2e11, 2e8, 7.6923e10, 5e8, 0] := by rfl
/-- `groundTruthZeroPoisson` belongs to `AdmissibleTransIsoSet`. -/
theorem groundTruthZeroPoisson_mem_admissibleTransIsoSet :
    groundTruthZeroPoisson ∈ AdmissibleTransIsoSet := by
  have hmod : HasPositiveModuli groundTruthZeroPoisson := by
    rw [hasPositiveModuli_iff, groundTruthZeroPoisson_def]; norm_num
  refine ⟨hmod, (posDef_transIsoComplianceVoigt_iff_transIsoDenom_pos hmod).mpr ?_⟩
  rw [transIsoDenom_def, groundTruthZeroPoisson_def]; norm_num

/-- Quantitative Poisson-ratio stiffness sensitivity law and benchmark bound: the relative shift
in in-plane normal stiffness `C 0 0` induced by nonzero $\nu_{xz}$ equals
`ν^2 * (E_z / E_x) * E_x^2 / D(p)`, which at `groundTruthParams` (`E_z / E_x = 1e-3`, `ν = 0.3`)
is strictly less than `1e-3`, explaining the flat sensitivity landscape with respect to
$\nu_{xz}$. -/
theorem poisson_ratio_stiffness_sensitivity_bound :
    (∀ {Ex Ez Gxy Gxz ν : ℝ},
      let p := mkTransIsoParams Ex Ez Gxy Gxz ν
      let p₀ := mkTransIsoParams Ex Ez Gxy Gxz 0
      p ∈ AdmissibleTransIsoSet → p₀ ∈ AdmissibleTransIsoSet →
      (transIsoStiffnessVoigt p 0 0 - transIsoStiffnessVoigt p₀ 0 0) /
          transIsoStiffnessVoigt p₀ 0 0 =
        ν ^ 2 * (Ez / Ex) * Ex ^ 2 / transIsoDenom p) ∧
    groundTruthParams 1 / groundTruthParams 0 = 1e-3 ∧
    |transIsoStiffnessVoigt groundTruthParams 0 0 -
        transIsoStiffnessVoigt groundTruthZeroPoisson 0 0| /
      transIsoStiffnessVoigt groundTruthZeroPoisson 0 0 < 1e-3 := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro Ex Ez Gxy Gxz ν p p₀ hp hp₀
    rcases hasPositiveModuli_iff.mp hp.1 with ⟨hEx, _, hGxy, _⟩
    simp only [p, mkTransIsoParams_zero, mkTransIsoParams_two] at hEx hGxy
    have hDp : transIsoDenom p ≠ 0 := (transIsoDenom_pos_of_mem_admissibleTransIsoSet hp).ne'
    have hDp₀_pos := transIsoDenom_pos_of_mem_admissibleTransIsoSet hp₀
    have h4G : 4 * Gxy - Ex ≠ 0 := by
      intro h0
      rw [transIsoDenom_def] at hDp₀_pos
      simp only [p₀, mkTransIsoParams_zero, mkTransIsoParams_one, mkTransIsoParams_two,
        mkTransIsoParams_four] at hDp₀_pos
      nlinarith
    obtain ⟨hc, _⟩ := transIsoStiffnessVoigt_entries hp
    obtain ⟨hc₀, _⟩ := transIsoStiffnessVoigt_entries hp₀
    have hDp₀_eq : transIsoDenom p₀ = Ex * (4 * Gxy - Ex) := by
      rw [transIsoDenom_def]
      simp only [p₀, mkTransIsoParams_zero, mkTransIsoParams_one, mkTransIsoParams_two,
        mkTransIsoParams_four]; ring
    have hDp_eq : transIsoDenom p = 4 * Gxy * (Ex - ν ^ 2 * Ez) - Ex ^ 2 := by
      rw [transIsoDenom_def]
      simp only [p, mkTransIsoParams_zero, mkTransIsoParams_one, mkTransIsoParams_two,
        mkTransIsoParams_four]
    have hDp' : 4 * Gxy * (Ex - ν ^ 2 * Ez) - Ex ^ 2 ≠ 0 := hDp_eq ▸ hDp
    rw [hc, hc₀, hDp₀_eq, hDp_eq]
    simp only [p, p₀, mkTransIsoParams_zero, mkTransIsoParams_one, mkTransIsoParams_two,
      mkTransIsoParams_four]
    apply eq_of_sub_eq_zero
    field_simp [hEx.ne', hGxy.ne', h4G, hDp']
    ring
  · obtain ⟨hc, _⟩ := transIsoStiffnessVoigt_entries groundTruthParams_mem_admissibleTransIsoSet
    obtain ⟨hc₀, _⟩ :=
      transIsoStiffnessVoigt_entries groundTruthZeroPoisson_mem_admissibleTransIsoSet
    rw [hc, hc₀, transIsoDenom_def, transIsoDenom_def, groundTruthZeroPoisson_def]
    simp only [groundTruthParams_zero, groundTruthParams_one, groundTruthParams_two,
      groundTruthParams_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-! ### Section 3: 60-Member Rotor Benchmark Ensemble and Unified Spectral EKI Bridge -/

private lemma groundTruthParams_pos (k : Fin 5) : 0 < groundTruthParams k := by
  fin_cases k <;> norm_num

/-- Every parameter vector within `±10%` coordinatewise of `groundTruthParams` has positive
moduli, satisfies `SatisfiesStrictPaperConstraint`, belongs to `AdmissibleTransIsoSet`, and has
strictly positive-definite compliance and stiffness matrices. -/
theorem admissible_of_near_groundTruthParams {p : TransIsoParams}
    (hnear : ∀ k : Fin 5,
      (9 / 10 : ℝ) * groundTruthParams k ≤ p k ∧ p k ≤ (11 / 10 : ℝ) * groundTruthParams k) :
    HasPositiveModuli p ∧
      SatisfiesStrictPaperConstraint p ∧
      p ∈ AdmissibleTransIsoSet ∧
      (transIsoComplianceVoigt p).PosDef ∧
      (transIsoStiffnessVoigt p).PosDef := by
  have h0 := hnear 0; have h1 := hnear 1; have h2 := hnear 2
  have h3 := hnear 3; have h4 := hnear 4
  simp only [groundTruthParams_zero, groundTruthParams_one, groundTruthParams_two,
    groundTruthParams_three, groundTruthParams_four] at h0 h1 h2 h3 h4
  have hp_mod : HasPositiveModuli p :=
    hasPositiveModuli_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hp2_pos : 0 < p 2 := by linarith
  have hnonneg : 0 ≤ p 0 / (2 * p 2) - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  have hp0_sq : (p 0) ^ 2 ≤ (2.2e11 : ℝ) ^ 2 := by nlinarith
  have hp4_sq : (p 4) ^ 2 ≤ (0.33 : ℝ) ^ 2 := by nlinarith
  have hprod_lo : 4 * (6.92307e10 : ℝ) * 1.8e11 ≤ 4 * p 2 * p 0 := by nlinarith
  have hprod_hi : 4 * p 2 * (p 4) ^ 2 * p 1 ≤
      4 * (8.46153e10 : ℝ) * (0.33 : ℝ) ^ 2 * 2.2e8 := by
    have h41 : (p 4) ^ 2 * p 1 ≤ (0.33 : ℝ) ^ 2 * 2.2e8 := by nlinarith [sq_nonneg (p 4)]
    nlinarith [sq_nonneg (p 4)]
  have hstrict_poly : (p 0) ^ 2 + 4 * p 2 * (p 4) ^ 2 * p 1 < 4 * p 2 * p 0 := by
    linarith
  have hc : SatisfiesStrictPaperConstraint p := by
    rw [satisfiesStrictPaperConstraint_iff, abs_of_nonneg hnonneg]
    refine ⟨?_, by linarith⟩
    have hrew : p 0 * (p 0 / (2 * p 2) - 1) = ((p 0) ^ 2 - 2 * p 2 * p 0) / (2 * p 2) := by
      field_simp [hp2_pos.ne']
    rw [hrew]
    have hlt : ((p 0) ^ 2 - 2 * p 2 * p 0) / (2 * p 2) < p 0 - 2 * (p 4) ^ 2 * p 1 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hcomp_pd := posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint hp_mod hc
  have hstiff_pd := posDef_transIsoStiffnessVoigt_of_satisfiesStrictPaperConstraint hp_mod hc
  exact ⟨hp_mod, hc, ⟨hp_mod, hcomp_pd⟩, hcomp_pd, hstiff_pd⟩

/-- Explicit 60-member initial rotor ensemble `benchmarkEnsemble60 : Fin 60 → TransIsoParams`
centered at `groundTruthParams` (`6` symmetric `±` perturbation scales along each of the `5`
coordinate axes inside `[0.9 * p_true, 1.1 * p_true] ⊂ (0.5 * p_true, 1.5 * p_true)`). -/
noncomputable def benchmarkEnsemble60 (j : Fin 60) : TransIsoParams :=
  fun k ↦ groundTruthParams k *
    (1 + if k = ⟨j.val % 5, by omega⟩ then
      (if (j.val / 5) % 2 = 0 then (1 : ℝ) else -1) * (((j.val / 10 : ℕ) + 1 : ℝ) / 60)
    else 0)
/-- Definitional unfolding of `benchmarkEnsemble60`. -/
theorem benchmarkEnsemble60_def (j : Fin 60) :
    benchmarkEnsemble60 j = fun k ↦ groundTruthParams k *
      (1 + if k = ⟨j.val % 5, by omega⟩ then
        (if (j.val / 5) % 2 = 0 then (1 : ℝ) else -1) * (((j.val / 10 : ℕ) + 1 : ℝ) / 60)
      else 0) := by rfl
/-- Coordinate `k` of `benchmarkEnsemble60 j`. -/
@[simp, grind =] theorem benchmarkEnsemble60_apply (j : Fin 60) (k : Fin 5) :
    benchmarkEnsemble60 j k = groundTruthParams k *
      (1 + if k = ⟨j.val % 5, by omega⟩ then
        (if (j.val / 5) % 2 = 0 then (1 : ℝ) else -1) * (((j.val / 10 : ℕ) + 1 : ℝ) / 60)
      else 0) := by rfl

private lemma benchmarkEnsemble60_mem_tenth_box (j : Fin 60) (k : Fin 5) :
    (9 / 10 : ℝ) * groundTruthParams k ≤ benchmarkEnsemble60 j k ∧
      benchmarkEnsemble60 j k ≤ (11 / 10 : ℝ) * groundTruthParams k := by
  have hgt := groundTruthParams_pos k
  have hq_le : ((j.val / 10 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : j.val / 10 ≤ 5)
  have hscale_lo : 0 ≤ (((j.val / 10 : ℕ) + 1 : ℝ) / 60) := by positivity
  have hscale_hi : (((j.val / 10 : ℕ) + 1 : ℝ) / 60) ≤ 1 / 10 := by linarith
  rw [benchmarkEnsemble60_apply]
  split_ifs <;> (constructor <;> nlinarith)

/-- Every member of `benchmarkEnsemble60` lies strictly inside the initialization box
`(0.5 * groundTruthParams k, 1.5 * groundTruthParams k)` and belongs to `AdmissibleTransIsoSet`
with positive moduli, strict Arnold–Falk constraint satisfaction, and positive-definite compliance
and stiffness matrices. -/
theorem benchmarkEnsemble60_bounds_and_admissible (j : Fin 60) :
    (∀ k : Fin 5, 0.5 * groundTruthParams k < benchmarkEnsemble60 j k ∧
      benchmarkEnsemble60 j k < 1.5 * groundTruthParams k) ∧
    HasPositiveModuli (benchmarkEnsemble60 j) ∧
    SatisfiesStrictPaperConstraint (benchmarkEnsemble60 j) ∧
    benchmarkEnsemble60 j ∈ AdmissibleTransIsoSet ∧
    (transIsoComplianceVoigt (benchmarkEnsemble60 j)).PosDef ∧
    (transIsoStiffnessVoigt (benchmarkEnsemble60 j)).PosDef := by
  refine ⟨fun k ↦ ?_, admissible_of_near_groundTruthParams (benchmarkEnsemble60_mem_tenth_box j)⟩
  obtain ⟨hlo, hhi⟩ := benchmarkEnsemble60_mem_tenth_box j k
  have hgt := groundTruthParams_pos k
  exact ⟨by linarith, by linarith⟩

private def pairPermFin60 : Equiv.Perm (Fin 60) where
  toFun j := ⟨if (j.val / 5) % 2 = 0 then j.val + 5 else j.val - 5, by split_ifs <;> omega⟩
  invFun j := ⟨if (j.val / 5) % 2 = 0 then j.val + 5 else j.val - 5, by split_ifs <;> omega⟩
  left_inv j := by ext; dsimp; split_ifs <;> omega
  right_inv j := by ext; dsimp; split_ifs <;> omega

private lemma benchmarkEnsemble60_add_pairPerm (j : Fin 60) (k : Fin 5) :
    benchmarkEnsemble60 j k + benchmarkEnsemble60 (pairPermFin60 j) k =
      2 * groundTruthParams k := by
  have hmod : (pairPermFin60 j).val % 5 = j.val % 5 := by dsimp [pairPermFin60]; split_ifs <;> omega
  have hdiv10 : (pairPermFin60 j).val / 10 = j.val / 10 := by
    dsimp [pairPermFin60]; split_ifs <;> omega
  have hcoord : (⟨(pairPermFin60 j).val % 5, by omega⟩ : Fin 5) = ⟨j.val % 5, by omega⟩ :=
    Fin.ext hmod
  rw [benchmarkEnsemble60_apply, benchmarkEnsemble60_apply, hcoord, hdiv10]
  by_cases hk : k = ⟨j.val % 5, by omega⟩
  · simp only [hk, ↓reduceIte]
    by_cases hs : (j.val / 5) % 2 = 0
    · have hs' : ((pairPermFin60 j).val / 5) % 2 ≠ 0 := by
        dsimp [pairPermFin60]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]; omega
      simp only [hs, ↓reduceIte, hs']; ring
    · have hs' : ((pairPermFin60 j).val / 5) % 2 = 0 := by
        dsimp [pairPermFin60]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]; omega
      simp only [hs, ↓reduceIte, hs']; ring
  · simp only [hk, ↓reduceIte]; ring

/-- The sample mean of `benchmarkEnsemble60` equals `groundTruthParams` exactly. -/
@[simp, grind =] theorem ensembleMean_benchmarkEnsemble60 :
    ensembleMean benchmarkEnsemble60 = groundTruthParams := by
  ext k; rw [ensembleMean_apply]
  have hsum_perm : ∑ j : Fin 60, benchmarkEnsemble60 (pairPermFin60 j) k =
      ∑ j : Fin 60, benchmarkEnsemble60 j k :=
    Equiv.sum_comp pairPermFin60 (fun j ↦ benchmarkEnsemble60 j k)
  have hdouble : 2 * ∑ j : Fin 60, benchmarkEnsemble60 j k = 120 * groundTruthParams k := by
    calc 2 * ∑ j : Fin 60, benchmarkEnsemble60 j k
        = ∑ j : Fin 60, benchmarkEnsemble60 j k +
            ∑ j : Fin 60, benchmarkEnsemble60 (pairPermFin60 j) k := by linarith
      _ = ∑ j : Fin 60, (benchmarkEnsemble60 j k + benchmarkEnsemble60 (pairPermFin60 j) k) :=
          Finset.sum_add_distrib.symm
      _ = ∑ _ : Fin 60, (2 * groundTruthParams k) :=
          Finset.sum_congr rfl fun j _ ↦ benchmarkEnsemble60_add_pairPerm j k
      _ = 120 * groundTruthParams k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- The 60-member benchmark ensemble spans the entire five-dimensional parameter space
`ensembleSpan benchmarkEnsemble60 = ⊤`. -/
@[simp] theorem ensembleSpan_benchmarkEnsemble60 :
    ensembleSpan benchmarkEnsemble60 = ⊤ := by
  rw [eq_top_iff]; intro v _
  have hbasis : ∀ i : Fin 5, Pi.single i (1 : ℝ) ∈ ensembleSpan benchmarkEnsemble60 := by
    intro i
    let j₀ : Fin 60 := ⟨i.val, by omega⟩; let j₁ : Fin 60 := ⟨i.val + 5, by omega⟩
    have hdiff_mem : benchmarkEnsemble60 j₀ - benchmarkEnsemble60 j₁ ∈
        ensembleSpan benchmarkEnsemble60 :=
      Submodule.sub_mem _ (mem_ensembleSpan_self _ j₀) (mem_ensembleSpan_self _ j₁)
    have hdiff_eq : benchmarkEnsemble60 j₀ - benchmarkEnsemble60 j₁ =
        (groundTruthParams i / 30) • Pi.single i (1 : ℝ) := by
      ext k
      have hj₀_mod : (⟨j₀.val % 5, by omega⟩ : Fin 5) = i := by ext; dsimp [j₀]; omega
      have hj₁_mod : (⟨j₁.val % 5, by omega⟩ : Fin 5) = i := by ext; dsimp [j₁]; omega
      have hj₀_s : (j₀.val / 5) % 2 = 0 := by dsimp [j₀]; omega
      have hj₁_s : (j₁.val / 5) % 2 = 1 := by dsimp [j₁]; omega
      have hj₀_q : j₀.val / 10 = 0 := by dsimp [j₀]; omega
      have hj₁_q : j₁.val / 10 = 0 := by dsimp [j₁]; omega
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, benchmarkEnsemble60_apply,
        hj₀_mod, hj₁_mod, hj₀_s, hj₁_s, hj₀_q, hj₁_q]
      by_cases hki : k = i
      · subst hki; simp; ring
      · simp [hki]
    rw [hdiff_eq] at hdiff_mem
    simpa [smul_smul, div_self (groundTruthParams_pos i).ne', one_smul] using
      Submodule.smul_mem (ensembleSpan benchmarkEnsemble60) (groundTruthParams i / 30)⁻¹ hdiff_mem
  have hv_eq : v = ∑ i : Fin 5, v i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
  rw [hv_eq]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (hbasis i)

/-- Strict positive definiteness of the sample parameter covariance matrix
`sampleCovPP benchmarkEnsemble60`. -/
theorem posDef_sampleCovPP_benchmarkEnsemble60 :
    (sampleCovPP benchmarkEnsemble60).PosDef := by
  have hdiag : sampleCovPP benchmarkEnsemble60 =
      Matrix.diagonal (fun i ↦ sampleCovPP benchmarkEnsemble60 i i) := by
    ext i k; by_cases hik : i = k
    · subst hik; simp
    · rw [Matrix.diagonal_apply_ne _ hik, sampleCovPP_apply, ensembleMean_benchmarkEnsemble60]
      have hzero : ∀ j : Fin 60,
          (benchmarkEnsemble60 j i - groundTruthParams i) *
            (benchmarkEnsemble60 j k - groundTruthParams k) = 0 := fun j ↦ by
        by_cases hij : i = ⟨j.val % 5, by omega⟩
        · have hkj : k ≠ ⟨j.val % 5, by omega⟩ := fun h ↦ hik (hij.trans h.symm)
          rw [benchmarkEnsemble60_apply j k]; simp [hkj]
        · rw [benchmarkEnsemble60_apply j i]; simp [hij]
      simp_rw [hzero]; simp
  rw [hdiag]; refine Matrix.PosDef.diagonal fun i ↦ ?_
  rw [sampleCovPP_apply, ensembleMean_benchmarkEnsemble60]
  let j₀ : Fin 60 := ⟨i.val, by omega⟩
  have hj₀_pos : 0 < (benchmarkEnsemble60 j₀ i - groundTruthParams i) *
      (benchmarkEnsemble60 j₀ i - groundTruthParams i) := by
    have hj₀_mod : (⟨j₀.val % 5, by omega⟩ : Fin 5) = i := by ext; dsimp [j₀]; omega
    have hj₀_s : (j₀.val / 5) % 2 = 0 := by dsimp [j₀]; omega
    have hj₀_q : j₀.val / 10 = 0 := by dsimp [j₀]; omega
    rw [benchmarkEnsemble60_apply, hj₀_mod, hj₀_s, hj₀_q]
    simp only [↓reduceIte, Nat.cast_zero, zero_add]
    have hgt := groundTruthParams_pos i
    have hval : groundTruthParams i * (1 + 1 * (1 / 60)) - groundTruthParams i =
        groundTruthParams i / 60 := by ring
    rw [hval]; positivity
  have hsum_pos : 0 < ∑ j : Fin 60,
      (benchmarkEnsemble60 j i - groundTruthParams i) *
        (benchmarkEnsemble60 j i - groundTruthParams i) :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
  exact mul_pos (by norm_num) hsum_pos

/-- Unified end-to-end rotor spectral recovery theorem on `(groundTruthParams, benchmarkEnsemble60)`
for `J = 60`, `N = 7`, `α = 1`, and noise level `0 < δ`, verifying jointly: initialization-box
admissibility and positive definiteness, exact ensemble mean and zero mean relative error, full
parameter span, positive-definite sample parameter covariance, positivity of all seven modal
eigenvalues, unique noiseless least-squares recovery, positive definiteness and invertibility of the
EKI innovation matrix, equivalence of Gaussian MLE and `repairedMleCost`, unique global iterative
Tikhonov optimality, and satisfaction of the discrepancy principle at `groundTruthParams`. -/
theorem rotor_benchmark_sixty_seven_end_to_end_bridge
    {bgEnergy : Fin 7 → ℝ} (hbg : ∀ m : Fin 7, 0 ≤ bgEnergy m) {δ : ℝ} (hδ : 0 < δ) :
    let f₇ := modalRayleighForward bgEnergy sevenModeStrains (fun _ ↦ 1)
    let Γ := multNoiseCov (f₇ groundTruthParams) δ
    (∀ j : Fin 60,
      (∀ k : Fin 5, 0.5 * groundTruthParams k < benchmarkEnsemble60 j k ∧
        benchmarkEnsemble60 j k < 1.5 * groundTruthParams k) ∧
      HasPositiveModuli (benchmarkEnsemble60 j) ∧
      SatisfiesStrictPaperConstraint (benchmarkEnsemble60 j) ∧
      benchmarkEnsemble60 j ∈ AdmissibleTransIsoSet ∧
      (transIsoComplianceVoigt (benchmarkEnsemble60 j)).PosDef ∧
      (transIsoStiffnessVoigt (benchmarkEnsemble60 j)).PosDef) ∧
    (ensembleMean benchmarkEnsemble60 = groundTruthParams ∧
      (∀ k : Fin 5, paramRelError groundTruthParams (ensembleMean benchmarkEnsemble60) k = 0) ∧
      ensembleSpan benchmarkEnsemble60 = ⊤ ∧
      (sampleCovPP benchmarkEnsemble60).PosDef) ∧
    ((∀ m : Fin 7, 0 < f₇ groundTruthParams m) ∧
      IsMinOn (leastSquaresCost f₇ (f₇ groundTruthParams)) AdmissibleTransIsoSet
        groundTruthParams ∧
      ∀ p ∈ AdmissibleTransIsoSet,
        IsMinOn (leastSquaresCost f₇ (f₇ groundTruthParams)) AdmissibleTransIsoSet p →
          p = groundTruthParams) ∧
    (Γ.PosDef ∧
      (sampleCovGG (f₇ ∘ benchmarkEnsemble60) + (1 : ℝ) • Γ).PosDef ∧
      IsUnit (sampleCovGG (f₇ ∘ benchmarkEnsemble60) + (1 : ℝ) • Γ)) ∧
    (∀ (Λδ : Fin 7 → ℝ) {pStar : TransIsoParams}, pStar ∈ AdmissibleTransIsoSet →
      (IsMaxOn (multNoiseLikelihood f₇ δ Λδ) AdmissibleTransIsoSet pStar ↔
        IsMinOn (repairedMleCost f₇ δ Λδ) AdmissibleTransIsoSet pStar)) ∧
    (∀ (Dfn : Matrix (Fin 7) (Fin 5) ℝ) (Λδ : Fin 7 → ℝ),
      let pStar := ekiTikhonovMeanStep Γ (sampleCovPP benchmarkEnsemble60) 1 Λδ
        (f₇ groundTruthParams) Dfn (ensembleMean benchmarkEnsemble60)
      IsMinOn (ekiTikhonovObjective Γ (sampleCovPP benchmarkEnsemble60) 1 Λδ
          (f₇ groundTruthParams) Dfn (ensembleMean benchmarkEnsemble60)) Set.univ pStar ∧
        ∀ p : TransIsoParams,
          IsMinOn (ekiTikhonovObjective Γ (sampleCovPP benchmarkEnsemble60) 1 Λδ
            (f₇ groundTruthParams) Dfn (ensembleMean benchmarkEnsemble60)) Set.univ p →
          p = pStar) ∧
    (∀ ζ : Fin 7 → ℝ,
      let Λδ : Fin 7 → ℝ := fun m ↦ multNoisyObs (f₇ groundTruthParams m) (ζ m)
      SatisfiesDiscrepancyPrinciple f₇ Γ Λδ (Λδ - f₇ groundTruthParams) groundTruthParams) := by
  intro f₇ Γ
  have hf₇_pos : ∀ p ∈ AdmissibleTransIsoSet, ∀ m : Fin 7, 0 < f₇ p m := fun p hp m ↦
    modalRayleighForward_pos hp (hbg m) zero_lt_one (isSymm_sevenModeStrains m)
      (Or.inl (sevenModeStrains_ne_zero m))
  have hf₇_gt_pos : ∀ m : Fin 7, 0 < f₇ groundTruthParams m :=
    hf₇_pos groundTruthParams groundTruthParams_mem_admissibleTransIsoSet
  have hΓ_pos : Γ.PosDef := posDef_multNoiseCov hδ.ne' fun m ↦ (hf₇_gt_pos m).ne'
  have hJ : 1 < 60 := by decide
  have hlsq := unique_isMinOn_leastSquaresCost_sevenModeStrains_groundTruthParams bgEnergy
  refine ⟨benchmarkEnsemble60_bounds_and_admissible,
    ⟨ensembleMean_benchmarkEnsemble60, fun k ↦ by simp, ensembleSpan_benchmarkEnsemble60,
      posDef_sampleCovPP_benchmarkEnsemble60⟩,
    ⟨hf₇_gt_pos, hlsq.1, hlsq.2⟩,
    ⟨hΓ_pos, posDef_sampleCovGG_add_smul hJ zero_lt_one hΓ_pos (f₇ ∘ benchmarkEnsemble60),
      isUnit_sampleCovGG_add_smul hJ zero_lt_one hΓ_pos (f₇ ∘ benchmarkEnsemble60)⟩,
    fun Λδ _ hpStar ↦ isMaxOn_multNoiseLikelihood_iff_isMinOn_repairedMleCost Λδ
      (fun p hp ↦ hf₇_pos p hp) hpStar hδ,
    fun Dfn Λδ ↦ unique_isMinOn_ekiTikhonovObjective_univ hΓ_pos
      posDef_sampleCovPP_benchmarkEnsemble60 zero_lt_one Λδ (f₇ groundTruthParams) Dfn
      (ensembleMean benchmarkEnsemble60),
    fun ζ ↦ satisfiesDiscrepancyPrinciple_true_param Γ rfl⟩

end Papers.arxiv_2405_06388
