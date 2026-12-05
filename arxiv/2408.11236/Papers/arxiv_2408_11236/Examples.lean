module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. C. Rodríguez-Vallarte, G. Salgado, O. A.
   Sánchez-Valenzuela, "On extensions of Frobenius-K\"ahler and Sasakian Lie algebras",
   arXiv:2408.11236, https://arxiv.org/abs/2408.11236, DOI:
   https://doi.org/10.1142/s0219498827500939. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.Milnor
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2408_11236.Defs
public import Papers.arxiv_2408_11236.FrobeniusSasakianExtensions
public import Papers.arxiv_2408_11236.SasakianDoubleExtension
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 Examples (`arXiv:2408.11236`, §5)

Formalization of §5 (`main.tex:1371-1537`) under standard Lean axioms:
1. `h_3 = TauCeti.heisenberg ℝ` Sasakian metric & principal derivations (`α ∘ D = α`).
2. `h_3(D)` (`D_{4, 1/2}`), `de^3 = e^1 ∧ e^2 - e^3 ∧ e^4` (`paperWedge`), Theorem 4.2 & §5 `J`.
3. `h_3(D, E)` (`g_0`, trivial center) and `(h_3(D))_ω` (`g_5`, 1D center, adapted metric).
4. Positive-definite 5D Theorem 3.1 witness (`α(D z) ≠ 0`) and Remark 5.5 (`so(3)`).
-/

public section

namespace Papers.arxiv_2408_11236

open LieAlgebra LieModule.Cohomology LinearMap TauCeti
open LinearMap (BilinForm)
open Module (Basis Dual finrank)
open scoped RealInnerProductSpace

/-! ### 1. 3D Heisenberg Sasakian Lie Algebra (`main.tex:1376-1386`) -/
section HeisenbergExample
private lemma heis_repr_eq (x : heisenberg ℝ) (i : Fin 3) :
    (heisenbergBasis ℝ).repr x i = heisenbergEquivFun ℝ x i := by
  rw [← Basis.equivFun_apply, heisenbergBasis_equivFun]
private lemma heis_lie_repr (x y : heisenberg ℝ) :
    ⁅x, y⁆ = ((heisenbergBasis ℝ).repr x 0 * (heisenbergBasis ℝ).repr y 1 -
      (heisenbergBasis ℝ).repr y 0 * (heisenbergBasis ℝ).repr x 1) • heisenbergZ ℝ := by
  simpa [heis_repr_eq] using lie_eq_smul_heisenbergZ x y

/-- Contact $1$-form `α = e^3` on `TauCeti.heisenberg ℝ`. -/
noncomputable def heisAlpha : Dual ℝ (heisenberg ℝ) := (heisenbergBasis ℝ).dualBasis 2
theorem heisAlpha_def : heisAlpha = (heisenbergBasis ℝ).dualBasis 2 := by rfl
theorem heisAlpha_apply (x : heisenberg ℝ) : heisAlpha x = (heisenbergBasis ℝ).repr x 2 :=
  Basis.dualBasis_apply _ _ _
@[simp] theorem heisAlpha_heisenbergX : heisAlpha (heisenbergX ℝ) = 0 := by
  simp [heisAlpha_apply, heis_repr_eq]
@[simp] theorem heisAlpha_heisenbergY : heisAlpha (heisenbergY ℝ) = 0 := by
  simp [heisAlpha_apply, heis_repr_eq]
@[simp] theorem heisAlpha_heisenbergZ : heisAlpha (heisenbergZ ℝ) = 1 := by
  simp [heisAlpha_apply, heis_repr_eq]

/-- Almost contact endomorphism `Φ(e_1) = e_2`, `Φ(e_2) = -e_1`, `Φ(e_3) = 0` on `h_3`. -/
noncomputable def heisPhiEnd : heisenberg ℝ →ₗ[ℝ] heisenberg ℝ :=
  ((heisenbergBasis ℝ).dualBasis 0).smulRight (heisenbergY ℝ) -
    ((heisenbergBasis ℝ).dualBasis 1).smulRight (heisenbergX ℝ)
theorem heisPhiEnd_def : heisPhiEnd = ((heisenbergBasis ℝ).dualBasis 0).smulRight
    (heisenbergY ℝ) - ((heisenbergBasis ℝ).dualBasis 1).smulRight (heisenbergX ℝ) := by rfl
@[simp] theorem heisPhiEnd_apply (x : heisenberg ℝ) : heisPhiEnd x =
    (heisenbergBasis ℝ).repr x 0 • heisenbergY ℝ -
      (heisenbergBasis ℝ).repr x 1 • heisenbergX ℝ := by simp [heisPhiEnd_def]
theorem heisPhiEnd_basis_zero : heisPhiEnd (heisenbergBasis ℝ 0) = heisenbergBasis ℝ 1 := by
  simp [heis_repr_eq]
theorem heisPhiEnd_basis_one : heisPhiEnd (heisenbergBasis ℝ 1) = -heisenbergBasis ℝ 0 := by
  simp [heis_repr_eq]
theorem heisPhiEnd_basis_two : heisPhiEnd (heisenbergBasis ℝ 2) = 0 := by simp [heis_repr_eq]
private lemma heisPhiEnd_repr (x : heisenberg ℝ) :
    (heisenbergBasis ℝ).repr (heisPhiEnd x) 0 = -(heisenbergBasis ℝ).repr x 1 ∧
      (heisenbergBasis ℝ).repr (heisPhiEnd x) 1 = (heisenbergBasis ℝ).repr x 0 ∧
      (heisenbergBasis ℝ).repr (heisPhiEnd x) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [heisPhiEnd_apply, heis_repr_eq]; simp

/-- Standard Euclidean bilinear metric `g(e_i, e_j) = δ_{ij}` on `TauCeti.heisenberg ℝ`. -/
noncomputable def heisMetric : BilinForm ℝ (heisenberg ℝ) :=
  ∑ i : Fin 3, ((heisenbergBasis ℝ).dualBasis i).smulRight ((heisenbergBasis ℝ).dualBasis i)
theorem heisMetric_def : heisMetric = ∑ i : Fin 3,
    ((heisenbergBasis ℝ).dualBasis i).smulRight ((heisenbergBasis ℝ).dualBasis i) := by rfl
@[simp] theorem heisMetric_apply (x y : heisenberg ℝ) : heisMetric x y =
    ∑ i : Fin 3, (heisenbergBasis ℝ).repr x i * (heisenbergBasis ℝ).repr y i := by
  simp [heisMetric_def]
theorem heisMetric_basis (i j : Fin 3) :
    heisMetric (heisenbergBasis ℝ i) (heisenbergBasis ℝ j) = if i = j then 1 else 0 := by
  rw [heisMetric_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [heis_repr_eq]

/-- Standard metric Sasakian structure `(g, e_3, e^3, Φ)` on `TauCeti.heisenberg ℝ`. -/
noncomputable def heisSasakianMetric : SasakianMetricStructure (heisenberg ℝ) where
  φ := heisPhiEnd; ξ := heisenbergZ ℝ; η := heisAlpha; η_ξ := heisAlpha_heisenbergZ
  φ_apply_φ x := (heisenbergBasis ℝ).repr.injective (by
    ext i; fin_cases i <;> simp [heis_repr_eq, heisAlpha_apply])
  g := heisMetric; symm := ⟨fun _ _ ↦ by simp [mul_comm]⟩
  posDef x hx := by
    change 0 < heisMetric x x; rw [heisMetric_apply]
    obtain ⟨i₀, hi₀⟩ : ∃ i, (heisenbergBasis ℝ).repr x i ≠ 0 :=
      not_forall.mp fun h ↦ hx ((heisenbergBasis ℝ).repr.injective (by ext i; simp [h i]))
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  metric_φ x y := by
    simp only [heisMetric_apply, heisAlpha_apply, Fin.sum_univ_three, (heisPhiEnd_repr _).1,
      (heisPhiEnd_repr _).2.1, (heisPhiEnd_repr _).2.2]; ring
  fundamental_eq x y := by
    rw [heisMetric_apply, Fin.sum_univ_three, (heisPhiEnd_repr _).1, (heisPhiEnd_repr _).2.1,
      (heisPhiEnd_repr _).2.2, dOneForm_apply, heis_lie_repr, map_smul, heisAlpha_heisenbergZ,
      smul_eq_mul, mul_one]; ring
  normal x y := by
    have hφbr (u v : heisenberg ℝ) : heisPhiEnd ⁅u, v⁆ = 0 := by
      rw [heis_lie_repr, map_smul, ← heisenbergBasis_two, heisPhiEnd_basis_two, smul_zero]
    rw [nijenhuisTorsion_apply, dOneForm_apply, neg_neg, lieBracket_apply, lieBracket_apply,
      lieBracket_apply, lieBracket_apply, hφbr, hφbr, hφbr, map_zero, sub_zero, sub_zero,
      add_zero, heis_lie_repr, heis_lie_repr, map_smul, heisAlpha_heisenbergZ, smul_eq_mul,
      mul_one, (heisPhiEnd_repr x).1, (heisPhiEnd_repr x).2.1, (heisPhiEnd_repr y).1,
      (heisPhiEnd_repr y).2.1]; congr 1; ring
@[simp] theorem heisSasakianMetric_φ : heisSasakianMetric.φ = heisPhiEnd := by rfl
@[simp] theorem heisSasakianMetric_ξ : heisSasakianMetric.ξ = heisenbergZ ℝ := by rfl
@[simp] theorem heisSasakianMetric_η : heisSasakianMetric.η = heisAlpha := by rfl
@[simp] theorem heisSasakianMetric_g : heisSasakianMetric.g = heisMetric := by rfl

/-- Explicit `SasakianStructure` companion to `heisSasakianMetric` with exposed projections. -/
noncomputable def heisSasakianStruct : SasakianStructure (heisenberg ℝ) where
  φ := heisPhiEnd; ξ := heisenbergZ ℝ; η := heisAlpha; η_ξ := heisAlpha_heisenbergZ
  φ_apply_φ := heisSasakianMetric.φ_apply_φ
  isContact := (isContactLieForm_def _).mpr
    (heisSasakianMetric.compatible_kirillovForm.isContact heisAlpha.isAlt_kirillovForm)
  lie_ξ x := (Dual.kirillovForm_apply _ _ _).symm.trans
    (heisSasakianMetric.compatible_kirillovForm.1 x)
  kirillov_φ x y := (Dual.kirillovForm_apply _ _ _).symm.trans
    ((heisSasakianMetric.compatible_kirillovForm.2.1 x y).trans (Dual.kirillovForm_apply _ _ _))
  normal := heisSasakianMetric.normal
@[simp] theorem heisSasakianStruct_φ : heisSasakianStruct.φ = heisPhiEnd := by rfl
@[simp] theorem heisSasakianStruct_ξ : heisSasakianStruct.ξ = heisenbergZ ℝ := by rfl
@[simp] theorem heisSasakianStruct_η : heisSasakianStruct.η = heisAlpha := by rfl
theorem finrank_heisenberg_eq_three : finrank ℝ (heisenberg ℝ) = 3 := TauCeti.finrank_heisenberg ℝ

/-- Every Sasakian structure on `TauCeti.heisenberg ℝ` has Reeb vector in `center ℝ _`. -/
theorem heisenberg_sasakian_ξ_mem_center (S : SasakianStructure (heisenberg ℝ)) :
    S.ξ ∈ center ℝ (heisenberg ℝ) := by
  have hηZ : S.η (heisenbergZ ℝ) ≠ 0 := fun hZ ↦ by
    have hlie (u v : heisenberg ℝ) : S.η ⁅u, v⁆ = 0 := by
      rw [lie_eq_smul_heisenbergZ, map_smul, hZ, smul_zero]
    have hker (a : heisenberg ℝ) : a - S.η a • S.ξ = 0 :=
      ((isContactLieForm_iff S.η).mp S.isContact).2 (a - S.η a • S.ξ) (by simp [S.η_ξ])
        fun w _ ↦ by
          rw [sub_lie, smul_lie, map_sub, map_smul, hlie, S.lie_ξ_left, smul_zero, sub_zero]
    have hbr : ⁅heisenbergX ℝ, heisenbergY ℝ⁆ = 0 := by
      rw [sub_eq_zero.mp (hker (heisenbergX ℝ)), sub_eq_zero.mp (hker (heisenbergY ℝ)),
        smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    rw [lie_heisenbergX_heisenbergY] at hbr; exact heisenbergZ_ne_zero hbr
  rw [LieModule.mem_maxTrivSubmodule]; intro w; have h0 := S.lie_ξ_right w
  rw [lie_eq_smul_heisenbergZ w S.ξ, map_smul, smul_eq_mul] at h0
  rw [lie_eq_smul_heisenbergZ w S.ξ, (mul_eq_zero.mp h0).resolve_right hηZ, zero_smul]
end HeisenbergExample

/-! ### 2. Principal Derivations of `h_3` (`main.tex:1389-1400`) -/
section PrincipalDerivations
/-- Coordinate matrix `D_mat i j` of `D ∈ Der(h_3)` in `heisenbergBasis ℝ`. -/
noncomputable def heisDerivMatrix (D : LieDerivation ℝ (heisenberg ℝ) (heisenberg ℝ))
    (i j : Fin 3) : ℝ := (heisenbergBasis ℝ).repr (D (heisenbergBasis ℝ j)) i
theorem heisDerivMatrix_def (D : LieDerivation ℝ (heisenberg ℝ) (heisenberg ℝ)) (i j : Fin 3) :
    heisDerivMatrix D i j = (heisenbergBasis ℝ).repr (D (heisenbergBasis ℝ j)) i := by rfl

/-- Characterization `α ∘ D = α ↔ D_{3j} = δ_{3j}` on `h_3` (`main.tex:1394-1396`). -/
theorem heis_principal_deriv_iff (D : LieDerivation ℝ (heisenberg ℝ) (heisenberg ℝ)) :
    heisAlpha.comp D.toLinearMap = heisAlpha ↔
      heisDerivMatrix D 2 0 = 0 ∧ heisDerivMatrix D 2 1 = 0 ∧ heisDerivMatrix D 2 2 = 1 := by
  have hval (j : Fin 3) : (heisAlpha.comp D.toLinearMap) (heisenbergBasis ℝ j) =
      heisDerivMatrix D 2 j := Basis.dualBasis_apply _ _ _
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ (heisenbergBasis ℝ).ext fun j ↦ ?_⟩
  · have hk (j : Fin 3) : heisDerivMatrix D 2 j = heisAlpha (heisenbergBasis ℝ j) := by
      rw [← hval j]; exact LinearMap.congr_fun h (heisenbergBasis ℝ j)
    exact ⟨by simpa using hk 0, by simpa using hk 1, by simpa using hk 2⟩
  · rw [hval]; fin_cases j <;> simp [h0, h1, h2]

/-- Derivation identities `D_{11} + D_{22} = 1` and `D_{13} = D_{23} = 0` for any principal
derivation of `h_3` (`main.tex:1398-1400`). -/
theorem heis_principal_deriv_coeffs (D : LieDerivation ℝ (heisenberg ℝ) (heisenberg ℝ))
    (hD : heisAlpha.comp D.toLinearMap = heisAlpha) :
    heisDerivMatrix D 0 0 + heisDerivMatrix D 1 1 = 1 ∧
      heisDerivMatrix D 0 2 = 0 ∧ heisDerivMatrix D 1 2 = 0 := by
  have h22 : heisDerivMatrix D 2 2 = 1 := ((heis_principal_deriv_iff D).mp hD).2.2
  have hleib := D.apply_lie_eq_add (heisenbergX ℝ) (heisenbergY ℝ)
  rw [lie_heisenbergX_heisenbergY, heis_lie_repr (heisenbergX ℝ) (D (heisenbergY ℝ)),
    heis_lie_repr (D (heisenbergX ℝ)) (heisenbergY ℝ), ← heisenbergBasis_zero,
    ← heisenbergBasis_one, ← heisenbergBasis_two] at hleib
  have hc (k : Fin 3) := congrArg (fun v ↦ (heisenbergBasis ℝ).repr v k) hleib
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
  simp only [map_add, map_smul, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul] at hc0 hc1 hc2
  norm_num at hc0 hc1 hc2
  rw [heisDerivMatrix_def, heisDerivMatrix_def, heisDerivMatrix_def, heisDerivMatrix_def,
    heisenbergBasis_zero, heisenbergBasis_one, heisenbergBasis_two]
  rw [heisDerivMatrix_def, heisenbergBasis_two] at h22; exact ⟨by linarith, hc0, hc1⟩
end PrincipalDerivations

/-! ### 3. 4D Frobenius-Kähler Lie Algebra `h_3(D)` (`D_{4, 1/2}`, `main.tex:1401-1478`) -/
section FourDimFK
/-- Principal derivation `D(e_1) = (1/2) e_1`, `D(e_2) = (1/2) e_2`, `D(e_3) = e_3` on `h_3`. -/
noncomputable def heisHalfDeriv : LieDerivation ℝ (heisenberg ℝ) (heisenberg ℝ) where
  toLinearMap := (1 / 2 : ℝ) • LinearMap.id + ((1 / 2 : ℝ) • heisAlpha).smulRight (heisenbergZ ℝ)
  leibniz' x y := by
    have hbr : ⁅x, y⁆ = heisAlpha ⁅x, y⁆ • heisenbergZ ℝ := by
      rw [heis_lie_repr, map_smul, heisAlpha_heisenbergZ, smul_eq_mul, mul_one]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, lie_add, lie_smul, lie_heisenbergZ, smul_zero, add_zero,
      smul_eq_mul]
    rw [← lie_skew y x, smul_neg, sub_neg_eq_add, ← smul_smul, ← hbr]
@[simp] theorem heisHalfDeriv_apply (x : heisenberg ℝ) :
    heisHalfDeriv x = (1 / 2 : ℝ) • x + ((1 / 2 : ℝ) * heisAlpha x) • heisenbergZ ℝ := by rfl
theorem heisHalfDeriv_basis_zero :
    heisHalfDeriv (heisenbergBasis ℝ 0) = (1 / 2 : ℝ) • heisenbergBasis ℝ 0 := by
  rw [heisenbergBasis_zero, heisHalfDeriv_apply, heisAlpha_heisenbergX]; simp
theorem heisHalfDeriv_basis_one :
    heisHalfDeriv (heisenbergBasis ℝ 1) = (1 / 2 : ℝ) • heisenbergBasis ℝ 1 := by
  rw [heisenbergBasis_one, heisHalfDeriv_apply, heisAlpha_heisenbergY]; simp
theorem heisHalfDeriv_basis_two : heisHalfDeriv (heisenbergBasis ℝ 2) = heisenbergBasis ℝ 2 := by
  rw [heisenbergBasis_two, heisHalfDeriv_apply, heisAlpha_heisenbergZ]; module

/-- `heisHalfDeriv` is a principal derivation: `α ∘ D = α`. -/
theorem heisAlpha_comp_heisHalfDeriv : heisAlpha.comp heisHalfDeriv.toLinearMap = heisAlpha := by
  ext x; simp [heisHalfDeriv_apply]; ring
/-- `heisHalfDeriv` commutes with `heisPhiEnd`: `[Φ, D] = 0`. -/
theorem heisPhiEnd_comm_heisHalfDeriv (x : heisenberg ℝ) :
    heisPhiEnd (heisHalfDeriv x) = heisHalfDeriv (heisPhiEnd x) := by
  simp only [heisHalfDeriv_apply, map_add, map_smul, ← heisenbergBasis_two, heisPhiEnd_basis_two,
    smul_zero, add_zero, heisAlpha_apply, (heisPhiEnd_repr _).2.2, mul_zero, zero_smul]

/-- The 4D Frobenius-Kähler Lie algebra `h_3(D)` (`D_{4, 1/2}` of [Ovando]). -/
abbrev h3D : Type := DerivExt heisHalfDeriv
theorem finrank_h3D : finrank ℝ h3D = 4 := by rw [finrank_derivExt, finrank_heisenberg_eq_three]

private noncomputable def h3DCoord (v : h3D) : Fin 4 → ℝ
  | 0 => (heisenbergBasis ℝ).repr (derivProj heisHalfDeriv v) 0
  | 1 => (heisenbergBasis ℝ).repr (derivProj heisHalfDeriv v) 1
  | 2 => (heisenbergBasis ℝ).repr (derivProj heisHalfDeriv v) 2
  | 3 => derivDual heisHalfDeriv v

/-- Coordinate equivalence `h3D ≃ₗ[ℝ] (Fin 4 → ℝ)` sending `(e_1, e_2, e_3, e_4)` to standard
basis vectors. -/
noncomputable def h3DEquivFun : h3D ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := h3DCoord
  map_add' _ _ := by
    ext i; fin_cases i <;> simp only [h3DCoord, map_add, Finsupp.add_apply, Pi.add_apply]
  map_smul' _ _ := by
    ext i; fin_cases i <;> simp only [h3DCoord, map_smul, Finsupp.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
  invFun f := derivInl heisHalfDeriv
      (f 0 • heisenbergX ℝ + f 1 • heisenbergY ℝ + f 2 • heisenbergZ ℝ) +
    f 3 • derivGen heisHalfDeriv
  left_inv v := by
    conv_rhs => rw [derivExt_decomp heisHalfDeriv v]
    dsimp only [h3DCoord]; congr 2; simpa [heis_repr_eq] using
      (eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ _).symm
  right_inv f := by
    ext i; simp only [h3DCoord, map_add, map_smul, derivProj_derivInl, derivProj_derivGen,
      derivDual_derivInl, derivDual_derivGen, smul_zero, add_zero, zero_add, smul_eq_mul,
      mul_one, mul_zero]; fin_cases i <;> simp [heis_repr_eq]

/-- Standard basis `(e_1, e_2, e_3, e_4)` of `h3D` with `e_4 = derivGen heisHalfDeriv`. -/
noncomputable def h3DBasis : Basis (Fin 4) ℝ h3D := Basis.ofEquivFun h3DEquivFun
@[simp] theorem h3DBasis_equivFun : h3DBasis.equivFun = h3DEquivFun := Basis.equivFun_ofEquivFun _
private lemma h3DEquivFun_basis (i j : Fin 4) :
    h3DEquivFun (h3DBasis i) j = if i = j then 1 else 0 := by
  rw [← h3DBasis_equivFun, Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply, eq_comm]
private lemma h3DBasis_eq {i : Fin 4} {v : h3D}
    (h : ∀ k, h3DCoord v k = if i = k then 1 else 0) : h3DBasis i = v :=
  h3DEquivFun.injective (by ext k; rw [h3DEquivFun_basis]; exact (h k).symm)
theorem h3DBasis_zero : h3DBasis 0 = derivInl heisHalfDeriv (heisenbergX ℝ) :=
  h3DBasis_eq fun k ↦ by fin_cases k <;> simp [h3DCoord, heis_repr_eq]
theorem h3DBasis_one : h3DBasis 1 = derivInl heisHalfDeriv (heisenbergY ℝ) :=
  h3DBasis_eq fun k ↦ by fin_cases k <;> simp [h3DCoord, heis_repr_eq]
theorem h3DBasis_two : h3DBasis 2 = derivInl heisHalfDeriv (heisenbergZ ℝ) :=
  h3DBasis_eq fun k ↦ by fin_cases k <;> simp [h3DCoord, heis_repr_eq]
theorem h3DBasis_three : h3DBasis 3 = derivGen heisHalfDeriv :=
  h3DBasis_eq fun k ↦ by fin_cases k <;> simp [h3DCoord]
theorem h3D_lie_zero_one : ⁅h3DBasis 0, h3DBasis 1⁆ = h3DBasis 2 := by
  rw [h3DBasis_zero, h3DBasis_one, h3DBasis_two, lie_derivInl_derivInl,
    lie_heisenbergX_heisenbergY]
theorem h3D_lie_three_zero : ⁅h3DBasis 3, h3DBasis 0⁆ = (1 / 2 : ℝ) • h3DBasis 0 := by
  rw [h3DBasis_three, h3DBasis_zero, lie_derivGen_derivInl, ← heisenbergBasis_zero,
    heisHalfDeriv_basis_zero, heisenbergBasis_zero, map_smul]
theorem h3D_lie_three_one : ⁅h3DBasis 3, h3DBasis 1⁆ = (1 / 2 : ℝ) • h3DBasis 1 := by
  rw [h3DBasis_three, h3DBasis_one, lie_derivGen_derivInl, ← heisenbergBasis_one,
    heisHalfDeriv_basis_one, heisenbergBasis_one, map_smul]
theorem h3D_lie_three_two : ⁅h3DBasis 3, h3DBasis 2⁆ = h3DBasis 2 := by
  rw [h3DBasis_three, h3DBasis_two, lie_derivGen_derivInl, ← heisenbergBasis_two,
    heisHalfDeriv_basis_two, heisenbergBasis_two]
theorem h3D_lie_zero_two : ⁅h3DBasis 0, h3DBasis 2⁆ = 0 := by
  rw [h3DBasis_zero, h3DBasis_two, lie_derivInl_derivInl, lie_heisenbergZ, map_zero]
theorem h3D_lie_one_two : ⁅h3DBasis 1, h3DBasis 2⁆ = 0 := by
  rw [h3DBasis_one, h3DBasis_two, lie_derivInl_derivInl, lie_heisenbergZ, map_zero]

private lemma h3DEquivFun_lie (u v : h3D) : h3DEquivFun ⁅u, v⁆ = ![
    (1 / 2 : ℝ) * (h3DEquivFun u 3 * h3DEquivFun v 0 - h3DEquivFun u 0 * h3DEquivFun v 3),
    (1 / 2 : ℝ) * (h3DEquivFun u 3 * h3DEquivFun v 1 - h3DEquivFun u 1 * h3DEquivFun v 3),
    h3DEquivFun u 0 * h3DEquivFun v 1 - h3DEquivFun u 1 * h3DEquivFun v 0 +
      h3DEquivFun u 3 * h3DEquivFun v 2 - h3DEquivFun u 2 * h3DEquivFun v 3, 0] := by
  have hpr (x : h3D) : derivProj heisHalfDeriv x = h3DEquivFun x 0 • heisenbergX ℝ +
      h3DEquivFun x 1 • heisenbergY ℝ + h3DEquivFun x 2 • heisenbergZ ℝ := by
    simpa [h3DEquivFun, h3DCoord, heis_repr_eq] using
      eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ (derivProj heisHalfDeriv x)
  have hbr : ⁅u, v⁆ = derivInl heisHalfDeriv (⁅derivProj heisHalfDeriv u, derivProj heisHalfDeriv
      v⁆ + derivDual heisHalfDeriv u • heisHalfDeriv (derivProj heisHalfDeriv v) - derivDual
      heisHalfDeriv v • heisHalfDeriv (derivProj heisHalfDeriv u)) := by
    conv_lhs => rw [derivExt_decomp heisHalfDeriv u, derivExt_decomp heisHalfDeriv v]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_derivInl_derivInl,
      lie_derivGen_derivInl, lie_derivInl_derivGen, lie_derivGen_self, smul_zero, add_zero,
      map_add, map_sub, map_smul, smul_neg]; module
  ext i; fin_cases i <;> first
    | (change derivDual heisHalfDeriv ⁅u, v⁆ = 0; exact derivDual_lie heisHalfDeriv u v)
    | (change (heisenbergBasis ℝ).repr (derivProj heisHalfDeriv ⁅u, v⁆) _ = _
       rw [hbr, derivProj_derivInl, hpr u, hpr v]
       simp [show ∀ w, derivDual heisHalfDeriv w = h3DEquivFun w 3 from fun _ ↦ rfl,
         heis_repr_eq, heisHalfDeriv_apply]; ring)

private lemma h3D_kirillov_eq (u v : h3D) : liftDualDeriv heisHalfDeriv heisAlpha ⁅u, v⁆ =
    h3DEquivFun u 0 * h3DEquivFun v 1 - h3DEquivFun u 1 * h3DEquivFun v 0 +
      h3DEquivFun u 3 * h3DEquivFun v 2 - h3DEquivFun u 2 * h3DEquivFun v 3 := by
  rw [derivExt_decomp heisHalfDeriv ⁅u, v⁆, map_add, map_smul, derivDual_lie, zero_smul,
    add_zero, liftDualDeriv_derivInl, heisAlpha_apply]
  exact congrFun (h3DEquivFun_lie u v) 2

theorem dOneForm_h3D_zero_one :
    dOneForm (liftDualDeriv heisHalfDeriv heisAlpha) (h3DBasis 0) (h3DBasis 1) = -1 := by
  rw [dOneForm_apply, h3D_lie_zero_one, h3DBasis_two, liftDualDeriv_derivInl,
    heisAlpha_heisenbergZ]
theorem dOneForm_h3D_two_three :
    dOneForm (liftDualDeriv heisHalfDeriv heisAlpha) (h3DBasis 2) (h3DBasis 3) = 1 := by
  rw [dOneForm_apply, ← lie_skew, h3D_lie_three_two, h3DBasis_two, map_neg,
    liftDualDeriv_derivInl, heisAlpha_heisenbergZ, neg_neg]
theorem dOneForm_h3D_eq_zero {i j : Fin 4} (hij : i < j) (h01 : (i, j) ≠ (0, 1))
    (h23 : (i, j) ≠ (2, 3)) :
    dOneForm (liftDualDeriv heisHalfDeriv heisAlpha) (h3DBasis i) (h3DBasis j) = 0 := by
  rw [dOneForm_apply, h3D_kirillov_eq]; fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide) | exact absurd rfl h01 | exact absurd rfl h23
    | simp [h3DEquivFun_basis]

/-- Paper's exterior wedge pairing `(χ₁ ∧ χ₂)(x₁, x₂) = χ₂(x₁) χ₁(x₂) - χ₂(x₂) χ₁(x₁)`
(`main.tex:1434-1464`). -/
def paperWedge {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (χ₁ χ₂ : Dual R V) : BilinForm R V := χ₂.smulRight χ₁ - χ₁.smulRight χ₂
theorem paperWedge_def {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (χ₁ χ₂ : Dual R V) : paperWedge χ₁ χ₂ = χ₂.smulRight χ₁ - χ₁.smulRight χ₂ := by rfl
@[simp] theorem paperWedge_apply {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (χ₁ χ₂ : Dual R V) (x₁ x₂ : V) :
    paperWedge χ₁ χ₂ x₁ x₂ = χ₂ x₁ * χ₁ x₂ - χ₂ x₂ * χ₁ x₁ := by simp [paperWedge_def, mul_comm]
/-- Relation `(χ₁ ∧ χ₂)(x₁, x₂) = -det [χ₁(x₁), χ₁(x₂); χ₂(x₁), χ₂(x₂)]` (`main.tex:1458`). -/
theorem paperWedge_eq_neg_det {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (χ₁ χ₂ : Dual R V) (x₁ x₂ : V) :
    paperWedge χ₁ χ₂ x₁ x₂ = -(χ₁ x₁ * χ₂ x₂ - χ₁ x₂ * χ₂ x₁) ∧
      paperWedge χ₁ χ₂ x₁ x₂ = -Matrix.det !![χ₁ x₁, χ₁ x₂; χ₂ x₁, χ₂ x₂] := by
  rw [paperWedge_apply, Matrix.det_fin_two_of]; constructor <;> ring

/-- `d(e^3) = e^1 ∧ e^2 - e^3 ∧ e^4` under `paperWedge` (`main.tex:1426`). -/
theorem dOneForm_h3D_eq_paperWedge : dOneForm (liftDualDeriv heisHalfDeriv heisAlpha) =
    paperWedge (h3DBasis.dualBasis 0) (h3DBasis.dualBasis 1) -
      paperWedge (h3DBasis.dualBasis 2) (h3DBasis.dualBasis 3) := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  have hc (k : Fin 4) (w : h3D) : h3DBasis.dualBasis k w = h3DEquivFun w k := by
    rw [Basis.dualBasis_apply, ← Basis.equivFun_apply, h3DBasis_equivFun]
  simp only [dOneForm_apply, h3D_kirillov_eq, LinearMap.sub_apply, paperWedge_apply, hc]; ring

/-- **Theorem 4.2** applied to `(h_3, heisHalfDeriv)`, giving `J e_3 = e_4, J e_4 = -e_3`. -/
noncomputable def h3D_frobeniusKahler_thm42 : FrobeniusKahlerStructure h3D :=
  frobeniusKahlerOfSasakianDeriv heisSasakianStruct heisHalfDeriv
    (by simpa using heisAlpha_comp_heisHalfDeriv)
    fun x _ ↦ by simpa [heisSasakianStruct_φ] using heisPhiEnd_comm_heisHalfDeriv x

/-- Section 5 complex structure `J(e_1) = e_2`, `J(e_2) = -e_1`, `J(e_3) = -e_4`, `J(e_4) = e_3`
(`main.tex:1468-1472`). -/
noncomputable def h3DJSec5 : AlmostComplexStructure h3D where
  toLinearMap := h3DEquivFun.symm.toLinearMap.comp (LinearMap.pi ![-LinearMap.proj 1,
    LinearMap.proj 0, LinearMap.proj 3, -LinearMap.proj 2] ∘ₗ h3DEquivFun.toLinearMap)
  square_neg := LinearMap.ext fun v ↦ h3DEquivFun.injective (by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.neg_apply, map_neg]; ext i; fin_cases i <;> simp)
@[simp] private lemma h3DEquivFun_h3DJSec5 (v : h3D) : h3DEquivFun (h3DJSec5 v) =
    ![-h3DEquivFun v 1, h3DEquivFun v 0, h3DEquivFun v 3, -h3DEquivFun v 2] := by
  change h3DEquivFun (h3DEquivFun.symm _) = _; rw [LinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> rfl
theorem h3DJSec5_basis_zero : h3DJSec5 (h3DBasis 0) = h3DBasis 1 := h3DEquivFun.injective (by
  rw [h3DEquivFun_h3DJSec5]; ext i; fin_cases i <;> simp [h3DEquivFun_basis])
theorem h3DJSec5_basis_one : h3DJSec5 (h3DBasis 1) = -h3DBasis 0 := h3DEquivFun.injective (by
  rw [h3DEquivFun_h3DJSec5, map_neg]; ext i; fin_cases i <;> simp [h3DEquivFun_basis])
theorem h3DJSec5_basis_two : h3DJSec5 (h3DBasis 2) = -h3DBasis 3 := h3DEquivFun.injective (by
  rw [h3DEquivFun_h3DJSec5, map_neg]; ext i; fin_cases i <;> simp [h3DEquivFun_basis])
theorem h3DJSec5_basis_three : h3DJSec5 (h3DBasis 3) = h3DBasis 2 := h3DEquivFun.injective (by
  rw [h3DEquivFun_h3DJSec5]; ext i; fin_cases i <;> simp [h3DEquivFun_basis])

/-- Section 5 Frobenius-Kähler structure `(e^3, J)` on `h_3(D)` (`main.tex:1428-1472`). -/
noncomputable def h3D_frobeniusKahler_sec5 : FrobeniusKahlerStructure h3D where
  α := liftDualDeriv heisHalfDeriv heisAlpha
  frobenius := by
    have hkir : (liftDualDeriv heisHalfDeriv heisAlpha).kirillovForm =
        h3D_frobeniusKahler_thm42.α.kirillovForm := by
      ext u v; rw [Dual.kirillovForm_apply, Dual.kirillovForm_apply, h3D_frobeniusKahler_thm42,
        frobeniusKahlerOfSasakianDeriv_α, heisSasakianStruct_η,
        derivExt_decomp heisHalfDeriv ⁅u, v⁆, derivDual_lie, zero_smul, add_zero,
        contactDerivForm_derivInl, liftDualDeriv_derivInl]
    rw [isFrobeniusFunctional_iff_nondegenerate, hkir]
    exact h3D_frobeniusKahler_thm42.frobenius.nondegenerate
  J := h3DJSec5
  invariant u v := by
    simp only [h3D_kirillov_eq, h3DEquivFun_h3DJSec5, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  integrable := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ h3DEquivFun.injective (by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, nijenhuis_apply]
    simp only [map_sub, h3DEquivFun_lie, h3DEquivFun_h3DJSec5]
    ext i; fin_cases i <;> simp <;> ring)
@[simp] theorem h3D_frobeniusKahler_sec5_α :
    h3D_frobeniusKahler_sec5.α = liftDualDeriv heisHalfDeriv heisAlpha := by rfl
@[simp] theorem h3D_frobeniusKahler_sec5_J : h3D_frobeniusKahler_sec5.J = h3DJSec5 := by rfl

/-- Exact symplectic form `ω = -e^1 ∧ e^2 + e^3 ∧ e^4` on `h_3(D)` (`main.tex:1430`). -/
theorem symplecticForm_h3D_eq_paperWedge : h3D_frobeniusKahler_sec5.symplecticForm.toBilinForm =
    -paperWedge (h3DBasis.dualBasis 0) (h3DBasis.dualBasis 1) +
      paperWedge (h3DBasis.dualBasis 2) (h3DBasis.dualBasis 3) := by
  rw [h3D_frobeniusKahler_sec5.symplecticForm_eq_neg_dOneForm, h3D_frobeniusKahler_sec5_α,
    dOneForm_h3D_eq_paperWedge]; abel

/-- Positive-definite adapted Hermitian compatibility of `h3D_frobeniusKahler_sec5`. -/
theorem h3D_frobeniusKahler_sec5_compatible :
    h3D_frobeniusKahler_sec5.symplecticForm.Compatible h3D_frobeniusKahler_sec5.J := by
  refine SymplecticForm.Compatible.of_tames
    ((h3D_frobeniusKahler_sec5.symplecticForm.invariant_iff _).mpr fun x y ↦ by
      simpa [FrobeniusKahlerStructure.symplecticForm_apply]
        using h3D_frobeniusKahler_sec5.invariant x y) fun v hv ↦ ?_
  rw [FrobeniusKahlerStructure.symplecticForm_apply, h3D_frobeniusKahler_sec5_α,
    h3D_frobeniusKahler_sec5_J, h3D_kirillov_eq, h3DEquivFun_h3DJSec5]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsum : 0 < ∑ i : Fin 4, h3DEquivFun v i * h3DEquivFun v i :=
    let ⟨i₀, hi₀⟩ := not_forall.mp fun h ↦ hv (h3DEquivFun.injective (by
      rw [map_zero]; ext i; exact h i))
    Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩
  rw [Fin.sum_univ_four] at hsum; linarith
end FourDimFK

/-! ### 4. 5D Sasakian Lie Algebra `h_3(D, E)` (`g_0` of [A-F-V], `main.tex:1482-1496`) -/
section FiveDimDerivExt
/-- Derivation `E ∈ Der(h_3(D))` with `E(e_1) = -e_2`, `E(e_2) = e_1`, `E(e_3) = E(e_4) = 0`. -/
noncomputable def heisRotDeriv : LieDerivation ℝ h3D h3D where
  toLinearMap := (derivInl heisHalfDeriv).toLinearMap.comp
    ((-heisPhiEnd).comp (derivProj heisHalfDeriv))
  leibniz' u v := by
    have h0 (a b : heisenberg ℝ) : heisPhiEnd ⁅a, b⁆ = 0 := by
      rw [heis_lie_repr, map_smul, ← heisenbergBasis_two, heisPhiEnd_basis_two, smul_zero]
    have hbr (a b : heisenberg ℝ) : ⁅heisPhiEnd a, b⁆ + ⁅a, heisPhiEnd b⁆ = 0 := by
      rw [heis_lie_repr, heis_lie_repr, ← add_smul, ← zero_smul ℝ (heisenbergZ ℝ)]
      simp only [(heisPhiEnd_repr _).1, (heisPhiEnd_repr _).2.1]; congr 1; ring
    set D := heisHalfDeriv; set x := derivProj D u; set y := derivProj D v
    have hproj : derivProj D ⁅u, v⁆ = ⁅x, y⁆ + derivDual D u • D y - derivDual D v • D x := by
      conv_lhs => rw [derivExt_decomp D u, derivExt_decomp D v]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_derivInl_derivInl,
        lie_derivGen_derivInl, lie_derivInl_derivGen, lie_derivGen_self, smul_zero, add_zero,
        map_add, map_neg, map_smul, derivProj_derivInl]; module
    change derivInl D (-heisPhiEnd (derivProj D ⁅u, v⁆)) =
      ⁅u, derivInl D (-heisPhiEnd y)⁆ - ⁅v, derivInl D (-heisPhiEnd x)⁆
    rw [hproj, map_sub, map_add, map_smul, map_smul, h0, zero_add, neg_sub,
      heisPhiEnd_comm_heisHalfDeriv, heisPhiEnd_comm_heisHalfDeriv, map_sub, map_smul, map_smul]
    conv_rhs => rw [derivExt_decomp D u, derivExt_decomp D v]
    simp only [add_lie, smul_lie, lie_derivInl_derivInl, lie_derivGen_derivInl, lie_neg, map_neg]
    rw [← lie_skew y (heisPhiEnd x), map_neg, ← sub_eq_zero]
    have hbr' := congrArg (derivInl D) (hbr x y); rw [map_add, map_zero] at hbr'
    calc _ = derivInl D ⁅heisPhiEnd x, y⁆ + derivInl D ⁅x, heisPhiEnd y⁆ := by module
      _ = 0 := hbr'
@[simp] theorem heisRotDeriv_apply (v : h3D) :
    heisRotDeriv v = derivInl heisHalfDeriv (-heisPhiEnd (derivProj heisHalfDeriv v)) := by rfl
theorem heisRotDeriv_basis_zero : heisRotDeriv (h3DBasis 0) = -h3DBasis 1 := by
  simp [h3DBasis_zero, h3DBasis_one, ← heisenbergBasis_zero]
theorem heisRotDeriv_basis_one : heisRotDeriv (h3DBasis 1) = h3DBasis 0 := by
  simp [h3DBasis_one, h3DBasis_zero, ← heisenbergBasis_one]
theorem heisRotDeriv_basis_two : heisRotDeriv (h3DBasis 2) = 0 := by
  simp [h3DBasis_two, ← heisenbergBasis_two]
theorem heisRotDeriv_basis_three : heisRotDeriv (h3DBasis 3) = 0 := by simp [h3DBasis_three]

/-- `α ∘ E = 0` on `h_3(D)` (`main.tex:1488`). -/
theorem h3D_alpha_comp_heisRotDeriv :
    h3D_frobeniusKahler_sec5.α.comp heisRotDeriv.toLinearMap = 0 := by
  ext v; change h3D_frobeniusKahler_sec5.α (heisRotDeriv v) = 0
  rw [h3D_frobeniusKahler_sec5_α, heisRotDeriv_apply, liftDualDeriv_derivInl, map_neg,
    heisAlpha_apply, (heisPhiEnd_repr _).2.2, neg_zero]

/-- `[E, J] = 0` on `h_3(D)` (`main.tex:1488`). -/
theorem heisRotDeriv_comm_J_sec5 :
    heisRotDeriv.toLinearMap.comp h3D_frobeniusKahler_sec5.J.toLinearMap =
      h3D_frobeniusKahler_sec5.J.toLinearMap.comp heisRotDeriv.toLinearMap := by
  refine h3DBasis.ext fun i ↦ ?_
  change heisRotDeriv (h3D_frobeniusKahler_sec5.J (h3DBasis i)) =
    h3D_frobeniusKahler_sec5.J (heisRotDeriv (h3DBasis i))
  rw [h3D_frobeniusKahler_sec5_J]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · rw [h3DJSec5_basis_zero, heisRotDeriv_basis_one, heisRotDeriv_basis_zero, map_neg,
      h3DJSec5_basis_one, neg_neg]
  · rw [h3DJSec5_basis_one, map_neg, heisRotDeriv_basis_zero, neg_neg, heisRotDeriv_basis_one,
      h3DJSec5_basis_zero]
  · rw [h3DJSec5_basis_two, map_neg, heisRotDeriv_basis_three, neg_zero, heisRotDeriv_basis_two,
      map_zero]
  · rw [h3DJSec5_basis_three, heisRotDeriv_basis_two, heisRotDeriv_basis_three, map_zero]

/-- The 5D Sasakian Lie algebra `h_3(D, E)` (`g_0` of [A-F-V], `main.tex:1489-1490`). -/
abbrev h3DE : Type := DerivExt heisRotDeriv
/-- Sasakian structure on `h_3(D, E)` via Theorem 4.1 (`sasakianOfFrobeniusKahlerDeriv`). -/
noncomputable def h3DE_sasakian : SasakianStructure h3DE :=
  sasakianOfFrobeniusKahlerDeriv h3D_frobeniusKahler_sec5 heisRotDeriv
    h3D_alpha_comp_heisRotDeriv heisRotDeriv_comm_J_sec5
theorem finrank_h3DE : finrank ℝ h3DE = 5 := by rw [finrank_derivExt, finrank_h3D]

/-- `h_3(D, E)` has trivial Lie center (`main.tex:1484-1485`). -/
theorem center_h3DE_eq_bot : LieAlgebra.center ℝ h3DE = ⊥ := by
  rw [eq_bot_iff]; intro V hV
  rw [LieSubmodule.mem_bot]; rw [LieModule.mem_maxTrivSubmodule] at hV
  have hV' (w : h3DE) : ⁅V, w⁆ = 0 := by rw [← lie_skew, hV w, neg_zero]
  have h0 := derivExt_decomp heisRotDeriv V
  set u := derivProj heisRotDeriv V; set t := derivDual heisRotDeriv V
  have hbr_inl (w : h3D) (hw : heisRotDeriv w = 0) : ⁅u, w⁆ = 0 := by
    have hbr := hV' (derivInl heisRotDeriv w)
    rw [h0, add_lie, smul_lie, lie_derivInl_derivInl, lie_derivGen_derivInl, hw, map_zero,
      smul_zero, add_zero] at hbr
    exact derivInl_injective heisRotDeriv (hbr.trans (map_zero _).symm)
  have h1 (k : Fin 4) := congrFun (congrArg h3DEquivFun
    (hbr_inl (h3DBasis 3) heisRotDeriv_basis_three)) k
  have h2 := congrFun (congrArg h3DEquivFun (hbr_inl (h3DBasis 2) heisRotDeriv_basis_two)) 2
  simp only [h3DEquivFun_lie, map_zero, h3DEquivFun_basis, Matrix.cons_val, Pi.zero_apply,
    Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_sub, sub_zero, add_zero, zero_add] at h1 h2
  have hu0 : u = 0 := h3DEquivFun.injective (by
    have h10 := h1 0; have h11 := h1 1; have h12 := h1 2; dsimp at h10 h11 h12
    rw [map_zero]; ext i; fin_cases i <;> simp <;> linarith [h10, h11, h12, h2])
  have ht0 : t = 0 := by
    have hbr := hV' (derivInl heisRotDeriv (h3DBasis 0))
    rw [h0, hu0, map_zero, zero_add, smul_lie, lie_derivGen_derivInl, heisRotDeriv_basis_zero,
      map_neg, smul_neg, neg_eq_zero, ← map_smul] at hbr
    have ht1 := congrArg (fun w : h3D ↦ h3DEquivFun w 1)
      (derivInl_injective heisRotDeriv (hbr.trans (map_zero _).symm))
    rwa [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, h3DEquivFun_basis,
      ite_eq_left_iff.mpr (by decide), mul_one] at ht1
  rw [h0, hu0, ht0, map_zero, zero_smul, add_zero]
end FiveDimDerivExt

/-! ### 5. 5D Sasakian Central Extension `(h_3(D))_ω` (`g_5` of [A-F-V], `main.tex:1499-1511`) -/
section FiveDimCentralExt
private lemma frobeniusKahlerCocycle_eval (F : FrobeniusKahlerStructure h3D) (x y : h3D) :
    TrivialLieModule.equiv ℝ h3D ℝ
        ((frobeniusKahlerCocycle F : twoCochain ℝ h3D (TrivialLieModule ℝ h3D ℝ)) x y) =
      F.α ⁅x, y⁆ := by
  rw [frobeniusKahlerCocycle_def]
  exact (equiv_scalarTwoCocycle_apply _ _ _ x y).trans (Dual.kirillovForm_apply F.α x y)

/-- The 5D central extension `(h_3(D))_ω` (`g_5` of [A-F-V]). -/
abbrev h3DCentral : Type := CentralExt (frobeniusKahlerCocycle h3D_frobeniusKahler_sec5)
/-- Sasakian structure on `(h_3(D))_ω` via Corollary 4.3 (`sasakianOfFrobeniusKahlerCentral`). -/
noncomputable def h3DCentral_sasakian : SasakianStructure h3DCentral :=
  sasakianOfFrobeniusKahlerCentral h3D_frobeniusKahler_sec5
theorem finrank_h3DCentral : finrank ℝ h3DCentral = 5 := by rw [finrank_centralExt, finrank_h3D]

/-- The Lie center of `(h_3(D))_ω` is the 1D line spanned by `centralGen`. -/
theorem center_h3DCentral_toSubmodule : (LieAlgebra.center ℝ h3DCentral).toSubmodule =
    ℝ ∙ centralGen (frobeniusKahlerCocycle h3D_frobeniusKahler_sec5) := by
  let c := frobeniusKahlerCocycle h3D_frobeniusKahler_sec5
  refine le_antisymm (fun v hv ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (centralGen_mem_center c))
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hv
  have hv_eq := centralExt_decomp c v
  have hker : ofTwoCocycle.proj c v ∈ LinearMap.ker h3D_frobeniusKahler_sec5.α.kirillovForm := by
    rw [LinearMap.mem_ker]; ext y
    have hbr : ⁅v, centralInl c y⁆ = 0 := by rw [← lie_skew, hv (centralInl c y), neg_zero]
    rw [hv_eq, add_lie, smul_lie, lie_centralGen_left, smul_zero, add_zero, lie_centralInl] at hbr
    have hd := congrArg (centralDual c) hbr
    simp only [map_zero, map_add, map_smul, centralDual_centralInl, centralDual_centralGen,
      smul_eq_mul, mul_one, zero_add] at hd
    rw [frobeniusKahlerCocycle_eval] at hd; exact (Dual.kirillovForm_apply _ _ _).trans hd
  rw [h3D_frobeniusKahler_sec5.frobenius.ker_eq_bot, Submodule.mem_bot] at hker
  rw [hv_eq, hker, map_zero, zero_add]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `(h_3(D))_ω` has nontrivial Lie center (`main.tex:1503-1504`). -/
theorem center_h3DCentral_ne_bot : LieAlgebra.center ℝ h3DCentral ≠ ⊥ := by
  intro hbot
  have hmem : centralGen (frobeniusKahlerCocycle h3D_frobeniusKahler_sec5) ∈
      (LieAlgebra.center ℝ h3DCentral).toSubmodule := centralGen_mem_center _
  rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot, centralGen_def] at hmem
  exact ofTwoCocycle.centralElement_ne_zero _ hmem

/-- `h3DCentral_sasakian` is compatible with the Kirillov form of its contact $1$-form. -/
theorem h3DCentral_compatible : h3DCentral_sasakian.toAlmostContactStructure.Compatible
    h3DCentral_sasakian.η.kirillovForm := by
  let c := frobeniusKahlerCocycle h3D_frobeniusKahler_sec5
  rw [AlmostContactStructure.compatible_iff]
  refine ⟨fun v ↦ (Dual.kirillovForm_apply _ _ _).trans (h3DCentral_sasakian.lie_ξ v),
    fun v w ↦ (Dual.kirillovForm_apply _ _ _).trans ((h3DCentral_sasakian.kirillov_φ v w).trans
      (Dual.kirillovForm_apply _ _ _).symm), fun v hv hne ↦ ?_⟩
  have hv_eq : v = centralInl c (ofTwoCocycle.proj c v) := by
    have h := centralExt_decomp c v
    rw [h3DCentral_sasakian, sasakianOfFrobeniusKahlerCentral_η] at hv
    rwa [LinearMap.mem_ker.mp hv, zero_smul, add_zero] at h
  have hx_ne : ofTwoCocycle.proj c v ≠ 0 := fun hx0 ↦ hne (by rw [hv_eq, hx0, map_zero])
  rw [hv_eq, Dual.kirillovForm_apply, h3DCentral_sasakian, sasakianOfFrobeniusKahlerCentral_φ,
    sasakianOfFrobeniusKahlerCentral_η, frobeniusKahlerCentralPhi_centralInl, lie_centralInl,
    map_add, centralDual_centralInl, zero_add, map_smul, centralDual_centralGen,
    smul_eq_mul, mul_one, frobeniusKahlerCocycle_eval,
    ← FrobeniusKahlerStructure.symplecticForm_apply]
  exact h3D_frobeniusKahler_sec5_compatible.tames (ofTwoCocycle.proj c v) hx_ne

/-- Positive-definite `SasakianMetricStructure` on `(h_3(D))_ω` (`g_5`). -/
noncomputable def h3DCentral_sasakianMetric : SasakianMetricStructure h3DCentral :=
  h3DCentral_sasakian.toMetricOfCompatible h3DCentral_compatible
end FiveDimCentralExt

/-! ### 6. Positive-Definite 5D Double-Extension Witness for Theorem 3.1 -/
section PositiveDoubleExtWitness
/-- Zero bilinear $2$-cocycle `θ = 0` on `TauCeti.heisenberg ℝ`. -/
def heisZeroTheta : BilinForm ℝ (heisenberg ℝ) := 0
@[simp] theorem heisZeroTheta_apply (x y : heisenberg ℝ) : heisZeroTheta x y = 0 := by rfl
theorem heisZeroTheta_isAlt : heisZeroTheta.IsAlt := fun _ ↦ by rfl
theorem heisZeroTheta_isLieTwoCocycle : heisZeroTheta.IsLieTwoCocycle := by
  rw [BilinForm.isLieTwoCocycle_iff]; intro _ _ _; simp
/-- Scalar Lie $2$-cocycle attached to `θ = 0` on `TauCeti.heisenberg ℝ`. -/
abbrev heisZeroCocycle : twoCocycle ℝ (heisenberg ℝ) (TrivialLieModule ℝ (heisenberg ℝ) ℝ) :=
  scalarTwoCocycle heisZeroTheta heisZeroTheta_isAlt heisZeroTheta_isLieTwoCocycle

/-- Derivation `D` on `CentralExt heisZeroCocycle` with `D(centralInl x) = 0` and
`D(centralGen) = centralGen`. -/
def heisDoubleExtDeriv :
    LieDerivation ℝ (CentralExt heisZeroCocycle) (CentralExt heisZeroCocycle) where
  toLinearMap := (centralDual heisZeroCocycle).smulRight (centralGen heisZeroCocycle)
  leibniz' u v := by
    have hbr : centralDual heisZeroCocycle ⁅u, v⁆ = 0 := by
      conv_lhs => rw [centralExt_decomp heisZeroCocycle u, centralExt_decomp heisZeroCocycle v]
      simp [heisZeroTheta_apply]
    simp only [LinearMap.smulRight_apply, hbr, zero_smul, lie_smul, lie_centralGen_right,
      smul_zero, sub_self]
theorem heisDoubleExtDeriv_apply (v : CentralExt heisZeroCocycle) :
    heisDoubleExtDeriv v = centralDual heisZeroCocycle v • centralGen heisZeroCocycle := by rfl
@[simp] theorem heisDoubleExtDeriv_centralInl (x : heisenberg ℝ) :
    heisDoubleExtDeriv (centralInl heisZeroCocycle x) = 0 := by simp [heisDoubleExtDeriv_apply]
@[simp] theorem heisDoubleExtDeriv_centralGen :
    heisDoubleExtDeriv (centralGen heisZeroCocycle) = centralGen heisZeroCocycle := by
  simp [heisDoubleExtDeriv_apply]
/-- Positive-definite 5D double extension `DoubleExt heisZeroCocycle heisDoubleExtDeriv`. -/
abbrev heisPosDoubleExt : Type := DoubleExt heisZeroCocycle heisDoubleExtDeriv

private lemma heisPosDoubleExt_form_bracket (x y : heisenberg ℝ) (r₁ s₁ r₂ s₂ : ℝ) :
    doubleExtForm heisSasakianStruct heisZeroCocycle heisDoubleExtDeriv
      ⁅derivInl heisDoubleExtDeriv (centralInl heisZeroCocycle x +
          r₁ • centralGen heisZeroCocycle) + s₁ • derivGen heisDoubleExtDeriv,
        derivInl heisDoubleExtDeriv (centralInl heisZeroCocycle y +
          r₂ • centralGen heisZeroCocycle) + s₂ • derivGen heisDoubleExtDeriv⁆ =
      heisAlpha ⁅x, y⁆ + s₁ * r₂ - s₂ * r₁ := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_derivInl_derivInl,
    lie_derivGen_derivInl, lie_derivInl_derivGen, lie_derivGen_self, lie_centralGen_left,
    lie_centralGen_right, lie_centralInl_scalar, heisZeroTheta_apply, zero_smul, add_zero,
    map_add, map_neg, map_smul, map_zero, heisDoubleExtDeriv_centralInl,
    heisDoubleExtDeriv_centralGen, doubleExtForm_centralInl, doubleExtForm_centralGen,
    heisSasakianStruct_η, smul_eq_mul, mul_one, smul_zero]; ring

/-- Contact property `IsContactLieForm αₑ` for `heisPosDoubleExt`. -/
theorem isContactLieForm_heisPosDoubleExt :
    IsContactLieForm (doubleExtForm heisSasakianStruct heisZeroCocycle heisDoubleExtDeriv) := by
  let αₑ := doubleExtForm heisSasakianStruct heisZeroCocycle heisDoubleExtDeriv
  rw [isContactLieForm_iff]
  refine ⟨fun h0 ↦ one_ne_zero ((doubleExtForm_centralGen _ _ _).symm.trans (by rw [h0]; rfl)),
    fun V hV hVW ↦ ?_⟩
  rw [derivExt_decomp heisDoubleExtDeriv V,
    centralExt_decomp heisZeroCocycle (derivProj heisDoubleExtDeriv V)] at hV ⊢
  set x := ofTwoCocycle.proj heisZeroCocycle (derivProj heisDoubleExtDeriv V)
  set r := centralDual heisZeroCocycle (derivProj heisDoubleExtDeriv V)
  set s := derivDual heisDoubleExtDeriv V
  have hred (z : heisenberg ℝ) (a b : ℝ) : αₑ (derivInl heisDoubleExtDeriv (centralInl
      heisZeroCocycle z + a • centralGen heisZeroCocycle) + b • derivGen heisDoubleExtDeriv) =
      heisAlpha z + a := by
    simp only [αₑ, map_add, map_smul, doubleExtForm_centralInl, doubleExtForm_centralGen,
      doubleExtForm_derivGen, heisSasakianStruct_η, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hxr : heisAlpha x + r = 0 := by rwa [hred] at hV
  have htest (y : heisenberg ℝ) (r₂ s₂ : ℝ) (hy : heisAlpha y + r₂ = 0) :
      heisAlpha ⁅x, y⁆ + s * r₂ - s₂ * r = 0 := by
    have h := hVW (derivInl heisDoubleExtDeriv (centralInl heisZeroCocycle y +
        r₂ • centralGen heisZeroCocycle) + s₂ • derivGen heisDoubleExtDeriv) (by rwa [hred])
    rwa [derivExt_decomp heisDoubleExtDeriv V,
      centralExt_decomp heisZeroCocycle (derivProj heisDoubleExtDeriv V),
      heisPosDoubleExt_form_bracket] at h
  have hr0 : r = 0 := by simpa using htest 0 0 1 (by simp)
  have hs0 : s = 0 := by simpa [lie_heisenbergZ, hr0] using htest (heisenbergZ ℝ) (-1) 0 (by simp)
  have hx0 : x = 0 := ((isContactLieForm_iff heisSasakianStruct.η).mp
    heisSasakianStruct.isContact).2 x (by rw [heisSasakianStruct_η]; linarith) fun y hy ↦ by
      simpa [hr0] using htest y 0 0 (by simpa using hy)
  rw [hx0, hr0, hs0, zero_smul, map_zero, add_zero, zero_smul, map_zero, add_zero]

/-- Reeb vector `ξ = centralInl e_3` (`a = 1, b = 0, u = 0`) on `heisPosDoubleExt`. -/
theorem heisPosDoubleExt_reeb (V : heisPosDoubleExt) :
    doubleExtForm heisSasakianStruct heisZeroCocycle heisDoubleExtDeriv
      ⁅doubleExtXi heisZeroCocycle heisDoubleExtDeriv 0 heisSasakianStruct.ξ 1 0, V⁆ = 0 := by
  have hξ : doubleExtXi heisZeroCocycle heisDoubleExtDeriv 0 heisSasakianStruct.ξ 1 0 =
      derivInl heisDoubleExtDeriv (centralInl heisZeroCocycle (heisenbergZ ℝ)) := by
    simp [doubleExtXi_def, doubleExtXiCentral_def]
  rw [hξ, derivExt_decomp heisDoubleExtDeriv V,
    centralExt_decomp heisZeroCocycle (derivProj heisDoubleExtDeriv V)]
  simp only [lie_add, lie_smul, lie_derivInl_derivInl,
    ← lie_skew _ (derivGen heisDoubleExtDeriv), lie_derivGen_derivInl,
    heisDoubleExtDeriv_centralInl, map_zero, neg_zero, smul_zero, zero_smul,
    lie_centralGen_right, lie_centralInl_scalar, heisZeroTheta_apply, heisenbergZ_lie, add_zero]

/-- `αₑ (derivInl D (D z)) = 1 ≠ 0` on `heisPosDoubleExt`. -/
theorem heisPosDoubleExt_alpha_Dz : doubleExtForm heisSasakianStruct heisZeroCocycle
    heisDoubleExtDeriv (derivInl heisDoubleExtDeriv (heisDoubleExtDeriv
      (centralGen heisZeroCocycle))) = 1 := by simp
theorem heisPosDoubleExt_alpha_Dz_ne_zero : doubleExtForm heisSasakianStruct heisZeroCocycle
    heisDoubleExtDeriv (derivInl heisDoubleExtDeriv (heisDoubleExtDeriv
      (centralGen heisZeroCocycle))) ≠ 0 := by rw [heisPosDoubleExt_alpha_Dz]; exact one_ne_zero

/-- All five conditions `(1)–(5)` of Theorem 3.1 (`sasakian_doubleExt_iff`) hold for
`(a = 1, b = 0, u = 0, c₀ = 1, d = -1)`. -/
theorem heisPosDoubleExt_conds :
    (∀ x ∈ LinearMap.ker heisSasakianStruct.η, ∀ y ∈ LinearMap.ker heisSasakianStruct.η,
      heisZeroTheta (heisSasakianStruct.φ x) y + heisZeroTheta x (heisSasakianStruct.φ y) = 0) ∧
    ((0 : heisenberg ℝ) ∈ LinearMap.ker heisZeroTheta ∧
      heisSasakianStruct.ξ ∈ LinearMap.ker heisZeroTheta) ∧
    (∀ x ∈ LinearMap.ker heisSasakianStruct.η,
      derivInl heisDoubleExtDeriv (heisDoubleExtDeriv (centralInl heisZeroCocycle
        (heisSasakianStruct.φ x))) = doubleExtPhi heisSasakianStruct heisZeroCocycle
          heisDoubleExtDeriv 0 1 0 1 (-1) (derivInl heisDoubleExtDeriv (heisDoubleExtDeriv
            (centralInl heisZeroCocycle x)))) ∧
    (∀ x : heisenberg ℝ, ⁅(0 : heisenberg ℝ), x⁆ =
      -heisSasakianStruct.φ ⁅(0 : heisenberg ℝ), heisSasakianStruct.φ x⁆) ∧
    ((1 : ℝ) • derivInl heisDoubleExtDeriv (centralInl heisZeroCocycle
        ⁅heisSasakianStruct.ξ, (0 : heisenberg ℝ)⁆) + doubleExtPhi heisSasakianStruct
        heisZeroCocycle heisDoubleExtDeriv 0 1 0 1 (-1) (derivInl heisDoubleExtDeriv
          (heisDoubleExtDeriv (doubleExtXiCentral heisZeroCocycle 0
            heisSasakianStruct.ξ 1 0))) = 0) := by
  refine ⟨fun _ _ _ _ ↦ by simp, ⟨Submodule.zero_mem _, LinearMap.mem_ker.mpr (by ext; simp)⟩,
    fun _ _ ↦ by simp only [heisDoubleExtDeriv_centralInl, map_zero],
    fun _ ↦ by simp only [zero_lie, map_zero, neg_zero], ?_⟩
  simp only [doubleExtXiCentral_def, heisSasakianStruct_ξ, lie_zero, map_zero, zero_smul,
    zero_add, add_zero, one_smul, heisDoubleExtDeriv_centralInl]

theorem heisPosDoubleExt_iff_witness :
    (∃ S : SasakianStructure heisPosDoubleExt,
      S.φ = doubleExtPhi heisSasakianStruct heisZeroCocycle heisDoubleExtDeriv 0 1 0 1 (-1) ∧
      S.ξ = doubleExtXi heisZeroCocycle heisDoubleExtDeriv 0 heisSasakianStruct.ξ 1 0 ∧
      S.η = doubleExtForm heisSasakianStruct heisZeroCocycle heisDoubleExtDeriv) :=
  (sasakian_doubleExt_iff heisSasakianStruct heisZeroTheta heisZeroTheta_isAlt
    heisZeroTheta_isLieTwoCocycle heisDoubleExtDeriv (Submodule.zero_mem _) (add_zero 1)
    (add_neg_cancel 1) one_ne_zero isContactLieForm_heisPosDoubleExt heisPosDoubleExt_reeb
    heisPosDoubleExt_alpha_Dz_ne_zero).mpr heisPosDoubleExt_conds

/-- 5D Sasakian structure on `heisPosDoubleExt` produced by Theorem 3.1. -/
noncomputable def heisPosDoubleExt_sasakian : SasakianStructure heisPosDoubleExt :=
  heisPosDoubleExt_iff_witness.choose
@[simp] theorem heisPosDoubleExt_sasakian_φ : heisPosDoubleExt_sasakian.φ =
    doubleExtPhi heisSasakianStruct heisZeroCocycle heisDoubleExtDeriv 0 1 0 1 (-1) :=
  heisPosDoubleExt_iff_witness.choose_spec.1
@[simp] theorem heisPosDoubleExt_sasakian_ξ : heisPosDoubleExt_sasakian.ξ =
    doubleExtXi heisZeroCocycle heisDoubleExtDeriv 0 heisSasakianStruct.ξ 1 0 :=
  heisPosDoubleExt_iff_witness.choose_spec.2.1
@[simp] theorem heisPosDoubleExt_sasakian_η : heisPosDoubleExt_sasakian.η =
    doubleExtForm heisSasakianStruct heisZeroCocycle heisDoubleExtDeriv :=
  heisPosDoubleExt_iff_witness.choose_spec.2.2
theorem finrank_heisPosDoubleExt : finrank ℝ heisPosDoubleExt = 5 := by
  have : FiniteDimensional ℝ (CentralExt heisZeroCocycle) :=
    Module.Finite.equiv (centralExtLinearEquiv heisZeroCocycle)
  rw [finrank_derivExt, finrank_centralExt, finrank_heisenberg_eq_three]

/-- `heisPosDoubleExt_sasakian` is compatible with its Kirillov form (positive-definite adapted
Sasakian metric). -/
theorem heisPosDoubleExt_compatible : heisPosDoubleExt_sasakian.toAlmostContactStructure.Compatible
    heisPosDoubleExt_sasakian.η.kirillovForm := by
  let Sb := heisSasakianStruct
  let Φ := doubleExtPhi Sb heisZeroCocycle heisDoubleExtDeriv 0 1 0 1 (-1)
  let αₑ := doubleExtForm Sb heisZeroCocycle heisDoubleExtDeriv
  rw [AlmostContactStructure.compatible_iff]
  refine ⟨fun V ↦ (Dual.kirillovForm_apply _ _ _).trans (heisPosDoubleExt_sasakian.lie_ξ V),
    fun U V ↦ (Dual.kirillovForm_apply _ _ _).trans ((heisPosDoubleExt_sasakian.kirillov_φ U
      V).trans (Dual.kirillovForm_apply _ _ _).symm), fun V hV hne ↦ ?_⟩
  obtain ⟨x, s_w, s_D, s_ξ, hx, hV_eq⟩ := doubleExt_decomp Sb heisZeroCocycle heisDoubleExtDeriv
    0 (Submodule.zero_mem _) (add_zero 1) (add_neg_cancel 1) one_ne_zero V
  have hsξ : s_ξ = 0 := by
    have hαV : doubleExtForm Sb heisZeroCocycle heisDoubleExtDeriv V = 0 :=
      heisPosDoubleExt_sasakian_η ▸ LinearMap.mem_ker.mp hV
    rw [hV_eq] at hαV
    simp only [map_add, map_smul, doubleExtForm_centralInl, LinearMap.mem_ker.mp hx,
      doubleExtForm_doubleExtW _ _ _ (add_neg_cancel 1), doubleExtForm_derivGen,
      doubleExtForm_doubleExtXi _ _ _ (Submodule.zero_mem _) (add_zero 1), smul_eq_mul,
      mul_zero, mul_one, zero_add] at hαV
    exact hαV
  have hV_rep : V = derivInl heisDoubleExtDeriv (centralInl heisZeroCocycle (x + s_w • Sb.ξ) +
      (-s_w) • centralGen heisZeroCocycle) + s_D • derivGen heisDoubleExtDeriv := by
    rw [hV_eq, hsξ, doubleExtW_def]; simp only [map_add, map_smul, zero_smul, add_zero, one_smul]
    module
  have hΦ_rep : Φ V = derivInl heisDoubleExtDeriv (centralInl heisZeroCocycle
      (Sb.φ x + (-s_D) • Sb.ξ) + s_D • centralGen heisZeroCocycle) +
      s_w • derivGen heisDoubleExtDeriv := by
    rw [hV_eq, hsξ, zero_smul, add_zero, map_add, map_add, map_smul, map_smul,
      doubleExtPhi_centralInl_of_mem_ker _ _ _ _ _ _ _ _ hx,
      doubleExtPhi_doubleExtW _ _ _ _ (add_zero 1) (add_neg_cancel 1) one_ne_zero,
      doubleExtPhi_derivGen, doubleExtW_def]; simp only [map_add, map_smul, one_smul]; module
  have hα_br : αₑ ⁅V, Φ V⁆ = heisAlpha ⁅x, heisPhiEnd x⁆ + (s_w ^ 2 + s_D ^ 2) := by
    dsimp only [αₑ]; rw [hΦ_rep, hV_rep, heisPosDoubleExt_form_bracket]
    dsimp only [Sb]; rw [heisSasakianStruct_φ, heisSasakianStruct_ξ]
    simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul, heisenbergZ_lie,
      lie_heisenbergZ, map_zero, smul_zero]; ring
  have hpos_x : x ≠ 0 → 0 < heisAlpha ⁅x, heisPhiEnd x⁆ := fun hx0 ↦ by
    simpa [Dual.kirillovForm_apply] using
      heisSasakianMetric.compatible_kirillovForm.pos_of_mem_ker hx hx0
  rw [Dual.kirillovForm_apply, heisPosDoubleExt_sasakian_η, heisPosDoubleExt_sasakian_φ]
  change 0 < αₑ ⁅V, Φ V⁆; rw [hα_br]
  by_cases hx0 : x = 0
  · have hswd : s_w ≠ 0 ∨ s_D ≠ 0 := not_and_or.mp fun h0 ↦ hne (by
      rw [hV_rep, hx0, h0.1, h0.2]; simp only [zero_smul, neg_zero, map_zero, add_zero])
    rw [hx0, zero_lie, map_zero, zero_add]
    rcases hswd with h | h <;> linarith [sq_pos_of_ne_zero h, sq_nonneg s_w, sq_nonneg s_D]
  · linarith [hpos_x hx0, sq_nonneg s_w, sq_nonneg s_D]

/-- Genuine positive-definite `SasakianMetricStructure` on `heisPosDoubleExt`. -/
noncomputable def heisPosDoubleExt_sasakianMetric : SasakianMetricStructure heisPosDoubleExt :=
  heisPosDoubleExt_sasakian.toMetricOfCompatible heisPosDoubleExt_compatible
end PositiveDoubleExtWitness

/-! ### 7. Remark 5.5 (`main.tex:1530-1536`): `so(3)` Has No Principal Derivation -/
section Remark55SO3
@[simp] private lemma so3_add_coord (u v : Milnor3 1 1 1) (i : Fin 3) :
    (u + v).toEuclidean i = u.toEuclidean i + v.toEuclidean i := rfl
@[simp] private lemma so3_sub_coord (u v : Milnor3 1 1 1) (i : Fin 3) :
    (u - v).toEuclidean i = u.toEuclidean i - v.toEuclidean i := rfl
@[simp] private lemma so3_neg_coord (u : Milnor3 1 1 1) (i : Fin 3) :
    (-u).toEuclidean i = -u.toEuclidean i := rfl
@[simp] private lemma so3_zero_coord (i : Fin 3) : (0 : Milnor3 1 1 1).toEuclidean i = 0 := rfl
@[simp] private lemma so3_ofEuclidean_toLp (f : Fin 3 → ℝ) (i : Fin 3) :
    (Milnor3.ofEuclidean (WithLp.toLp 2 f) : Milnor3 1 1 1).toEuclidean i = f i := rfl
private lemma so3_inner_eq (u v : Milnor3 1 1 1) : ⟪u, v⟫ = u.toEuclidean 0 * v.toEuclidean 0 +
    u.toEuclidean 1 * v.toEuclidean 1 + u.toEuclidean 2 * v.toEuclidean 2 := by
  change ⟪u.toEuclidean, v.toEuclidean⟫ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [mul_comm]

/-- Contact $1$-form `α = e^2` on `LieAlgebra.Milnor3 1 1 1` (`so(3)`). -/
def so3Alpha : Dual ℝ (Milnor3 1 1 1) where
  toFun u := u.toEuclidean 2; map_add' _ _ := rfl; map_smul' _ _ := rfl
theorem so3Alpha_def (u : Milnor3 1 1 1) : so3Alpha u = u.toEuclidean 2 := by rfl
@[simp] theorem so3Alpha_apply (u : Milnor3 1 1 1) : so3Alpha u = u.toEuclidean 2 := by rfl
theorem so3Alpha_eq_dualBasis : so3Alpha = (Milnor3.orthonormalBasis 1 1 1).toBasis.dualBasis 2 :=
  (Milnor3.orthonormalBasis 1 1 1).toBasis.ext fun i ↦ by fin_cases i <;> simp

/-- Endomorphism `Φ(e_0) = e_1`, `Φ(e_1) = -e_0`, `Φ(e_2) = 0` on `Milnor3 1 1 1`. -/
def so3Phi : Milnor3 1 1 1 →ₗ[ℝ] Milnor3 1 1 1 where
  toFun u := Milnor3.ofEuclidean (WithLp.toLp 2 ![-u.toEuclidean 1, u.toEuclidean 0, 0])
  map_add' _ _ := Milnor3.ext fun i ↦ by
    fin_cases i <;> first | exact neg_add _ _ | rfl | exact (add_zero 0).symm
  map_smul' _ _ := Milnor3.ext fun i ↦ by fin_cases i <;> simp
@[simp] theorem so3Phi_toEuclidean_zero (u : Milnor3 1 1 1) :
    (so3Phi u).toEuclidean 0 = -u.toEuclidean 1 := by rfl
@[simp] theorem so3Phi_toEuclidean_one (u : Milnor3 1 1 1) :
    (so3Phi u).toEuclidean 1 = u.toEuclidean 0 := by rfl
@[simp] theorem so3Phi_toEuclidean_two (u : Milnor3 1 1 1) :
    (so3Phi u).toEuclidean 2 = 0 := by rfl

/-- Standard Euclidean metric `g(u, v) = ⟪u, v⟫` on `LieAlgebra.Milnor3 1 1 1`. -/
noncomputable def so3Metric : BilinForm ℝ (Milnor3 1 1 1) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪u, v⟫) (fun _ _ _ ↦ inner_add_left _ _ _)
    (fun _ _ _ ↦ real_inner_smul_left _ _ _) (fun _ _ _ ↦ inner_add_right _ _ _)
    (fun _ _ _ ↦ real_inner_smul_right _ _ _)
@[simp] theorem so3Metric_apply (u v : Milnor3 1 1 1) : so3Metric u v = ⟪u, v⟫ := by rfl

/-- Positive-definite `SasakianMetricStructure` on `Milnor3 1 1 1` (`so(3)`). -/
noncomputable def so3SasakianMetric : SasakianMetricStructure (Milnor3 1 1 1) where
  φ := so3Phi; ξ := Milnor3.orthonormalBasis 1 1 1 2; η := so3Alpha; η_ξ := by simp
  φ_apply_φ u := Milnor3.ext fun i ↦ by fin_cases i <;> simp
  g := so3Metric; symm := ⟨fun u v ↦ real_inner_comm v u⟩
  posDef u hu := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, so3Metric_apply]
    exact real_inner_self_pos.mpr hu
  metric_φ u v := by
    simp only [so3Metric_apply, so3_inner_eq, so3Phi_toEuclidean_zero, so3Phi_toEuclidean_one,
      so3Phi_toEuclidean_two, so3Alpha_apply]; ring
  fundamental_eq u v := by
    rw [so3Metric_apply, so3_inner_eq, so3Phi_toEuclidean_zero, so3Phi_toEuclidean_one,
      so3Phi_toEuclidean_two, dOneForm_apply, so3Alpha_apply, Milnor3.toEuclidean_lie_two]; ring
  normal u v := by
    simp only [nijenhuisTorsion_apply, dOneForm_apply, neg_neg, lieBracket_apply]
    refine Milnor3.ext fun i ↦ ?_; (fin_cases i <;> simp); ring
@[simp] theorem so3SasakianMetric_φ : so3SasakianMetric.φ = so3Phi := by rfl
@[simp] theorem so3SasakianMetric_ξ :
    so3SasakianMetric.ξ = Milnor3.orthonormalBasis 1 1 1 2 := by rfl
@[simp] theorem so3SasakianMetric_η : so3SasakianMetric.η = so3Alpha := by rfl
@[simp] theorem so3SasakianMetric_g : so3SasakianMetric.g = so3Metric := by rfl
theorem so3SasakianMetric_φ_basis_zero :
    so3SasakianMetric.φ (Milnor3.orthonormalBasis 1 1 1 0) = Milnor3.orthonormalBasis 1 1 1 1 :=
  Milnor3.ext fun i ↦ by fin_cases i <;> simp
theorem so3SasakianMetric_φ_basis_one :
    so3SasakianMetric.φ (Milnor3.orthonormalBasis 1 1 1 1) = -Milnor3.orthonormalBasis 1 1 1 0 :=
  Milnor3.ext fun i ↦ by fin_cases i <;> simp
theorem so3SasakianMetric_φ_basis_two :
    so3SasakianMetric.φ (Milnor3.orthonormalBasis 1 1 1 2) = 0 :=
  Milnor3.ext fun i ↦ by fin_cases i <;> simp

/-- Every Lie derivation of `LieAlgebra.Milnor3 1 1 1` (`so(3)`) is inner (`D = ad v`). -/
theorem so3_derivation_eq_ad (D : LieDerivation ℝ (Milnor3 1 1 1) (Milnor3 1 1 1)) :
    ∃ v : Milnor3 1 1 1, ∀ x : Milnor3 1 1 1, D x = ⁅v, x⁆ := by
  let b := Milnor3.orthonormalBasis 1 1 1
  have hbr (j₀ j₁ j₂ : Fin 3) (hlie : ⁅b j₀, b j₁⁆ = b j₂) (k : Fin 3) :
      (D (b j₂)).toEuclidean k = (⁅b j₀, D (b j₁)⁆ + ⁅D (b j₀), b j₁⁆).toEuclidean k := by
    rw [← hlie, D.apply_lie_eq_add]
  have h01 := hbr 0 1 2 (by simpa using (Milnor3.isMilnorBasis 1 1 1).lie_zero_one)
  have h12 := hbr 1 2 0 (by simpa using (Milnor3.isMilnorBasis 1 1 1).lie_one_two)
  have h20 := hbr 2 0 1 (by simpa using (Milnor3.isMilnorBasis 1 1 1).lie_two_zero)
  have e0 := h01 0; have e1 := h01 1; have e2 := h01 2; have f0 := h12 0; have f1 := h12 1
  have f2 := h12 2; have g0 := h20 0; have g1 := h20 1; have g2 := h20 2
  simp only [b, so3_add_coord, Milnor3.toEuclidean_lie_zero, Milnor3.toEuclidean_lie_one,
    Milnor3.toEuclidean_lie_two, Milnor3.toEuclidean_orthonormalBasis]
    at e0 e1 e2 f0 f1 f2 g0 g1 g2
  norm_num at e0 e1 e2 f0 f1 f2 g0 g1 g2
  let v : Milnor3 1 1 1 := Milnor3.ofEuclidean (WithLp.toLp 2
    ![(D (b 1)).toEuclidean 2, (D (b 2)).toEuclidean 0, (D (b 0)).toEuclidean 1])
  refine ⟨v, fun x ↦ LinearMap.congr_fun (show D.toLinearMap =
      LieAlgebra.ad ℝ (Milnor3 1 1 1) v from b.toBasis.ext fun j ↦ by
    simpa [LieAlgebra.ad_apply] using Milnor3.ext fun i ↦ by
      fin_cases j <;> fin_cases i <;> simp [v, b] <;> linarith) x⟩

/-- **Remark 5.5** (`main.tex:1530-1536`): `LieAlgebra.Milnor3 1 1 1` (`so(3)`) with its
Sasakian metric structure admits no principal derivation (`α ∘ D = α`). -/
theorem so3_no_principal_deriv :
    ¬ ∃ D : LieDerivation ℝ (Milnor3 1 1 1) (Milnor3 1 1 1),
      so3Alpha.comp D.toLinearMap = so3Alpha := by
  rintro ⟨D, hD⟩; obtain ⟨v, hv⟩ := so3_derivation_eq_ad D
  have h1 := LinearMap.congr_fun hD (Milnor3.orthonormalBasis 1 1 1 2)
  change so3Alpha (D _) = so3Alpha _ at h1
  rw [hv, so3Alpha_apply, so3Alpha_apply, Milnor3.toEuclidean_lie_two,
    Milnor3.toEuclidean_orthonormalBasis] at h1; norm_num at h1
end Remark55SO3

end Papers.arxiv_2408_11236
