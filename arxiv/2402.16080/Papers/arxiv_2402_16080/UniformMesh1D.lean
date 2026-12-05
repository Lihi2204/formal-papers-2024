module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jipei Chen, Victor M. Calo, Quanling Deng,
   "Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems", arXiv:2402.16080,
   https://arxiv.org/abs/2402.16080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Uniform Mesh, `P₁` Hat Basis Functions, and Matrix Constructions

Formalization of the Section 4 1D uniform `P₁` finite element setup:
hat basis functions (`hatBasis1D`, `hatBasisDeriv1D`), stiffness matrix `K`, mass matrix `M`,
2-point Gauss–Legendre and Gauss–Lobatto quadrature mass matrices `M_G = M` and `M_L = h I`,
pentadiagonal interface gradient-jump penalty
matrices `S` and `S_g` (`\eqref{eq:kms1d}`), and interior row-sum lumping invariance
(`Remark 3.1`) for `arXiv:2402.16080v1`.

## Main declarations

* `Papers.arxiv_2402_16080.uniformMeshSize`, `Papers.arxiv_2402_16080.hatBasis1D`,
  `Papers.arxiv_2402_16080.hatBasisDeriv1D`, `Papers.arxiv_2402_16080.hatBasis1D_node`,
  `Papers.arxiv_2402_16080.hatBasis1D_on_elem`:
  uniform `P₁` Lagrange hat basis functions on `[0, 1]` and their elementwise slopes.
* `Papers.arxiv_2402_16080.stiffnessMatrix1D`, `Papers.arxiv_2402_16080.massMatrix1D`,
  `Papers.arxiv_2402_16080.quadratureMassMatrix1D`,
  `Papers.arxiv_2402_16080.gaussLegendreMassMatrix1D`,
  `Papers.arxiv_2402_16080.gaussLobattoMassMatrix1D`,
  `Papers.arxiv_2402_16080.gaussLegendreMassMatrix1D_eq_massMatrix1D`,
  `Papers.arxiv_2402_16080.gaussLobattoMassMatrix1D_eq_diagonal`:
  1D stiffness and mass matrices, `M_G = M`, and `M_L = h I`.
* `Papers.arxiv_2402_16080.jumpPenaltyMatrix1D`,
  `Papers.arxiv_2402_16080.scaledJumpPenaltyMatrix1D`,
  `Papers.arxiv_2402_16080.jumpPenaltyMatrix1D_apply`,
  `Papers.arxiv_2402_16080.jumpPenaltyMatrix1D_eq_interface_sum`,
  `Papers.arxiv_2402_16080.scaledJumpPenaltyMatrix1D_interior_rowSum_zero`:
  pentadiagonal jump-penalty matrices (`\eqref{eq:kms1d}`) and interior mass-lumping invariance
  (`Remark 3.1`).

## Source correspondence

* `gsFEM.tex` (`arXiv:2402.16080v1`):
  * `\label{sec:ana}` (`\eqref{eq:kms1d}`): `hatBasis1D`, `hatBasisDeriv1D`, `stiffnessMatrix1D`,
    `massMatrix1D`, `gaussLegendreMassMatrix1D`, `gaussLobattoMassMatrix1D`,
    `jumpPenaltyMatrix1D`, `scaledJumpPenaltyMatrix1D`, `stiffnessMatrix1D_eq_basis_sum`,
    `gaussLegendreMassMatrix1D_eq_massMatrix1D`, `gaussLobattoMassMatrix1D_eq_diagonal`,
    `jumpPenaltyMatrix1D_eq_interface_sum`, `jumpPenaltyMatrix1D_apply`.
  * `Remark 3.1`: `scaledJumpPenaltyMatrix1D_interior_rowSum_zero`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped Matrix Polynomial

namespace Papers.arxiv_2402_16080

/-! ### 1. 1D Uniform Mesh and `P₁` Hat Basis Functions -/

section UniformMesh

private lemma sum_fin_two_elem_support {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1))
    (f : Fin N → ℝ) (hsupp : ∀ r : Fin N, r.1 ≠ k.1 → r.1 ≠ k.1 + 1 → f r = 0) :
    ∑ r : Fin N, f r = f ⟨k.1, by omega⟩ + f ⟨k.1 + 1, by omega⟩ := by
  let r0 : Fin N := ⟨k.1, by omega⟩
  let r1 : Fin N := ⟨k.1 + 1, by omega⟩
  have hne : r0 ≠ r1 := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [r0, r1] at hv
    omega
  have hsplit : ∀ r : Fin N, f r =
      (if r = r0 then f r0 else 0) + (if r = r1 then f r1 else 0) := by
    intro r
    by_cases h0 : r = r0
    · subst h0; simp [hne]
    · by_cases h1 : r = r1
      · subst h1; simp [h0]
      · have hv0 : r.1 ≠ k.1 := fun h ↦ h0 (Fin.ext h)
        have hv1 : r.1 ≠ k.1 + 1 := fun h ↦ h1 (Fin.ext h)
        simp [h0, h1, hsupp r hv0 hv1]
  rw [Finset.sum_congr rfl fun r _ ↦ hsplit r, Finset.sum_add_distrib]
  simp [r0, r1]

/-- Uniform mesh size `h = 1 / N` on `(0, 1)`. -/
noncomputable def uniformMeshSize (N : ℕ) : ℝ :=
  1 / (N : ℝ)

/-- Definitional unfolding of `uniformMeshSize`. -/
theorem uniformMeshSize_def (N : ℕ) : uniformMeshSize N = 1 / (N : ℝ) := by
  rfl

/-- `k`-th interior `P₁` Lagrange hat basis function `φ_{k+1}` on a uniform partition of `[0, 1]`
into `N` elements, centered at `x_{k+1} = (k + 1) / N` (`k : Fin (N - 1)`). -/
noncomputable def hatBasis1D (N : ℕ) (k : Fin (N - 1)) (x : ℝ) : ℝ :=
  max 0 (1 - |x - ((k.1 + 1 : ℝ) / (N : ℝ))| * (N : ℝ))

/-- Definitional unfolding of `hatBasis1D`. -/
theorem hatBasis1D_def (N : ℕ) (k : Fin (N - 1)) (x : ℝ) :
    hatBasis1D N k x = max 0 (1 - |x - ((k.1 + 1 : ℝ) / (N : ℝ))| * (N : ℝ)) := by
  rfl

/-- Nodal Kronecker delta property `φ_{k+1}(r / N) = δ_{k+1, r}` at every mesh node `r / N`. -/
theorem hatBasis1D_node {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) (r : ℕ) :
    hatBasis1D N k ((r : ℝ) / (N : ℝ)) = if r = k.1 + 1 then 1 else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hatBasis1D_def]
  by_cases hr : r = k.1 + 1
  · subst hr
    simp
  · simp only [hr, ite_false, max_eq_left_iff, sub_nonpos]
    have hdiff : |(r : ℝ) / (N : ℝ) - ((k.1 + 1 : ℝ) / (N : ℝ))| * (N : ℝ) =
        |(r : ℝ) - ((k.1 + 1 : ℕ) : ℝ)| := by
      have hsub : (r : ℝ) / (N : ℝ) - ((k.1 + 1 : ℝ) / (N : ℝ)) =
          ((r : ℝ) - ((k.1 + 1 : ℕ) : ℝ)) / (N : ℝ) := by push_cast; ring
      rw [hsub, abs_div, abs_of_pos hN_pos, div_mul_cancel₀ _ hN_pos.ne']
    rw [hdiff]
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have h1 : ((r : ℝ) - ((k.1 + 1 : ℕ) : ℝ)) ≤ -1 := by
        have : r + 1 ≤ k.1 + 1 := hlt
        have : (r : ℝ) + 1 ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h1 : (1 : ℝ) ≤ (r : ℝ) - ((k.1 + 1 : ℕ) : ℝ) := by
        have : (k.1 + 1) + 1 ≤ r := hgt
        have : ((k.1 + 1 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- Constant derivative of `hatBasis1D N k` on element `r` (`[r / N, (r + 1) / N]`):
`+N` on `[k / N, (k + 1) / N]`, `-N` on `[(k + 1) / N, (k + 2) / N]`, and `0` elsewhere. -/
noncomputable def hatBasisDeriv1D (N : ℕ) (k : Fin (N - 1)) (r : Fin N) : ℝ :=
  if r.1 = k.1 then (N : ℝ) else if r.1 = k.1 + 1 then -(N : ℝ) else 0

/-- Definitional unfolding of `hatBasisDeriv1D`. -/
theorem hatBasisDeriv1D_def (N : ℕ) (k : Fin (N - 1)) (r : Fin N) :
    hatBasisDeriv1D N k r =
      if r.1 = k.1 then (N : ℝ) else if r.1 = k.1 + 1 then -(N : ℝ) else 0 := by
  rfl

/-- Affine formula for `hatBasis1D N k` on element `r`: for `ξ ∈ [0, 1]`,
`φ_{k+1}((r + ξ) / N) = (1 - ξ) φ_{k+1}(r / N) + ξ φ_{k+1}((r + 1) / N)`. -/
theorem hatBasis1D_on_elem {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) (r : Fin N)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ)) =
      if r.1 = k.1 then ξ else if r.1 = k.1 + 1 then 1 - ξ else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hatBasis1D_def]
  have hdiff : |((r.1 : ℝ) + ξ) / (N : ℝ) - ((k.1 + 1 : ℝ) / (N : ℝ))| * (N : ℝ) =
      |(r.1 : ℝ) - (k.1 : ℝ) - 1 + ξ| := by
    have hsub : ((r.1 : ℝ) + ξ) / (N : ℝ) - ((k.1 + 1 : ℝ) / (N : ℝ)) =
        ((r.1 : ℝ) - (k.1 : ℝ) - 1 + ξ) / (N : ℝ) := by ring
    rw [hsub, abs_div, abs_of_pos hN_pos, div_mul_cancel₀ _ hN_pos.ne']
  rw [hdiff]
  by_cases hr0 : r.1 = k.1
  · simp only [hr0, ite_true]
    have habs : |(k.1 : ℝ) - (k.1 : ℝ) - 1 + ξ| = 1 - ξ := by
      have : (k.1 : ℝ) - (k.1 : ℝ) - 1 + ξ = -(1 - ξ) := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith)]
    rw [habs, max_eq_right (by linarith)]
    ring
  · simp only [hr0, ite_false]
    by_cases hr1 : r.1 = k.1 + 1
    · simp only [hr1, ite_true, Nat.cast_add, Nat.cast_one]
      have habs : |(k.1 : ℝ) + 1 - (k.1 : ℝ) - 1 + ξ| = ξ := by
        have : (k.1 : ℝ) + 1 - (k.1 : ℝ) - 1 + ξ = ξ := by ring
        rw [this, abs_of_nonneg hξ0]
      rw [habs, max_eq_right (by linarith)]
    · simp only [hr1, ite_false, max_eq_left_iff, sub_nonpos]
      rcases lt_or_gt_of_ne hr0 with hlt | hgt
      · have hle : (r.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hge : (k.1 : ℝ) + 2 ≤ (r.1 : ℝ) := by
          have : k.1 + 2 ≤ r.1 := by omega
          exact_mod_cast this
        rw [abs_of_nonneg (by linarith)]
        linarith

end UniformMesh

/-! ### 2. Stiffness, Mass, Quadrature, and Jump-Penalty Matrices (`\eqref{eq:kms1d}`) -/

section Matrices

/-- Standard 1D uniform `P₁` stiffness matrix `K = (1 / h) T_{N-1}` (`\eqref{eq:kms1d}`). -/
noncomputable def stiffnessMatrix1D (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (N : ℝ) • Matrix.poissonTridiag (N - 1)

/-- Definitional unfolding of `stiffnessMatrix1D`. -/
theorem stiffnessMatrix1D_def (N : ℕ) :
    stiffnessMatrix1D N = (N : ℝ) • Matrix.poissonTridiag (N - 1) := by
  rfl

/-- `stiffnessMatrix1D N` agrees with `Matrix.poissonP1Stiffness (N - 1)` for `2 ≤ N`. -/
theorem stiffnessMatrix1D_eq_poissonP1Stiffness {N : ℕ} (hN : 2 ≤ N) :
    stiffnessMatrix1D N = Matrix.poissonP1Stiffness (N - 1) := by
  rw [stiffnessMatrix1D_def, Matrix.poissonP1Stiffness_def]
  congr 1
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    have : N - 1 + 1 = N := by omega
    exact_mod_cast this
  rw [hcast]

/-- Exact assembly of `stiffnessMatrix1D N` from elementwise `P₁` basis derivatives:
`K_{kl} = ∑_{r=0}^{N-1} h · φ_l'|_r · φ_k'|_r`. -/
theorem stiffnessMatrix1D_eq_basis_sum {N : ℕ} (hN : 2 ≤ N) (k l : Fin (N - 1)) :
    stiffnessMatrix1D N k l =
      ∑ r : Fin N, uniformMeshSize N * hatBasisDeriv1D N l r * hatBasisDeriv1D N k r := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sum_fin_two_elem_support hN k]
  · simp only [stiffnessMatrix1D_def, Matrix.smul_apply, smul_eq_mul, Matrix.poissonTridiag_apply,
      uniformMeshSize_def, hatBasisDeriv1D_def, ite_true, show k.1 + 1 ≠ k.1 by omega, ite_false]
    by_cases hkl : k.1 = l.1
    · simp [hkl, hN_pos.ne']; ring
    · by_cases hkl1 : k.1 + 1 = l.1
      · simp [hkl, hkl1, show k.1 ≠ l.1 + 1 by omega, hN_pos.ne']
      · by_cases hlk1 : l.1 + 1 = k.1
        · simp [hkl, hkl1, hlk1, hN_pos.ne']
        · simp [hkl, hkl1, hlk1, show k.1 ≠ l.1 + 1 by omega]
  · intro r hv0 hv1
    simp [hatBasisDeriv1D_def, hv0, hv1]

/-- Standard 1D uniform `P₁` mass matrix `M = (h / 6) G_{N-1}` (`\eqref{eq:kms1d}`). -/
noncomputable def massMatrix1D (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (1 / (6 * (N : ℝ))) • Matrix.massTridiag (N - 1)

/-- Definitional unfolding of `massMatrix1D`. -/
theorem massMatrix1D_def (N : ℕ) :
    massMatrix1D N = (1 / (6 * (N : ℝ))) • Matrix.massTridiag (N - 1) := by
  rfl

/-- `massMatrix1D N` agrees with `Matrix.poissonP1Mass (N - 1)` for `2 ≤ N`. -/
theorem massMatrix1D_eq_poissonP1Mass {N : ℕ} (hN : 2 ≤ N) :
    massMatrix1D N = Matrix.poissonP1Mass (N - 1) := by
  rw [massMatrix1D_def, Matrix.poissonP1Mass_def]
  congr 1
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    have : N - 1 + 1 = N := by omega
    exact_mod_cast this
  rw [hcast]

/-- Algebraic identity `M = h (I - (1 / 6) T_{N-1})` connecting the Galerkin mass matrix to the
1D Poisson tridiagonal matrix. -/
theorem massMatrix1D_eq_sub_poissonTridiag {N : ℕ} (hN : 2 ≤ N) :
    massMatrix1D N =
      uniformMeshSize N • (1 - (1 / 6 : ℝ) • Matrix.poissonTridiag (N - 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  ext k l
  simp only [massMatrix1D_def, uniformMeshSize_def, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.massTridiag_apply, Matrix.poissonTridiag_apply, smul_eq_mul]
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true]
    field_simp [hN_pos.ne']; ring
  · have hval : k.1 ≠ l.1 := fun h ↦ hkl (Fin.ext h)
    simp only [hkl, hval, ite_false]
    by_cases hadj : k.1 + 1 = l.1 ∨ l.1 + 1 = k.1
    · simp only [hadj, ite_true]
      field_simp [hN_pos.ne']; ring
    · simp [hadj]

/-- Exact elementwise `L²` mass integral matching `massMatrix1D`. -/
theorem unit_interval_hatBasis_integral {N : ℕ} (hN : 2 ≤ N) (k l : Fin (N - 1)) :
    (∑ r : Fin N, uniformMeshSize N *
      ∫ ξ in (0 : ℝ)..1,
        hatBasis1D N l (((r.1 : ℝ) + ξ) / (N : ℝ)) *
          hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ))) =
      massMatrix1D N k l := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_xx : (∫ ξ in (0 : ℝ)..1, ξ * ξ) = 1 / 3 := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 3 * (1 / 3 : ℝ)) (x * x) x := by
      intro x _
      exact ((hasDerivAt_pow 3 x).mul_const (1 / 3 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have hint_x1x : (∫ ξ in (0 : ℝ)..1, ξ * (1 - ξ)) = 1 / 6 := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 / 2 : ℝ) - t ^ 3 * (1 / 3 : ℝ)) (x * (1 - x)) x := by
      intro x _
      exact (((hasDerivAt_pow 2 x).mul_const (1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 3 x).mul_const (1 / 3 : ℝ))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have hint_1x1x : (∫ ξ in (0 : ℝ)..1, (1 - ξ) * (1 - ξ)) = 1 / 3 := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 2 + t ^ 3 * (1 / 3 : ℝ)) ((1 - x) * (1 - x)) x := by
      intro x _
      exact (((hasDerivAt_id x).sub (hasDerivAt_pow 2 x)).add
        ((hasDerivAt_pow 3 x).mul_const (1 / 3 : ℝ))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have hcell : ∀ r : Fin N,
      (∫ ξ in (0 : ℝ)..1,
        hatBasis1D N l (((r.1 : ℝ) + ξ) / (N : ℝ)) *
          hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ))) =
      ∫ ξ in (0 : ℝ)..1,
        (if r.1 = l.1 then ξ else if r.1 = l.1 + 1 then 1 - ξ else 0) *
          (if r.1 = k.1 then ξ else if r.1 = k.1 + 1 then 1 - ξ else 0) := by
    intro r
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hξ
    rw [hatBasis1D_on_elem hN l r hξ.1 hξ.2, hatBasis1D_on_elem hN k r hξ.1 hξ.2]
  simp_rw [hcell]
  rw [sum_fin_two_elem_support hN k]
  · simp only [massMatrix1D_def, Matrix.smul_apply, Matrix.massTridiag_apply, uniformMeshSize_def,
      smul_eq_mul, ite_true, show k.1 + 1 ≠ k.1 by omega, ite_false]
    by_cases hkl : k.1 = l.1
    · simp only [hkl, ite_true, show l.1 ≠ l.1 + 1 by omega, show l.1 + 1 ≠ l.1 by omega,
        ite_false, hint_xx, hint_1x1x]
      field_simp [hN_pos.ne']; ring
    · by_cases hkl1 : k.1 + 1 = l.1
      · simp only [hkl, hkl1, ite_true, show k.1 ≠ l.1 + 1 by omega, ite_false, hint_x1x]
        field_simp [hN_pos.ne']
        simp [intervalIntegral.integral_zero]
      · by_cases hlk1 : l.1 + 1 = k.1
        · have hint' : (∫ ξ in (0 : ℝ)..1, (1 - ξ) * ξ) = 1 / 6 := by
            simpa [mul_comm] using hint_x1x
          simp only [hkl, hkl1, hlk1, ite_true, Nat.succ_ne_self, or_true, ite_false, hint']
          field_simp [hN_pos.ne']
          simp [intervalIntegral.integral_zero]
        · simp [hkl, hkl1, hlk1, show k.1 ≠ l.1 + 1 by omega]
  · intro r hv0 hv1
    simp [hv0, hv1]

/-- Mass matrix integrated on each element `[r / N, (r + 1) / N]` via a unit quadrature rule `Q`
on `[0, 1]`. -/
noncomputable def quadratureMassMatrix1D {q : ℕ} (Q : Quadrature.UnitRule q) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun k l ↦
    ∑ r : Fin N, uniformMeshSize N *
      Q.eval fun ξ ↦
        hatBasis1D N l (((r.1 : ℝ) + ξ) / (N : ℝ)) *
          hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ))

/-- Definitional unfolding of `quadratureMassMatrix1D`. -/
theorem quadratureMassMatrix1D_def {q : ℕ} (Q : Quadrature.UnitRule q) (N : ℕ) :
    quadratureMassMatrix1D Q N =
      Matrix.of fun k l ↦
        ∑ r : Fin N, uniformMeshSize N *
          Q.eval fun ξ ↦
            hatBasis1D N l (((r.1 : ℝ) + ξ) / (N : ℝ)) *
              hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ)) := by
  rfl

/-- 2-point Gauss–Legendre mass matrix `M_G`. -/
noncomputable def gaussLegendreMassMatrix1D (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  quadratureMassMatrix1D (Quadrature.gaussLegendreUnitRule 1) N

/-- Definitional unfolding of `gaussLegendreMassMatrix1D`. -/
theorem gaussLegendreMassMatrix1D_def (N : ℕ) :
    gaussLegendreMassMatrix1D N =
      quadratureMassMatrix1D (Quadrature.gaussLegendreUnitRule 1) N := by
  rfl

/-- 2-point Gauss–Lobatto mass matrix `M_L`. -/
noncomputable def gaussLobattoMassMatrix1D (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  quadratureMassMatrix1D (Quadrature.gaussLobattoUnitRule 1) N

/-- Definitional unfolding of `gaussLobattoMassMatrix1D`. -/
theorem gaussLobattoMassMatrix1D_def (N : ℕ) :
    gaussLobattoMassMatrix1D N =
      quadratureMassMatrix1D (Quadrature.gaussLobattoUnitRule 1) N := by
  rfl

/-- For linear elements (`p = 1`), the 2-point Gauss–Legendre mass matrix `M_G` coincides
identically with the exact Galerkin mass matrix `M`. -/
theorem gaussLegendreMassMatrix1D_eq_massMatrix1D {N : ℕ} (hN : 2 ≤ N) :
    gaussLegendreMassMatrix1D N = massMatrix1D N := by
  have hexact := Quadrature.isExactOfDegree_gaussLegendreUnitRule 1
  ext k l
  rw [gaussLegendreMassMatrix1D_def, quadratureMassMatrix1D_def, Matrix.of_apply]
  have hcell : ∀ r : Fin N,
      (Quadrature.gaussLegendreUnitRule 1).eval (fun ξ ↦
        hatBasis1D N l (((r.1 : ℝ) + ξ) / (N : ℝ)) *
          hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ))) =
      ∫ ξ in (0 : ℝ)..1,
        hatBasis1D N l (((r.1 : ℝ) + ξ) / (N : ℝ)) *
          hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ)) := by
    intro r
    let pl : ℝ[X] :=
      if r.1 = l.1 then Polynomial.X
      else if r.1 = l.1 + 1 then 1 - Polynomial.X else 0
    let pk : ℝ[X] :=
      if r.1 = k.1 then Polynomial.X
      else if r.1 = k.1 + 1 then 1 - Polynomial.X else 0
    have hdeg1 : ∀ p : ℝ[X],
        (p = Polynomial.X ∨ p = 1 - Polynomial.X ∨ p = 0) → p.natDegree ≤ 1 := by
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact Polynomial.natDegree_X_le
      · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      · simp
    have hdeg_prod : (pl * pk).natDegree ≤ 2 * 1 + 1 := by
      have h1 : pl.natDegree ≤ 1 := hdeg1 pl (by dsimp [pl]; split_ifs <;> simp)
      have h2 : pk.natDegree ≤ 1 := hdeg1 pk (by dsimp [pk]; split_ifs <;> simp)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hq_eq : (Quadrature.gaussLegendreUnitRule 1).eval (fun ξ ↦
        hatBasis1D N l (((r.1 : ℝ) + ξ) / (N : ℝ)) *
          hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ))) =
        (Quadrature.gaussLegendreUnitRule 1).eval (fun ξ ↦ (pl * pk).eval ξ) := by
      simp only [Quadrature.UnitRule.eval_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem := Quadrature.isInUnitInterval_gaussLegendreUnitRule 1 i
      rw [hatBasis1D_on_elem hN l r hmem.1 hmem.2, hatBasis1D_on_elem hN k r hmem.1 hmem.2]
      dsimp [pl, pk]
      split_ifs <;> simp
    rw [hq_eq, hexact (pl * pk) hdeg_prod]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hξ
    rw [hatBasis1D_on_elem hN l r hξ.1 hξ.2, hatBasis1D_on_elem hN k r hξ.1 hξ.2]
    dsimp [pl, pk]
    split_ifs <;> simp
  simp_rw [hcell]
  exact unit_interval_hatBasis_integral hN k l

/-- **Gauss–Lobatto diagonal mass matrix for linear uniform elements**:
`(M_L)_{kl} = h δ_{kl}`, i.e., `M_L = h I_{N-1}`. -/
theorem gaussLobattoMassMatrix1D_eq_diagonal {N : ℕ} (hN : 2 ≤ N) :
    gaussLobattoMassMatrix1D N =
      uniformMeshSize N • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) := by
  have hsum : (Quadrature.gaussLobattoUnitRule 1).weights 0 +
      (Quadrature.gaussLobattoUnitRule 1).weights 1 = 1 := by
    have hex1 := Quadrature.isExactOfDegree_gaussLobattoUnitRule (le_rfl : 1 ≤ 1)
      (1 : Polynomial ℝ) (by simp)
    simp only [Quadrature.UnitRule.eval_apply, smul_eq_mul, Polynomial.eval_one, mul_one] at hex1
    rw [Fin.sum_univ_two] at hex1
    simpa [Fin.isValue] using hex1
  have hw1 : (Quadrature.gaussLobattoUnitRule 1).weights 1 = 1 / 2 := by
    have hex := Quadrature.isExactOfDegree_gaussLobattoUnitRule (le_rfl : 1 ≤ 1)
      Polynomial.X (by simp)
    simp only [Quadrature.UnitRule.eval_apply, smul_eq_mul,
      Quadrature.gaussLobattoUnitRule_nodes] at hex
    rw [Fin.sum_univ_two] at hex
    simp only [Fin.isValue, Quadrature.gaussLobattoUnitNodes_zero,
      show (1 : Fin 2) = Fin.last 1 from rfl, Quadrature.gaussLobattoUnitNodes_last le_rfl,
      Polynomial.eval_X] at hex
    have hfl : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hfl] at hex
    have hint_x : (∫ x in (0 : ℝ)..1, x) = 1 / 2 := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 / 2 : ℝ)) x x := by
        intro x _
        exact ((hasDerivAt_pow 2 x).mul_const (1 / 2 : ℝ)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
    linarith
  have hw0 : (Quadrature.gaussLobattoUnitRule 1).weights 0 = 1 / 2 := by linarith
  have hw1_last : (Quadrature.gaussLobattoUnitRule 1).weights (Fin.last 1) = 1 / 2 := hw1
  ext k l
  rw [gaussLobattoMassMatrix1D_def, quadratureMassMatrix1D_def, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hcell : ∀ r : Fin N,
      (Quadrature.gaussLobattoUnitRule 1).eval (fun ξ ↦
        hatBasis1D N l (((r.1 : ℝ) + ξ) / (N : ℝ)) *
          hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ))) =
      (1 / 2 : ℝ) * (hatBasis1D N l ((r.1 : ℝ) / (N : ℝ)) *
        hatBasis1D N k ((r.1 : ℝ) / (N : ℝ))) +
      (1 / 2 : ℝ) * (hatBasis1D N l (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)) *
        hatBasis1D N k (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ))) := by
    intro r
    simp only [Quadrature.UnitRule.eval_apply, smul_eq_mul,
      Quadrature.gaussLobattoUnitRule_nodes]
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Quadrature.gaussLobattoUnitNodes_zero,
      show (1 : Fin 2) = Fin.last 1 from rfl, Quadrature.gaussLobattoUnitNodes_last le_rfl,
      hw0, hw1_last, add_zero]
    have h1 : ((r.1 : ℝ) + 1) / (N : ℝ) = (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      push_cast; ring
    rw [h1]
  simp_rw [hcell, hatBasis1D_node hN]
  rw [sum_fin_two_elem_support hN k]
  · simp only [ite_true]
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true, show k.1 ≠ k.1 + 1 by omega, show k.1 + 1 + 1 ≠ k.1 + 1 by omega,
        ite_false]
      ring
    · have hval0 : k.1 ≠ l.1 := Fin.val_ne_of_ne hkl
      simp [hkl, hval0]
  · intro r hv0 hv1
    simp [hv0, hv1]

/-- 1D uniform `P₁` interface gradient-jump penalty matrix `S = (1 / h) T_{N-1}²`
(`\eqref{eq:kms1d}`). -/
noncomputable def jumpPenaltyMatrix1D (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (N : ℝ) • (Matrix.poissonTridiag (N - 1) ^ 2)

/-- Definitional unfolding of `jumpPenaltyMatrix1D`. -/
theorem jumpPenaltyMatrix1D_def (N : ℕ) :
    jumpPenaltyMatrix1D N = (N : ℝ) • (Matrix.poissonTridiag (N - 1) ^ 2) := by
  rfl

/-- Cubic-scaled 1D uniform `P₁` interface gradient-jump penalty matrix `S_g = h T_{N-1}²`
(`\eqref{eq:bilinearOfGeneSoftFEM}`). -/
noncomputable def scaledJumpPenaltyMatrix1D (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  uniformMeshSize N • (Matrix.poissonTridiag (N - 1) ^ 2)

/-- Definitional unfolding of `scaledJumpPenaltyMatrix1D`. -/
theorem scaledJumpPenaltyMatrix1D_def (N : ℕ) :
    scaledJumpPenaltyMatrix1D N = uniformMeshSize N • (Matrix.poissonTridiag (N - 1) ^ 2) := by
  rfl

/-- `S_g = h² S` on a uniform 1D mesh. -/
theorem scaledJumpPenaltyMatrix1D_eq_sq_smul {N : ℕ} (hN : 2 ≤ N) :
    scaledJumpPenaltyMatrix1D N = (uniformMeshSize N ^ 2) • jumpPenaltyMatrix1D N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  ext k l
  simp only [scaledJumpPenaltyMatrix1D_def, jumpPenaltyMatrix1D_def, uniformMeshSize_def,
    Matrix.smul_apply, smul_eq_mul]
  field_simp [hN_pos.ne']

/-- Explicit pentadiagonal entry formula for `S` matching `\eqref{eq:kms1d}`:
`4/h` when `N = 2` (`1 × 1` system), `5/h` at boundary corners `(0, 0)` and `(m-1, m-1)` for
`N ≥ 3`, `6/h` on interior diagonal, `-4/h` on sub/super-diagonal, `1/h` on second
sub/super-diagonal, and `0` elsewhere. -/
theorem jumpPenaltyMatrix1D_apply (N : ℕ) (k l : Fin (N - 1)) :
    jumpPenaltyMatrix1D N k l =
      (N : ℝ) *
        (if k.1 = l.1 then
          if k.1 = 0 ∧ k.1 + 1 = N - 1 then 4
          else if k.1 = 0 ∨ k.1 + 1 = N - 1 then 5
          else 6
        else if k.1 + 1 = l.1 ∨ l.1 + 1 = k.1 then -4
        else if k.1 + 2 = l.1 ∨ l.1 + 2 = k.1 then 1
        else 0) := by
  simp only [jumpPenaltyMatrix1D_def, Matrix.smul_apply, sq, Matrix.mul_apply, smul_eq_mul]
  congr 1
  let T : ℕ → ℕ → ℝ := fun i j ↦
    if i = j then 2 else if i + 1 = j ∨ j + 1 = i then -1 else 0
  have hT_eq : ∀ i j : Fin (N - 1), Matrix.poissonTridiag (N - 1) i j = T i.1 j.1 := fun i j ↦ by
    simp [Matrix.poissonTridiag_apply, T]
  have hrow : ∀ r : ℕ, T k.1 r * T r l.1 =
      (if r = k.1 then 2 * T k.1 l.1 else 0) +
      (if r = k.1 + 1 then -T (k.1 + 1) l.1 else 0) +
      (if 0 < k.1 ∧ r = k.1 - 1 then -T (k.1 - 1) l.1 else 0) := by
    intro r
    by_cases h0 : r = k.1
    · rw [h0]
      have hTkk : T k.1 k.1 = 2 := by simp [T]
      simp [hTkk, show ¬ (0 < k.1 ∧ k.1 = k.1 - 1) by omega]
    · by_cases h1 : r = k.1 + 1
      · rw [h1]
        have hTkp : T k.1 (k.1 + 1) = -1 := by simp [T]
        simp [hTkp, show ¬ (0 < k.1 ∧ k.1 + 1 = k.1 - 1) by omega]
      · by_cases h2 : 0 < k.1 ∧ r = k.1 - 1
        · rcases h2 with ⟨hk0, hr⟩
          rw [hr]
          have hTkm : T k.1 (k.1 - 1) = -1 := by
            simp [T, show k.1 ≠ k.1 - 1 by omega, show k.1 - 1 + 1 = k.1 by omega]
          simp [hTkm, show k.1 - 1 ≠ k.1 by omega, show k.1 - 1 ≠ k.1 + 1 by omega, hk0]
        · have hTkr : T k.1 r = 0 := by
            dsimp only [T]
            split_ifs <;> first | omega | rfl
          simp [hTkr, h0, h1, h2]
  simp_rw [hT_eq, Fin.sum_univ_eq_sum_range (fun r ↦ T k.1 r * T r l.1), hrow]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs0 : (∑ r ∈ Finset.range (N - 1), if r = k.1 then 2 * T k.1 l.1 else 0) =
      2 * T k.1 l.1 := by
    simp [Finset.sum_ite_eq', k.2]
  have hs1 : (∑ r ∈ Finset.range (N - 1), if r = k.1 + 1 then -T (k.1 + 1) l.1 else 0) =
      if k.1 + 1 < N - 1 then -T (k.1 + 1) l.1 else 0 := by
    simp [Finset.sum_ite_eq']
  have hs2 : (∑ r ∈ Finset.range (N - 1),
        if 0 < k.1 ∧ r = k.1 - 1 then -T (k.1 - 1) l.1 else 0) =
      if 0 < k.1 then -T (k.1 - 1) l.1 else 0 := by
    by_cases hk0 : 0 < k.1
    · simp only [hk0, true_and, ite_true]
      simp [Finset.sum_ite_eq', show k.1 - 1 < N - 1 by have := k.2; omega]
    · simp [hk0]
  rw [hs0, hs1, hs2]
  by_cases hkl : k.1 = l.1
  · rw [hkl]
    have hT0 : T l.1 l.1 = 2 := by simp [T]
    have hTp : T (l.1 + 1) l.1 = -1 := by simp [T]
    have hTm : 0 < l.1 → T (l.1 - 1) l.1 = -1 := fun hl0 ↦ by
      dsimp only [T]; split_ifs <;> first | omega | rfl
    simp only [ite_true, hT0, hTp]
    by_cases hl0 : l.1 = 0 <;> by_cases hl1 : l.1 + 1 = N - 1
    · have hlt : ¬ (l.1 + 1 < N - 1) := by omega
      have hpos : ¬ (0 < l.1) := by omega
      rw [hl0] at hl1 hlt hpos
      simp [hl0, hl1]; norm_num
    · have hlt : l.1 + 1 < N - 1 := by have := l.2; omega
      have hpos : ¬ (0 < l.1) := by omega
      rw [hl0] at hl1 hlt hpos
      simp [hl0, hl1, hlt]; norm_num
    · have hlt : ¬ (l.1 + 1 < N - 1) := by omega
      have hpos : 0 < l.1 := by omega
      simp [hl0, hl1, hpos, hTm hpos]; norm_num
    · have hlt : l.1 + 1 < N - 1 := by have := l.2; omega
      have hpos : 0 < l.1 := by omega
      simp [hl0, hl1, hlt, hpos, hTm hpos]; norm_num
  · have hnot0 : ¬ (k.1 = l.1) := hkl
    simp only [hnot0, ite_false]
    by_cases hkl1 : k.1 + 1 = l.1
    · have hT0 : T k.1 l.1 = -1 := by dsimp only [T]; split_ifs <;> first | omega | rfl
      have hTp : T (k.1 + 1) l.1 = 2 := by rw [hkl1]; simp [T]
      have hTm : 0 < k.1 → T (k.1 - 1) l.1 = 0 := fun hk0 ↦ by
        dsimp only [T]; split_ifs <;> first | omega | rfl
      have hk1_lt : k.1 + 1 < N - 1 := by rw [hkl1]; exact l.2
      rw [hT0, hTp]
      simp only [ite_true, hkl1, true_or]
      by_cases hk0 : 0 < k.1 <;> simp [hk0, hTm] <;> norm_num
    · by_cases hlk1 : l.1 + 1 = k.1
      · have hT0 : T k.1 l.1 = -1 := by dsimp only [T]; split_ifs <;> first | omega | rfl
        have hTp : T (k.1 + 1) l.1 = 0 := by dsimp only [T]; split_ifs <;> first | omega | rfl
        have hk0 : 0 < k.1 := by omega
        have hTm : T (k.1 - 1) l.1 = 2 := by dsimp only [T]; split_ifs <;> first | omega | rfl
        simp only [hT0, hTp, hk0, hTm, ite_true, hlk1, or_true]
        by_cases hk1 : k.1 + 1 < N - 1 <;> simp [hk1] <;> norm_num
      · have hnot1 : ¬ (k.1 + 1 = l.1 ∨ l.1 + 1 = k.1) := by omega
        simp only [hnot1, ite_false]
        by_cases hkl2 : k.1 + 2 = l.1
        · have hT0 : T k.1 l.1 = 0 := by
            dsimp only [T]; split_ifs; first | omega | rfl
          have hTp : T (k.1 + 1) l.1 = -1 := by
            dsimp only [T]; split_ifs; all_goals first | omega | rfl
          have hTm : 0 < k.1 → T (k.1 - 1) l.1 = 0 := fun hk0 ↦ by
            dsimp only [T]; split_ifs <;> first | omega | rfl
          have hk1_lt : k.1 + 1 < N - 1 := by have := l.2; omega
          simp only [hT0, hTp, hk1_lt, ite_true, hkl2, true_or]
          by_cases hk0 : 0 < k.1 <;> simp [hk0, hTm]
        · by_cases hlk2 : l.1 + 2 = k.1
          · have hT0 : T k.1 l.1 = 0 := by
              dsimp only [T]; split_ifs; first | omega | rfl
            have hTp : T (k.1 + 1) l.1 = 0 := by
              dsimp only [T]; split_ifs; all_goals first | omega | rfl
            have hk0 : 0 < k.1 := by omega
            have hTm : T (k.1 - 1) l.1 = -1 := by dsimp only [T]; split_ifs <;> first | omega | rfl
            simp only [hT0, hTp, hk0, hTm, ite_true, hlk2, or_true]
            by_cases hk1 : k.1 + 1 < N - 1 <;> simp [hk1]
          · have hT0 : T k.1 l.1 = 0 := by
              dsimp only [T]; split_ifs; first | omega | rfl
            have hTp : T (k.1 + 1) l.1 = 0 := by
              dsimp only [T]; split_ifs; all_goals first | omega | rfl
            have hTm : 0 < k.1 → T (k.1 - 1) l.1 = 0 := fun hk0 ↦ by
              dsimp only [T]; split_ifs <;> first | omega | rfl
            have hnot2 : ¬ (k.1 + 2 = l.1 ∨ l.1 + 2 = k.1) := by omega
            simp only [hT0, hTp, hnot2, ite_false]
            by_cases hk1 : k.1 + 1 < N - 1 <;> by_cases hk0 : 0 < k.1 <;>
              simp [hk1, hk0, hTm]

/-- Exact assembly of `jumpPenaltyMatrix1D N` from interior interface normal-derivative jumps
`S_{kl} = ∑_{r=1}^{N-1} h ⟦φ_l'⟧_{r h} ⟦φ_k'⟧_{r h}` (`\eqref{eq:bfs}`, `\eqref{eq:kms1d}`). -/
theorem jumpPenaltyMatrix1D_eq_interface_sum {N : ℕ} (hN : 2 ≤ N) (k l : Fin (N - 1)) :
    jumpPenaltyMatrix1D N k l =
      uniformMeshSize N * ∑ r : Fin (N - 1),
        (hatBasisDeriv1D N l ⟨r.1, by omega⟩ - hatBasisDeriv1D N l ⟨r.1 + 1, by omega⟩) *
          (hatBasisDeriv1D N k ⟨r.1, by omega⟩ - hatBasisDeriv1D N k ⟨r.1 + 1, by omega⟩) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjump : ∀ (i r : Fin (N - 1)),
      hatBasisDeriv1D N i ⟨r.1, by omega⟩ - hatBasisDeriv1D N i ⟨r.1 + 1, by omega⟩ =
        (N : ℝ) * Matrix.poissonTridiag (N - 1) i r := by
    intro i r
    simp only [hatBasisDeriv1D_def, Matrix.poissonTridiag_apply]
    by_cases hir : i.1 = r.1
    · simp [hir]
      ring
    · by_cases hir1 : i.1 + 1 = r.1
      · simp [hir, hir1, show r.1 ≠ i.1 by omega, show r.1 + 1 ≠ i.1 by omega]
      · by_cases hri1 : r.1 + 1 = i.1
        · simp [hir, hir1, hri1, show r.1 ≠ i.1 by omega, show r.1 ≠ i.1 + 1 by omega]
        · simp [hir, hir1, hri1, show r.1 ≠ i.1 by omega, show r.1 ≠ i.1 + 1 by omega]
  simp_rw [hjump]
  simp only [jumpPenaltyMatrix1D_def, uniformMeshSize_def, Matrix.smul_apply, sq,
    Matrix.mul_apply, smul_eq_mul]
  have hsymm : ∀ r : Fin (N - 1),
      Matrix.poissonTridiag (N - 1) l r = Matrix.poissonTridiag (N - 1) r l := fun r ↦ by
    simpa [Matrix.IsSymm] using congrFun (congrFun (Matrix.isSymm_poissonTridiag (N - 1)) r) l
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hsymm r]
  field_simp [hN_pos.ne']

/-- **Interior row-sum lumping invariance (`Remark 3.1`)**: on every interior row `k` away from
the two boundary layers (`2 ≤ k.1` and `k.1 + 3 ≤ N - 1`), the entries of `S_g` sum to zero, so
mass lumping leaves interior rows of `M_{gs} = M + η_M S_g` unchanged. -/
theorem scaledJumpPenaltyMatrix1D_interior_rowSum_zero (N : ℕ)
    {k : Fin (N - 1)} (hk0 : 2 ≤ k.1) (hk1 : k.1 + 3 ≤ N - 1) :
    ∑ l : Fin (N - 1), scaledJumpPenaltyMatrix1D N k l = 0 := by
  have hT_row : ∀ r : Fin (N - 1), 1 ≤ r.1 → r.1 + 2 ≤ N - 1 →
      ∑ l : Fin (N - 1), Matrix.poissonTridiag (N - 1) r l = 0 := by
    intro r hr0 hr1
    let rm : Fin (N - 1) := ⟨r.1 - 1, by omega⟩
    let rp : Fin (N - 1) := ⟨r.1 + 1, by omega⟩
    have hsplit : ∀ l : Fin (N - 1), Matrix.poissonTridiag (N - 1) r l =
        (if l = r then (2 : ℝ) else 0) + (if l = rm then -1 else 0) +
          (if l = rp then -1 else 0) := by
      intro l
      simp only [Matrix.poissonTridiag_apply]
      by_cases h0 : l = r
      · subst h0
        simp [show l ≠ rm by exact Fin.ne_of_val_ne (by dsimp [rm]; omega),
          show l ≠ rp by exact Fin.ne_of_val_ne (by dsimp [rp]; omega)]
      · by_cases h1 : l = rp
        · subst h1
          simp [h0, rp, show rp ≠ rm by exact Fin.ne_of_val_ne (by dsimp [rp, rm]; omega)]
        · by_cases h2 : l = rm
          · subst h2
            simp [h0, h1, rm, show r.1 ≠ r.1 - 1 by omega,
              show r.1 + 1 ≠ r.1 - 1 by omega, show r.1 - 1 + 1 = r.1 by omega]
          · have hv0 : r.1 ≠ l.1 := fun h ↦ h0 (Fin.ext h.symm)
            have hv1 : r.1 + 1 ≠ l.1 := fun h ↦ h1 (Fin.ext h.symm)
            have hv2 : l.1 + 1 ≠ r.1 := fun h ↦ h2 (Fin.ext (by dsimp [rm]; omega))
            simp [h0, h1, h2, hv0, hv1, hv2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp; ring
  have hsq_row : ∑ l : Fin (N - 1), (Matrix.poissonTridiag (N - 1) ^ 2) k l = 0 := by
    simp_rw [sq, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← Finset.mul_sum]
    by_cases hcoup : r.1 = k.1 ∨ k.1 + 1 = r.1 ∨ r.1 + 1 = k.1
    · rw [hT_row r (by omega) (by omega), mul_zero]
    · have hkr : Matrix.poissonTridiag (N - 1) k r = 0 := by
        simp only [Matrix.poissonTridiag_apply]
        simp [show k.1 ≠ r.1 by omega, show ¬ (k.1 + 1 = r.1 ∨ r.1 + 1 = k.1) by omega]
      rw [hkr, zero_mul]
  simp only [scaledJumpPenaltyMatrix1D_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    hsq_row, mul_zero]

end Matrices

end Papers.arxiv_2402_16080
