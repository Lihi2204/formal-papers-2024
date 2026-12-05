module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony M. Bloch, Peter E. Crouch, Tudor S.
   Ratiu, "Symmetric Discrete Optimal Control and Deep Learning", arXiv:2404.06556,
   https://arxiv.org/abs/2404.06556v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2404_06556.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Optimal Control on Adjoint Orbits and Double Bracket Flows (Section 3.4)

Formalization of Section 3.4 of Anthony M. Bloch, Peter E. Crouch, and Tudor S. Ratiu,
*Symmetric Discrete Optimal Control and Deep Learning* (`arXiv:2404.06556`,
`OptDeep_2024m2.tex`, L1121–L1248): `SoSpace 3` basis and
Killing-form witness, Theorem `op`, Corollary `opb`, repaired Corollary `opbm` with `M = 1` double
bracket reduction, variational necessity via `TauCeti.dysonSeriesLeft`, and explicit
counterexamples on `SoSpace 3` for Corollary `opbm` (see `## Formalization Notes` in
`Papers/arxiv_2404_06556/README.md`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2404_06556

/-! ### 1. Standard Orthonormal Lie Basis of `SoSpace 3` (`so(3)`) -/

section CompactRealForms

private def so3Mat1 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
private def so3Mat2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
private def so3Mat3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
private lemma isSkew_so3Mat1 : IsSkewMatrix so3Mat1 := by
  rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3Mat1]
private lemma isSkew_so3Mat2 : IsSkewMatrix so3Mat2 := by
  rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3Mat2]
private lemma isSkew_so3Mat3 : IsSkewMatrix so3Mat3 := by
  rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3Mat3]
/-- First standard basis element `e₁ ∈ so(3)`. -/
def so3E1 : SoSpace 3 := SoSpace.mkOfSkew isSkew_so3Mat1
/-- Second standard basis element `e₂ ∈ so(3)`. -/
def so3E2 : SoSpace 3 := SoSpace.mkOfSkew isSkew_so3Mat2
/-- Third standard basis element `e₃ ∈ so(3)`. -/
def so3E3 : SoSpace 3 := SoSpace.mkOfSkew isSkew_so3Mat3
@[simp] theorem so3E1_lie_so3E2 : ⁅so3E1, so3E2⁆ = so3E3 := SoSpace.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so3E1, so3E2, so3E3, so3Mat1, so3Mat2, so3Mat3]
@[simp] theorem so3E2_lie_so3E3 : ⁅so3E2, so3E3⁆ = so3E1 := SoSpace.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so3E1, so3E2, so3E3, so3Mat1, so3Mat2, so3Mat3]
@[simp] theorem so3E3_lie_so3E1 : ⁅so3E3, so3E1⁆ = so3E2 := SoSpace.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so3E1, so3E2, so3E3, so3Mat1, so3Mat2, so3Mat3]
private lemma so3_inner_expand (x y : SoSpace 3) :
    ⟪x, y⟫_ℝ = -(1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, x.toMatrix i j * y.toMatrix j i := by
  simp [SoSpace.inner_eq_soInner, soInner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
theorem so3_inner_e1_e1 : ⟪so3E1, so3E1⟫_ℝ = 1 := by
  rw [so3_inner_expand]; simp [so3E1, so3Mat1, Fin.sum_univ_three]; norm_num
theorem so3_inner_e2_e2 : ⟪so3E2, so3E2⟫_ℝ = 1 := by
  rw [so3_inner_expand]; simp [so3E2, so3Mat2, Fin.sum_univ_three]; norm_num
theorem so3_inner_e3_e3 : ⟪so3E3, so3E3⟫_ℝ = 1 := by
  rw [so3_inner_expand]; simp [so3E3, so3Mat3, Fin.sum_univ_three]; norm_num
theorem so3_inner_e1_e2 : ⟪so3E1, so3E2⟫_ℝ = 0 := by
  rw [so3_inner_expand]; simp [so3E1, so3E2, so3Mat1, so3Mat2, Fin.sum_univ_three]
theorem so3_inner_e2_e3 : ⟪so3E2, so3E3⟫_ℝ = 0 := by
  rw [so3_inner_expand]; simp [so3E2, so3E3, so3Mat2, so3Mat3, Fin.sum_univ_three]
theorem so3_inner_e3_e1 : ⟪so3E3, so3E1⟫_ℝ = 0 := by
  rw [so3_inner_expand]; simp [so3E3, so3E1, so3Mat3, so3Mat1, Fin.sum_univ_three]

private lemma so3_inner_e2_e1 : ⟪so3E2, so3E1⟫_ℝ = 0 := by rw [real_inner_comm, so3_inner_e1_e2]
private lemma so3_inner_e3_e2 : ⟪so3E3, so3E2⟫_ℝ = 0 := by rw [real_inner_comm, so3_inner_e2_e3]
private lemma so3_inner_e1_e3 : ⟪so3E1, so3E3⟫_ℝ = 0 := by rw [real_inner_comm, so3_inner_e3_e1]
private lemma norm_eq_one_of_inner_self {x : SoSpace 3} (h : ⟪x, x⟫_ℝ = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg x]

@[simp] theorem so3_norm_e1 : ‖so3E1‖ = 1 := norm_eq_one_of_inner_self so3_inner_e1_e1
@[simp] theorem so3_norm_e2 : ‖so3E2‖ = 1 := norm_eq_one_of_inner_self so3_inner_e2_e2
@[simp] theorem so3_norm_e3 : ‖so3E3‖ = 1 := norm_eq_one_of_inner_self so3_inner_e3_e3

/-- Coordinate expansion of any element of `SoSpace 3` in `(so3E1, so3E2, so3E3)`. -/
theorem so3_eq_sum_coords (x : SoSpace 3) :
    x = ⟪x, so3E1⟫_ℝ • so3E1 + ⟪x, so3E2⟫_ℝ • so3E2 + ⟪x, so3E3⟫_ℝ • so3E3 := by
  have hsk : x.toMatrixᵀ = -x.toMatrix := (isSkewMatrix_iff _).mp x.isSkew
  have hent (i j : Fin 3) : x.toMatrix j i = -x.toMatrix i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsk i) j
  have hdiag (i : Fin 3) : x.toMatrix i i = 0 := by linarith [hent i i]
  have hc1 : ⟪x, so3E1⟫_ℝ = x.toMatrix 2 1 := by
    rw [so3_inner_expand]; simp [so3E1, so3Mat1, Fin.sum_univ_three]; linarith [hent 2 1]
  have hc2 : ⟪x, so3E2⟫_ℝ = x.toMatrix 0 2 := by
    rw [so3_inner_expand]; simp [so3E2, so3Mat2, Fin.sum_univ_three]; linarith [hent 0 2]
  have hc3 : ⟪x, so3E3⟫_ℝ = x.toMatrix 1 0 := by
    rw [so3_inner_expand]; simp [so3E3, so3Mat3, Fin.sum_univ_three]; linarith [hent 1 0]
  apply SoSpace.ext; ext i j; rw [hc1, hc2, hc3]
  fin_cases i <;> fin_cases j <;>
    simp [so3E1, so3E2, so3E3, so3Mat1, so3Mat2, so3Mat3, hdiag 0, hdiag 1, hdiag 2,
      hent 0 1, hent 0 2, hent 1 2]

private lemma so3_norm_sq_coords (a b c : ℝ) :
    ‖a • so3E1 + b • so3E2 + c • so3E3‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    so3_inner_e1_e1, so3_inner_e2_e2, so3_inner_e3_e3, so3_inner_e1_e2, so3_inner_e2_e3,
    so3_inner_e3_e1, so3_inner_e2_e1, so3_inner_e3_e2, so3_inner_e1_e3]; ring

private lemma so3_lie_coords (x y : SoSpace 3) :
    ⁅x, y⁆ = (⟪x, so3E2⟫_ℝ * ⟪y, so3E3⟫_ℝ - ⟪x, so3E3⟫_ℝ * ⟪y, so3E2⟫_ℝ) • so3E1 +
      (⟪x, so3E3⟫_ℝ * ⟪y, so3E1⟫_ℝ - ⟪x, so3E1⟫_ℝ * ⟪y, so3E3⟫_ℝ) • so3E2 +
      (⟪x, so3E1⟫_ℝ * ⟪y, so3E2⟫_ℝ - ⟪x, so3E2⟫_ℝ * ⟪y, so3E1⟫_ℝ) • so3E3 := by
  have h21 : ⁅so3E2, so3E1⁆ = -so3E3 := by rw [← lie_skew, so3E1_lie_so3E2]
  have h32 : ⁅so3E3, so3E2⁆ = -so3E1 := by rw [← lie_skew, so3E2_lie_so3E3]
  have h13 : ⁅so3E1, so3E3⁆ = -so3E2 := by rw [← lie_skew, so3E3_lie_so3E1]
  conv_lhs => rw [so3_eq_sum_coords x, so3_eq_sum_coords y]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
    so3E1_lie_so3E2, so3E2_lie_so3E3, so3E3_lie_so3E1, h21, h32, h13, smul_neg]; module

/-- Cross-product norm bound `‖⁅x, y⁆‖ ≤ ‖x‖ * ‖y‖` on `SoSpace 3`. -/
theorem so3_norm_lie_le (x y : SoSpace 3) : ‖⁅x, y⁆‖ ≤ ‖x‖ * ‖y‖ := by
  have hsq (z : SoSpace 3) : ‖z‖ ^ 2 = ⟪z, so3E1⟫_ℝ ^ 2 + ⟪z, so3E2⟫_ℝ ^ 2 + ⟪z, so3E3⟫_ℝ ^ 2 := by
    conv_lhs => rw [so3_eq_sum_coords z]; exact so3_norm_sq_coords _ _ _
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg x) (norm_nonneg y))
  rw [so3_lie_coords x y, so3_norm_sq_coords, mul_pow, hsq x, hsq y]
  nlinarith [sq_nonneg (⟪x, so3E1⟫_ℝ * ⟪y, so3E1⟫_ℝ + ⟪x, so3E2⟫_ℝ * ⟪y, so3E2⟫_ℝ +
    ⟪x, so3E3⟫_ℝ * ⟪y, so3E3⟫_ℝ)]

/-- Standard orthonormal basis `(so3E1, so3E2, so3E3)` of `SoSpace 3`. -/
def so3OrthonormalBasis : OrthonormalBasis (Fin 3) ℝ (SoSpace 3) :=
  OrthonormalBasis.mk (v := ![so3E1, so3E2, so3E3])
    (by rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
          simp [-SoSpace.inner_eq_soInner, so3_inner_e1_e2, so3_inner_e2_e3, so3_inner_e3_e1,
            so3_inner_e2_e1, so3_inner_e3_e2, so3_inner_e1_e3])
    (fun x _ ↦ by
      rw [so3_eq_sum_coords x]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

/-- The Killing form on `SoSpace 3` satisfies `killingForm ℝ (SoSpace 3) x x = -2 ‖x‖² < 0` for
every nonzero `x : SoSpace 3`, witnessing that `CompactLieForm` is inhabited on `so(3)`. -/
theorem so3_killingForm_neg_def (x : SoSpace 3) (hx : x ≠ 0) :
    killingForm ℝ (SoSpace 3) x x < 0 := by
  have hinv := (isAdInvariantInner_iff _).mp (isAdInvariantInner_soSpace 3)
  have hterm (v : SoSpace 3) : ⟪v, ⁅x, ⁅x, v⁆⁆⟫_ℝ = -‖⁅x, v⁆‖ ^ 2 := by
    rw [← hinv v x ⁅x, v⁆, ← lie_skew v x, inner_neg_left, real_inner_self_eq_norm_sq]
  have hnx : ‖x‖ ^ 2 = ⟪x, so3E1⟫_ℝ ^ 2 + ⟪x, so3E2⟫_ℝ ^ 2 + ⟪x, so3E3⟫_ℝ ^ 2 := by
    conv_lhs => rw [so3_eq_sum_coords x]; exact so3_norm_sq_coords _ _ _
  have hval : killingForm ℝ (SoSpace 3) x x = -2 * ‖x‖ ^ 2 := by
    rw [killingForm_apply_apply, LinearMap.trace_eq_sum_inner _ so3OrthonormalBasis,
      Fin.sum_univ_three]
    change ⟪so3OrthonormalBasis 0, ⁅x, ⁅x, so3OrthonormalBasis 0⁆⁆⟫_ℝ +
        ⟪so3OrthonormalBasis 1, ⁅x, ⁅x, so3OrthonormalBasis 1⁆⁆⟫_ℝ +
        ⟪so3OrthonormalBasis 2, ⁅x, ⁅x, so3OrthonormalBasis 2⁆⁆⟫_ℝ = -2 * ‖x‖ ^ 2
    simp only [so3OrthonormalBasis, OrthonormalBasis.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hterm, hterm, hterm, so3_lie_coords x so3E1, so3_lie_coords x so3E2, so3_lie_coords x so3E3,
      so3_norm_sq_coords, so3_norm_sq_coords, so3_norm_sq_coords, hnx]
    simp only [so3_inner_e1_e1, so3_inner_e2_e2, so3_inner_e3_e3, so3_inner_e1_e2,
      so3_inner_e2_e3, so3_inner_e3_e1, so3_inner_e2_e1, so3_inner_e3_e2, so3_inner_e1_e3]; ring
  rw [hval]; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]

end CompactRealForms

/-! ### 2. Maximum Principle & Hamiltonian Vector Fields (Theorems `op`, `opb`, `opbm`) -/

private lemma hasFDerivAt_half_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) ((innerSL ℝ (f x)).comp f') x := by
  have hfun : (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) = fun y ↦ (1 / 2 : ℝ) * ⟪f y, f y⟫_ℝ :=
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  rw [hfun]; refine ((hf.inner ℝ hf).const_mul (1 / 2 : ℝ)).congr_fderiv ?_; ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, smul_eq_mul, real_inner_comm (f' w) (f x)]; ring

section HamiltonianSystems

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤]

/-- Reduced multi-trajectory Hamiltonian on `(PiLp 2 (fun _ : Fin M ↦ 𝔤))²`
obtained by substituting the optimal shared control `u* = ∑_b ⁅pᵇ, xᵇ⁆`. -/
def multiAdjointOrbitReducedHam {M : ℕ} (V : 𝔤 → ℝ)
    (xp : PiLp 2 (fun _ : Fin M ↦ 𝔤) × PiLp 2 (fun _ : Fin M ↦ 𝔤)) : ℝ :=
  (1 / 2 : ℝ) * ‖∑ b : Fin M, ⁅xp.2 b, xp.1 b⁆‖ ^ 2 + ∑ a : Fin M, V (xp.1 a)
/-- Definitional unfolding of `multiAdjointOrbitReducedHam`. -/
lemma multiAdjointOrbitReducedHam_def {M : ℕ} (V : 𝔤 → ℝ) :
    multiAdjointOrbitReducedHam (M := M) V =
      fun xp ↦ (1 / 2 : ℝ) * ‖∑ b : Fin M, ⁅xp.2 b, xp.1 b⁆‖ ^ 2 + ∑ a : Fin M, V (xp.1 a) := by
  rfl
/-- Evaluation lemma for `multiAdjointOrbitReducedHam`. -/
@[simp] lemma multiAdjointOrbitReducedHam_apply {M : ℕ} (V : 𝔤 → ℝ)
    (x p : PiLp 2 (fun _ : Fin M ↦ 𝔤)) :
    multiAdjointOrbitReducedHam V (x, p) =
      (1 / 2 : ℝ) * ‖∑ b : Fin M, ⁅p b, x b⁆‖ ^ 2 + ∑ a : Fin M, V (x a) := by rfl

variable [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤]

private lemma inner_lie_self_eq_zero (hinv : IsAdInvariantInner 𝔤) (x u : 𝔤) :
    ⟪x, ⁅x, u⁆⟫_ℝ = 0 := by
  rw [← (isAdInvariantInner_iff 𝔤).mp hinv x x u, lie_self, inner_zero_left]
private lemma norm_sq_lie_eq_neg_inner_double (hinv : IsAdInvariantInner 𝔤) (p x : 𝔤) :
    ‖⁅p, x⁆‖ ^ 2 = -⟪x, ⁅p, ⁅p, x⁆⁆⟫_ℝ := by
  rw [← (isAdInvariantInner_iff 𝔤).mp hinv x p ⁅p, x⁆, ← lie_skew x p, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq]

/-- Reduced optimal Hamiltonian identity (L1186):
`H*(x, p) = (1 / 2) ‖⁅p, x⁆‖² + V(x) = -(1 / 2) ⟪x, ⁅p, ⁅p, x⁆⁆⟫ + V(x)`. -/
theorem adjoint_orbit_reduced_hamiltonian_eq (hinv : IsAdInvariantInner 𝔤) (V : 𝔤 → ℝ) (x p : 𝔤) :
    adjointOrbitReducedHam V (x, p) = (1 / 2 : ℝ) * ‖⁅p, x⁆‖ ^ 2 + V x := by
  rw [adjointOrbitReducedHam_apply, norm_sq_lie_eq_neg_inner_double hinv p x]; ring

/-- Completing the square in the Pontryagin Hamiltonian on adjoint orbits:
`H(x, p, u) = H*(x, p) - (1 / 2) ‖u - ⁅p, x⁆‖²`. -/
theorem adjoint_orbit_hamiltonian_eq_sub_sq (hinv : IsAdInvariantInner 𝔤) (V : 𝔤 → ℝ)
    (x p u : 𝔤) :
    adjointOrbitHam V x p u =
      adjointOrbitReducedHam V (x, p) - (1 / 2 : ℝ) * ‖u - ⁅p, x⁆‖ ^ 2 := by
  rw [adjointOrbitHam_apply, adjoint_orbit_reduced_hamiltonian_eq hinv,
    ← (isAdInvariantInner_iff 𝔤).mp hinv p x u, norm_sub_sq_real, real_inner_comm u ⁅p, x⁆]; ring

/-- Unique global maximization of the adjoint-orbit Hamiltonian at `u* = ⁅p, x⁆` (L1180). -/
theorem adjoint_orbit_hamiltonian_unique_max (hinv : IsAdInvariantInner 𝔤) (V : 𝔤 → ℝ) (x p : 𝔤) :
    (∀ u : 𝔤, adjointOrbitHam V x p u ≤ adjointOrbitHam V x p ⁅p, x⁆) ∧
      (∀ u : 𝔤, adjointOrbitHam V x p u = adjointOrbitHam V x p ⁅p, x⁆ ↔ u = ⁅p, x⁆) := by
  have hstar : adjointOrbitHam V x p ⁅p, x⁆ = adjointOrbitReducedHam V (x, p) := by
    rw [adjoint_orbit_hamiltonian_eq_sub_sq hinv, sub_self, norm_zero]; ring
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [hstar, adjoint_orbit_hamiltonian_eq_sub_sq hinv]; nlinarith [sq_nonneg ‖u - ⁅p, x⁆‖]
  · rw [hstar, adjoint_orbit_hamiltonian_eq_sub_sq hinv]
    exact ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
      fun h ↦ by simp [h]⟩

/-- Gradient of `u ↦ H(x, p, u)` is `⁅p, x⁆ - u` (L1177). -/
theorem hasGradientAt_adjointOrbitHam [CompleteSpace 𝔤] (hinv : IsAdInvariantInner 𝔤)
    (V : 𝔤 → ℝ) (x p u : 𝔤) : HasGradientAt (adjointOrbitHam V x p) (⁅p, x⁆ - u) u := by
  have hfun : adjointOrbitHam V x p = fun v ↦ ⟪⁅p, x⁆, v⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2 + V x :=
    funext fun v ↦ by rw [adjointOrbitHam_apply, ← (isAdInvariantInner_iff 𝔤).mp hinv p x v]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  refine ((((InnerProductSpace.toDual ℝ 𝔤 ⁅p, x⁆).hasFDerivAt (x := u)).fun_sub
    (hasFDerivAt_half_norm_sq ((ContinuousLinearMap.id ℝ 𝔤).hasFDerivAt (x := u)))).fun_add
    (hasFDerivAt_const (V x) u)).congr_fderiv ?_
  ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Critical point characterization `∇_u H(x, p, u) = 0 ↔ u = ⁅p, x⁆` (L1177–L1181). -/
theorem gradient_adjointOrbitHam_eq_zero_iff [CompleteSpace 𝔤] (hinv : IsAdInvariantInner 𝔤)
    (V : 𝔤 → ℝ) (x p u : 𝔤) : gradient (adjointOrbitHam V x p) u = 0 ↔ u = ⁅p, x⁆ := by
  rw [(hasGradientAt_adjointOrbitHam hinv V x p u).gradient, sub_eq_zero, eq_comm]

/-- Conservation of norm along any adjoint-orbit curve `ẋ = ⁅x, u⁆` on `[a, b]`. -/
theorem adjoint_orbit_norm_const (hinv : IsAdInvariantInner 𝔤) {a b : ℝ} (hab : a ≤ b)
    {x u : ℝ → 𝔤} (hx : ∀ t ∈ Icc a b, HasDerivAt x ⁅x t, u t⁆ t) :
    ∀ t ∈ Icc a b, ‖x t‖ = ‖x a‖ := by
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ ⟪x s, x s⟫_ℝ) 0 (Icc a b) t := fun t ht ↦ by
    have h := ((hx t ht).inner ℝ (hx t ht)).hasDerivWithinAt (s := Icc a b)
    have h1 := inner_lie_self_eq_zero hinv (x t) (u t)
    rwa [h1, real_inner_comm, h1, add_zero] at h
  intro t ht
  have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hd (fun _ _ ↦ by simp) (convex_Icc a b) ⟨le_rfl, hab⟩ ht
  simp only [real_inner_self_eq_norm_sq, zero_mul] at hconst
  have hsq : ‖x t‖ ^ 2 = ‖x a‖ ^ 2 := sub_eq_zero.mp (norm_le_zero_iff.mp hconst)
  nlinarith [norm_nonneg (x t), norm_nonneg (x a)]

/-- Inner-product representation of Brockett's double-bracket potential (L1208):
`V(x) = -(1 / 2) ‖⁅x, n⁆‖² = (1 / 2) ⟪x, ⁅n, ⁅n, x⁆⁆⟫`. -/
theorem brockettPotential_eq_inner (hinv : IsAdInvariantInner 𝔤) (n x : 𝔤) :
    brockettPotential n x = (1 / 2 : ℝ) * ⟪x, ⁅n, ⁅n, x⁆⁆⟫_ℝ := by
  rw [brockettPotential_apply, ← real_inner_self_eq_norm_sq,
    (isAdInvariantInner_iff 𝔤).mp hinv x n ⁅x, n⁆, ← lie_skew x n, lie_neg, inner_neg_right]; ring

/-- Multi-trajectory Pontryagin Hamiltonian for `M` adjoint-orbit trajectories sharing control `u`:
`H_M(x, p, u) = ∑_a ⟪pᵃ, ⁅xᵃ, u⁆⟫ - (1 / 2) ‖u‖² + ∑_a V(xᵃ)`. -/
def multiAdjointOrbitHam {M : ℕ} (V : 𝔤 → ℝ) (x p : Fin M → 𝔤) (u : 𝔤) : ℝ :=
  (∑ a : Fin M, ⟪p a, ⁅x a, u⁆⟫_ℝ) - (1 / 2 : ℝ) * ‖u‖ ^ 2 + ∑ a : Fin M, V (x a)
/-- Definitional unfolding of `multiAdjointOrbitHam`. -/
lemma multiAdjointOrbitHam_def {M : ℕ} (V : 𝔤 → ℝ) :
    multiAdjointOrbitHam (M := M) V =
      fun x p u ↦ (∑ a : Fin M, ⟪p a, ⁅x a, u⁆⟫_ℝ) - (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        ∑ a : Fin M, V (x a) := by rfl
/-- Evaluation lemma for `multiAdjointOrbitHam`. -/
@[simp] lemma multiAdjointOrbitHam_apply {M : ℕ} (V : 𝔤 → ℝ) (x p : Fin M → 𝔤) (u : 𝔤) :
    multiAdjointOrbitHam V x p u =
      (∑ a : Fin M, ⟪p a, ⁅x a, u⁆⟫_ℝ) - (1 / 2 : ℝ) * ‖u‖ ^ 2 + ∑ a : Fin M, V (x a) := by rfl

/-- Completing the square in the multi-trajectory Hamiltonian. -/
theorem multi_adjoint_orbit_hamiltonian_eq_sub_sq {M : ℕ} (hinv : IsAdInvariantInner 𝔤)
    (V : 𝔤 → ℝ) (x p : Fin M → 𝔤) (u : 𝔤) :
    multiAdjointOrbitHam V x p u =
      (1 / 2 : ℝ) * ‖∑ b : Fin M, ⁅p b, x b⁆‖ ^ 2 + (∑ a : Fin M, V (x a)) -
        (1 / 2 : ℝ) * ‖u - ∑ b : Fin M, ⁅p b, x b⁆‖ ^ 2 := by
  have hsum : ∑ a : Fin M, ⟪p a, ⁅x a, u⁆⟫_ℝ = ⟪∑ b : Fin M, ⁅p b, x b⁆, u⟫_ℝ := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun a _ ↦ ((isAdInvariantInner_iff 𝔤).mp hinv (p a) (x a) u).symm
  rw [multiAdjointOrbitHam_apply, hsum, norm_sub_sq_real, real_inner_comm u]; ring

/-- Unique global maximization of the multi-trajectory Hamiltonian at `u* = ∑ b, ⁅p b, x b⁆`. -/
theorem multi_adjoint_orbit_hamiltonian_unique_max {M : ℕ} (hinv : IsAdInvariantInner 𝔤)
    (V : 𝔤 → ℝ) (x p : Fin M → 𝔤) :
    (∀ u : 𝔤, multiAdjointOrbitHam V x p u ≤
        multiAdjointOrbitHam V x p (∑ b : Fin M, ⁅p b, x b⁆)) ∧
      (∀ u : 𝔤, multiAdjointOrbitHam V x p u =
        multiAdjointOrbitHam V x p (∑ b : Fin M, ⁅p b, x b⁆) ↔
          u = ∑ b : Fin M, ⁅p b, x b⁆) := by
  set uStar : 𝔤 := ∑ b : Fin M, ⁅p b, x b⁆
  have hstar : multiAdjointOrbitHam V x p uStar = (1 / 2 : ℝ) * ‖uStar‖ ^ 2 + ∑ a, V (x a) := by
    rw [multi_adjoint_orbit_hamiltonian_eq_sub_sq hinv, sub_self, norm_zero]; ring
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [hstar, multi_adjoint_orbit_hamiltonian_eq_sub_sq hinv]; nlinarith [sq_nonneg ‖u - uStar‖]
  · rw [hstar, multi_adjoint_orbit_hamiltonian_eq_sub_sq hinv]
    exact ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
      by rintro rfl; simp [uStar]⟩

private lemma inner_lie_swap (hinv : IsAdInvariantInner 𝔤) (u x w : 𝔤) :
    ⟪u, ⁅w, x⁆⟫_ℝ = ⟪⁅x, u⁆, w⟫_ℝ := by
  rw [← lie_skew w x, inner_neg_right, ← (isAdInvariantInner_iff 𝔤).mp hinv u x w,
    ← lie_skew u x, inner_neg_left, neg_neg]
private lemma inner_lie_neg (hinv : IsAdInvariantInner 𝔤) (u p w : 𝔤) :
    ⟪u, ⁅p, w⁆⟫_ℝ = -⟪⁅p, u⁆, w⟫_ℝ := by
  rw [← (isAdInvariantInner_iff 𝔤).mp hinv u p w, ← lie_skew u p, inner_neg_left]

section FiniteDimHamiltonian
variable [FiniteDimensional ℝ 𝔤]
private def adCLM (x : 𝔤) : 𝔤 →L[ℝ] 𝔤 := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ 𝔤 x)
private lemma adCLM_apply (x y : 𝔤) : adCLM x y = ⁅x, y⁆ := rfl
private def bracketCLM : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  LinearMap.toContinuousLinearMap
    { toFun := adCLM, map_add' := fun x y ↦ by ext z; simp [adCLM_apply, add_lie]
      map_smul' := fun c x ↦ by ext z; simp [adCLM_apply, smul_lie] }
private lemma bracketCLM_apply (x y : 𝔤) : bracketCLM x y = ⁅x, y⁆ := rfl

/-- **Theorem `op` (Maximum Principle on Adjoint Orbits, L1162–L1192).**
With respect to `TauCeti.stdSymplecticForm` on `𝔤 × 𝔤`, the Hamiltonian vector field of
`adjointOrbitReducedHam V` is `(⁅x, ⁅p, x⁆⁆, ⁅p, ⁅p, x⁆⁆ - V')` whenever `HasGradientAt V V' x`. -/
theorem hamiltonianVectorField_adjointOrbitReducedHam (hinv : IsAdInvariantInner 𝔤)
    {V : 𝔤 → ℝ} {V' x : 𝔤} (hV : HasGradientAt V V' x) (p : 𝔤) :
    (TauCeti.stdSymplecticForm (V := 𝔤)).hamiltonianVectorField (adjointOrbitReducedHam V) (x, p) =
      (⁅x, ⁅p, x⁆⁆, ⁅p, ⁅p, x⁆⁆ - V') := by
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  have h1 := (ContinuousLinearMap.fst ℝ 𝔤 𝔤).hasFDerivAt (x := (x, p))
  have h2 := (ContinuousLinearMap.snd ℝ 𝔤 𝔤).hasFDerivAt (x := (x, p))
  have hH := (hasFDerivAt_half_norm_sq (bracketCLM.hasFDerivAt_of_bilinear h2 h1)).fun_add
    (hV.hasFDerivAt.comp (x, p) h1)
  rw [(hH.congr_of_eventuallyEq (Eventually.of_forall fun ⟨x', p'⟩ ↦
    adjoint_orbit_reduced_hamiltonian_eq hinv V x' p')).fderiv]; rintro ⟨δx, δp⟩
  simp only [TauCeti.stdSymplecticForm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, bracketCLM_apply, add_apply]
  rw [inner_add_right, inner_sub_left, inner_lie_swap hinv ⁅p, x⁆ x δp,
    inner_lie_neg hinv ⁅p, x⁆ p δx]; ring

/-- Gradient of Brockett's double-bracket potential: `∇V(x) = ⁅n, ⁅n, x⁆⁆`. -/
theorem hasGradientAt_brockettPotential (hinv : IsAdInvariantInner 𝔤) (n x : 𝔤) :
    HasGradientAt (brockettPotential n) ⁅n, ⁅n, x⁆⁆ x := by
  have hfun : brockettPotential n = fun y ↦ -((1 / 2 : ℝ) * ‖(-adCLM n) y‖ ^ 2) :=
    funext fun y ↦ by
      rw [brockettPotential_apply, show (-adCLM n) y = ⁅y, n⁆ from lie_skew y n]; ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_half_norm_sq (-adCLM n).hasFDerivAt).fun_neg.congr_fderiv ?_; ext w
  simp only [neg_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, adCLM_apply]
  rw [inner_neg_left, inner_neg_right, neg_neg, ← (isAdInvariantInner_iff 𝔤).mp hinv ⁅n, x⁆ n w,
    ← lie_skew ⁅n, x⁆ n, inner_neg_left, neg_neg]

/-- Smoothness (`ContDiff ℝ ⊤`) of Brockett's double-bracket potential. -/
theorem contDiff_brockettPotential (n : 𝔤) : ContDiff ℝ (⊤ : ℕ∞) (brockettPotential n) := by
  have hfun : brockettPotential n = fun y ↦ -(1 / 2 : ℝ) * ⟪(-adCLM n) y, (-adCLM n) y⟫_ℝ :=
    funext fun y ↦ by
      rw [brockettPotential_apply, real_inner_self_eq_norm_sq,
        show (-adCLM n) y = ⁅y, n⁆ from lie_skew y n]
  rw [hfun]; exact contDiff_const.mul ((-adCLM n).contDiff.inner ℝ (-adCLM n).contDiff)

/-- **Corollary `opb` (Brockett's Double Bracket Variational Problem, L1196–L1208).**
The canonical Hamiltonian vector field of `adjointOrbitReducedHam (brockettPotential n)` on
`𝔤 × 𝔤` is `(⁅x, ⁅p, x⁆⁆, ⁅p, ⁅p, x⁆⁆ - ⁅n, ⁅n, x⁆⁆)`. -/
theorem brockett_maximum_principle (hinv : IsAdInvariantInner 𝔤) (n x p : 𝔤) :
    (TauCeti.stdSymplecticForm (V := 𝔤)).hamiltonianVectorField
        (adjointOrbitReducedHam (brockettPotential n)) (x, p) =
      (⁅x, ⁅p, x⁆⁆, ⁅p, ⁅p, x⁆⁆ - ⁅n, ⁅n, x⁆⁆) :=
  hamiltonianVectorField_adjointOrbitReducedHam hinv (hasGradientAt_brockettPotential hinv n x) p

/-- **Repaired Corollary `opbm` (Hamiltonian Vector Field on `(Fin M → 𝔤) × (Fin M → 𝔤)`).**
Under `V = brockettPotential n`, the canonical symplectic Hamiltonian vector field of
`multiAdjointOrbitReducedHam (brockettPotential n)` yields
`ẋᵃ = ⁅xᵃ, ∑ b, ⁅pᵇ, xᵇ⁆⁆`, `ṗᵃ = ⁅pᵃ, ∑ b, ⁅pᵇ, xᵇ⁆⁆ - ⁅n, ⁅n, xᵃ⁆⁆`. -/
theorem multi_adjoint_orbit_maximum_principle {M : ℕ} (hinv : IsAdInvariantInner 𝔤) (n : 𝔤)
    (x p : PiLp 2 (fun _ : Fin M ↦ 𝔤)) :
    let uStar : 𝔤 := ∑ b : Fin M, ⁅p b, x b⁆
    (TauCeti.stdSymplecticForm (V := PiLp 2 (fun _ : Fin M ↦ 𝔤))).hamiltonianVectorField
        (multiAdjointOrbitReducedHam (brockettPotential n)) (x, p) =
      (WithLp.toLp 2 (fun a : Fin M ↦ ⁅x a, uStar⁆),
        WithLp.toLp 2 (fun a : Fin M ↦ ⁅p a, uStar⁆ - ⁅n, ⁅n, x a⁆⁆)) := by
  dsimp only; let E := PiLp 2 (fun _ : Fin M ↦ 𝔤); set uStar : 𝔤 := ∑ b : Fin M, ⁅p b, x b⁆
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  let proj (a : Fin M) : E →L[ℝ] 𝔤 := PiLp.proj 2 (fun _ : Fin M ↦ 𝔤) a
  have hf1 (a : Fin M) := ((proj a).comp (ContinuousLinearMap.fst ℝ E E)).hasFDerivAt (x := (x, p))
  have hf2 (a : Fin M) := ((proj a).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt (x := (x, p))
  have hH := (hasFDerivAt_half_norm_sq (HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
    bracketCLM.hasFDerivAt_of_bilinear (hf2 a) (hf1 a))).fun_add (HasFDerivAt.fun_sum
    fun a (_ : a ∈ Finset.univ) ↦ (hasGradientAt_brockettPotential hinv n (x a)).hasFDerivAt.comp
      (x, p) (hf1 a))
  rw [(hH.congr_of_eventuallyEq (Eventually.of_forall fun ⟨x', p'⟩ ↦
    multiAdjointOrbitReducedHam_apply _ x' p')).fderiv]; rintro ⟨δx, δp⟩
  simp only [TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.precompR_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    bracketCLM_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, proj]
  change (∑ a : Fin M, ⟪⁅x a, uStar⁆, δp a⟫_ℝ) -
      ∑ a : Fin M, ⟪⁅p a, uStar⁆ - ⁅n, ⁅n, x a⁆⁆, δx a⟫_ℝ =
    ⟪uStar, ∑ a : Fin M, (⁅p a, δx a⁆ + ⁅δp a, x a⁆)⟫_ℝ + ∑ a : Fin M, ⟪⁅n, ⁅n, x a⁆⁆, δx a⟫_ℝ
  rw [inner_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_add_right, inner_sub_left, inner_lie_swap hinv uStar (x a) (δp a),
    inner_lie_neg hinv uStar (p a) (δx a)]; ring

/-- **Double bracket reduction for linear terminal cost `φ(x) = ⟪x, n⟫` (L1241–L1245; `M = 1`).**
In the single-trajectory case `M = 1` with `φ(x) = ⟪x, n⟫_ℝ`, `p(t) ≡ -n` satisfies
`p(T) = -∇φ(x(T))` and `ṗ = 0`, reducing `ẋ = ⁅x, ⁅p, x⁆⁆` to Brockett's double bracket flow
`ẋ = ⁅x, ⁅x, n⁆⁆`, along which `t ↦ ⟪x(t), n⟫_ℝ` decreases with derivative `-‖⁅x(t), n⁆‖²`.
This cancellation fails for `M ≥ 2` under the coupled `opbm` equations (and `φ` is not
`ℝ⁺`-valued as in `L1215`); see `## Formalization Notes` in `Papers/arxiv_2404_06556/README.md` and
`opbm_counterexample_double_bracket_multi`. -/
theorem double_bracket_constant_costate_of_linear_terminal_cost (hinv : IsAdInvariantInner 𝔤)
    (n : 𝔤) {a b T : ℝ} {x : ℝ → 𝔤}
    (hx : ∀ t ∈ Icc a b, HasDerivAt x ⁅x t, ⁅x t, n⁆⁆ t) :
    let φ : 𝔤 → ℝ := fun z ↦ ⟪z, n⟫_ℝ
    let p : ℝ → 𝔤 := fun _ ↦ -n
    p T = -gradient φ (x T) ∧
    (∀ t : ℝ, HasDerivAt p (⁅p t, ⁅p t, x t⁆⁆ - ⁅n, ⁅n, x t⁆⁆) t) ∧
    (∀ t ∈ Icc a b, HasDerivAt x ⁅x t, ⁅p t, x t⁆⁆ t) ∧
    (∀ t ∈ Icc a b, HasDerivAt (fun s ↦ ⟪x s, n⟫_ℝ) (-‖⁅x t, n⁆‖ ^ 2) t) ∧
    AntitoneOn (fun s ↦ ⟪x s, n⟫_ℝ) (Icc a b) := by
  dsimp only
  have hgrad (z : 𝔤) : gradient (fun y ↦ ⟪y, n⟫_ℝ) z = n := by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    rw [show (fun y : 𝔤 ↦ ⟪y, n⟫_ℝ) = InnerProductSpace.toDual ℝ 𝔤 n from
      funext fun y ↦ by simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]]
    exact (InnerProductSpace.toDual ℝ 𝔤 n).hasFDerivAt
  have hmon_d : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ ⟪x s, n⟫_ℝ) (-‖⁅x t, n⁆‖ ^ 2) t := fun t ht ↦ by
    have hd := (hx t ht).inner ℝ (hasDerivAt_const t n)
    simp only [inner_zero_right, zero_add] at hd; refine hd.congr_deriv ?_
    rw [← lie_skew (x t) ⁅x t, n⁆, inner_neg_left,
      (isAdInvariantInner_iff 𝔤).mp hinv ⁅x t, n⁆ (x t) n, real_inner_self_eq_norm_sq]
  refine ⟨by rw [hgrad], fun t ↦ ?_, fun t ht ↦ ?_, hmon_d, ?_⟩
  · rw [show ⁅-n, ⁅-n, x t⁆⁆ - ⁅n, ⁅n, x t⁆⁆ = 0 by
      rw [neg_lie, neg_lie, lie_neg, neg_neg, sub_self]]; exact hasDerivAt_const t (-n)
  · rw [show ⁅x t, ⁅-n, x t⁆⁆ = ⁅x t, ⁅x t, n⁆⁆ by rw [neg_lie, lie_skew (x t) n]]; exact hx t ht
  · exact antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht ↦ (hmon_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hmon_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hmon_d t (interior_subset ht)).deriv]; exact neg_nonpos.mpr (sq_nonneg _)

/-! ### 3. Variational Necessity via `TauCeti.dysonSeriesLeft` -/

private lemma exists_norm_le_of_isCompact {α E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] {s : Set α} (hs : IsCompact s) {f : α → E}
    (hf : ContinuousOn f s) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ s, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hs.image_of_continuousOn hf.norm).isBounded.subset_closedBall 0
  refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hm := hM ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hm
  exact hm.trans (le_max_left _ _)

private def clampIcc {E : Type*} {T : ℝ} (hT : 0 ≤ T) (f : ℝ → E) (t : ℝ) : E :=
  f (Set.projIcc 0 T hT t)
private lemma continuous_clampIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) : Continuous (clampIcc hT f) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
    (Set.projIcc 0 T hT t).2
private lemma clampIcc_of_mem {E : Type*} {T : ℝ} (hT : 0 ≤ T) (f : ℝ → E) {t : ℝ}
    (ht : t ∈ Icc 0 T) : clampIcc hT f t = f t := by simp [clampIcc, Set.projIcc_of_mem hT ht]
private def adjOp (u : ℝ → 𝔤) (t : ℝ) : 𝔤 →L[ℝ] 𝔤 := -adCLM (u t)
private lemma continuous_adjOp {u : ℝ → 𝔤} (hu : Continuous u) : Continuous (adjOp u) :=
  ((bracketCLM (𝔤 := 𝔤)).continuous.comp hu).neg
private lemma adjOp_apply (u : ℝ → 𝔤) (t : ℝ) (z : 𝔤) : adjOp u t z = ⁅z, u t⁆ := lie_skew z (u t)
private def pertTraj {T : ℝ} (hT : 0 ≤ T) (u v : ℝ → 𝔤) (x₀ : 𝔤) (ε t : ℝ) : 𝔤 :=
  TauCeti.dysonSeriesLeft (adjOp fun s ↦ clampIcc hT u s + ε • clampIcc hT v s) t x₀
private def linVar {T : ℝ} (hT : 0 ≤ T) (u v : ℝ → 𝔤) (x₀ : 𝔤) (t : ℝ) : 𝔤 :=
  TauCeti.dysonSeriesLeft (adjOp (clampIcc hT u)) t (0 + ∫ s in (0 : ℝ)..t,
    TauCeti.dysonSeries (-adjOp (clampIcc hT u)) s ⁅pertTraj hT u v x₀ 0 s, clampIcc hT v s⁆)

private lemma eq_of_hasDerivAt_adjoint_orbit_Icc {T : ℝ} {u : ℝ → 𝔤}
    (hu : ContinuousOn u (Icc 0 T)) {x₁ x₂ : ℝ → 𝔤} (h0 : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Icc 0 T, HasDerivAt x₁ ⁅x₁ t, u t⁆ t)
    (hx₂ : ∀ t ∈ Icc 0 T, HasDerivAt x₂ ⁅x₂ t, u t⁆ t) : ∀ t ∈ Icc 0 T, x₁ t = x₂ t := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isCompact isCompact_Icc hu
  have hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun τ ↦ x₁ τ - x₂ τ) ⁅x₁ s - x₂ s, u s⁆ s := fun s hs ↦ by
    simpa only [sub_lie] using (hx₁ s hs).fun_sub (hx₂ s hs)
  intro t ht
  exact sub_eq_zero.mp <| eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun τ ↦ x₁ τ - x₂ τ) (f' := fun s ↦ ⁅x₁ s - x₂ s, u s⁆)
    (K := ‖bracketCLM (𝔤 := 𝔤)‖ * M) (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (sub_eq_zero.mpr h0)
    (fun s hs ↦ ((bracketCLM.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left
      (hM s (Ico_subset_Icc_self hs)) (by positivity))).trans_eq (by ring)) t ht

private lemma pertTraj_props (hinv : IsAdInvariantInner 𝔤) {T : ℝ} (hT : 0 < T) {u v : ℝ → 𝔤}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    {x : ℝ → 𝔤} (hx : ∀ t ∈ Icc 0 T, HasDerivAt x ⁅x t, u t⁆ t) :
    let xp := pertTraj hT.le u v (x 0)
    let y := linVar hT.le u v (x 0)
    (∀ ε, xp ε 0 = x 0) ∧ (∀ ε, ∀ t ∈ Icc 0 T, HasDerivAt (xp ε) ⁅xp ε t, u t + ε • v t⁆ t) ∧
    (∀ t ∈ Icc 0 T, xp 0 t = x t) ∧ (∀ ε, ∀ t ∈ Icc 0 T, ‖xp ε t‖ = ‖x 0‖) ∧
    y 0 = 0 ∧ (∀ t ∈ Icc 0 T, HasDerivAt y (⁅y t, u t⁆ + ⁅x t, v t⁆) t) ∧
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ (∀ ε, ∀ t ∈ Icc 0 T, ‖xp ε t - x t‖ ≤ |ε| * C₁) ∧
      (∀ ε, ∀ t ∈ Icc 0 T, ‖xp ε t - x t - ε • y t‖ ≤ ε ^ 2 * C₂) := by
  intro xp y; have huE := continuous_clampIcc hT.le hu; have hvE := continuous_clampIcc hT.le hv
  have hxp0 (ε : ℝ) : xp ε 0 = x 0 := by simp [xp, pertTraj, TauCeti.dysonSeriesLeft_zero]
  have hxp_all (ε t : ℝ) : HasDerivAt (xp ε)
      ⁅xp ε t, clampIcc hT.le u t + ε • clampIcc hT.le v t⁆ t :=
    (TauCeti.hasDerivAt_dysonSeriesLeft_apply (continuous_adjOp (huE.add (hvE.const_smul ε)))
      (x 0) t).congr_deriv (adjOp_apply _ _ _)
  have hxp_d (ε t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (xp ε) ⁅xp ε t, u t + ε • v t⁆ t :=
    (hxp_all ε t).congr_deriv (by rw [clampIcc_of_mem hT.le u ht, clampIcc_of_mem hT.le v ht])
  have hxp0_eq : ∀ t ∈ Icc 0 T, xp 0 t = x t := eq_of_hasDerivAt_adjoint_orbit_Icc hu (hxp0 0)
    (fun t ht ↦ (hxp_d 0 t ht).congr_deriv (by simp)) hx
  have hxp_norm (ε : ℝ) : ∀ t ∈ Icc 0 T, ‖xp ε t‖ = ‖x 0‖ := fun t ht ↦ by
    have := adjoint_orbit_norm_const hinv hT.le (hxp_d ε) t ht; rwa [hxp0 ε] at this
  have hy0 : y 0 = 0 := by simp [y, linVar, TauCeti.dysonSeriesLeft_zero]
  have hy_d (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt y (⁅y t, u t⁆ + ⁅x t, v t⁆) t := by
    refine (TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral (continuous_adjOp huE)
      (show Continuous (fun s ↦ ⁅xp 0 s, clampIcc hT.le v s⁆) from
        (bracketCLM (𝔤 := 𝔤)).continuous₂.comp
          ((continuous_iff_continuousAt.mpr fun s ↦ (hxp_all 0 s).continuousAt).prodMk hvE))
      0 t).congr_deriv ?_
    rw [adjOp_apply, clampIcc_of_mem hT.le u ht, clampIcc_of_mem hT.le v ht, hxp0_eq t ht]; rfl
  obtain ⟨Mu, hMu0, hMu⟩ := exists_norm_le_of_isCompact isCompact_Icc hu
  obtain ⟨Mv, hMv0, hMv⟩ := exists_norm_le_of_isCompact isCompact_Icc hv
  set B : ℝ := ‖bracketCLM (𝔤 := 𝔤)‖; set K : ℝ := B * Mu + 1; have hKpos : 0 < K := by positivity
  set G : ℝ := (Real.exp (K * T) - 1) / K
  have hG0 : 0 ≤ G := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hKpos.le
  have hgron {w f : ℝ → 𝔤} {E : ℝ} (hE : 0 ≤ E) (hw0 : w 0 = 0)
      (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (⁅w t, u t⁆ + f t) t)
      (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ E) : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ E * G := fun t ht ↦ by
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := w) (f' := fun s ↦ ⁅w s, u s⁆ + f s) (δ := 0) (K := K) (ε := E) (a := 0) (b := T)
      (fun s hs ↦ (hw s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hw s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [hw0])
      (fun s hs ↦ by
        have hsI := Ico_subset_Icc_self hs
        have h1 : ‖⁅w s, u s⁆‖ ≤ B * ‖w s‖ * Mu := (bracketCLM.le_opNorm₂ _ _).trans
          (mul_le_mul_of_nonneg_left (hMu s hsI) (by positivity))
        have h2 := (norm_add_le ⁅w s, u s⁆ (f s)).trans (add_le_add h1 (hf s hsI))
        nlinarith [norm_nonneg (w s)]) t ht
    rw [gronwallBound_of_K_ne_0 hKpos.ne'] at hg; simp only [sub_zero, zero_mul, zero_add] at hg
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hKpos.le)
    exact (hg.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1)
      (div_nonneg hE hKpos.le))).trans_eq (by simp only [G]; ring)
  set C₁ : ℝ := (B * ‖x 0‖ * Mv) * G; set C₂ : ℝ := (B * C₁ * Mv) * G
  have hlip : ∀ ε, ∀ t ∈ Icc 0 T, ‖xp ε t - x t‖ ≤ |ε| * C₁ := fun ε t ht ↦
    (hgron (w := fun τ ↦ xp ε τ - x τ) (f := fun s ↦ ε • ⁅xp ε s, v s⁆)
      (E := |ε| * (B * ‖x 0‖ * Mv)) (by positivity) (by simp [hxp0 ε])
      (fun s hs ↦ ((hxp_d ε s hs).fun_sub (hx s hs)).congr_deriv (by
        simp only [lie_add, lie_smul, sub_lie]; abel))
      (fun s hs ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((bracketCLM.le_opNorm₂ _ _).trans <| by
          rw [hxp_norm ε s hs]; exact mul_le_mul_of_nonneg_left (hMv s hs) (by positivity))
          (abs_nonneg ε)) t ht).trans_eq (by simp only [C₁]; ring)
  have htaylor : ∀ ε, ∀ t ∈ Icc 0 T, ‖xp ε t - x t - ε • y t‖ ≤ ε ^ 2 * C₂ := fun ε t ht ↦
    (hgron (w := fun τ ↦ xp ε τ - x τ - ε • y τ) (f := fun s ↦ ε • ⁅xp ε s - x s, v s⁆)
      (E := ε ^ 2 * (B * C₁ * Mv)) (by positivity) (by simp [hxp0 ε, hy0])
      (fun s hs ↦ (((hxp_d ε s hs).fun_sub (hx s hs)).fun_sub
        ((hy_d s hs).fun_const_smul ε)).congr_deriv (by
          simp only [lie_add, lie_smul, sub_lie, smul_lie, smul_add, smul_sub]; abel))
      (fun s hs ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hbr : ‖⁅xp ε s - x s, v s⁆‖ ≤ B * (|ε| * C₁) * Mv :=
          (bracketCLM.le_opNorm₂ _ _).trans <|
            mul_le_mul (mul_le_mul_of_nonneg_left (hlip ε s hs) (by positivity))
              (hMv s hs) (norm_nonneg _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hbr (abs_nonneg ε)).trans_eq
          (by rw [← sq_abs ε]; ring)) t ht).trans_eq (by simp only [C₂]; ring)
  exact ⟨hxp0, hxp_d, hxp0_eq, hxp_norm, hy0, hy_d, C₁, C₂, by positivity, by positivity,
    hlip, htaylor⟩

private lemma hasDerivAt_integral_potential_variation {T : ℝ} (hT : 0 < T)
    {V : 𝔤 → ℝ} (hV : ContDiff ℝ 1 V) {x y : ℝ → 𝔤} {x_pert : ℝ → ℝ → 𝔤} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hx_cont : ContinuousOn x (Icc 0 T))
    (hy_cont : ContinuousOn y (Icc 0 T)) (hxp_cont : ∀ ε, ContinuousOn (x_pert ε) (Icc 0 T))
    (hxp_norm : ∀ ε, ∀ t ∈ Icc 0 T, ‖x_pert ε t‖ = ‖x 0‖)
    (hx_norm : ∀ t ∈ Icc 0 T, ‖x t‖ = ‖x 0‖)
    (hlip : ∀ ε, ∀ t ∈ Icc 0 T, ‖x_pert ε t - x t‖ ≤ |ε| * C₁)
    (htaylor : ∀ ε, ∀ t ∈ Icc 0 T, ‖x_pert ε t - x t - ε • y t‖ ≤ ε ^ 2 * C₂) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T, V (x_pert ε t))
      (∫ t in (0 : ℝ)..T, ⟪gradient V (x t), y t⟫_ℝ) 0 := by
  have hV_diff := hV.differentiable one_ne_zero
  have hdf_cont : Continuous (fderiv ℝ V) := (contDiff_one_iff_fderiv.mp hV).2
  have hgrad_cont : Continuous (gradient V) :=
    (InnerProductSpace.toDual ℝ 𝔤).symm.continuous.comp hdf_cont
  have hx0_eq : ∀ t ∈ Icc 0 T, x_pert 0 t = x t := fun t ht ↦ by
    have h := hlip 0 t ht; rw [abs_zero, zero_mul] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hB : IsCompact (Metric.closedBall (0 : 𝔤) ‖x 0‖) := isCompact_closedBall 0 ‖x 0‖
  obtain ⟨Mg, hMg0, hMg⟩ := exists_norm_le_of_isCompact hB hgrad_cont.continuousOn
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]; intro η hη
  have hη' : 0 < η / (4 * T * (C₁ + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hB.uniformContinuousOn_of_continuous hdf_cont.continuousOn) _ hη'
  filter_upwards [eventually_nhdsWithin_of_forall fun ε (hε : ε ≠ 0) ↦ hε,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min (show 0 < δ₁ / (C₁ + 1) by positivity)
      (show 0 < η / (4 * T * (Mg * C₂ + 1)) by positivity)))] with ε hε_ne hε_b
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_b
  have hint_e : IntervalIntegrable (fun t ↦ V (x_pert ε t)) volume 0 T :=
    (hV_diff.continuous.comp_continuousOn (hxp_cont ε)).intervalIntegrable_of_Icc hT.le
  have hint_0 : IntervalIntegrable (fun t ↦ V (x t)) volume 0 T :=
    (hV_diff.continuous.comp_continuousOn hx_cont).intervalIntegrable_of_Icc hT.le
  have hint_g : IntervalIntegrable (fun t ↦ ⟪gradient V (x t), y t⟫_ℝ) volume 0 T :=
    ((hgrad_cont.comp_continuousOn hx_cont).inner (𝕜 := ℝ) hy_cont).intervalIntegrable_of_Icc hT.le
  have h0_eq : (∫ t in (0 : ℝ)..T, V (x_pert 0 t)) = ∫ t in (0 : ℝ)..T, V (x t) :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; rw [hx0_eq t ht]
  rw [Real.dist_eq, show ε⁻¹ • ((∫ t in (0 : ℝ)..T, V (x_pert (0 + ε) t)) -
        ∫ t in (0 : ℝ)..T, V (x_pert 0 t)) - ∫ t in (0 : ℝ)..T, ⟪gradient V (x t), y t⟫_ℝ =
      ∫ t in (0 : ℝ)..T, (ε⁻¹ * (V (x_pert ε t) - V (x t)) - ⟪gradient V (x t), y t⟫_ℝ) by
    rw [zero_add, h0_eq, smul_eq_mul, ← intervalIntegral.integral_sub hint_e hint_0,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hint_e.sub hint_0).const_mul ε⁻¹) hint_g]]
  have hpt : ∀ t ∈ uIoc 0 T,
      ‖ε⁻¹ * (V (x_pert ε t) - V (x t)) - ⟪gradient V (x t), y t⟫_ℝ‖ ≤
        η / (4 * T) + η / (4 * T) := by
    intro t ht; rw [uIoc_of_le hT.le] at ht; have htI := Ioc_subset_Icc_self ht
    have hxtB : x t ∈ Metric.closedBall (0 : 𝔤) ‖x 0‖ := by simp [hx_norm t htI]
    have hxetB : x_pert ε t ∈ Metric.closedBall (0 : 𝔤) ‖x 0‖ := by simp [hxp_norm ε t htI]
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := V) (f' := fderiv ℝ V) (φ := fderiv ℝ V (x t)) (C := η / (4 * T * (C₁ + 1)))
      (fun z _ ↦ (hV_diff z).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have hdiff : a • x t + b • x_pert ε t - x t = b • (x_pert ε t - x t) :=
          calc a • x t + b • x_pert ε t - x t
              = a • x t + b • x_pert ε t - (a + b) • x t := by rw [hab, one_smul]
            _ = b • (x_pert ε t - x t) := by rw [add_smul, smul_sub]; abel
        have hdist : dist (a • x t + b • x_pert ε t) (x t) < δ₁ := by
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hb]
          have h1 := (mul_le_of_le_one_left (norm_nonneg _) (by linarith : b ≤ 1)).trans
            (hlip ε t htI)
          have h2 : |ε| * (C₁ + 1) < δ₁ :=
            (lt_div_iff₀ (by linarith)).mp (lt_of_lt_of_le hε_b (min_le_left _ _))
          nlinarith [abs_nonneg ε]
        rw [← dist_eq_norm]
        exact (hδ₁_uc _ ((convex_closedBall (0 : 𝔤) ‖x 0‖).segment_subset hxtB hxetB
          ⟨a, b, ha, hb, hab, rfl⟩) _ hxtB hdist).le)
      (convex_segment (x t) (x_pert ε t)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs, ← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hmv
    have hrem1 := hmv.trans (mul_le_mul_of_nonneg_left (hlip ε t htI) hη'.le)
    have hrem2 := (abs_real_inner_le_norm (gradient V (x t)) (x_pert ε t - x t - ε • y t)).trans
      (mul_le_mul (hMg (x t) hxtB) (htaylor ε t htI) (norm_nonneg _) hMg0)
    rw [Real.norm_eq_abs, show ε⁻¹ * (V (x_pert ε t) - V (x t)) - ⟪gradient V (x t), y t⟫_ℝ =
      ε⁻¹ * (V (x_pert ε t) - V (x t) - ⟪gradient V (x t), x_pert ε t - x t⟫_ℝ) +
        ε⁻¹ * ⟪gradient V (x t), x_pert ε t - x t - ε • y t⟫_ℝ by
      simp only [inner_sub_right, real_inner_smul_right]; field_simp [hε_ne]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_inv]
      refine (mul_le_mul_of_nonneg_left hrem1 (inv_nonneg.mpr (abs_nonneg ε))).trans ?_
      rw [show |ε|⁻¹ * (η / (4 * T * (C₁ + 1)) * (|ε| * C₁)) = (η / (4 * T)) * (C₁ / (C₁ + 1)) by
        field_simp [abs_ne_zero.mpr hε_ne]]
      exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
        (by positivity)).trans_eq (mul_one _)
    · rw [abs_mul, abs_inv]
      refine (mul_le_mul_of_nonneg_left hrem2 (inv_nonneg.mpr (abs_nonneg ε))).trans ?_
      rw [show |ε|⁻¹ * (Mg * (ε ^ 2 * C₂)) = |ε| * (Mg * C₂) by
        rw [← sq_abs ε]; field_simp [abs_ne_zero.mpr hε_ne]]
      have h3 : |ε| * (Mg * C₂ + 1) < η / (4 * T) := by
        have := (lt_div_iff₀ (show 0 < 4 * T * (Mg * C₂ + 1) by positivity)).mp
          (lt_of_lt_of_le hε_b (min_le_right _ _))
        rw [lt_div_iff₀ (by positivity)]; linarith
      nlinarith [abs_nonneg ε]
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT.le), sub_zero] at hnorm_le
  have hhalf : (η / (4 * T) + η / (4 * T)) * T = η / 2 := by field_simp [hT.ne']; ring
  linarith

private lemma exists_backward_adjoint {T : ℝ} (hT : 0 < T) {u g_x : ℝ → 𝔤}
    (hu : ContinuousOn u (Icc 0 T)) (hgx : ContinuousOn g_x (Icc 0 T)) (g_f : 𝔤) :
    ∃ p : ℝ → 𝔤, p T = g_f ∧ ∀ t ∈ Icc 0 T, HasDerivAt p (⁅p t, u t⁆ - g_x t) t := by
  let A := adjOp (clampIcc hT.le u); have hA := continuous_adjOp (continuous_clampIcc hT.le hu)
  let p₀ : 𝔤 := TauCeti.dysonSeries (-A) T g_f -
    ∫ s in (0 : ℝ)..T, TauCeti.dysonSeries (-A) s (-clampIcc hT.le g_x s)
  let p : ℝ → 𝔤 := fun t ↦ TauCeti.dysonSeriesLeft A t
    (p₀ + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-A) s (-clampIcc hT.le g_x s))
  refine ⟨p, ?_, fun t ht ↦ (TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hA
      (continuous_clampIcc hT.le hgx).neg p₀ t).congr_deriv (by
        simp only [p, A, adjOp_apply, Pi.neg_apply, clampIcc_of_mem hT.le u ht,
          clampIcc_of_mem hT.le g_x ht, sub_eq_add_neg])⟩
  simp only [p, show p₀ + ∫ s in (0 : ℝ)..T, TauCeti.dysonSeries (-A) s (-clampIcc hT.le g_x s) =
    TauCeti.dysonSeries (-A) T g_f from sub_add_cancel _ _]
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using
    DFunLike.congr_fun (TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA T) g_f

private lemma hasDerivAt_single_cost_variation (hinv : IsAdInvariantInner 𝔤) {T : ℝ} (hT : 0 < T)
    {V φ : 𝔤 → ℝ} (hV : ContDiff ℝ 1 V) {φ' : 𝔤} {u v x p : ℝ → 𝔤}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x ⁅x t, u t⁆ t) (hφ : HasGradientAt φ φ' (x T))
    (hp_term : p T = -φ') (hp_d : ∀ t ∈ Icc 0 T, HasDerivAt p (⁅p t, u t⁆ - gradient V (x t)) t) :
    HasDerivAt (fun ε ↦ (∫ t in (0 : ℝ)..T, (-V (pertTraj hT.le u v (x 0) ε t))) +
        φ (pertTraj hT.le u v (x 0) ε T))
      (-(∫ t in (0 : ℝ)..T, ⟪⁅p t, x t⁆, v t⟫_ℝ)) 0 := by
  obtain ⟨_, hxp_d, hxp0_eq, hxp_norm, hy0, hy_d, C₁, C₂, hC₁, hC₂, hlip, htaylor⟩ :=
    pertTraj_props hinv hT hu hv hx
  set xp := pertTraj hT.le u v (x 0); set y := linVar hT.le u v (x 0)
  have hx_c : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  have hp_c : ContinuousOn p (Icc 0 T) := fun t ht ↦ (hp_d t ht).continuousAt.continuousWithinAt
  have hy_c : ContinuousOn y (Icc 0 T) := fun t ht ↦ (hy_d t ht).continuousAt.continuousWithinAt
  have hV_neg : HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T, (-V (xp ε t)))
      (-(∫ t in (0 : ℝ)..T, ⟪gradient V (x t), y t⟫_ℝ)) 0 := by
    simpa only [intervalIntegral.integral_neg] using
      (hasDerivAt_integral_potential_variation hT hV hC₁ hC₂ hx_c hy_c
        (fun ε t ht ↦ (hxp_d ε t ht).continuousAt.continuousWithinAt) hxp_norm
        (adjoint_orbit_norm_const hinv hT.le hx) hlip htaylor).fun_neg
  have hxT_d : HasDerivAt (fun ε ↦ xp ε T) (y T) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]; intro η hη
    filter_upwards [eventually_nhdsWithin_of_forall fun ε (hε : ε ≠ 0) ↦ hε,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (show 0 < η / (C₂ + 1) by positivity))]
      with ε hε_ne hε_b
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_b
    rw [dist_eq_norm, zero_add, hxp0_eq T ⟨hT.le, le_rfl⟩,
      show ε⁻¹ • (xp ε T - x T) - y T = ε⁻¹ • (xp ε T - x T - ε • y T) by
        simp only [smul_sub, inv_smul_smul₀ hε_ne], norm_smul, norm_inv, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (htaylor ε T ⟨hT.le, le_rfl⟩)
      (inv_nonneg.mpr (abs_nonneg ε))
    rw [show |ε|⁻¹ * (ε ^ 2 * C₂) = |ε| * C₂ by
      rw [← sq_abs ε]; field_simp [abs_ne_zero.mpr hε_ne]] at h1
    have h2 : |ε| * (C₂ + 1) < η := (lt_div_iff₀ (by linarith)).mp hε_b; nlinarith [abs_nonneg ε]
  have hφ_d : HasDerivAt (fun ε ↦ φ (xp ε T)) ⟪φ', y T⟫_ℝ 0 := by
    have hφ' : HasFDerivAt φ (InnerProductSpace.toDual ℝ 𝔤 φ') (xp 0 T) := by
      rw [hxp0_eq T ⟨hT.le, le_rfl⟩]; exact hφ.hasFDerivAt
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hφ'.comp_hasDerivAt (0 : ℝ) hxT_d
  have hgrad_c : ContinuousOn (fun t ↦ gradient V (x t)) (Icc 0 T) :=
    ((InnerProductSpace.toDual ℝ 𝔤).symm.continuous.comp
      (contDiff_one_iff_fderiv.mp hV).2).comp_continuousOn hx_c
  have hbr_c {a b : ℝ → 𝔤} (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) :
      ContinuousOn (fun t ↦ ⁅a t, b t⁆) (Icc 0 T) :=
    (bracketCLM (𝔤 := 𝔤)).continuous₂.comp_continuousOn (ha.prodMk hb)
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    (v := fun t ↦ ⁅y t, u t⁆ + ⁅x t, v t⁆) (w := fun t ↦ ⁅p t, u t⁆ - gradient V (x t)) (F := ∅)
    hT.le hy_c hp_c (((hbr_c hy_c hu).fun_add (hbr_c hx_c hv)).intervalIntegrable_of_Icc hT.le)
    (((hbr_c hp_c hu).fun_sub hgrad_c).intervalIntegrable_of_Icc hT.le)
    (fun t ht ↦ hy_d t (Ioo_subset_Icc_self ht.1)) (fun t ht ↦ hp_d t (Ioo_subset_Icc_self ht.1))
  rw [hp_term, hy0, inner_zero_right, sub_zero, inner_neg_left] at hibp
  have hpt (t : ℝ) : ⟪p t, ⁅y t, u t⁆ + ⁅x t, v t⁆⟫_ℝ + ⟪⁅p t, u t⁆ - gradient V (x t), y t⟫_ℝ =
      ⟪⁅p t, x t⁆, v t⟫_ℝ - ⟪gradient V (x t), y t⟫_ℝ := by
    have hcan : ⟪p t, ⁅y t, u t⁆⟫_ℝ + ⟪⁅p t, u t⁆, y t⟫_ℝ = 0 := by
      rw [← lie_skew (y t) (u t), inner_neg_right,
        ← (isAdInvariantInner_iff 𝔤).mp hinv (p t) (u t) (y t)]; ring
    rw [inner_add_right, inner_sub_left, ← (isAdInvariantInner_iff 𝔤).mp hinv (p t) (x t) (v t)]
    linarith
  simp_rw [hpt] at hibp
  rw [intervalIntegral.integral_sub
    (((hbr_c hp_c hx_c).inner (𝕜 := ℝ) hv).intervalIntegrable_of_Icc (μ := volume) hT.le)
    ((hgrad_c.inner (𝕜 := ℝ) hy_c).intervalIntegrable_of_Icc (μ := volume) hT.le)] at hibp
  exact (hV_neg.fun_add hφ_d).congr_deriv (by linarith)

omit [FiniteDimensional ℝ 𝔤] in
private lemma hasDerivAt_control_energy_variation {T : ℝ} (hT : 0 < T) {u v : ℝ → 𝔤}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖u t + ε • v t‖ ^ 2)
      (∫ t in (0 : ℝ)..T, ⟪u t, v t⟫_ℝ) 0 := by
  have h1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖u t‖ ^ 2) volume 0 T :=
    ((hu.norm.pow 2).const_mul _).intervalIntegrable_of_Icc hT.le
  have h2 : IntervalIntegrable (fun t ↦ ⟪u t, v t⟫_ℝ) volume 0 T :=
    (hu.inner (𝕜 := ℝ) hv).intervalIntegrable_of_Icc hT.le
  have h3 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖v t‖ ^ 2) volume 0 T :=
    ((hv.norm.pow 2).const_mul _).intervalIntegrable_of_Icc hT.le
  have hpoly : (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖u t + ε • v t‖ ^ 2) =
      fun ε ↦ (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖u t‖ ^ 2) + ε * (∫ t in (0 : ℝ)..T, ⟪u t, v t⟫_ℝ) +
        ε ^ 2 * (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖v t‖ ^ 2) := funext fun ε ↦ by
    simp_rw [show ∀ t, (1 / 2 : ℝ) * ‖u t + ε • v t‖ ^ 2 =
      ((1 / 2 : ℝ) * ‖u t‖ ^ 2 + ε * ⟪u t, v t⟫_ℝ) + ε ^ 2 * ((1 / 2 : ℝ) * ‖v t‖ ^ 2) from
      fun t ↦ by rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; ring]
    rw [intervalIntegral.integral_add (h1.add (h2.const_mul ε)) (h3.const_mul (ε ^ 2)),
      intervalIntegral.integral_add h1 (h2.const_mul ε),
      intervalIntegral.integral_const_mul (r := ε),
      intervalIntegral.integral_const_mul (r := ε ^ 2)]
  rw [hpoly]
  simpa using ((hasDerivAt_const (0 : ℝ) _).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const _)).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)

omit [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
private lemma eq_zero_on_Icc_of_integral_norm_sq_eq_zero {T : ℝ} (hT : 0 < T)
    {w : ℝ → 𝔤} (hw : ContinuousOn w (Icc 0 T)) (hint : ∫ t in (0 : ℝ)..T, ‖w t‖ ^ 2 = 0) :
    ∀ t ∈ Icc 0 T, w t = 0 := by
  intro t ht; by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp (hw.norm.pow 2) t ht (‖w t‖ ^ 2 / 2)
    (half_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)))
  let a : ℝ := max 0 (t - δ / 2); let b : ℝ := min T (t + δ / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨hT, by linarith [ht.1, ht.2, hδ]⟩, ⟨by linarith [ht.1, ht.2, hδ], by linarith⟩⟩
  have hsub : Ioo a b ⊆ Function.support (fun s ↦ ‖w s‖ ^ 2) ∩ Ioc 0 T := fun s hs ↦ by
    have hsI : s ∈ Icc 0 T := ⟨(le_max_left 0 _).trans hs.1.le, hs.2.le.trans (min_le_left T _)⟩
    have hbd := hball s hsI (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 _).trans hs.1.le],
        by linarith [hs.2.le.trans (min_le_right T _)]⟩)
    simp only [Real.dist_eq, abs_lt, Pi.pow_apply] at hbd
    exact ⟨Function.mem_support.mpr (by linarith), ⟨(le_max_left 0 _).trans_lt hs.1, hsI.2⟩⟩
  have hpos_int : 0 < ∫ s in (0 : ℝ)..T, ‖w s‖ ^ 2 := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hw.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hT.le)]
    exact ⟨hT, ((Measure.measure_Ioo_pos volume).mpr hab).trans_le (measure_mono hsub)⟩
  linarith

/-- **Repaired Variational Necessity for Multi-Trajectory Adjoint Orbits (Corollary `opbm`,
L1215–L1238).**
If `(x, u)` locally minimizes `adjointOrbitMLCost V φ T` over continuous shared controls `u` on
`[0, T]` with `ẋᵃ = ⁅xᵃ, u⁆`, then there exist costates `p : Fin M → ℝ → 𝔤` solving
`pᵃ(T) = -∇φ(xᵃ(T))`, `u(t) = ∑ b, ⁅pᵇ(t), xᵇ(t)⁆`,
`ẋᵃ(t) = ⁅xᵃ(t), ∑ b, ⁅pᵇ(t), xᵇ(t)⁆⁆`, and
`ṗᵃ(t) = ⁅pᵃ(t), ∑ b, ⁅pᵇ(t), xᵇ(t)⁆⁆ - ∇V(xᵃ(t))`. -/
theorem multi_adjoint_orbit_variational_necessity {M : ℕ} (hinv : IsAdInvariantInner 𝔤)
    {T : ℝ} (hT : 0 < T) {V φ : 𝔤 → ℝ} (hV : ContDiff ℝ 1 V)
    {x : Fin M → ℝ → 𝔤} {u : ℝ → 𝔤} {φ' : Fin M → 𝔤} (hu : ContinuousOn u (Icc 0 T))
    (hx : ∀ a : Fin M, ∀ t ∈ Icc 0 T, HasDerivAt (x a) ⁅x a t, u t⁆ t)
    (hφ : ∀ a : Fin M, HasGradientAt φ (φ' a) (x a T))
    (hmin : ∃ δ > 0, ∀ (u' : ℝ → 𝔤) (x' : Fin M → ℝ → 𝔤),
      ContinuousOn u' (Icc 0 T) → (∀ t ∈ Icc 0 T, ‖u' t - u t‖ < δ) →
      (∀ a : Fin M, x' a 0 = x a 0) →
      (∀ a : Fin M, ∀ t ∈ Icc 0 T, HasDerivAt (x' a) ⁅x' a t, u' t⁆ t) →
      adjointOrbitMLCost V φ T x u ≤ adjointOrbitMLCost V φ T x' u') :
    ∃ p : Fin M → ℝ → 𝔤, (∀ a : Fin M, p a T = -φ' a) ∧
      (∀ t ∈ Icc 0 T, u t = ∑ b : Fin M, ⁅p b t, x b t⁆) ∧
      (∀ a : Fin M, ∀ t ∈ Icc 0 T, HasDerivAt (x a) ⁅x a t, ∑ b : Fin M, ⁅p b t, x b t⁆⁆ t) ∧
      (∀ a : Fin M, ∀ t ∈ Icc 0 T,
        HasDerivAt (p a) (⁅p a t, ∑ b : Fin M, ⁅p b t, x b t⁆⁆ - gradient V (x a t)) t) := by
  have hx_c (a : Fin M) : ContinuousOn (x a) (Icc 0 T) :=
    fun t ht ↦ (hx a t ht).continuousAt.continuousWithinAt
  have hgradV_c (a : Fin M) : ContinuousOn (fun t ↦ gradient V (x a t)) (Icc 0 T) :=
    ((InnerProductSpace.toDual ℝ 𝔤).symm.continuous.comp
      (contDiff_one_iff_fderiv.mp hV).2).comp_continuousOn (hx_c a)
  choose p hp_term hp_d using fun a : Fin M ↦ exists_backward_adjoint hT hu (hgradV_c a) (-φ' a)
  have hp_c (a : Fin M) : ContinuousOn (p a) (Icc 0 T) :=
    fun t ht ↦ (hp_d a t ht).continuousAt.continuousWithinAt
  let v : ℝ → 𝔤 := fun t ↦ u t - ∑ b : Fin M, ⁅p b t, x b t⁆
  have hv : ContinuousOn v (Icc 0 T) := hu.sub (continuousOn_finsetSum Finset.univ fun b _ ↦
    (bracketCLM (𝔤 := 𝔤)).continuous₂.comp_continuousOn ((hp_c b).prodMk (hx_c b)))
  have hprops (a : Fin M) := pertTraj_props hinv hT hu hv (hx a)
  let J : ℝ → ℝ := fun ε ↦
    adjointOrbitMLCost V φ T (fun a ↦ pertTraj hT.le u v (x a 0) ε) (fun t ↦ u t + ε • v t)
  have hJ_eq (ε : ℝ) : J ε = (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖u t + ε • v t‖ ^ 2) +
      ∑ a : Fin M, ((∫ t in (0 : ℝ)..T, (-V (pertTraj hT.le u v (x a 0) ε t))) +
        φ (pertTraj hT.le u v (x a 0) ε T)) := by
    have h1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖u t + ε • v t‖ ^ 2) volume 0 T :=
      (((hu.add (hv.const_smul ε)).norm.pow 2).const_mul _).intervalIntegrable_of_Icc hT.le
    have h2a (a : Fin M) : IntervalIntegrable (fun t ↦ V (pertTraj hT.le u v (x a 0) ε t))
        volume 0 T := (hV.continuous.comp_continuousOn fun t ht ↦
      ((hprops a).2.1 ε t ht).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hT.le
    have h2 : IntervalIntegrable (fun t ↦ ∑ a : Fin M, V (pertTraj hT.le u v (x a 0) ε t))
        volume 0 T := by
      convert IntervalIntegrable.sum Finset.univ fun a _ ↦ h2a a using 1
      ext t; rw [Finset.sum_apply]
    simp only [J, adjointOrbitMLCost_apply, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_finsetSum fun a _ ↦ h2a a, Finset.sum_add_distrib,
      intervalIntegral.integral_neg, Finset.sum_neg_distrib]; ring
  have hJ_d : HasDerivAt J (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) 0 := by
    have hsum := (hasDerivAt_control_energy_variation hT hu hv).fun_add
      (HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        hasDerivAt_single_cost_variation hinv hT hV hu hv (hx a) (hφ a) (hp_term a) (hp_d a))
    rw [funext hJ_eq]; refine hsum.congr_deriv ?_
    have hint1 : IntervalIntegrable (fun t ↦ ⟪u t, v t⟫_ℝ) volume 0 T :=
      (hu.inner (𝕜 := ℝ) hv).intervalIntegrable_of_Icc hT.le
    have hint2a (a : Fin M) : IntervalIntegrable (fun t ↦ ⟪⁅p a t, x a t⁆, v t⟫_ℝ) volume 0 T :=
      (((bracketCLM (𝔤 := 𝔤)).continuous₂.comp_continuousOn
        ((hp_c a).prodMk (hx_c a))).inner (𝕜 := ℝ) hv).intervalIntegrable_of_Icc hT.le
    have hint2 : IntervalIntegrable (fun t ↦ ∑ a : Fin M, ⟪⁅p a t, x a t⁆, v t⟫_ℝ) volume 0 T := by
      convert IntervalIntegrable.sum Finset.univ fun a _ ↦ hint2a a using 1
      ext t; rw [Finset.sum_apply]
    rw [Finset.sum_neg_distrib, ← intervalIntegral.integral_finsetSum fun a _ ↦ hint2a a,
      ← sub_eq_add_neg, ← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [← sum_inner, ← inner_sub_left, ← real_inner_self_eq_norm_sq]
  obtain ⟨δ, hδ, hmin'⟩ := hmin
  obtain ⟨Mv, hMv0, hMv_bd⟩ := exists_norm_le_of_isCompact isCompact_Icc hv
  have hloc : IsLocalMin J 0 := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ)
      (show 0 < δ / (Mv + 1) by positivity)) fun ε hε ↦ ?_
    rw [dist_zero_right, Real.norm_eq_abs] at hε
    have hJ0 : J 0 = adjointOrbitMLCost V φ T x u := by
      simp only [J, adjointOrbitMLCost_apply, zero_smul, add_zero]; congr 1
      · refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT.le] at ht; congr 1
        exact Finset.sum_congr rfl fun a _ ↦ by rw [(hprops a).2.2.1 t ht]
      · exact Finset.sum_congr rfl fun a _ ↦ by rw [(hprops a).2.2.1 T ⟨hT.le, le_rfl⟩]
    rw [hJ0]
    refine hmin' (fun t ↦ u t + ε • v t) (fun a ↦ pertTraj hT.le u v (x a 0) ε)
      (hu.add (hv.const_smul ε)) (fun t ht ↦ ?_) (fun a ↦ (hprops a).1 ε)
      (fun a ↦ (hprops a).2.1 ε)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : |ε| * (Mv + 1) < δ := (lt_div_iff₀ (by linarith)).mp hε
    nlinarith [abs_nonneg ε, hMv_bd t ht]
  have hu_eq : ∀ t ∈ Icc 0 T, u t = ∑ b : Fin M, ⁅p b t, x b t⁆ := fun t ht ↦
    sub_eq_zero.mp (eq_zero_on_Icc_of_integral_norm_sq_eq_zero hT hv
      (by rw [← hJ_d.deriv]; exact hloc.deriv_eq_zero) t ht)
  exact ⟨p, hp_term, hu_eq, fun a t ht ↦ by rw [← hu_eq t ht]; exact hx a t ht,
    fun a t ht ↦ by rw [← hu_eq t ht]; exact hp_d a t ht⟩

/-- **Variational Maximum Principle on Adjoint Orbits (Theorem `op`, L1162–L1192).**
Single-trajectory specialization yielding `p T = -φ'`, `ṗ = ⁅p, u⁆ - ∇V(x)`, `u = ⁅p, x⁆`,
`ẋ = ⁅x, ⁅p, x⁆⁆`, and `ṗ = ⁅p, ⁅p, x⁆⁆ - ∇V(x)` on `[0, T]`. -/
theorem adjoint_orbit_variational_necessity (hinv : IsAdInvariantInner 𝔤)
    {T : ℝ} (hT : 0 < T) {V φ : 𝔤 → ℝ} (hV : ContDiff ℝ 1 V) {x u : ℝ → 𝔤} {φ' : 𝔤}
    (hu : ContinuousOn u (Icc 0 T)) (hx : ∀ t ∈ Icc 0 T, HasDerivAt x ⁅x t, u t⁆ t)
    (hφ : HasGradientAt φ φ' (x T))
    (hmin : ∃ δ > 0, ∀ (u' x' : ℝ → 𝔤), ContinuousOn u' (Icc 0 T) →
      (∀ t ∈ Icc 0 T, ‖u' t - u t‖ < δ) → x' 0 = x 0 →
      (∀ t ∈ Icc 0 T, HasDerivAt x' ⁅x' t, u' t⁆ t) →
      adjointOrbitCost V T x u + φ (x T) ≤ adjointOrbitCost V T x' u' + φ (x' T)) :
    ∃ p : ℝ → 𝔤, p T = -φ' ∧ (∀ t ∈ Icc 0 T, HasDerivAt p (⁅p t, u t⁆ - gradient V (x t)) t) ∧
      (∀ t ∈ Icc 0 T, u t = ⁅p t, x t⁆) ∧ (∀ t ∈ Icc 0 T, HasDerivAt x ⁅x t, ⁅p t, x t⁆⁆ t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p (⁅p t, ⁅p t, x t⁆⁆ - gradient V (x t)) t) := by
  obtain ⟨δ, hδ, hmin'⟩ := hmin
  obtain ⟨p, hp_term, hu_eq, hx_d, hp_d⟩ := multi_adjoint_orbit_variational_necessity (M := 1)
    hinv hT hV (x := fun _ ↦ x) (φ' := fun _ ↦ φ') hu (fun _ ↦ hx) (fun _ ↦ hφ)
    ⟨δ, hδ, fun u' x' hu' hclose hx0' hx' ↦ by
      simpa only [adjointOrbitMLCost_apply, adjointOrbitCost_apply, Fin.sum_univ_one] using
        hmin' u' (x' 0) hu' hclose (hx0' 0) (hx' 0)⟩
  have hu' : ∀ t ∈ Icc 0 T, u t = ⁅p 0 t, x t⁆ := fun t ht ↦ by simpa using hu_eq t ht
  have hp' : ∀ t ∈ Icc 0 T, HasDerivAt (p 0) (⁅p 0 t, ⁅p 0 t, x t⁆⁆ - gradient V (x t)) t :=
    fun t ht ↦ by simpa using hp_d 0 t ht
  exact ⟨p 0, hp_term 0, fun t ht ↦ by rw [hu' t ht]; exact hp' t ht, hu',
    fun t ht ↦ by simpa using hx_d 0 t ht, hp'⟩

/-- Variational necessity specialization of Theorem `op` to `V = brockettPotential n`
(Corollary `opb`, L1196–L1208). -/
theorem brockett_variational_necessity (hinv : IsAdInvariantInner 𝔤)
    {T : ℝ} (hT : 0 < T) (n : 𝔤) {φ : 𝔤 → ℝ} {x u : ℝ → 𝔤} {φ' : 𝔤}
    (hu : ContinuousOn u (Icc 0 T)) (hx : ∀ t ∈ Icc 0 T, HasDerivAt x ⁅x t, u t⁆ t)
    (hφ : HasGradientAt φ φ' (x T))
    (hmin : ∃ δ > 0, ∀ (u' x' : ℝ → 𝔤), ContinuousOn u' (Icc 0 T) →
      (∀ t ∈ Icc 0 T, ‖u' t - u t‖ < δ) → x' 0 = x 0 →
      (∀ t ∈ Icc 0 T, HasDerivAt x' ⁅x' t, u' t⁆ t) →
      adjointOrbitCost (brockettPotential n) T x u + φ (x T) ≤
        adjointOrbitCost (brockettPotential n) T x' u' + φ (x' T)) :
    ∃ p : ℝ → 𝔤, p T = -φ' ∧ (∀ t ∈ Icc 0 T, u t = ⁅p t, x t⁆) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt x ⁅x t, ⁅p t, x t⁆⁆ t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p (⁅p t, ⁅p t, x t⁆⁆ - ⁅n, ⁅n, x t⁆⁆) t) := by
  obtain ⟨p, hp_term, _, hu_eq, hx_d, hp_d⟩ := adjoint_orbit_variational_necessity hinv hT
    ((contDiff_brockettPotential n).of_le (by simp)) hu hx hφ hmin
  exact ⟨p, hp_term, hu_eq, hx_d, fun t ht ↦ by
    simpa only [(hasGradientAt_brockettPotential hinv n (x t)).gradient] using hp_d t ht⟩

/-- Specialization of `multi_adjoint_orbit_variational_necessity` to `V = brockettPotential n`
(repaired Corollary `opbm`, L1223–L1238). -/
theorem multi_brockett_variational_necessity {M : ℕ} (hinv : IsAdInvariantInner 𝔤)
    {T : ℝ} (hT : 0 < T) (n : 𝔤) {φ : 𝔤 → ℝ} {x : Fin M → ℝ → 𝔤} {u : ℝ → 𝔤} {φ' : Fin M → 𝔤}
    (hu : ContinuousOn u (Icc 0 T))
    (hx : ∀ a : Fin M, ∀ t ∈ Icc 0 T, HasDerivAt (x a) ⁅x a t, u t⁆ t)
    (hφ : ∀ a : Fin M, HasGradientAt φ (φ' a) (x a T))
    (hmin : ∃ δ > 0, ∀ (u' : ℝ → 𝔤) (x' : Fin M → ℝ → 𝔤), ContinuousOn u' (Icc 0 T) →
      (∀ t ∈ Icc 0 T, ‖u' t - u t‖ < δ) → (∀ a : Fin M, x' a 0 = x a 0) →
      (∀ a : Fin M, ∀ t ∈ Icc 0 T, HasDerivAt (x' a) ⁅x' a t, u' t⁆ t) →
      adjointOrbitMLCost (brockettPotential n) φ T x u ≤
        adjointOrbitMLCost (brockettPotential n) φ T x' u') :
    ∃ p : Fin M → ℝ → 𝔤, (∀ a : Fin M, p a T = -φ' a) ∧
      (∀ t ∈ Icc 0 T, u t = ∑ b : Fin M, ⁅p b t, x b t⁆) ∧
      (∀ a : Fin M, ∀ t ∈ Icc 0 T, HasDerivAt (x a) ⁅x a t, ∑ b : Fin M, ⁅p b t, x b t⁆⁆ t) ∧
      (∀ a : Fin M, ∀ t ∈ Icc 0 T,
        HasDerivAt (p a) (⁅p a t, ∑ b : Fin M, ⁅p b t, x b t⁆⁆ - ⁅n, ⁅n, x a t⁆⁆) t) := by
  obtain ⟨p, hp_term, hu_eq, hx_d, hp_d⟩ := multi_adjoint_orbit_variational_necessity hinv hT
    ((contDiff_brockettPotential n).of_le (by simp)) hu hx hφ hmin
  exact ⟨p, hp_term, hu_eq, hx_d, fun a t ht ↦ by
    simpa only [(hasGradientAt_brockettPotential hinv n (x a t)).gradient] using hp_d a t ht⟩

end FiniteDimHamiltonian

end HamiltonianSystems

/-! ### 4. Statement Discrepancy Counterexamples for Corollary `opbm` on `SoSpace 3` (`so(3)`) -/

section OpbmCounterexamples

private lemma hasGradientAt_half_norm_sq_add (c x : SoSpace 3) :
    HasGradientAt (fun z : SoSpace 3 ↦ (1 / 2 : ℝ) * ‖z + c‖ ^ 2) (x + c) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hadd : HasFDerivAt (fun z : SoSpace 3 ↦ z + c) (ContinuousLinearMap.id ℝ (SoSpace 3)) x := by
    simpa using ((ContinuousLinearMap.id ℝ (SoSpace 3)).hasFDerivAt (x := x)).fun_add
      (hasFDerivAt_const c x)
  refine (hasFDerivAt_half_norm_sq hadd).congr_fderiv ?_
  ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- **Statement discrepancy counterexample for Corollary `opbm` (missing shared-control sum,
L1228–L1236).**
On `SoSpace 3` with `M = 2`, `T = 1`, `n = 0`, `φ(x) = (1 / 2) ‖x + e₃‖²`, and antipodal initial
states `x¹(0) = e₁`, `x²(0) = -e₁`, `u* ≡ 0` is a global minimizer, yet NO costate `p` with
`p¹(1) = ±∇φ(x¹(1))` satisfies `ẋ¹ = ⁅x¹, ⁅p¹, x¹⁆⁆` at `t = 1`. -/
theorem opbm_counterexample_missing_sum :
    let φ : SoSpace 3 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z + so3E3‖ ^ 2
    let xStar : Fin 2 → ℝ → SoSpace 3 := ![fun _ ↦ so3E1, fun _ ↦ -so3E1]
    let uStar : ℝ → SoSpace 3 := fun _ ↦ 0
    (∀ z, 0 ≤ φ z) ∧
    (∀ a : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (xStar a) ⁅xStar a t, uStar t⁆ t) ∧
    (∀ (u : ℝ → SoSpace 3) (x : Fin 2 → ℝ → SoSpace 3),
      ContinuousOn u (Icc 0 1) → (∀ a : Fin 2, x a 0 = xStar a 0) →
      (∀ a : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (x a) ⁅x a t, u t⁆ t) →
      adjointOrbitMLCost (brockettPotential 0) φ 1 xStar uStar ≤
        adjointOrbitMLCost (brockettPotential 0) φ 1 x u) ∧
    (¬ ∃ p : Fin 2 → ℝ → SoSpace 3,
      (p 0 1 = gradient φ (xStar 0 1) ∨ p 0 1 = -gradient φ (xStar 0 1)) ∧
      HasDerivAt (xStar 0) ⁅xStar 0 1, ⁅p 0 1, xStar 0 1⁆⁆ 1) := by
  dsimp only; set φ : SoSpace 3 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z + so3E3‖ ^ 2
  set xStar : Fin 2 → ℝ → SoSpace 3 := ![fun _ ↦ so3E1, fun _ ↦ -so3E1]
  set uStar : ℝ → SoSpace 3 := fun _ ↦ 0; have hinv := isAdInvariantInner_soSpace 3
  have hbrock0 (z : SoSpace 3) : brockettPotential 0 z = 0 := by simp [brockettPotential_apply]
  refine ⟨fun z ↦ by positivity, fun a t _ ↦ by
      fin_cases a <;> simpa [xStar, uStar] using hasDerivAt_const t _,
    fun u x _ hx0 hx ↦ ?_, ?_⟩
  · have hsum_zero : x 0 1 + x 1 1 = 0 := by
      have hn := adjoint_orbit_norm_const hinv zero_le_one (x := fun s ↦ x 0 s + x 1 s) (u := u)
        (fun t ht ↦ by simpa only [add_lie] using (hx 0 t ht).fun_add (hx 1 t ht))
        1 ⟨zero_le_one, le_rfl⟩
      rw [show x 0 0 + x 1 0 = 0 by simp [hx0 0, hx0 1, xStar], norm_zero] at hn
      exact norm_eq_zero.mp hn
    have hnx0 : ‖x 0 1‖ = 1 := by
      have hn := adjoint_orbit_norm_const hinv zero_le_one (hx 0) 1 ⟨zero_le_one, le_rfl⟩
      rw [hx0 0] at hn; simpa [xStar] using hn
    have hterm_x : ∑ a : Fin 2, φ (x a 1) = 2 := by
      rw [Fin.sum_univ_two, eq_neg_of_add_eq_zero_right hsum_zero]
      simp only [φ, norm_add_sq_real, norm_neg, hnx0, so3_norm_e3, inner_neg_left]; ring
    have hterm_star : ∑ a : Fin 2, φ (xStar a 1) = 2 := by
      rw [Fin.sum_univ_two]
      simp only [φ, xStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_add_sq_real, norm_neg, so3_norm_e1, so3_norm_e3, inner_neg_left, so3_inner_e1_e3]
      norm_num
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * ‖u t‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
    simp only [adjointOrbitMLCost_apply, hbrock0, Finset.sum_const_zero, sub_zero, hterm_x,
      hterm_star, uStar, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, intervalIntegral.integral_zero]; linarith
  · rintro ⟨p, hp_sign, hderiv⟩
    have hgrad : gradient φ (xStar 0 1) = so3E1 + so3E3 :=
      (hasGradientAt_half_norm_sq_add so3E3 so3E1).gradient
    have heq : ⁅xStar 0 1, ⁅p 0 1, xStar 0 1⁆⁆ = 0 :=
      hderiv.unique (by simpa [xStar] using hasDerivAt_const (1 : ℝ) so3E1)
    have hne : so3E3 ≠ 0 := fun h ↦ by have := congrArg norm h; simp [so3_norm_e3] at this
    rcases hp_sign with hp | hp <;> rw [hp, hgrad] at heq
    · simp only [xStar, Matrix.cons_val_zero, add_lie, lie_self, zero_add, so3E3_lie_so3E1,
        so3E1_lie_so3E2] at heq; exact hne heq
    · simp only [xStar, Matrix.cons_val_zero, neg_lie, add_lie, lie_self, zero_add, so3E3_lie_so3E1,
        lie_neg, so3E1_lie_so3E2, neg_eq_zero] at heq; exact hne heq

private lemma cauchy_schwarz_unit_interval {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (f t) ^ 2 := by
  set c : ℝ := ∫ t in (0 : ℝ)..1, f t
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have h1 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun t ↦ 2 * c * f t) volume 0 1 :=
    (hf.const_mul (2 * c)).intervalIntegrable_of_Icc zero_le_one
  have hexp : ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 = (∫ t in (0 : ℝ)..1, (f t) ^ 2) - c ^ 2 := by
    simp_rw [show ∀ t, (f t - c) ^ 2 = ((f t) ^ 2 - 2 * c * f t) + c ^ 2 from fun _ ↦ by ring]
    rw [intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul, one_mul, c]; ring
  linarith

private lemma spherical_arcsin_bound_so3 {u x : ℝ → SoSpace 3}
    (hu : ContinuousOn u (Icc 0 1)) (hx0 : x 0 = so3E1)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x ⁅x t, u t⁆ t) :
    |Real.arcsin ⟪x 1, so3E3⟫_ℝ| ≤ ∫ t in (0 : ℝ)..1, ‖u t‖ := by
  have hinv := isAdInvariantInner_soSpace 3
  have hnx : ∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ = 1 := fun t ht ↦ by
    have h := adjoint_orbit_norm_const hinv zero_le_one hx t ht; rwa [hx0, so3_norm_e1] at h
  let s : ℝ → ℝ := fun t ↦ ⟪x t, so3E3⟫_ℝ
  have hs0 : s 0 = 0 := by simp only [s, hx0]; exact so3_inner_e1_e3
  have hs_le : ∀ t ∈ Icc (0 : ℝ) 1, |s t| ≤ 1 := fun t ht ↦
    (abs_real_inner_le_norm _ _).trans_eq (by rw [hnx t ht, so3_norm_e3, mul_one])
  have hs_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt s ⟪⁅x t, u t⁆, so3E3⟫_ℝ t := fun t ht ↦ by
    simpa only [inner_zero_right, zero_add] using (hx t ht).inner ℝ (hasDerivAt_const t so3E3)
  have hs'_bd : ∀ t ∈ Icc (0 : ℝ) 1, |⟪⁅x t, u t⁆, so3E3⟫_ℝ| ≤ ‖u t‖ * √(1 - (s t) ^ 2) := by
    intro t ht
    have hnp : ‖so3E3 - s t • x t‖ = √(1 - (s t) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, so3_norm_e3, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnx t ht, real_inner_comm (x t) so3E3]
      congr 1; simp only [s]; ring
    rw [show ⟪⁅x t, u t⁆, so3E3⟫_ℝ = ⟪⁅x t, u t⁆, so3E3 - s t • x t⟫_ℝ by
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x t) ⁅x t, u t⁆,
        inner_lie_self_eq_zero hinv, mul_zero, sub_zero]]
    calc |⟪⁅x t, u t⁆, so3E3 - s t • x t⟫_ℝ|
        ≤ ‖⁅x t, u t⁆‖ * ‖so3E3 - s t • x t‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖x t‖ * ‖u t‖) * √(1 - (s t) ^ 2) := by
          rw [hnp]; exact mul_le_mul_of_nonneg_right (so3_norm_lie_le _ _) (Real.sqrt_nonneg _)
      _ = ‖u t‖ * √(1 - (s t) ^ 2) := by rw [hnx t ht, one_mul]
  have hx_c : ContinuousOn x (Icc 0 1) := fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  have hreg : ∀ r ∈ Ioo (0 : ℝ) 1, |Real.arcsin (r * s 1)| ≤ ∫ t in (0 : ℝ)..1, ‖u t‖ := by
    intro r hr
    let g' : ℝ → ℝ := fun t ↦ (1 / √(1 - (r * s t) ^ 2)) * (r * ⟪⁅x t, u t⁆, so3E3⟫_ℝ)
    have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hdp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < √(1 - (r * s t) ^ 2) := fun t ht ↦ Real.sqrt_pos.mpr <| by
      have hst2 : (s t) ^ 2 ≤ 1 := by
        simpa using sq_le_sq.mpr (by simpa using hs_le t ht : |s t| ≤ |1|)
      nlinarith [hr2, hst2, sq_nonneg r, sq_nonneg (s t)]
    have hg_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ Real.arcsin (r * s τ)) (g' t) t := by
      intro t ht
      have hrs : |r * s t| < 1 := by
        rw [abs_mul, abs_of_pos hr.1]
        exact (mul_le_of_le_one_right hr.1.le (hs_le t ht)).trans_lt hr.2
      exact (Real.hasDerivAt_arcsin (fun h ↦ by rw [h, abs_neg, abs_one] at hrs; linarith)
        (fun h ↦ by rw [h, abs_one] at hrs; linarith)).comp t ((hs_d t ht).const_mul r)
    have hg'_c : ContinuousOn g' (Icc 0 1) :=
      (continuousOn_const.div ((continuousOn_const.sub
        (((hx_c.inner (𝕜 := ℝ) continuousOn_const).const_mul r).pow 2)).sqrt)
        fun t ht ↦ (hdp t ht).ne').mul
        ((((bracketCLM (𝔤 := SoSpace 3)).continuous₂.comp_continuousOn
          (hx_c.prodMk hu)).inner (𝕜 := ℝ) continuousOn_const).const_mul r)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hg_d t (by rwa [uIcc_of_le zero_le_one] at ht))
      (hg'_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, |g' t| ≤ ‖u t‖ := fun t ht ↦ by
      have hsr : r * √(1 - (s t) ^ 2) ≤ √(1 - (r * s t) ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq hr.1.le, ← Real.sqrt_mul (sq_nonneg r)]
        exact Real.sqrt_le_sqrt (by nlinarith [hr2, sq_nonneg (s t)])
      simp only [g', one_div, abs_mul, abs_inv, abs_of_pos (hdp t ht), abs_of_pos hr.1]
      rw [inv_mul_le_iff₀ (hdp t ht)]
      exact ((mul_le_mul_of_nonneg_left (hs'_bd t ht) hr.1.le).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hsr (norm_nonneg _)).trans_eq (mul_comm _ _))
    calc |Real.arcsin (r * s 1)| = |∫ t in (0 : ℝ)..1, g' t| := by rw [hftc]; simp [hs0]
      _ ≤ ∫ t in (0 : ℝ)..1, |g' t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖u t‖ := intervalIntegral.integral_mono_on zero_le_one
          (hg'_c.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          (hu.norm.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hbd
  simpa only [Function.comp_apply, Pi.mul_apply, id_eq, one_mul, s] using le_of_tendsto
    (((Real.continuous_arcsin.comp
      (continuous_id.mul continuous_const)).abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) hreg)

/-- **Statement discrepancy counterexample for Corollary `opbm` (wrong terminal costate sign,
L1235).**
On `SoSpace 3` with `M = 1`, `T = 1`, `n = 0`, `φ(x) = (1 / 2) ‖x + e₃‖²`, and `x(0) = e₁`,
`u*(t) ≡ β₀ • e₂` (with `β₀ ∈ (-π / 2, 0)`, `β₀ + cos β₀ = 0`) is a global minimizer, yet NO
costate `p` with `p(1) = +∇φ(x*(1))` satisfies `ẋ* = ⁅x*, ⁅p, x*⁆⁆` at `1` (while `-∇φ` does). -/
theorem opbm_counterexample_terminal_sign :
    let φ : SoSpace 3 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z + so3E3‖ ^ 2
    ∃ (β₀ : ℝ) (xStar : Fin 1 → ℝ → SoSpace 3) (uStar : ℝ → SoSpace 3),
      β₀ ∈ Ioo (-(Real.pi / 2)) 0 ∧ β₀ + Real.cos β₀ = 0 ∧ xStar 0 0 = so3E1 ∧ (∀ z, 0 ≤ φ z) ∧
      (∀ t : ℝ, HasDerivAt (xStar 0) ⁅xStar 0 t, uStar t⁆ t) ∧
      (∀ (u : ℝ → SoSpace 3) (x : Fin 1 → ℝ → SoSpace 3),
        ContinuousOn u (Icc 0 1) → x 0 0 = so3E1 →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (x 0) ⁅x 0 t, u t⁆ t) →
        adjointOrbitMLCost (brockettPotential 0) φ 1 xStar uStar ≤
          adjointOrbitMLCost (brockettPotential 0) φ 1 x u) ∧
      (¬ ∃ p : Fin 1 → ℝ → SoSpace 3, p 0 1 = gradient φ (xStar 0 1) ∧
        HasDerivAt (xStar 0) ⁅xStar 0 1, ⁅p 0 1, xStar 0 1⁆⁆ 1) ∧
      (∃ p : Fin 1 → ℝ → SoSpace 3, p 0 1 = -gradient φ (xStar 0 1) ∧
        HasDerivAt (xStar 0) ⁅xStar 0 1, ⁅p 0 1, xStar 0 1⁆⁆ 1) := by
  dsimp only; set φ : SoSpace 3 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z + so3E3‖ ^ 2
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := intermediate_value_Ioo (neg_nonpos.mpr hpi.le)
    (f := fun β ↦ β + Real.cos β) (continuous_id.add Real.continuous_cos).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨by rw [Real.cos_neg, Real.cos_pi_div_two]; linarith, by simp⟩)
  let uStar : ℝ → SoSpace 3 := fun _ ↦ β₀ • so3E2
  let xStar : Fin 1 → ℝ → SoSpace 3 := fun _ t ↦
    Real.cos (β₀ * t) • so3E1 + Real.sin (β₀ * t) • so3E3
  have h32 : ⁅so3E3, so3E2⁆ = -so3E1 := by rw [← lie_skew, so3E2_lie_so3E3]
  have hxStar_d (t : ℝ) : HasDerivAt (xStar 0) ⁅xStar 0 t, uStar t⁆ t := by
    refine ((((Real.hasDerivAt_cos (β₀ * t)).comp t ((hasDerivAt_id t).const_mul β₀)).smul_const
      so3E1).fun_add (((Real.hasDerivAt_sin (β₀ * t)).comp t
        ((hasDerivAt_id t).const_mul β₀)).smul_const so3E3)).congr_deriv ?_
    simp only [xStar, uStar, add_lie, smul_lie, lie_smul, so3E1_lie_so3E2, h32, smul_neg, mul_one]
    module
  have hbrock0 (z : SoSpace 3) : brockettPotential 0 z = 0 := by simp [brockettPotential_apply]
  have hcost_star : adjointOrbitMLCost (brockettPotential 0) φ 1 xStar uStar =
      (1 / 2 : ℝ) * β₀ ^ 2 + 1 + Real.sin β₀ := by
    simp only [adjointOrbitMLCost_apply, hbrock0, Finset.sum_const_zero, sub_zero, Fin.sum_univ_one,
      uStar, norm_smul, Real.norm_eq_abs, so3_norm_e2, mul_one, sq_abs,
      intervalIntegral.integral_const, smul_eq_mul, one_mul, φ, xStar]
    rw [show Real.cos β₀ • so3E1 + Real.sin β₀ • so3E3 + so3E3 =
        Real.cos β₀ • so3E1 + (Real.sin β₀ + 1) • so3E3 by rw [add_smul, one_smul]; abel,
      norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, so3_norm_e1,
      so3_norm_e3, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      so3_inner_e1_e3]; nlinarith [Real.sin_sq_add_cos_sq β₀]
  have hh_min : ∀ α : ℝ, (1 / 2 : ℝ) * β₀ ^ 2 + 1 + Real.sin β₀ ≤
      (1 / 2 : ℝ) * α ^ 2 + 1 + Real.sin α := by
    let h : ℝ → ℝ := fun α ↦ (1 / 2 : ℝ) * α ^ 2 + 1 + Real.sin α
    have hh_d (α : ℝ) : HasDerivAt h (α + Real.cos α) α :=
      ((((hasDerivAt_pow 2 α).const_mul (1 / 2 : ℝ)).fun_add (hasDerivAt_const α (1 : ℝ))).fun_add
        (Real.hasDerivAt_sin α)).congr_deriv (by ring)
    have hh'_d (α : ℝ) : HasDerivAt (fun τ ↦ τ + Real.cos τ) (1 - Real.sin α) α :=
      ((hasDerivAt_id α).fun_add (Real.hasDerivAt_cos α)).congr_deriv (by ring)
    have hh'_mono : Monotone (fun τ ↦ τ + Real.cos τ) :=
      monotone_of_deriv_nonneg (fun α ↦ (hh'_d α).differentiableAt)
        fun α ↦ by rw [(hh'_d α).deriv]; linarith [Real.sin_le_one α]
    intro α; rcases le_total β₀ α with hle | hle
    · exact monotoneOn_of_deriv_nonneg (convex_Ici β₀)
        (fun t _ ↦ (hh_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hh_d t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hh_d t).deriv]; simpa [hβ₀_eq] using hh'_mono (interior_subset ht))
        self_mem_Ici hle hle
    · exact antitoneOn_of_deriv_nonpos (convex_Iic β₀)
        (fun t _ ↦ (hh_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hh_d t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hh_d t).deriv]; simpa [hβ₀_eq] using hh'_mono (interior_subset ht))
        hle self_mem_Iic hle
  have hcos_pos : 0 < Real.cos β₀ := Real.cos_pos_of_mem_Ioo ⟨hβ₀_mem.1, hβ₀_mem.2.trans hpi⟩
  have hbr_grad : ⁅gradient φ (xStar 0 1), xStar 0 1⁆ = (-β₀) • so3E2 := by
    rw [(hasGradientAt_half_norm_sq_add so3E3 (xStar 0 1)).gradient, add_lie, lie_self, zero_add]
    simp only [xStar, mul_one, lie_add, lie_smul, lie_self, smul_zero, add_zero, so3E3_lie_so3E1]
    congr 1; linarith
  refine ⟨β₀, xStar, uStar, hβ₀_mem, hβ₀_eq, by simp [xStar], fun _ ↦ by positivity,
    hxStar_d, ?_, ?_, ?_⟩
  · intro u x hu hx0 hx
    have hnx1 : ‖x 0 1‖ = 1 := by
      simpa [hx0] using adjoint_orbit_norm_const (isAdInvariantInner_soSpace 3) zero_le_one hx 1
        ⟨zero_le_one, le_rfl⟩
    set α : ℝ := Real.arcsin ⟪x 0 1, so3E3⟫_ℝ
    have hs_le : |⟪x 0 1, so3E3⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [hnx1, so3_norm_e3, mul_one])
    have hα_sq : α ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2 :=
      ((sq_abs α).symm.trans_le (pow_le_pow_left₀ (abs_nonneg α)
        (spherical_arcsin_bound_so3 hu hx0 hx) 2)).trans (cauchy_schwarz_unit_interval hu.norm)
    have hphi : φ (x 0 1) = 1 + Real.sin α := by
      simp only [φ]; rw [norm_add_sq_real, hnx1, so3_norm_e3,
        Real.sin_arcsin (neg_le_of_abs_le hs_le) (le_of_abs_le hs_le)]; ring
    rw [hcost_star]
    simp only [adjointOrbitMLCost_apply, hbrock0, Finset.sum_const_zero, sub_zero, Fin.sum_univ_one,
      hphi, intervalIntegral.integral_const_mul]; linarith [hh_min α]
  · rintro ⟨p, hp_pos, hderiv⟩
    have heq : -⁅xStar 0 1, β₀ • so3E2⁆ = ⁅xStar 0 1, β₀ • so3E2⁆ := by
      have h := hderiv.unique (hxStar_d 1); rwa [hp_pos, hbr_grad, neg_smul, lie_neg] at h
    have h0 : ⁅xStar 0 1, β₀ • so3E2⁆ = 0 :=
      (smul_eq_zero.mp (show (2 : ℝ) • ⁅xStar 0 1, β₀ • so3E2⁆ = 0 by
        rw [two_smul ℝ]; exact add_eq_zero_iff_neg_eq.mpr heq)).resolve_left two_ne_zero
    have hcomp : ⟪⁅xStar 0 1, β₀ • so3E2⁆, so3E3⟫_ℝ = β₀ * Real.cos β₀ := by
      simp only [xStar, mul_one, add_lie, smul_lie, lie_smul, so3E1_lie_so3E2, h32,
        inner_add_left, real_inner_smul_left, inner_neg_left, so3_inner_e3_e3, so3_inner_e1_e3]
      ring
    exact (mul_ne_zero hβ₀_mem.2.ne hcos_pos.ne') (by rw [← hcomp, h0, inner_zero_left])
  · refine ⟨fun _ _ ↦ -gradient φ (xStar 0 1), rfl, ?_⟩
    rw [neg_lie, hbr_grad, ← neg_smul, neg_neg]; exact hxStar_d 1

/-- **Statement discrepancy counterexample for double-bracket linear terminal cost (`M ≥ 2`,
L1241–L1244).**
On `SoSpace 3` with `M = 2`, `n = so3E3`, `x⁰ ≡ so3E1`, `x¹ ≡ so3E1 + so3E2`, and `φ(z) = ⟪z, n⟫_ℝ`,
`φ` is not `ℝ⁺`-valued (`φ(-n) = -1 < 0`) as assumed at L1215, and under the coupled ML control
`u*(t) = ∑ b, ⁅pᵇ(t), xᵇ(t)⁆`, setting `pᵃ ≡ -n` gives `pᵃ(T) = -∇φ(xᵃ(T))` yet fails both the
coupled costate equation (`⁅p⁰, u*⁆ - ⁅n, ⁅n, x⁰⁆⁆ = -(e₁ + e₂) ≠ 0`, so `ṗ⁰ = 0` is violated)
and the single-trajectory double-bracket velocity (`⁅x⁰, u*⁆ = -2 e₃ ≠ -e₃ = ⁅x⁰, ⁅x⁰, n⁆⁆`). -/
theorem opbm_counterexample_double_bracket_multi (T : ℝ) :
    let n : SoSpace 3 := so3E3
    let φ : SoSpace 3 → ℝ := fun z ↦ ⟪z, n⟫_ℝ
    let x : Fin 2 → ℝ → SoSpace 3 := ![fun _ ↦ so3E1, fun _ ↦ so3E1 + so3E2]
    let p : Fin 2 → ℝ → SoSpace 3 := fun _ _ ↦ -n
    let uStar : ℝ → SoSpace 3 := fun t ↦ ∑ b : Fin 2, ⁅p b t, x b t⁆
    φ (-n) < 0 ∧
    (∀ a : Fin 2, p a T = -gradient φ (x a T)) ∧
    (∀ t : ℝ, ⁅p 0 t, uStar t⁆ - ⁅n, ⁅n, x 0 t⁆⁆ = -(so3E1 + so3E2) ∧
      ⁅p 0 t, uStar t⁆ - ⁅n, ⁅n, x 0 t⁆⁆ ≠ 0 ∧
      ¬ HasDerivAt (p 0) (⁅p 0 t, uStar t⁆ - ⁅n, ⁅n, x 0 t⁆⁆) t) ∧
    (∀ t : ℝ, ⁅x 0 t, uStar t⁆ = (-2 : ℝ) • so3E3 ∧
      ⁅x 0 t, ⁅x 0 t, n⁆⁆ = -so3E3 ∧
      ⁅x 0 t, uStar t⁆ ≠ ⁅x 0 t, ⁅x 0 t, n⁆⁆) := by
  dsimp only; set n : SoSpace 3 := so3E3; set φ : SoSpace 3 → ℝ := fun z ↦ ⟪z, n⟫_ℝ
  set x : Fin 2 → ℝ → SoSpace 3 := ![fun _ ↦ so3E1, fun _ ↦ so3E1 + so3E2]
  set p : Fin 2 → ℝ → SoSpace 3 := fun _ _ ↦ -n
  set uStar : ℝ → SoSpace 3 := fun t ↦ ∑ b : Fin 2, ⁅p b t, x b t⁆
  have hgrad (z : SoSpace 3) : gradient φ z = n := by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    rw [show φ = InnerProductSpace.toDual ℝ (SoSpace 3) n from
      funext fun y ↦ by simp [φ, InnerProductSpace.toDual_apply_apply, real_inner_comm]]
    exact (InnerProductSpace.toDual ℝ (SoSpace 3) n).hasFDerivAt
  have h32 : ⁅so3E3, so3E2⁆ = -so3E1 := by rw [← lie_skew, so3E2_lie_so3E3]
  have h13 : ⁅so3E1, so3E3⁆ = -so3E2 := by rw [← lie_skew, so3E3_lie_so3E1]
  have hu (t : ℝ) : uStar t = so3E1 - (2 : ℝ) • so3E2 := by
    simp only [uStar, Fin.sum_univ_two, p, x, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_lie, lie_add, so3E3_lie_so3E1, h32]
    module
  have hc (t : ℝ) : ⁅p 0 t, uStar t⁆ - ⁅n, ⁅n, x 0 t⁆⁆ = -(so3E1 + so3E2) := by
    rw [hu t]; simp only [p, x, n, Matrix.cons_val_zero, neg_lie, lie_sub, lie_smul,
      so3E3_lie_so3E1, h32]
    module
  have hne12 : -(so3E1 + so3E2) ≠ 0 := fun h ↦ by
    have h1 := congr_arg (fun z : SoSpace 3 ↦ ⟪z, so3E1⟫_ℝ) h
    simp only [inner_neg_left, inner_add_left, so3_inner_e1_e1, so3_inner_e2_e1,
      inner_zero_left] at h1
    norm_num at h1
  have hdx1 (t : ℝ) : ⁅x 0 t, uStar t⁆ = (-2 : ℝ) • so3E3 := by
    rw [hu t]; simp only [x, Matrix.cons_val_zero, lie_sub, lie_self, zero_sub, lie_smul,
      so3E1_lie_so3E2]
    module
  have hdx2 (t : ℝ) : ⁅x 0 t, ⁅x 0 t, n⁆⁆ = -so3E3 := by
    simp only [x, n, Matrix.cons_val_zero, h13, lie_neg, so3E1_lie_so3E2]
  have hne3 : (-2 : ℝ) • so3E3 ≠ -so3E3 := fun h ↦ by
    have h3 := congr_arg (fun z : SoSpace 3 ↦ ⟪z, so3E3⟫_ℝ) h
    simp only [real_inner_smul_left, inner_neg_left, so3_inner_e3_e3, mul_one] at h3
    linarith
  refine ⟨by simp only [n, inner_neg_left, so3_inner_e3_e3]; norm_num,
    fun a ↦ by simp only [hgrad],
    fun t ↦ ⟨hc t, (hc t).symm ▸ hne12, fun hd ↦ hne12 ?_⟩,
    fun t ↦ ⟨hdx1 t, hdx2 t, (hdx1 t).symm ▸ (hdx2 t).symm ▸ hne3⟩⟩
  rw [← hc t]; exact hd.unique (hasDerivAt_const t (-n))

end OpbmCounterexamples

end Papers.arxiv_2404_06556
