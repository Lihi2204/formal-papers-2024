module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.ContinuumKinematics
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.RCLike.Basic

/-!
# Projected Newton-Armijo Closest-Point Optimization on `[0, L]²`

This file formalizes under standard Lean axioms Section 4.2 (`\eqref{eq:NewtonMin}`) and
Appendix B.2 (`\label{sec:Newton}`, `\eqref{eq:NewtG}`, Steps 1–5) of Maxian and Donev
(`arXiv:2408.15913v3`, initial submission `arXiv:2408.15913v1`): the squared inter-fiber
distance objective, its analytical gradient and Fréchet derivative, eigenvalue-clamped symmetric
positive-definite inverse Hessian modification (together with a counterexample to the literal
printed formula in Step 2), active boundary index sets and reduced directions, Euclidean step-norm
capping (`‖WithLp.toLp 2 p‖ ≤ 0.1 * L`), box projection onto `[0, L]²` (identified with
`BoxProjection.extendedEuclideanBoxProj`), and finite Armijo backtracking step termination with
strict objective decrease.

## Main declarations

* `Papers.arxiv_2408_15913.sqDistObjective`, `Papers.arxiv_2408_15913.sqDistGrad`,
  `Papers.arxiv_2408_15913.sqDistFDerivCLM`,
  `Papers.arxiv_2408_15913.hasFDerivAt_sqDistObjective`:
  squared-distance objective and exact gradient/Fréchet derivative.
* `Papers.arxiv_2408_15913.modifiedNewtonInvHess`,
  `Papers.arxiv_2408_15913.posDef_modifiedNewtonInvHess`,
  `Papers.arxiv_2408_15913.modifiedNewtonInvHessPaperFormula`,
  `Papers.arxiv_2408_15913.modifiedNewtonInvHess_paperFormula_counterexample`:
  eigenvalue-clamped modified inverse Hessian, strict positive-definiteness, and counterexample
  to the printed Step 2 replacement rule.
* `Papers.arxiv_2408_15913.newtonBoundarySet`,
  `Papers.arxiv_2408_15913.newtonReducedGrad`,
  `Papers.arxiv_2408_15913.newtonReducedInvHess`,
  `Papers.arxiv_2408_15913.newtonRawDirection`,
  `Papers.arxiv_2408_15913.cappedNewtonDirection`,
  `Papers.arxiv_2408_15913.norm_cappedNewtonDirection_le`,
  `Papers.arxiv_2408_15913.exists_pos_smul_cappedNewtonDirection`:
  active boundary set, reduced operators, and Euclidean step-norm-capped descent direction.
* `Papers.arxiv_2408_15913.boxProject`,
  `Papers.arxiv_2408_15913.boxProject_eq_extendedEuclideanBoxProj`,
  `Papers.arxiv_2408_15913.satisfiesArmijo`,
  `Papers.arxiv_2408_15913.exists_dyadic_armijo_step`,
  `Papers.arxiv_2408_15913.exists_projectedNewton_armijo_step`:
  box projection, equivalence with `BoxProjection.extendedEuclideanBoxProj`, Armijo sufficient
  decrease, and full Steps 1–5 projected Newton-Armijo step.

## Source correspondence

* Section 4.2 (`\label{sec:SterSeg}`, `\eqref{eq:NewtonMin}`, Step 4) and Appendix B.2
  (`\label{sec:Newton}`, `\eqref{eq:NewtG}`, Steps 1–5).

## Formalization notes

* In Appendix B.2 Step 2 (`NonLocalHydroTemporal.tex:1136`,
  `arXiv:2408.15913v3` and `arXiv:2408.15913v3`), when $\lambda_{\min} < \lambda_{\max} /
  \kappa_{\max}$, the printed formula sets $\lambda_{\min}^* \leftarrow \kappa_{\max}
  \lambda_{\max}$
  instead of the condition-number floor $\lambda_{\min}^* \leftarrow \lambda_{\max} / \kappa_{\max}$
  (`modifiedNewtonInvHess`). `modifiedNewtonInvHessPaperFormula` formalizes the literal printed
  rule, and `modifiedNewtonInvHess_paperFormula_counterexample` proves that it differs from
  `modifiedNewtonInvHess` on `H = Matrix.diagonal ![(4 : ℝ), 1]` with `κ_max = 2` (traces
  `3 / 8` vs `3 / 4`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace Gradient Topology

namespace Papers.arxiv_2408_15913

/-! ### 1. Squared-Distance Objective and Analytical Gradient -/

/-- Squared inter-fiber distance objective `D(s_0, s_1) = ‖X_i(s_0) - X_j(s_1)‖²`. -/
def sqDistObjective (X_i X_j : ℝ → Vec3) (s : Fin 2 → ℝ) : ℝ := ‖X_i (s 0) - X_j (s 1)‖ ^ 2

/-- Unfolding identity for `sqDistObjective`. -/
@[simp, grind =]
theorem sqDistObjective_apply (X_i X_j : ℝ → Vec3) (s : Fin 2 → ℝ) :
    sqDistObjective X_i X_j s = ‖X_i (s 0) - X_j (s 1)‖ ^ 2 := by
  unfold sqDistObjective; rfl

/-- Analytical gradient vector `g(s) = ∇ D(s) ∈ ℝ²` (`\eqref{eq:NewtG}`). -/
def sqDistGrad (X_i X_j : ℝ → Vec3) (s : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * ⟪X_i (s 0), deriv X_i (s 0)⟫ - 2 * ⟪deriv X_i (s 0), X_j (s 1)⟫,
    2 * ⟪X_j (s 1), deriv X_j (s 1)⟫ - 2 * ⟪deriv X_j (s 1), X_i (s 0)⟫]

/-- First component of `sqDistGrad`. -/
@[simp, grind =]
theorem sqDistGrad_zero (X_i X_j : ℝ → Vec3) (s : Fin 2 → ℝ) :
    sqDistGrad X_i X_j s 0 =
      2 * ⟪X_i (s 0), deriv X_i (s 0)⟫ - 2 * ⟪deriv X_i (s 0), X_j (s 1)⟫ := by
  unfold sqDistGrad; rfl

/-- Second component of `sqDistGrad`. -/
@[simp, grind =]
theorem sqDistGrad_one (X_i X_j : ℝ → Vec3) (s : Fin 2 → ℝ) :
    sqDistGrad X_i X_j s 1 =
      2 * ⟪X_j (s 1), deriv X_j (s 1)⟫ - 2 * ⟪deriv X_j (s 1), X_i (s 0)⟫ := by
  unfold sqDistGrad; rfl

/-- Continuous linear functional `v ↦ sqDistGrad X_i X_j s ⬝ᵥ v`. -/
def sqDistFDerivCLM (X_i X_j : ℝ → Vec3) (s : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (sqDistGrad X_i X_j s 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
    (sqDistGrad X_i X_j s 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)

/-- Evaluation of `sqDistFDerivCLM` as a dot product with `sqDistGrad`. -/
@[simp, grind =]
theorem sqDistFDerivCLM_apply (X_i X_j : ℝ → Vec3) (s v : Fin 2 → ℝ) :
    sqDistFDerivCLM X_i X_j s v = sqDistGrad X_i X_j s ⬝ᵥ v := by
  simp [sqDistFDerivCLM, dotProduct]

/-- Fréchet differentiability of `sqDistObjective` at `s` for differentiable centerlines. -/
theorem hasFDerivAt_sqDistObjective {X_i X_j : ℝ → Vec3} {s : Fin 2 → ℝ}
    (hXi : DifferentiableAt ℝ X_i (s 0)) (hXj : DifferentiableAt ℝ X_j (s 1)) :
    HasFDerivAt (sqDistObjective X_i X_j) (sqDistFDerivCLM X_i X_j s) s := by
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) s :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) s :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hcomp_i : HasFDerivAt (fun x : Fin 2 → ℝ => X_i (x 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv X_i (s 0))).comp
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))) s :=
    hXi.hasDerivAt.hasFDerivAt.comp s hp0
  have hcomp_j : HasFDerivAt (fun x : Fin 2 → ℝ => X_j (x 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv X_j (s 1))).comp
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))) s :=
    hXj.hasDerivAt.hasFDerivAt.comp s hp1
  refine (hcomp_i.sub hcomp_j).norm_sq.congr_fderiv ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, Pi.sub_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    innerSL_apply_apply, sqDistFDerivCLM_apply, dotProduct, Fin.sum_univ_two, sqDistGrad_zero,
    sqDistGrad_one, nsmul_eq_mul, Nat.cast_ofNat]
  rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_left, inner_sub_left,
    real_inner_comm (X_j (s 1)) (deriv X_i (s 0)), real_inner_comm (X_i (s 0)) (deriv X_j (s 1))]
  ring

/-- Partial derivative with respect to `s_0` matches the first entry of `sqDistGrad`. -/
theorem hasDerivAt_sqDistObjective_left {X_i X_j : ℝ → Vec3} {s0 : ℝ} (s1 : ℝ)
    (hXi : DifferentiableAt ℝ X_i s0) :
    HasDerivAt (fun t : ℝ => sqDistObjective X_i X_j ![t, s1])
      (sqDistGrad X_i X_j ![s0, s1] 0) s0 := by
  refine (hXi.hasDerivAt.sub_const (X_j s1)).norm_sq.congr_deriv ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sqDistGrad_zero]
  rw [inner_sub_left, real_inner_comm (deriv X_i s0) (X_j s1)]; ring

/-- Partial derivative with respect to `s_1` matches the second entry of `sqDistGrad`. -/
theorem hasDerivAt_sqDistObjective_right {X_i X_j : ℝ → Vec3} (s0 : ℝ) {s1 : ℝ}
    (hXj : DifferentiableAt ℝ X_j s1) :
    HasDerivAt (fun t : ℝ => sqDistObjective X_i X_j ![s0, t])
      (sqDistGrad X_i X_j ![s0, s1] 1) s1 := by
  have hd : HasDerivAt (fun t : ℝ => X_i s0 - X_j t) (-deriv X_j s1) s1 := by
    simpa using hXj.hasDerivAt.const_sub (X_i s0)
  refine hd.norm_sq.congr_deriv ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sqDistGrad_one]
  rw [inner_neg_right, inner_sub_left, real_inner_comm (X_i s0) (deriv X_j s1)]; ring

/-! ### 2. Eigenvalue-Clamped Modified Inverse Hessian (Appendix B.2 Step 2) -/

/-- Step 2 eigenvalue-clamped modified inverse Hessian `H̃⁻¹ = Ψ diag(λ_0*⁻¹, λ_1*⁻¹) Ψᵀ`,
clamping each eigenvalue of the symmetric 2×2 Hessian `H` below by
`max (hH.eigenvalues 0) (hH.eigenvalues 1) / κ_max`. -/
def modifiedNewtonInvHess (κ_max : ℝ) {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsHermitian) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let lamFloor := max (hH.eigenvalues 0) (hH.eigenvalues 1) / κ_max
  Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℝ) hH.eigenvectorUnitary
    (Matrix.diagonal fun i : Fin 2 => (max (hH.eigenvalues i) lamFloor)⁻¹)

/-- Unfolding identity for `modifiedNewtonInvHess`. -/
theorem modifiedNewtonInvHess_def (κ_max : ℝ) {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsHermitian) :
    modifiedNewtonInvHess κ_max hH =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℝ) hH.eigenvectorUnitary
        (Matrix.diagonal fun i : Fin 2 =>
          (max (hH.eigenvalues i) (max (hH.eigenvalues 0) (hH.eigenvalues 1) / κ_max))⁻¹) := by
  unfold modifiedNewtonInvHess; rfl

/-- Strict positive-definiteness of `modifiedNewtonInvHess` whenever `1 ≤ κ_max` and the larger
eigenvalue `max (hH.eigenvalues 0) (hH.eigenvalues 1)` is strictly positive. -/
theorem posDef_modifiedNewtonInvHess {κ_max : ℝ} (hκ : 1 ≤ κ_max)
    {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsHermitian)
    (hpos : 0 < max (hH.eigenvalues 0) (hH.eigenvalues 1)) :
    (modifiedNewtonInvHess κ_max hH).PosDef := by
  have := RCLike.toStarOrderedRing (K := ℝ)
  have hκ_pos : 0 < κ_max := by linarith
  have hfloor : 0 < max (hH.eigenvalues 0) (hH.eigenvalues 1) / κ_max := div_pos hpos hκ_pos
  rw [modifiedNewtonInvHess_def, Unitary.conjStarAlgAut_apply]
  refine (Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe).mpr
    (Matrix.PosDef.diagonal fun i => ?_)
  exact inv_pos.mpr (lt_of_lt_of_le hfloor (le_max_right _ _))

/-- Literal printed Appendix B.2 Step 2 (`NonLocalHydroTemporal.tex:1136`) modified inverse
Hessian formula, which sets `λ_i* ← κ_max * lamMax` instead of `lamMax / κ_max` when
`λ_i < lamMax / κ_max`. -/
def modifiedNewtonInvHessPaperFormula (κ_max : ℝ) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.IsHermitian) : Matrix (Fin 2) (Fin 2) ℝ :=
  let lamMax := max (hH.eigenvalues 0) (hH.eigenvalues 1)
  Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℝ) hH.eigenvectorUnitary
    (Matrix.diagonal fun i : Fin 2 =>
      (if hH.eigenvalues i < lamMax / κ_max then κ_max * lamMax else hH.eigenvalues i)⁻¹)

/-- Unfolding identity for `modifiedNewtonInvHessPaperFormula`. -/
theorem modifiedNewtonInvHessPaperFormula_def (κ_max : ℝ) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.IsHermitian) :
    modifiedNewtonInvHessPaperFormula κ_max hH =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℝ) hH.eigenvectorUnitary
        (Matrix.diagonal fun i : Fin 2 =>
          (if hH.eigenvalues i < max (hH.eigenvalues 0) (hH.eigenvalues 1) / κ_max then
            κ_max * max (hH.eigenvalues 0) (hH.eigenvalues 1)
          else hH.eigenvalues i)⁻¹) := by
  unfold modifiedNewtonInvHessPaperFormula; rfl

/-- Concrete counterexample (Case-1 formalization note) showing that the literal printed rule
`modifiedNewtonInvHessPaperFormula` (`NonLocalHydroTemporal.tex:1136`) differs from
`modifiedNewtonInvHess` on the symmetric 2×2 Hessian `H = Matrix.diagonal ![(4 : ℝ), 1]` with
`κ_max = 2`: `1 ≤ κ_max` and `0 < max (hH.eigenvalues 0) (hH.eigenvalues 1) = 4`, while
`Matrix.trace (modifiedNewtonInvHessPaperFormula 2 hH) = 3 / 8 ≠ 3 / 4 =
Matrix.trace (modifiedNewtonInvHess 2 hH)`. -/
theorem modifiedNewtonInvHess_paperFormula_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
    have hH : H.IsHermitian := Matrix.isHermitian_diagonal ![(4 : ℝ), 1]
    let κ_max : ℝ := 2
    1 ≤ κ_max ∧ 0 < max (hH.eigenvalues 0) (hH.eigenvalues 1) ∧
      Matrix.trace (modifiedNewtonInvHessPaperFormula κ_max hH) = 3 / 8 ∧
      Matrix.trace (modifiedNewtonInvHess κ_max hH) = 3 / 4 ∧
      modifiedNewtonInvHessPaperFormula κ_max hH ≠ modifiedNewtonInvHess κ_max hH := by
  intro H hH κ_max
  have htrace_conj : ∀ D : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.trace
        (Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℝ) hH.eigenvectorUnitary D) =
        Matrix.trace D := fun D => by
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have htrace_H_lhs : Matrix.trace H = 5 := by
    simp [H, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have htrace_H_rhs : Matrix.trace H = hH.eigenvalues 0 + hH.eigenvalues 1 := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [htrace_conj, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp
  have hsum_eig : hH.eigenvalues 0 + hH.eigenvalues 1 = 5 := by linarith
  have heig0_mem : hH.eigenvalues 0 = 4 ∨ hH.eigenvalues 0 = 1 := by
    have hmv := hH.mulVec_eigenvectorBasis 0
    have hnorm : ‖hH.eigenvectorBasis 0‖ ^ 2 = 1 := by
      rw [hH.eigenvectorBasis.orthonormal.1 0, one_pow]
    have hsq : ∑ i : Fin 2, ‖(hH.eigenvectorBasis 0).ofLp i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis 0), hnorm]
    have hv0 := congrFun hmv 0
    have hv1 := congrFun hmv 1
    simp only [H, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hv0 hv1
    have h0' : (4 - hH.eigenvalues 0) * (hH.eigenvectorBasis 0).ofLp 0 = 0 := by linarith
    have h1' : (1 - hH.eigenvalues 0) * (hH.eigenvectorBasis 0).ofLp 1 = 0 := by linarith
    rcases mul_eq_zero.mp h0' with h4 | hz0
    · exact Or.inl (by linarith)
    · rcases mul_eq_zero.mp h1' with h1 | hz1
      · exact Or.inr (by linarith)
      · rw [Fin.sum_univ_two] at hsq
        simp [hz0, hz1] at hsq
  have hmax_eig : max (hH.eigenvalues 0) (hH.eigenvalues 1) = 4 := by
    rcases heig0_mem with h0 | h0
    · have h1 : hH.eigenvalues 1 = 1 := by linarith
      rw [h0, h1]; norm_num
    · have h1 : hH.eigenvalues 1 = 4 := by linarith
      rw [h0, h1]; norm_num
  have htr_paper : Matrix.trace (modifiedNewtonInvHessPaperFormula κ_max hH) = 3 / 8 := by
    rw [modifiedNewtonInvHessPaperFormula_def, htrace_conj, Matrix.trace_diagonal,
      Fin.sum_univ_two, hmax_eig]
    rcases heig0_mem with h0 | h0
    · have h1 : hH.eigenvalues 1 = 1 := by linarith
      rw [h0, h1]; norm_num [κ_max]
    · have h1 : hH.eigenvalues 1 = 4 := by linarith
      rw [h0, h1]; norm_num [κ_max]
  have htr_rep : Matrix.trace (modifiedNewtonInvHess κ_max hH) = 3 / 4 := by
    rw [modifiedNewtonInvHess_def, htrace_conj, Matrix.trace_diagonal, Fin.sum_univ_two,
      hmax_eig]
    rcases heig0_mem with h0 | h0
    · have h1 : hH.eigenvalues 1 = 1 := by linarith
      rw [h0, h1]; norm_num [κ_max]
    · have h1 : hH.eigenvalues 1 = 4 := by linarith
      rw [h0, h1]; norm_num [κ_max]
  refine ⟨by norm_num [κ_max], by rw [hmax_eig]; norm_num, htr_paper, htr_rep, fun heq => ?_⟩
  have htr_eq := congrArg Matrix.trace heq
  rw [htr_paper, htr_rep] at htr_eq
  norm_num at htr_eq

/-! ### 3. Active Boundary Set, Reduced Operators, and Capped Search Direction (Steps 3–4) -/

/-- Active boundary index set `B = {q | (s_q ≤ ε ∧ g_q > 0) ∨ (s_q ≥ L - ε ∧ g_q < 0)}`. -/
def newtonBoundarySet (L ε : ℝ) (s g : Fin 2 → ℝ) : Finset (Fin 2) :=
  Finset.univ.filter fun q : Fin 2 => (s q ≤ ε ∧ 0 < g q) ∨ (L - ε ≤ s q ∧ g q < 0)

/-- Membership characterization for `newtonBoundarySet`. -/
@[simp, grind =]
theorem mem_newtonBoundarySet_iff (L ε : ℝ) (s g : Fin 2 → ℝ) (q : Fin 2) :
    q ∈ newtonBoundarySet L ε s g ↔ (s q ≤ ε ∧ 0 < g q) ∨ (L - ε ≤ s q ∧ g q < 0) := by
  simp [newtonBoundarySet]

/-- Reduced gradient obtained by zeroing coordinates in the active boundary set `B`. -/
def newtonReducedGrad (B : Finset (Fin 2)) (g : Fin 2 → ℝ) (q : Fin 2) : ℝ :=
  if q ∈ B then 0 else g q

/-- Unfolding identity for `newtonReducedGrad`. -/
@[simp, grind =]
theorem newtonReducedGrad_apply (B : Finset (Fin 2)) (g : Fin 2 → ℝ) (q : Fin 2) :
    newtonReducedGrad B g q = if q ∈ B then 0 else g q := by
  unfold newtonReducedGrad; rfl

/-- Reduced inverse Hessian obtained by zeroing rows and columns in `B`. -/
def newtonReducedInvHess (B : Finset (Fin 2)) (Hinv : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p q => if p ∈ B ∨ q ∈ B then 0 else Hinv p q

/-- Unfolding identity for `newtonReducedInvHess`. -/
@[simp, grind =]
theorem newtonReducedInvHess_apply (B : Finset (Fin 2)) (Hinv : Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Fin 2) :
    newtonReducedInvHess B Hinv p q = if p ∈ B ∨ q ∈ B then 0 else Hinv p q := by
  unfold newtonReducedInvHess; rfl

/-- Raw projected-Newton search direction `p = -H̃⁻¹_red *ᵥ g_red`. -/
def newtonRawDirection (B : Finset (Fin 2)) (Hinv : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  -(newtonReducedInvHess B Hinv).mulVec (newtonReducedGrad B g)

/-- Unfolding identity for `newtonRawDirection`. -/
theorem newtonRawDirection_def (B : Finset (Fin 2)) (Hinv : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Fin 2 → ℝ) :
    newtonRawDirection B Hinv g =
      -(newtonReducedInvHess B Hinv).mulVec (newtonReducedGrad B g) := by
  unfold newtonRawDirection; rfl

/-- Step 4 Euclidean step-norm-capped projected-Newton direction: renormalizes `p` to
Euclidean norm `0.1 * L` whenever `‖WithLp.toLp 2 p‖ > 0.1 * L`. -/
def cappedNewtonDirection (L : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if 0.1 * L < ‖WithLp.toLp 2 p‖ then ((0.1 * L) / ‖WithLp.toLp 2 p‖) • p else p

/-- Unfolding identity for `cappedNewtonDirection`. -/
theorem cappedNewtonDirection_def (L : ℝ) (p : Fin 2 → ℝ) :
    cappedNewtonDirection L p =
      if 0.1 * L < ‖WithLp.toLp 2 p‖ then ((0.1 * L) / ‖WithLp.toLp 2 p‖) • p else p := by
  unfold cappedNewtonDirection; rfl

/-- For `0 ≤ L`, `cappedNewtonDirection L p` always satisfies
`‖WithLp.toLp 2 (cappedNewtonDirection L p)‖ ≤ 0.1 * L`. -/
theorem norm_cappedNewtonDirection_le {L : ℝ} (hL : 0 ≤ L) (p : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (cappedNewtonDirection L p)‖ ≤ 0.1 * L := by
  unfold cappedNewtonDirection
  split_ifs with hgt
  · have hcap_nn : 0 ≤ 0.1 * L := by positivity
    have hp_pos : 0 < ‖WithLp.toLp 2 p‖ := lt_of_le_of_lt hcap_nn hgt
    change ‖((0.1 * L) / ‖WithLp.toLp 2 p‖) • WithLp.toLp 2 p‖ ≤ 0.1 * L
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hcap_nn hp_pos.le),
      div_mul_cancel₀ _ hp_pos.ne']
  · exact le_of_not_gt hgt

/-- For `0 < L` and `p ≠ 0`, `cappedNewtonDirection L p` is a strictly positive scalar multiple
of `p`. -/
theorem exists_pos_smul_cappedNewtonDirection {L : ℝ} (hL : 0 < L) {p : Fin 2 → ℝ} (hp : p ≠ 0) :
    ∃ c > (0 : ℝ), cappedNewtonDirection L p = c • p := by
  unfold cappedNewtonDirection
  split_ifs with hgt
  · have hcap_pos : 0 < 0.1 * L := by positivity
    have hp_lp : WithLp.toLp 2 p ≠ 0 := fun h => hp (congrArg WithLp.ofLp h)
    have hp_pos : 0 < ‖WithLp.toLp 2 p‖ := norm_pos_iff.mpr hp_lp
    exact ⟨(0.1 * L) / ‖WithLp.toLp 2 p‖, div_pos hcap_pos hp_pos, rfl⟩
  · exact ⟨1, zero_lt_one, (one_smul ℝ p).symm⟩

/-! ### 4. Box Projection, Armijo Backtracking, and Full Steps 1–5 Convergence -/

/-- Coordinatewise box projection `P_{[0, L]}` onto `[0, L] × [0, L]`. -/
def boxProject (L : ℝ) (s : Fin 2 → ℝ) (q : Fin 2) : ℝ := max 0 (min L (s q))

/-- Unfolding identity for `boxProject`. -/
@[simp, grind =]
theorem boxProject_apply (L : ℝ) (s : Fin 2 → ℝ) (q : Fin 2) :
    boxProject L s q = max 0 (min L (s q)) := by
  unfold boxProject; rfl

/-- For `0 ≤ L`, `boxProject L s` lies in `[0, L]` in each coordinate. -/
theorem boxProject_mem_Icc {L : ℝ} (hL : 0 ≤ L) (s : Fin 2 → ℝ) (q : Fin 2) :
    boxProject L s q ∈ Set.Icc 0 L := by
  simp only [boxProject_apply, Set.mem_Icc, le_max_iff, max_le_iff, min_le_iff]
  exact ⟨Or.inl le_rfl, ⟨hL, Or.inl le_rfl⟩⟩

/-- Equivalence between `boxProject L s` and the `PaperLib` extended Euclidean box
projection `BoxProjection.extendedEuclideanBoxProj` onto `[0, L]²`. -/
theorem boxProject_eq_extendedEuclideanBoxProj (L : ℝ) (s : Fin 2 → ℝ) :
    WithLp.toLp 2 (boxProject L s) =
      BoxProjection.extendedEuclideanBoxProj (fun _ => (0 : EReal)) (fun _ => (L : EReal))
        (WithLp.toLp 2 s) := by
  ext q
  rw [BoxProjection.extendedEuclideanBoxProj_apply, ← EReal.coe_zero,
    BoxProjection.extendedScalarBoxProj_coe_coe, max_comm, min_comm]
  rfl

/-- Armijo sufficient-decrease predicate
`D(s) - D(P_{[0,L]}(s + α • p)) ≥ -(1/2) α (g_red ⬝ᵥ p)`. -/
def satisfiesArmijo (X_i X_j : ℝ → Vec3) (L : ℝ) (s g_red p : Fin 2 → ℝ) (α : ℝ) : Prop :=
  -(1 / 2) * α * (g_red ⬝ᵥ p) ≤
    sqDistObjective X_i X_j s - sqDistObjective X_i X_j (boxProject L (s + α • p))

/-- Unfolding equivalence for `satisfiesArmijo`. -/
@[simp, grind =]
theorem satisfiesArmijo_iff (X_i X_j : ℝ → Vec3) (L : ℝ) (s g_red p : Fin 2 → ℝ) (α : ℝ) :
    satisfiesArmijo X_i X_j L s g_red p α ↔
      -(1 / 2) * α * (g_red ⬝ᵥ p) ≤
        sqDistObjective X_i X_j s - sqDistObjective X_i X_j (boxProject L (s + α • p)) := by
  unfold satisfiesArmijo; exact Iff.rfl

/-- Active coordinates in `B` have zero component in `newtonRawDirection`. -/
theorem newtonRawDirection_eq_zero_of_mem {B : Finset (Fin 2)}
    {Hinv : Matrix (Fin 2) (Fin 2) ℝ} {g : Fin 2 → ℝ} {q : Fin 2} (hq : q ∈ B) :
    newtonRawDirection B Hinv g q = 0 := by
  simp [newtonRawDirection, Matrix.mulVec, dotProduct, newtonReducedInvHess, hq]

/-- Strict descent property when `Hinv` is SPD on vectors supported off `B` and `g_red ≠ 0`. -/
theorem newtonRawDirection_descent {B : Finset (Fin 2)} {Hinv : Matrix (Fin 2) (Fin 2) ℝ}
    {g : Fin 2 → ℝ}
    (hSPD : ∀ v : Fin 2 → ℝ, v ≠ 0 → (∀ q ∈ B, v q = 0) → 0 < v ⬝ᵥ Hinv.mulVec v)
    (hg_ne : newtonReducedGrad B g ≠ 0) :
    newtonReducedGrad B g ⬝ᵥ newtonRawDirection B Hinv g < 0 := by
  set g_red := newtonReducedGrad B g
  have hgB : ∀ q ∈ B, g_red q = 0 := fun q hq => by simp [g_red, hq]
  have hquad : g_red ⬝ᵥ newtonRawDirection B Hinv g = -(g_red ⬝ᵥ Hinv.mulVec g_red) := by
    rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
    simp only [newtonRawDirection, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      newtonReducedInvHess, Matrix.of_apply]
    by_cases hb0 : (0 : Fin 2) ∈ B <;> by_cases hb1 : (1 : Fin 2) ∈ B <;>
      simp [g_red, hb0, hb1]; ring
  rw [hquad]; linarith [hSPD g_red hg_ne hgB]

/-- Right-derivative of clamped coordinate `α ↦ boxProject L (s + α • p) q` along `(0, ∞)`. -/
private theorem hasDerivWithinAt_boxProject_coord {L : ℝ} (hL : 0 < L)
    (s p : Fin 2 → ℝ) (q : Fin 2) (hsq : s q ∈ Set.Icc 0 L) :
    let p_eff : ℝ :=
      if s q = 0 ∧ p q < 0 then 0 else if s q = L ∧ 0 < p q then 0 else p q
    HasDerivWithinAt (fun α : ℝ => boxProject L (s + α • p) q) p_eff (Set.Ioi 0) 0 := by
  intro p_eff
  have hbase : boxProject L (s + (0 : ℝ) • p) q = s q := by
    simp [boxProject, min_eq_right hsq.2, max_eq_right hsq.1]
  by_cases h0 : s q = 0 ∧ p q < 0
  · rw [show p_eff = 0 by simp [p_eff, h0]]
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi (0 : ℝ)) (s q)).congr_of_eventuallyEq ?_ hbase
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hle0 : s q + α * p q ≤ 0 := by
      rw [h0.1, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hα.out.le h0.2.le
    rw [boxProject_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      min_eq_right (hle0.trans hL.le), max_eq_left hle0, h0.1]
  · by_cases hL_act : s q = L ∧ 0 < p q
    · rw [show p_eff = 0 by simp [p_eff, hL_act]]
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi (0 : ℝ)) (s q)).congr_of_eventuallyEq ?_
        hbase
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hgeL : L ≤ s q + α * p q := by
        rw [hL_act.1]; linarith [mul_nonneg hα.out.le hL_act.2.le]
      rw [boxProject_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        min_eq_left hgeL, max_eq_right hL.le, hL_act.1]
    · rw [show p_eff = p q by simp [p_eff, h0, hL_act]]
      have hlin : HasDerivWithinAt (fun α : ℝ => s q + α * p q) (p q) (Set.Ioi 0) 0 := by
        simpa using ((hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0)).mul_const (p q)).const_add (s q)
      refine hlin.congr_of_eventuallyEq ?_ (by simpa using hbase)
      by_cases hp0 : p q = 0
      · filter_upwards with α; simp [boxProject, hp0, min_eq_right hsq.2, max_eq_right hsq.1]
      · have hpos_bound : ∃ δ > 0, ∀ α : ℝ, 0 < α → α < δ →
            0 ≤ s q + α * p q ∧ s q + α * p q ≤ L := by
          rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
          · have hs_pos : 0 < s q := lt_of_le_of_ne hsq.1 fun heq => h0 ⟨heq.symm, hp_neg⟩
            refine ⟨s q / (-p q), div_pos hs_pos (neg_pos.mpr hp_neg), fun α hα0 hαδ => ?_⟩
            have hmul : α * (-p q) < s q := (lt_div_iff₀ (neg_pos.mpr hp_neg)).mp hαδ
            exact ⟨by linarith, by nlinarith [hsq.2]⟩
          · have hs_lt : s q < L := lt_of_le_of_ne hsq.2 fun heq => hL_act ⟨heq, hp_pos⟩
            refine ⟨(L - s q) / p q, div_pos (sub_pos.mpr hs_lt) hp_pos, fun α hα0 hαδ => ?_⟩
            have hmul : α * p q < L - s q := (lt_div_iff₀ hp_pos).mp hαδ
            exact ⟨by nlinarith [hsq.1, hL], by linarith⟩
        obtain ⟨δ, hδ_pos, hδ⟩ := hpos_bound
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos), self_mem_nhdsWithin]
          with α hα_lt hα_gt
        obtain ⟨hlo, hhi⟩ := hδ α hα_gt hα_lt
        simp [boxProject, min_eq_right hhi, max_eq_right hlo]

/-- Projected Newton Armijo backtracking termination (Appendix B.2 Steps 3–5): for `s ∈ [0, L]²`
(`0 < L`, `0 ≤ ε`), `c > 0`, differentiable `X_i, X_j` at `s`, `Hinv` SPD on free coordinates,
and `g_red ≠ 0`, `g_red ⬝ᵥ p < 0` and there exists `n : ℕ` with `α = 2 ^ (-(n : ℤ))` satisfying
`satisfiesArmijo`. -/
theorem exists_dyadic_armijo_step {X_i X_j : ℝ → Vec3} {L ε : ℝ} {s : Fin 2 → ℝ}
    {Hinv : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hL : 0 < L) (hε : 0 ≤ ε) (hc : 0 < c) (hs : ∀ q : Fin 2, s q ∈ Set.Icc 0 L)
    (hXi : DifferentiableAt ℝ X_i (s 0)) (hXj : DifferentiableAt ℝ X_j (s 1))
    (hSPD : ∀ v : Fin 2 → ℝ, v ≠ 0 →
      (∀ q ∈ newtonBoundarySet L ε s (sqDistGrad X_i X_j s), v q = 0) → 0 < v ⬝ᵥ Hinv.mulVec v)
    (hg_ne : newtonReducedGrad (newtonBoundarySet L ε s (sqDistGrad X_i X_j s))
        (sqDistGrad X_i X_j s) ≠ 0) :
    let g := sqDistGrad X_i X_j s
    let B := newtonBoundarySet L ε s g
    let g_red := newtonReducedGrad B g
    let p := c • newtonRawDirection B Hinv g
    g_red ⬝ᵥ p < 0 ∧ ∃ n : ℕ, satisfiesArmijo X_i X_j L s g_red p ((2 : ℝ) ^ (-(n : ℤ))) := by
  intro g B g_red p
  have hdesc_raw : g_red ⬝ᵥ newtonRawDirection B Hinv g < 0 :=
    newtonRawDirection_descent hSPD hg_ne
  have hdesc : g_red ⬝ᵥ p < 0 := by
    have hsmul : g_red ⬝ᵥ p = c * (g_red ⬝ᵥ newtonRawDirection B Hinv g) := by
      rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
      simp only [p, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul]; exact mul_neg_of_pos_of_neg hc hdesc_raw
  refine ⟨hdesc, ?_⟩
  let p_eff : Fin 2 → ℝ := fun q =>
    if s q = 0 ∧ p q < 0 then 0 else if s q = L ∧ 0 < p q then 0 else p q
  have hcoord_le : ∀ q : Fin 2, g q * p_eff q ≤ g_red q * p q := by
    intro q; by_cases hqB : q ∈ B
    · have hp0 : p q = 0 := by simp [p, newtonRawDirection_eq_zero_of_mem hqB]
      simp [p_eff, hp0]
    · have hgq : g_red q = g q := by simp [g_red, hqB]
      rw [hgq]
      have hqB' : ¬((s q ≤ ε ∧ 0 < g q) ∨ (L - ε ≤ s q ∧ g q < 0)) := by simpa [B] using hqB
      push Not at hqB'; dsimp only [p_eff]
      split_ifs with h0 hL_act
      · have hle : g q ≤ 0 := hqB'.1 (by linarith [h0.1])
        simpa [mul_zero] using mul_nonneg_of_nonpos_of_nonpos hle h0.2.le
      · have hge : 0 ≤ g q := hqB'.2 (by linarith [hL_act.1])
        simpa [mul_zero] using mul_nonneg hge hL_act.2.le
      · exact le_rfl
  have hgp_le : g ⬝ᵥ p_eff ≤ g_red ⬝ᵥ p := by
    rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
    exact add_le_add (hcoord_le 0) (hcoord_le 1)
  have hproj0 : boxProject L (s + (0 : ℝ) • p) = s := by
    ext q; simp [boxProject, min_eq_right (hs q).2, max_eq_right (hs q).1]
  have hd_vec : HasDerivWithinAt (fun α : ℝ => boxProject L (s + α • p)) p_eff (Set.Ioi 0) 0 :=
    hasDerivWithinAt_pi.mpr fun q => hasDerivWithinAt_boxProject_coord hL s p q (hs q)
  have hd_obj : HasDerivWithinAt
      (fun α : ℝ => sqDistObjective X_i X_j (boxProject L (s + α • p)))
      (g ⬝ᵥ p_eff) (Set.Ioi 0) 0 := by
    have hfderiv : HasFDerivAt (sqDistObjective X_i X_j)
        (sqDistFDerivCLM X_i X_j s) (boxProject L (s + (0 : ℝ) • p)) := by
      rw [hproj0]; exact hasFDerivAt_sqDistObjective hXi hXj
    refine (hfderiv.comp_hasDerivWithinAt (0 : ℝ) hd_vec).congr_deriv ?_
    simp [sqDistFDerivCLM_apply, g]
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp hd_obj
  have hev := hlim.eventually (gt_mem_nhds (by linarith : g ⬝ᵥ p_eff < (1 / 2) * (g_red ⬝ᵥ p)))
  rw [Filter.eventually_iff_exists_mem] at hev
  obtain ⟨U, hU_mem, hU⟩ := hev
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at hU_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hU_mem
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) < δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using hn⟩
  refine ⟨n, ?_⟩
  set α : ℝ := (2 : ℝ) ^ (-(n : ℤ))
  have hα_pos : 0 < α := by positivity
  have hslope := hU α (hδ_sub ⟨hα_pos, hn⟩)
  simp only [slope_def_field, sub_zero, hproj0] at hslope
  rw [satisfiesArmijo_iff]; linarith [(div_lt_iff₀ hα_pos).mp hslope]

/-- Full Appendix B.2 Steps 1–5 projected Newton-Armijo step theorem: at any feasible point
`s ∈ [0, L]²` (`0 < L`, `0 ≤ ε`) with nonzero reduced gradient `g_red ≠ 0` and symmetric 2×2
Hessian `H` having `0 < max (hH.eigenvalues 0) (hH.eigenvalues 1)` (`1 ≤ κ_max`), the
eigenvalue-clamped and `0.1 * L`-norm-capped projected Newton direction `p` is a strict descent
direction with `‖WithLp.toLp 2 p‖ ≤ 0.1 * L`, and finite dyadic Armijo backtracking produces a
feasible point `s_next ∈ [0, L]²` satisfying the Armijo condition and strictly decreasing
`sqDistObjective`. -/
theorem exists_projectedNewton_armijo_step {X_i X_j : ℝ → Vec3} {L ε κ_max : ℝ}
    {s : Fin 2 → ℝ} {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : 0 < L) (hε : 0 ≤ ε) (hκ : 1 ≤ κ_max)
    (hs : ∀ q : Fin 2, s q ∈ Set.Icc 0 L)
    (hXi : DifferentiableAt ℝ X_i (s 0)) (hXj : DifferentiableAt ℝ X_j (s 1))
    (hH : H.IsHermitian)
    (hpos : 0 < max (hH.eigenvalues 0) (hH.eigenvalues 1))
    (hg_ne : newtonReducedGrad (newtonBoundarySet L ε s (sqDistGrad X_i X_j s))
      (sqDistGrad X_i X_j s) ≠ 0) :
    let g := sqDistGrad X_i X_j s
    let B := newtonBoundarySet L ε s g
    let g_red := newtonReducedGrad B g
    let Hinv := modifiedNewtonInvHess κ_max hH
    let p := cappedNewtonDirection L (newtonRawDirection B Hinv g)
    ‖WithLp.toLp 2 p‖ ≤ 0.1 * L ∧ g_red ⬝ᵥ p < 0 ∧
      ∃ n : ℕ,
        let α : ℝ := (2 : ℝ) ^ (-(n : ℤ))
        let s_next := boxProject L (s + α • p)
        (∀ q : Fin 2, s_next q ∈ Set.Icc 0 L) ∧
        satisfiesArmijo X_i X_j L s g_red p α ∧
        sqDistObjective X_i X_j s_next < sqDistObjective X_i X_j s := by
  intro g B g_red Hinv p
  have hHinv_pd : Hinv.PosDef := posDef_modifiedNewtonInvHess hκ hH hpos
  have hSPD : ∀ v : Fin 2 → ℝ, v ≠ 0 → (∀ q ∈ B, v q = 0) → 0 < v ⬝ᵥ Hinv.mulVec v :=
    fun v hv _ => hHinv_pd.dotProduct_mulVec_pos hv
  have hdesc_raw : g_red ⬝ᵥ newtonRawDirection B Hinv g < 0 :=
    newtonRawDirection_descent hSPD hg_ne
  have hp_raw_ne : newtonRawDirection B Hinv g ≠ 0 := by
    intro h0; rw [h0, dotProduct_zero] at hdesc_raw; exact lt_irrefl 0 hdesc_raw
  obtain ⟨c, hc_pos, hcap_eq⟩ := exists_pos_smul_cappedNewtonDirection hL hp_raw_ne
  obtain ⟨hdesc_smul, n, harmijo_smul⟩ :=
    exists_dyadic_armijo_step hL hε hc_pos hs hXi hXj hSPD hg_ne
  have hp_eq : p = c • newtonRawDirection B Hinv g := hcap_eq
  have hdesc : g_red ⬝ᵥ p < 0 := by simpa only [hp_eq] using hdesc_smul
  have harmijo : satisfiesArmijo X_i X_j L s g_red p ((2 : ℝ) ^ (-(n : ℤ))) := by
    simpa only [hp_eq] using harmijo_smul
  refine ⟨norm_cappedNewtonDirection_le hL.le _, hdesc, n, ?_⟩
  intro α s_next
  have hα_pos : 0 < α := by positivity
  have hdecrease : sqDistObjective X_i X_j s_next < sqDistObjective X_i X_j s := by
    have ha := (satisfiesArmijo_iff X_i X_j L s g_red p α).mp harmijo
    have hpos_rhs : 0 < -(1 / 2) * α * (g_red ⬝ᵥ p) := by
      have : 0 < (1 / 2) * α * (-(g_red ⬝ᵥ p)) := mul_pos (by positivity) (neg_pos.mpr hdesc)
      linarith
    change -(1 / 2) * α * (g_red ⬝ᵥ p) ≤
      sqDistObjective X_i X_j s - sqDistObjective X_i X_j s_next at ha
    linarith
  exact ⟨fun q => boxProject_mem_Icc hL.le (s + α • p) q, harmijo, hdecrease⟩

end Papers.arxiv_2408_15913
