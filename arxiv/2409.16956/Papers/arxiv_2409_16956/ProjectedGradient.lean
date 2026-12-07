module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Fiaschi, Marco Cococcioni,
   "Informed deep hierarchical classification: a non-standard analysis inspired approach",
   arXiv:2409.16956 (v2), https://arxiv.org/abs/2409.16956v2. Original paper copyright (c) 2024
   Lorenzo Fiaschi, Marco Cococcioni ("IEEE is credited as copyright holder of the present
   version of the manuscript"), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KernelProjection
public import PaperLib.Optimization.Multiobjective.Lexicographic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Shallow Projected Gradients and Constrained Frobenius Optimality for LH-DNNs

This module formalizes the shallow single-shared-layer projected-gradient theory of Section 4.3 of
Fiaschi and Cococcioni, *"Informed deep hierarchical classification: a non-standard analysis
inspired approach"* (`arXiv:2409.16956v2`), under standard Lean axioms over Frobenius-normed
matrices and `Multiobjective.epsilonWeightedObj`:

1. **Shallow LH-DNN architecture, head/shared gradients, and trace identity**:
   `shallowObjective`, `nsCombine`, `rowProjMatrix`, `multiRowProjMatrix`, `projectedUpdate`,
   `frobenius_inner_eq_trace_transpose_mul`, `hasGradientAt_shallowObjective`,
   `gradient_shallowObjective`, `hasGradientAt_shallowObjective_head`,
   `head_update_invariance_and_descent`.
2. **Shallow projected-gradient theorem (`theo:secondary_grad_at_opt_12dnn`)**:
   `theorem5_nonidempotent_counterexample`, `theorem5_nonlinear_curvature_counterexample`,
   `theorem5_repaired_idempotent_first_order`, `theorem5_repaired_general_grad_proj`.
3. **Constrained Frobenius optimality (`cor:secondary_grad_at_opt_12dnn`)**:
   `frobenius_inner_le_norm_kernelProj_mul_of_mulVec`, `corollary2_repaired_frobenius_max`,
   `corollary2_localMin_localInjective_incompatible`,
   `corollary2_localMin_thetaS_localInjective_incompatible`,
   `corollary2_concrete_counterexample`, `corollary2_repaired_isolated_min`.
4. **Multi-objective extension and rank remark (`prop:mobj`)**:
   `prop2_repaired_multiobjective`, `prop2_repaired_multiobjective_general_grad_proj`,
   `kernelProj_eq_zero_iff_rank_eq`, `prop2_hidden_dim_remark`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16956

open Filter PaperLib.Optimization
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Shallow LH-DNN architecture, matrix gradients, and projection operators -/

section ShallowDefs

/-- Single-sample scalar objective `L (θ_head ⬝ᵥ ρ (θ_s *ᵥ x))` of a shallow LH-DNN head. -/
def shallowObjective {m d : ℕ} (L : ℝ → ℝ) (ρ : (Fin m → ℝ) → Fin m → ℝ)
    (θ_head : Fin m → ℝ) (θ_s : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  L (θ_head ⬝ᵥ ρ (θ_s *ᵥ x))

/-- Definitional expansion of `shallowObjective`. -/
theorem shallowObjective_def {m d : ℕ} (L : ℝ → ℝ) (ρ : (Fin m → ℝ) → Fin m → ℝ)
    (θ_head : Fin m → ℝ) (θ_s : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) :
    shallowObjective L ρ θ_head θ_s x = L (θ_head ⬝ᵥ ρ (θ_s *ᵥ x)) :=
  rfl

/-- Evaluation lemma for `shallowObjective`. -/
@[simp, grind =]
theorem shallowObjective_apply {m d : ℕ} (L : ℝ → ℝ) (ρ : (Fin m → ℝ) → Fin m → ℝ)
    (θ_head : Fin m → ℝ) (θ_s : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) :
    shallowObjective L ρ θ_head θ_s x = L (θ_head ⬝ᵥ ρ (θ_s *ᵥ x)) :=
  rfl

/-- Hyperreal non-standard combination `f₁ u + ε * f₂ u` over `ℝ*`. -/
noncomputable def nsCombine {U : Type*} (f₁ f₂ : U → ℝ) (u : U) : ℝ* :=
  Multiobjective.epsilonWeightedObj (fun v ↦ ![f₁ v, f₂ v]) u

/-- Definitional expansion of `nsCombine`. -/
theorem nsCombine_def {U : Type*} (f₁ f₂ : U → ℝ) (u : U) :
    nsCombine f₁ f₂ u = Multiobjective.epsilonWeightedObj (fun v ↦ ![f₁ v, f₂ v]) u :=
  rfl

/-- Two-term expansion `nsCombine f₁ f₂ u = (f₁ u : ℝ*) + Hyperreal.epsilon * (f₂ u : ℝ*)`. -/
@[simp, grind =]
theorem nsCombine_apply {U : Type*} (f₁ f₂ : U → ℝ) (u : U) :
    nsCombine f₁ f₂ u = (f₁ u : ℝ*) + Hyperreal.epsilon * (f₂ u : ℝ*) := by
  rw [nsCombine_def, Multiobjective.epsilonWeightedObj_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Single-row projection constraint matrix `Matrix.of fun _ : Fin 1 ↦ D *ᵥ θ₁`. -/
def rowProjMatrix {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (θ₁ : Fin m → ℝ) :
    Matrix (Fin 1) (Fin m) ℝ :=
  Matrix.of fun _ ↦ D *ᵥ θ₁

/-- Definitional expansion of `rowProjMatrix`. -/
theorem rowProjMatrix_def {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (θ₁ : Fin m → ℝ) :
    rowProjMatrix D θ₁ = Matrix.of fun _ ↦ D *ᵥ θ₁ :=
  rfl

/-- Entrywise formula for `rowProjMatrix`. -/
@[simp, grind =]
theorem rowProjMatrix_apply {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (θ₁ : Fin m → ℝ)
    (i : Fin 1) (j : Fin m) :
    rowProjMatrix D θ₁ i j = (D *ᵥ θ₁) j :=
  rfl

/-- Multi-row projection constraint matrix `A^{(i)}` whose `j`-th row is `D *ᵥ θ_j`. -/
def multiRowProjMatrix {i m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (θ : Fin i → Fin m → ℝ) :
    Matrix (Fin i) (Fin m) ℝ :=
  Matrix.of fun j ↦ D *ᵥ θ j

/-- Definitional expansion of `multiRowProjMatrix`. -/
theorem multiRowProjMatrix_def {i m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (θ : Fin i → Fin m → ℝ) :
    multiRowProjMatrix D θ = Matrix.of fun j ↦ D *ᵥ θ j :=
  rfl

/-- Entrywise formula for `multiRowProjMatrix`. -/
@[simp, grind =]
theorem multiRowProjMatrix_apply {i m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (θ : Fin i → Fin m → ℝ) (r : Fin i) (c : Fin m) :
    multiRowProjMatrix D θ r c = (D *ᵥ θ r) c :=
  rfl

/-- Projected shared-layer update `ℓ' • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ)) x`. -/
def projectedUpdate {m d : ℕ} (ℓ' : ℝ) (D P : Matrix (Fin m) (Fin m) ℝ) (θ : Fin m → ℝ)
    (x : Fin d → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  ℓ' • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ)) x

/-- Definitional expansion of `projectedUpdate`. -/
theorem projectedUpdate_def {m d : ℕ} (ℓ' : ℝ) (D P : Matrix (Fin m) (Fin m) ℝ) (θ : Fin m → ℝ)
    (x : Fin d → ℝ) :
    projectedUpdate ℓ' D P θ x = ℓ' • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ)) x :=
  rfl

/-- Entrywise formula for `projectedUpdate`. -/
@[simp, grind =]
theorem projectedUpdate_apply {m d : ℕ} (ℓ' : ℝ) (D P : Matrix (Fin m) (Fin m) ℝ) (θ : Fin m → ℝ)
    (x : Fin d → ℝ) (i : Fin m) (j : Fin d) :
    projectedUpdate ℓ' D P θ x i j = ℓ' * ((D *ᵥ (P *ᵥ θ)) i * x j) :=
  rfl

end ShallowDefs

section ShallowAlgebraAndGradient

private lemma mul_vecMulVec {p m d : ℕ} (P : Matrix (Fin p) (Fin m) ℝ) (u : Fin m → ℝ)
    (x : Fin d → ℝ) :
    P * Matrix.vecMulVec u x = Matrix.vecMulVec (P *ᵥ u) x := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma frobenius_inner_vecMulVec {m d : ℕ} (u v : Fin m → ℝ) (x : Fin d → ℝ) :
    ⟪Matrix.vecMulVec u x, Matrix.vecMulVec v x⟫_ℝ = (u ⬝ᵥ v) * (x ⬝ᵥ x) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobenius_norm_sq_vecMulVec {m d : ℕ} (u : Fin m → ℝ) (x : Fin d → ℝ) :
    ‖Matrix.vecMulVec u x‖ ^ 2 = (u ⬝ᵥ u) * (x ⬝ᵥ x) := by
  rw [← real_inner_self_eq_norm_sq (Matrix.vecMulVec u x), frobenius_inner_vecMulVec]

private lemma smul_vecMulVec_ne_zero {m d : ℕ} {c : ℝ} {u : Fin m → ℝ} {x : Fin d → ℝ}
    (hc : c ≠ 0) (hu : u ≠ 0) (hx : x ≠ 0) :
    c • Matrix.vecMulVec u x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  intro h0
  have hij := congrArg (fun M : Matrix (Fin m) (Fin d) ℝ ↦ M i j) h0
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.zero_apply] at hij
  exact absurd hij (mul_ne_zero hc (mul_ne_zero hi hj))

private lemma dotProduct_vecMulVec_mulVec {m d : ℕ} (w u : Fin m → ℝ) (x : Fin d → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec u x *ᵥ x) = (w ⬝ᵥ u) * (x ⬝ᵥ x) := by
  simp only [Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_smul, mul_comm]

/-- Symmetry turns `multiRowProjMatrix D θ` into `(Matrix.of θ) * D`. -/
theorem multiRowProjMatrix_eq_mul_of_isSymm {i m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : D.IsSymm) (θ : Fin i → Fin m → ℝ) :
    multiRowProjMatrix D θ = Matrix.of θ * D := by
  ext r c
  simp only [multiRowProjMatrix_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hck := congrFun (congrFun hD.eq k) c
  simp only [Matrix.transpose_apply] at hck
  rw [hck, mul_comm]

/-- Symmetry turns `rowProjMatrix D θ₁` into `(Matrix.of fun _ : Fin 1 ↦ θ₁) * D`. -/
theorem rowProjMatrix_eq_mul_of_isSymm {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.IsSymm)
    (θ₁ : Fin m → ℝ) :
    rowProjMatrix D θ₁ = Matrix.of (fun _ : Fin 1 ↦ θ₁) * D := by
  rw [rowProjMatrix_def, ← multiRowProjMatrix_def]; exact multiRowProjMatrix_eq_mul_of_isSymm hD _

/-- For a full-row-rank projection matrix `A`, `A.kernelProj = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A`. -/
theorem kernelProj_eq_one_sub_transpose_mul_inv_of_fullRowRank {p m : ℕ}
    {A : Matrix (Fin p) (Fin m) ℝ} (hA : Function.Injective A.vecMul) :
    A.kernelProj = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A :=
  Matrix.kernelProj_eq_one_sub_transpose_mul_inv hA

/-- For a nonzero row constraint `D *ᵥ θ₁ ≠ 0`, `(rowProjMatrix D θ₁).kernelProj` equals both
`1 - Aᵀ * (A * Aᵀ)⁻¹ * A` and `1 - (v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v v`. -/
theorem rowProjMatrix_kernelProj_eq_one_sub {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (θ₁ : Fin m → ℝ) (h : D *ᵥ θ₁ ≠ 0) :
    let A := rowProjMatrix D θ₁
    A.kernelProj = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A ∧
      A.kernelProj = 1 - ((D *ᵥ θ₁) ⬝ᵥ (D *ᵥ θ₁))⁻¹ •
        Matrix.vecMulVec (D *ᵥ θ₁) (D *ᵥ θ₁) :=
  ⟨Matrix.kernelProj_eq_one_sub_transpose_mul_inv (Matrix.vecMul_injective_rowVec h),
    Matrix.kernelProj_rowVec_eq_one_sub h⟩

private lemma norm_mulVec_le_sqrt_dot_mul_frobenius {m d : ℕ} (Δ : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    ‖Δ *ᵥ x‖ ≤ √(x ⬝ᵥ x) * ‖Δ‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  intro i
  have hfnorm : ‖Δ‖ ^ 2 = ∑ k : Fin m, Δ k ⬝ᵥ Δ k := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [dotProduct]
  have hi_le : Δ i ⬝ᵥ Δ i ≤ ‖Δ‖ ^ 2 := by
    rw [hfnorm]; exact Finset.single_le_sum (fun k _ ↦ by
      simpa only [star_trivial] using dotProduct_star_self_nonneg (Δ k)) (Finset.mem_univ i)
  have hxx : 0 ≤ x ⬝ᵥ x := by simpa only [star_trivial] using dotProduct_star_self_nonneg x
  have hcs : ((Δ *ᵥ x) i) ^ 2 ≤ (Δ i ⬝ᵥ Δ i) * (x ⬝ᵥ x) := by
    simpa only [Matrix.mulVec, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ x
  have hsq : ‖(Δ *ᵥ x) i‖ ^ 2 ≤ (√(x ⬝ᵥ x) * ‖Δ‖) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hxx]
    calc ((Δ *ᵥ x) i) ^ 2 ≤ (Δ i ⬝ᵥ Δ i) * (x ⬝ᵥ x) := hcs
      _ ≤ ‖Δ‖ ^ 2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hi_le hxx
      _ = x ⬝ᵥ x * ‖Δ‖ ^ 2 := mul_comm _ _
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma abs_dotProduct_le_sum_abs_mul_norm {m : ℕ} (θ v : Fin m → ℝ) :
    |θ ⬝ᵥ v| ≤ (∑ i : Fin m, |θ i|) * ‖v‖ := by
  calc |θ ⬝ᵥ v| ≤ ∑ i : Fin m, |θ i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |θ i| * ‖v i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin m, |θ i| * ‖v‖ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i : Fin m, |θ i|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

private lemma frobenius_inner_smul_vecMulVec_diagonal {m d : ℕ} (ℓ' : ℝ) (dρ θ_head : Fin m → ℝ)
    (x : Fin d → ℝ) (Δ : Matrix (Fin m) (Fin d) ℝ) :
    ⟪ℓ' • Matrix.vecMulVec (Matrix.diagonal dρ *ᵥ θ_head) x, Δ⟫_ℝ =
      ℓ' * (θ_head ⬝ᵥ (Matrix.diagonal dρ *ᵥ (Δ *ᵥ x))) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Exact Frobenius gradient of a shallow LH-DNN head**. -/
theorem hasGradientAt_shallowObjective {m d : ℕ} {L : ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ_head : Fin m → ℝ} {θ_s : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {ℓ' : ℝ} {dρ : Fin m → ℝ}
    (hL : HasDerivAt L ℓ' (θ_head ⬝ᵥ ρ (θ_s *ᵥ x)))
    (hρ : HasFDerivAt ρ (Matrix.diagonal dρ).mulVecLin.toContinuousLinearMap (θ_s *ᵥ x)) :
    HasGradientAt (fun θ ↦ shallowObjective L ρ θ_head θ x)
      (ℓ' • Matrix.vecMulVec (Matrix.diagonal dρ *ᵥ θ_head) x) θ_s := by
  let k := θ_s *ᵥ x
  let D := Matrix.diagonal dρ
  have hmul_le : ∀ θ : Matrix (Fin m) (Fin d) ℝ, ‖θ *ᵥ x - k‖ ≤ √(x ⬝ᵥ x) * ‖θ - θ_s‖ := fun θ ↦ by
    rw [show θ *ᵥ x - k = (θ - θ_s) *ᵥ x from (Matrix.sub_mulVec θ θ_s x).symm]
    exact norm_mulVec_le_sqrt_dot_mul_frobenius (θ - θ_s) x
  have hmul_bigO : (fun θ : Matrix (Fin m) (Fin d) ℝ ↦ θ *ᵥ x - k) =O[𝓝 θ_s] (· - θ_s) :=
    Asymptotics.isBigO_iff.mpr ⟨√(x ⬝ᵥ x), Eventually.of_forall hmul_le⟩
  have hmul_tend : Tendsto (fun θ : Matrix (Fin m) (Fin d) ℝ ↦ θ *ᵥ x) (𝓝 θ_s) (𝓝 k) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hmul_bigO.norm_norm.trans_tendsto (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id)
  have hρ_lit : (fun θ : Matrix (Fin m) (Fin d) ℝ ↦
      ρ (θ *ᵥ x) - ρ k - D *ᵥ ((θ - θ_s) *ᵥ x)) =o[𝓝 θ_s] (· - θ_s) := by
    refine ((hasFDerivAt_iff_isLittleO.mp hρ).comp_tendsto hmul_tend |>.trans_isBigO
      hmul_bigO).congr' (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, D, k]
  have hdot_lit : (fun θ : Matrix (Fin m) (Fin d) ℝ ↦
      θ_head ⬝ᵥ ρ (θ *ᵥ x) - θ_head ⬝ᵥ ρ k - θ_head ⬝ᵥ (D *ᵥ ((θ - θ_s) *ᵥ x))) =o[𝓝 θ_s]
      (· - θ_s) := by
    have hbd : (fun θ : Matrix (Fin m) (Fin d) ℝ ↦
        θ_head ⬝ᵥ (ρ (θ *ᵥ x) - ρ k - D *ᵥ ((θ - θ_s) *ᵥ x))) =O[𝓝 θ_s]
        (fun θ ↦ ρ (θ *ᵥ x) - ρ k - D *ᵥ ((θ - θ_s) *ᵥ x)) :=
      Asymptotics.isBigO_iff.mpr ⟨∑ i : Fin m, |θ_head i|, Eventually.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs]; exact abs_dotProduct_le_sum_abs_mul_norm θ_head _⟩
    refine (hbd.trans_isLittleO hρ_lit).congr'
      (Eventually.of_forall fun θ ↦ by simp only [dotProduct_sub])
      (Eventually.of_forall fun _ ↦ rfl)
  have hlin_bigO : (fun θ : Matrix (Fin m) (Fin d) ℝ ↦
      θ_head ⬝ᵥ (D *ᵥ ((θ - θ_s) *ᵥ x))) =O[𝓝 θ_s] (· - θ_s) := by
    refine Asymptotics.isBigO_iff.mpr
      ⟨(∑ i : Fin m, |θ_head i|) * (‖dρ‖ * √(x ⬝ᵥ x)), Eventually.of_forall fun θ ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have hD_le : ‖D *ᵥ ((θ - θ_s) *ᵥ x)‖ ≤ ‖dρ‖ * ‖(θ - θ_s) *ᵥ x‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; intro i
      rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (dρ i),
        ← Real.norm_eq_abs (((θ - θ_s) *ᵥ x) i)]
      exact mul_le_mul (norm_le_pi_norm dρ i) (norm_le_pi_norm _ i) (norm_nonneg _) (norm_nonneg _)
    calc |θ_head ⬝ᵥ (D *ᵥ ((θ - θ_s) *ᵥ x))|
        ≤ (∑ i : Fin m, |θ_head i|) * ‖D *ᵥ ((θ - θ_s) *ᵥ x)‖ :=
          abs_dotProduct_le_sum_abs_mul_norm θ_head _
      _ ≤ (∑ i : Fin m, |θ_head i|) * (‖dρ‖ * (√(x ⬝ᵥ x) * ‖θ - θ_s‖)) :=
          mul_le_mul_of_nonneg_left (hD_le.trans (mul_le_mul_of_nonneg_left
            (norm_mulVec_le_sqrt_dot_mul_frobenius _ x) (norm_nonneg _)))
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = (∑ i : Fin m, |θ_head i|) * (‖dρ‖ * √(x ⬝ᵥ x)) * ‖θ - θ_s‖ := by ring
  have hdot_bigO : (fun θ : Matrix (Fin m) (Fin d) ℝ ↦
      θ_head ⬝ᵥ ρ (θ *ᵥ x) - θ_head ⬝ᵥ ρ k) =O[𝓝 θ_s] (· - θ_s) :=
    ((hdot_lit.isBigO).add hlin_bigO).congr'
      (Eventually.of_forall fun θ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hdot_tend : Tendsto (fun θ : Matrix (Fin m) (Fin d) ℝ ↦ θ_head ⬝ᵥ ρ (θ *ᵥ x))
      (𝓝 θ_s) (𝓝 (θ_head ⬝ᵥ ρ k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hdot_bigO.norm_norm.trans_tendsto (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id)
  have hL_lit : (fun θ : Matrix (Fin m) (Fin d) ℝ ↦ L (θ_head ⬝ᵥ ρ (θ *ᵥ x)) -
      L (θ_head ⬝ᵥ ρ k) - ℓ' * (θ_head ⬝ᵥ ρ (θ *ᵥ x) - θ_head ⬝ᵥ ρ k)) =o[𝓝 θ_s] (· - θ_s) := by
    have ho := (hasDerivAt_iff_isLittleO.mp hL).comp_tendsto hdot_tend |>.trans_isBigO hdot_bigO
    refine ho.congr' (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [Function.comp_apply, smul_eq_mul, mul_comm _ ℓ']; rfl
  rw [hasGradientAt_iff_isLittleO]
  refine (hL_lit.add (hdot_lit.const_smul_left ℓ')).congr' (Eventually.of_forall fun θ ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  simp only [shallowObjective_apply, frobenius_inner_smul_vecMulVec_diagonal, Pi.smul_apply,
    smul_eq_mul]
  change _ = L (θ_head ⬝ᵥ ρ (θ *ᵥ x)) - L (θ_head ⬝ᵥ ρ k) -
    ℓ' * (θ_head ⬝ᵥ (D *ᵥ ((θ - θ_s) *ᵥ x)))
  ring

/-- Explicit `gradient` evaluation for `shallowObjective`. -/
theorem gradient_shallowObjective {m d : ℕ} {L : ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ_head : Fin m → ℝ} {θ_s : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {ℓ' : ℝ} {dρ : Fin m → ℝ}
    (hL : HasDerivAt L ℓ' (θ_head ⬝ᵥ ρ (θ_s *ᵥ x)))
    (hρ : HasFDerivAt ρ (Matrix.diagonal dρ).mulVecLin.toContinuousLinearMap (θ_s *ᵥ x)) :
    ∇ (fun θ ↦ shallowObjective L ρ θ_head θ x) θ_s =
      ℓ' • Matrix.vecMulVec (Matrix.diagonal dρ *ᵥ θ_head) x :=
  (hasGradientAt_shallowObjective hL hρ).gradient

/-- Frobenius inner product equals matrix trace `(Aᵀ * B).trace` (`main.tex:632`). -/
theorem frobenius_inner_eq_trace_transpose_mul {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Exact gradient of `shallowObjective` with respect to the per-level linear head `θ_head`
(`main.tex:375-378`). -/
theorem hasGradientAt_shallowObjective_head {m d : ℕ} {L : ℝ → ℝ}
    {ρ : (Fin m → ℝ) → Fin m → ℝ} {θ₀ : EuclideanSpace ℝ (Fin m)}
    {θ_s : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ} {ℓ' : ℝ}
    (hL : HasDerivAt L ℓ' (WithLp.ofLp θ₀ ⬝ᵥ ρ (θ_s *ᵥ x))) :
    HasGradientAt
      (fun θ : EuclideanSpace ℝ (Fin m) ↦ shallowObjective L ρ (WithLp.ofLp θ) θ_s x)
      (ℓ' • WithLp.toLp 2 (ρ (θ_s *ᵥ x))) θ₀ := by
  let zLp : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (ρ (θ_s *ᵥ x))
  have hlin : ∀ θ : EuclideanSpace ℝ (Fin m), WithLp.ofLp θ ⬝ᵥ ρ (θ_s *ᵥ x) = ⟪zLp, θ⟫_ℝ :=
    fun θ ↦ by
      rw [PiLp.inner_apply]
      simp only [zLp, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  have hdot : HasGradientAt (fun θ : EuclideanSpace ℝ (Fin m) ↦ WithLp.ofLp θ ⬝ᵥ ρ (θ_s *ᵥ x))
      zLp θ₀ := by
    simp_rw [hlin]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) zLp).hasFDerivAt
  exact HasDerivAt.comp_hasGradientAt (f := L) hL hdot

private lemma frobenius_inner_smul_right {m d : ℕ} (r : ℝ) (A B : Matrix (Fin m) (Fin d) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

private lemma hasDerivAt_matrix_neg_smul {m d : ℕ} {f : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {g θs δ : Matrix (Fin m) (Fin d) ℝ} (hf : HasGradientAt f g θs) :
    HasDerivAt (fun t : ℝ ↦ f (θs - t • δ)) (-⟪g, δ⟫_ℝ) 0 := by
  have ho := hasGradientAt_iff_isLittleO.mp hf
  have hnorm_eq : ∀ t : ℝ, ‖(θs - t • δ) - θs‖ = |t| * ‖δ‖ := fun t ↦ by
    have hsub : (θs - t • δ) - θs = (-t) • δ := by ext i j; simp [sub_eq_add_neg]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg]
  have hlim : Tendsto (fun t : ℝ ↦ θs - t • δ) (𝓝 (0 : ℝ)) (𝓝 θs) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hsub : Tendsto (fun t : ℝ ↦ θs i j - t * δ i j) (𝓝 (0 : ℝ))
        (𝓝 (θs i j - (0 : ℝ) * δ i j)) :=
      tendsto_const_nhds.sub (tendsto_id.mul_const (δ i j))
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, sub_zero] using hsub
  have hbig : (fun t : ℝ ↦ (θs - t • δ) - θs) =O[𝓝 (0 : ℝ)] (id : ℝ → ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨‖δ‖, Eventually.of_forall fun t ↦ by
      rw [hnorm_eq, Real.norm_eq_abs, id_eq, mul_comm]⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine ((ho.comp_tendsto hlim).trans_isBigO hbig).congr'
    (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  have hsub : (θs - t • δ) - θs = -(t • δ) := by ext i j; simp [sub_eq_add_neg]
  have h0 : θs - (0 : ℝ) • δ = θs := by ext i j; simp
  simp only [Function.comp_apply, zero_add, h0, hsub, inner_neg_right, frobenius_inner_smul_right,
    smul_eq_mul, mul_neg]

private lemma eventually_lt_matrix_along_neg_grad {m d : ℕ} {f : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {g θs δ : Matrix (Fin m) (Fin d) ℝ} (hf : HasGradientAt f g θs) (hpos : 0 < ⟪δ, g⟫_ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (θs - t • δ) < f θs := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (θs - t • δ)) (-⟪δ, g⟫_ℝ) 0 := by
    rw [real_inner_comm]; exact hasDerivAt_matrix_neg_smul hf
  have hslope : (fun t : ℝ ↦ slope (fun s ↦ f (θs - s • δ)) 0 t) =
      (fun t : ℝ ↦ t⁻¹ * (f (θs - t • δ) - f θs)) := by
    ext t
    have h0' : θs - (0 : ℝ) • δ = θs := by ext i j; simp
    rw [slope_def_field, h0', sub_zero, div_eq_inv_mul]
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (θs - t • δ) - f θs)) (𝓝[>] (0 : ℝ))
      (𝓝 (-⟪δ, g⟫_ℝ)) := by
    simpa only [hslope] using (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  filter_upwards [htend.eventually (gt_mem_nhds (neg_lt_zero.mpr hpos)), self_mem_nhdsWithin]
    with t hmul ht
  by_contra hge
  push Not at hge
  exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr hge)) hmul

private lemma commute_diagonal_multiRowProj {i m : ℕ} {dρ : Fin m → ℝ}
    (hDidem : Matrix.diagonal dρ * Matrix.diagonal dρ = Matrix.diagonal dρ)
    (θ : Fin i → Fin m → ℝ) :
    Commute (Matrix.diagonal dρ) (multiRowProjMatrix (Matrix.diagonal dρ) θ).kernelProj := by
  rw [multiRowProjMatrix_eq_mul_of_isSymm (Matrix.isSymm_diagonal dρ)]
  exact Matrix.commute_kernelProj_mul_right _ (Matrix.isHermitian_diagonal dρ) hDidem

private lemma commute_diagonal_rowProj {m : ℕ} {dρ : Fin m → ℝ}
    (hDidem : Matrix.diagonal dρ * Matrix.diagonal dρ = Matrix.diagonal dρ)
    (θ₁ : Fin m → ℝ) :
    Commute (Matrix.diagonal dρ) (rowProjMatrix (Matrix.diagonal dρ) θ₁).kernelProj := by
  rw [rowProjMatrix_def, ← multiRowProjMatrix_def]
  exact commute_diagonal_multiRowProj hDidem (fun _ ↦ θ₁)

private lemma projectedUpdate_eq_kernelProj_mul {p m d : ℕ} {dρ : Fin m → ℝ}
    {A : Matrix (Fin p) (Fin m) ℝ} (hcomm : Commute (Matrix.diagonal dρ) A.kernelProj)
    (ℓ' : ℝ) (θ : Fin m → ℝ) (x : Fin d → ℝ) :
    projectedUpdate ℓ' (Matrix.diagonal dρ) A.kernelProj θ x =
      A.kernelProj * (ℓ' • Matrix.vecMulVec (Matrix.diagonal dρ *ᵥ θ) x) := by
  change ℓ' • Matrix.vecMulVec (Matrix.diagonal dρ *ᵥ (A.kernelProj *ᵥ θ)) x =
    A.kernelProj * (ℓ' • Matrix.vecMulVec (Matrix.diagonal dρ *ᵥ θ) x)
  have hcv : Matrix.diagonal dρ *ᵥ (A.kernelProj *ᵥ θ) =
      A.kernelProj *ᵥ (Matrix.diagonal dρ *ᵥ θ) := by
    rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec]
  rw [Matrix.mul_smul, mul_vecMulVec, hcv]

private lemma shallow_vecMulVec_orth_pair {m d : ℕ} (dρ u w : Fin m → ℝ) (x : Fin d → ℝ)
    (ℓ₁ ℓ₂ : ℝ) (hperp : (Matrix.diagonal dρ *ᵥ u) ⬝ᵥ w = 0) :
    (Matrix.diagonal dρ *ᵥ u) ⬝ᵥ ((ℓ₂ • Matrix.vecMulVec w x) *ᵥ x) = 0 ∧
      ⟪ℓ₂ • Matrix.vecMulVec w x, ℓ₁ • Matrix.vecMulVec (Matrix.diagonal dρ *ᵥ u) x⟫_ℝ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_vecMulVec_mulVec, hperp, zero_mul,
      smul_eq_mul, mul_zero]
  · rw [Matrix.frobenius_inner_smul_left, conj_trivial, frobenius_inner_smul_right,
      frobenius_inner_vecMulVec, dotProduct_comm _ (Matrix.diagonal dρ *ᵥ u), hperp, zero_mul,
      mul_zero, mul_zero]

end ShallowAlgebraAndGradient

/-! ### 2. Shallow projected-gradient theorem: counterexample and faithful repairs -/

section TheoremFive

/-- **Non-idempotent activation counterexample**: with `m = 2`, `d = 1`, `x = ![1]`, the smooth
linear activation `ρ(k) = ![k 0, 2 * k 1]` (`D = diag(1, 2)`), `L₁(u) = u ^ 2`, `L₂(u) = u`,
`θ₁ = ![1, 1]`, `θ₂ = ![1, 1]`, and global minimizer `θs = 0` of `f₁`:
the projected direction `δbar` violates first-order preservation
`(D *ᵥ θ₁) ⬝ᵥ (δbar *ᵥ x) = -2/5 ≠ 0`, has negative alignment `⟪δbar, ∇ f₂ θs⟫_ℝ = -2/5 < 0`,
and strictly increases both `f₁` and the nonstandard objective `nsCombine` for every `t > 0`. -/
theorem theorem5_nonidempotent_counterexample :
    let x : Fin 1 → ℝ := ![1]
    let dρ : Fin 2 → ℝ := ![1, 2]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dρ
    let ρ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun k ↦ D *ᵥ k
    let L₁ : ℝ → ℝ := fun u ↦ u ^ 2
    let L₂ : ℝ → ℝ := fun u ↦ u
    let θ₁ : Fin 2 → ℝ := ![1, 1]
    let θ₂ : Fin 2 → ℝ := ![1, 1]
    let θs : Matrix (Fin 2) (Fin 1) ℝ := 0
    let f₁ : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun θ ↦ shallowObjective L₁ ρ θ₁ θ x
    let f₂ : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun θ ↦ shallowObjective L₂ ρ θ₂ θ x
    let G₂ : Matrix (Fin 2) (Fin 1) ℝ := (1 : ℝ) • Matrix.vecMulVec (D *ᵥ θ₂) x
    let δbar : Matrix (Fin 2) (Fin 1) ℝ :=
      projectedUpdate 1 D (rowProjMatrix D θ₁).kernelProj θ₂ x
    IsMinOn f₁ Set.univ θs ∧
      HasFDerivAt ρ D.mulVecLin.toContinuousLinearMap (θs *ᵥ x) ∧
      HasGradientAt f₂ G₂ θs ∧
      G₂ ≠ 0 ∧
      δbar = Matrix.of (fun i _ ↦ match i with | 0 => (2 / 5 : ℝ) | 1 => -(2 / 5 : ℝ)) ∧
      (D *ᵥ θ₁) ⬝ᵥ (δbar *ᵥ x) = -(2 / 5 : ℝ) ∧
      (D *ᵥ θ₁) ⬝ᵥ (δbar *ᵥ x) ≠ 0 ∧
      ⟪δbar, G₂⟫_ℝ = -(2 / 5 : ℝ) ∧
      ⟪δbar, G₂⟫_ℝ < 0 ∧
      ∀ t : ℝ, 0 < t → f₁ θs < f₁ (θs - t • δbar) ∧
        nsCombine f₁ f₂ θs < nsCombine f₁ f₂ (θs - t • δbar) := by
  intro x dρ D ρ L₁ L₂ θ₁ θ₂ θs f₁ f₂ G₂ δbar
  have hmin : IsMinOn f₁ Set.univ θs := fun θ _ ↦ by
    simp only [f₁, shallowObjective_apply, L₁, θs, Matrix.zero_mulVec]
    rw [show ρ 0 = 0 from Matrix.mulVec_zero D, dotProduct_zero]
    norm_num
    exact sq_nonneg _
  have hρ := D.mulVecLin.toContinuousLinearMap.hasFDerivAt (x := θs *ᵥ x)
  have hgrad₂ := hasGradientAt_shallowObjective (L := L₂) (θ_head := θ₂) (θ_s := θs)
    (hasDerivAt_id _) hρ
  have hG₂ne : G₂ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) h0
    norm_num [G₂, D, dρ, θ₂, x, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal] at h00
  have hv_ne : D *ᵥ θ₁ ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0; norm_num [D, dρ, θ₁, Matrix.mulVec_diagonal] at h00
  have hvv : (D *ᵥ θ₁) ⬝ᵥ (D *ᵥ θ₁) = 5 := by
    norm_num [D, dρ, θ₁, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hproj : (rowProjMatrix D θ₁).kernelProj =
      1 - (5 : ℝ)⁻¹ • Matrix.vecMulVec (D *ᵥ θ₁) (D *ᵥ θ₁) := by
    rw [rowProjMatrix_def, Matrix.kernelProj_rowVec_eq_one_sub hv_ne, hvv]
  have hδbar : δbar =
      Matrix.of (fun i _ ↦ match i with | 0 => (2 / 5 : ℝ) | 1 => -(2 / 5 : ℝ)) := by
    ext i j; fin_cases j
    fin_cases i <;>
      simp only [δbar, projectedUpdate_apply, one_mul, hproj, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Matrix.of_apply, Fin.sum_univ_two] <;>
      norm_num [D, dρ, θ₁, θ₂, x, Matrix.diagonal_apply]
  have hdot1 : (D *ᵥ θ₁) ⬝ᵥ (δbar *ᵥ x) = -(2 / 5 : ℝ) := by
    rw [hδbar]
    norm_num [D, dρ, θ₁, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hinner : ⟪δbar, G₂⟫_ℝ = -(2 / 5 : ℝ) := by
    rw [hδbar, Matrix.frobenius_real_inner_eq_sum_mul]
    norm_num [G₂, D, dρ, θ₂, x, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  refine ⟨hmin, hρ, hgrad₂, hG₂ne, hδbar, hdot1, by rw [hdot1]; norm_num, hinner,
    by rw [hinner]; norm_num, fun t ht ↦ ?_⟩
  have hf1_0 : f₁ θs = 0 := by simp [f₁, shallowObjective_apply, L₁, θs, ρ]
  have hf2_0 : f₂ θs = 0 := by simp [f₂, shallowObjective_apply, L₂, θs, ρ]
  have hf1_t : f₁ (θs - t • δbar) = (4 / 25 : ℝ) * t ^ 2 := by
    simp only [f₁, shallowObjective_apply, L₁, ρ, θs, zero_sub, Matrix.neg_mulVec,
      Matrix.smul_mulVec]
    rw [hδbar]
    norm_num [D, dρ, θ₁, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.diagonal_apply]; ring
  have hf2_t : f₂ (θs - t • δbar) = (2 / 5 : ℝ) * t := by
    simp only [f₂, shallowObjective_apply, L₂, ρ, θs, zero_sub, Matrix.neg_mulVec,
      Matrix.smul_mulVec]
    rw [hδbar]
    norm_num [D, dρ, θ₂, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.diagonal_apply]; ring
  refine ⟨by rw [hf1_0, hf1_t]; positivity, ?_⟩
  rw [show nsCombine f₁ f₂ θs = 0 by simp [nsCombine_apply, hf1_0, hf2_0], nsCombine_apply,
    hf1_t, hf2_t]
  exact add_pos (by exact_mod_cast (by positivity : (0 : ℝ) < (4 / 25 : ℝ) * t ^ 2))
    (mul_pos Hyperreal.epsilon_pos (by exact_mod_cast (by positivity : (0 : ℝ) < (2 / 5 : ℝ) * t)))

/-- **Repaired shallow projected-gradient theorem (idempotent Jacobian)**: when the diagonal
Jacobian `D := Matrix.diagonal dρ` at `θs *ᵥ x` is idempotent (`D * D = D`), `D` commutes with
`P := (rowProjMatrix D θ₁).kernelProj`, so the projected update
`δbar := projectedUpdate ℓ'₂ D P θ₂ x` preserves `f₁` to first order, has nonnegative alignment
`⟪δbar, G₂⟫_ℝ = ‖δbar‖ ^ 2 ≥ 0`, and under local affinity of `ρ` near `θs *ᵥ x` preserves `f₁`
identically and strictly decreases `nsCombine f₁ f₂` for all sufficiently small `t > 0`. -/
theorem theorem5_repaired_idempotent_first_order {m d : ℕ}
    {L₁ L₂ : ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ₁ θ₂ : Fin m → ℝ} {θs : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {ℓ'₁ ℓ'₂ : ℝ} {dρ : Fin m → ℝ}
    (hDidem : Matrix.diagonal dρ * Matrix.diagonal dρ = Matrix.diagonal dρ)
    (hL₁ : HasDerivAt L₁ ℓ'₁ (θ₁ ⬝ᵥ ρ (θs *ᵥ x)))
    (hL₂ : HasDerivAt L₂ ℓ'₂ (θ₂ ⬝ᵥ ρ (θs *ᵥ x)))
    (hρ : HasFDerivAt ρ (Matrix.diagonal dρ).mulVecLin.toContinuousLinearMap (θs *ᵥ x)) :
    let D := Matrix.diagonal dρ
    let A := rowProjMatrix D θ₁
    let P := A.kernelProj
    let G₁ := ℓ'₁ • Matrix.vecMulVec (D *ᵥ θ₁) x
    let G₂ := ℓ'₂ • Matrix.vecMulVec (D *ᵥ θ₂) x
    let δbar := projectedUpdate ℓ'₂ D P θ₂ x
    let f₁ := fun θ ↦ shallowObjective L₁ ρ θ₁ θ x
    let f₂ := fun θ ↦ shallowObjective L₂ ρ θ₂ θ x
    Commute D P ∧
      δbar = P * G₂ ∧
      (D *ᵥ θ₁) ⬝ᵥ (δbar *ᵥ x) = 0 ∧
      ⟪δbar, G₁⟫_ℝ = 0 ∧
      HasDerivAt (fun t : ℝ ↦ f₁ (θs - t • δbar)) 0 0 ∧
      ⟪δbar, G₂⟫_ℝ = ‖δbar‖ ^ 2 ∧
      0 ≤ ⟪δbar, G₂⟫_ℝ ∧
      (ℓ'₂ ≠ 0 → x ≠ 0 → P *ᵥ (D *ᵥ θ₂) ≠ 0 → 0 < ⟪δbar, G₂⟫_ℝ) ∧
      ((∀ᶠ t in 𝓝[>] (0 : ℝ),
          ρ (θs *ᵥ x - t • (δbar *ᵥ x)) = ρ (θs *ᵥ x) - t • (D *ᵥ (δbar *ᵥ x))) →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), f₁ (θs - t • δbar) = f₁ θs) ∧
          (0 < ⟪δbar, G₂⟫_ℝ →
            ∀ᶠ t in 𝓝[>] (0 : ℝ), nsCombine f₁ f₂ (θs - t • δbar) < nsCombine f₁ f₂ θs)) := by
  intro D A P G₁ G₂ δbar f₁ f₂
  have hcomm : Commute D P := commute_diagonal_rowProj hDidem θ₁
  have hcomm_vec : D *ᵥ (P *ᵥ θ₂) = P *ᵥ (D *ᵥ θ₂) := by
    rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec]
  have hδeq : δbar = P * G₂ := projectedUpdate_eq_kernelProj_mul hcomm ℓ'₂ θ₂ x
  have hpair := shallow_vecMulVec_orth_pair dρ θ₁ (P *ᵥ (D *ᵥ θ₂)) x ℓ'₁ ℓ'₂
    (Matrix.dotProduct_kernelProj_rowVec (D *ᵥ θ₁) (D *ᵥ θ₂))
  have hdot1 : (D *ᵥ θ₁) ⬝ᵥ (δbar *ᵥ x) = 0 := by
    change (D *ᵥ θ₁) ⬝ᵥ ((ℓ'₂ • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ₂)) x) *ᵥ x) = 0
    rw [hcomm_vec]; exact hpair.1
  have hinner1 : ⟪δbar, G₁⟫_ℝ = 0 := by
    change ⟪ℓ'₂ • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ₂)) x, ℓ'₁ • Matrix.vecMulVec (D *ᵥ θ₁) x⟫_ℝ = 0
    rw [hcomm_vec]; exact hpair.2
  have hgrad₂ := hasGradientAt_shallowObjective hL₂ hρ
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ f₁ (θs - t • δbar)) 0 0 := by
    have hd := hasDerivAt_matrix_neg_smul (δ := δbar) (hasGradientAt_shallowObjective hL₁ hρ)
    rwa [real_inner_comm, hinner1, neg_zero] at hd
  have hinner2 : ⟪δbar, G₂⟫_ℝ = ‖δbar‖ ^ 2 := by
    rw [hδeq, Matrix.frobenius_inner_kernelProj_mul_self_eq_norm_sq]
  have hpos_of_ne : ℓ'₂ ≠ 0 → x ≠ 0 → P *ᵥ (D *ᵥ θ₂) ≠ 0 → 0 < ⟪δbar, G₂⟫_ℝ := fun hℓ hx hp ↦ by
    have hδne : δbar ≠ 0 := by
      change ℓ'₂ • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ₂)) x ≠ 0
      rw [hcomm_vec]; exact smul_vecMulVec_ne_zero hℓ hp hx
    rw [hinner2]; exact sq_pos_of_pos (norm_pos_iff.mpr hδne)
  refine ⟨hcomm, hδeq, hdot1, hinner1, hderiv1, hinner2, by rw [hinner2]; positivity, hpos_of_ne,
    fun haff ↦ ?_⟩
  have hf1_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), f₁ (θs - t • δbar) = f₁ θs := by
    filter_upwards [haff] with t ht
    have hdot_zero : θ₁ ⬝ᵥ (D *ᵥ (δbar *ᵥ x)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (Matrix.isSymm_diagonal dρ).eq]
      exact hdot1
    simp only [f₁, shallowObjective_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, ht,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_zero, mul_zero, sub_zero]
  refine ⟨hf1_eq, fun hpos2 ↦ ?_⟩
  filter_upwards [hf1_eq, eventually_lt_matrix_along_neg_grad hgrad₂ hpos2] with t ht1 ht2
  rw [nsCombine_apply, nsCombine_apply, ht1]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (Hyperreal.coe_lt_coe.mpr ht2)
    Hyperreal.epsilon_pos) _

/-- **Unconditional gradient projection (arbitrary `C¹` activation)**: without assuming `D * D = D`,
directly projecting the second-head gradient `G₂` via
`Δ := P * G₂ = ℓ'₂ • vecMulVec (P *ᵥ (D *ᵥ θ₂)) x` preserves `f₁` to first order and achieves
nonnegative (strict when `Δ ≠ 0`) alignment with `G₂`. -/
theorem theorem5_repaired_general_grad_proj {m d : ℕ}
    {L₁ L₂ : ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ₁ θ₂ : Fin m → ℝ} {θs : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {ℓ'₁ ℓ'₂ : ℝ} {dρ : Fin m → ℝ}
    (hL₁ : HasDerivAt L₁ ℓ'₁ (θ₁ ⬝ᵥ ρ (θs *ᵥ x)))
    (hL₂ : HasDerivAt L₂ ℓ'₂ (θ₂ ⬝ᵥ ρ (θs *ᵥ x)))
    (hρ : HasFDerivAt ρ (Matrix.diagonal dρ).mulVecLin.toContinuousLinearMap (θs *ᵥ x)) :
    let D := Matrix.diagonal dρ
    let A := rowProjMatrix D θ₁
    let P := A.kernelProj
    let G₁ := ℓ'₁ • Matrix.vecMulVec (D *ᵥ θ₁) x
    let G₂ := ℓ'₂ • Matrix.vecMulVec (D *ᵥ θ₂) x
    let Δ := ℓ'₂ • Matrix.vecMulVec (P *ᵥ (D *ᵥ θ₂)) x
    let f₁ := fun θ ↦ shallowObjective L₁ ρ θ₁ θ x
    let f₂ := fun θ ↦ shallowObjective L₂ ρ θ₂ θ x
    Δ = P * G₂ ∧
      (D *ᵥ θ₁) ⬝ᵥ (Δ *ᵥ x) = 0 ∧
      ⟪Δ, G₁⟫_ℝ = 0 ∧
      HasDerivAt (fun t : ℝ ↦ f₁ (θs - t • Δ)) 0 0 ∧
      ⟪Δ, G₂⟫_ℝ = ‖Δ‖ ^ 2 ∧
      0 ≤ ⟪Δ, G₂⟫_ℝ ∧
      (ℓ'₂ ≠ 0 → x ≠ 0 → P *ᵥ (D *ᵥ θ₂) ≠ 0 →
        0 < ⟪Δ, G₂⟫_ℝ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), f₂ (θs - t • Δ) < f₂ θs) := by
  intro D A P G₁ G₂ Δ f₁ f₂
  have hΔeq : Δ = P * G₂ := by
    change ℓ'₂ • Matrix.vecMulVec (P *ᵥ (D *ᵥ θ₂)) x = P * (ℓ'₂ • Matrix.vecMulVec (D *ᵥ θ₂) x)
    rw [Matrix.mul_smul, mul_vecMulVec]
  have hpair := shallow_vecMulVec_orth_pair dρ θ₁ (P *ᵥ (D *ᵥ θ₂)) x ℓ'₁ ℓ'₂
    (Matrix.dotProduct_kernelProj_rowVec (D *ᵥ θ₁) (D *ᵥ θ₂))
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ f₁ (θs - t • Δ)) 0 0 := by
    have hd := hasDerivAt_matrix_neg_smul (δ := Δ) (hasGradientAt_shallowObjective hL₁ hρ)
    rwa [real_inner_comm, hpair.2, neg_zero] at hd
  have hinner2 : ⟪Δ, G₂⟫_ℝ = ‖Δ‖ ^ 2 := by
    rw [hΔeq, Matrix.frobenius_inner_kernelProj_mul_self_eq_norm_sq]
  refine ⟨hΔeq, hpair.1, hpair.2, hderiv1, hinner2, by rw [hinner2]; positivity, fun hℓ hx hp ↦ ?_⟩
  have hpos : 0 < ⟪Δ, G₂⟫_ℝ := by
    rw [hinner2]; exact sq_pos_of_pos (norm_pos_iff.mpr (smul_vecMulVec_ne_zero hℓ hp hx))
  exact ⟨hpos, eventually_lt_matrix_along_neg_grad (hasGradientAt_shallowObjective hL₂ hρ) hpos⟩

/-- **Smooth nonlinear curvature counterexample (even with idempotent `D = 1`)**: with `m = 2`,
`d = 1`, `x = ![1]`, smooth activation `ρ(k) = ![k 0 + (k 0) ^ 2, k 1 + (k 1) ^ 2]`,
`L₁(u) = u ^ 2`, `L₂(u) = u`, `θ₁ = ![1, 1]`, `θ₂ = ![1, -1]`, and global minimizer `θs = 0`:
the diagonal Jacobian `D = 1` satisfies `D * D = D`, first-order sensitivity vanishes
(`(D *ᵥ θ₁) ⬝ᵥ (δbar *ᵥ x) = 0`), and `⟪δbar, G₂⟫_ℝ = 2 > 0`, yet quadratic curvature of `ρ`
makes `f₁ (θs - t • δbar) = 4 * t ^ 4 > 0` and strictly increases `nsCombine f₁ f₂` for every real
step `t > 0` — demonstrating the sharpness of local affinity independently of `D * D = D`. -/
theorem theorem5_nonlinear_curvature_counterexample :
    let x : Fin 1 → ℝ := ![1]
    let dρ : Fin 2 → ℝ := ![1, 1]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dρ
    let ρ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun k ↦ ![k 0 + (k 0) ^ 2, k 1 + (k 1) ^ 2]
    let L₁ : ℝ → ℝ := fun u ↦ u ^ 2
    let L₂ : ℝ → ℝ := fun u ↦ u
    let θ₁ : Fin 2 → ℝ := ![1, 1]
    let θ₂ : Fin 2 → ℝ := ![1, -1]
    let θs : Matrix (Fin 2) (Fin 1) ℝ := 0
    let f₁ : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun θ ↦ shallowObjective L₁ ρ θ₁ θ x
    let f₂ : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun θ ↦ shallowObjective L₂ ρ θ₂ θ x
    let G₂ : Matrix (Fin 2) (Fin 1) ℝ := (1 : ℝ) • Matrix.vecMulVec (D *ᵥ θ₂) x
    let δbar : Matrix (Fin 2) (Fin 1) ℝ :=
      projectedUpdate 1 D (rowProjMatrix D θ₁).kernelProj θ₂ x
    D * D = D ∧
      IsMinOn f₁ Set.univ θs ∧
      HasFDerivAt ρ D.mulVecLin.toContinuousLinearMap (θs *ᵥ x) ∧
      HasGradientAt f₂ G₂ θs ∧
      (D *ᵥ θ₁) ⬝ᵥ (δbar *ᵥ x) = 0 ∧
      ⟪δbar, G₂⟫_ℝ = 2 ∧
      ∀ t : ℝ, 0 < t →
        f₁ (θs - t • δbar) = 4 * t ^ 4 ∧
        f₁ θs < f₁ (θs - t • δbar) ∧
        nsCombine f₁ f₂ θs < nsCombine f₁ f₂ (θs - t • δbar) := by
  intro x dρ D ρ L₁ L₂ θ₁ θ₂ θs f₁ f₂ G₂ δbar
  have hD1 : D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [D, dρ]
  have hDidem : D * D = D := by rw [hD1, Matrix.mul_one]
  have hmin : IsMinOn f₁ Set.univ θs := fun θ _ ↦ by
    simp only [f₁, shallowObjective_apply, L₁, θs, Matrix.zero_mulVec, ρ]
    norm_num [θ₁, dotProduct, Fin.sum_univ_two]; exact sq_nonneg _
  have hρ : HasFDerivAt ρ D.mulVecLin.toContinuousLinearMap (θs *ᵥ x) := by
    have hk0 : θs *ᵥ x = 0 := by simp [θs]
    rw [hk0, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) hc] with k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [sub_zero, pi_norm_le_iff_of_nonneg (mul_nonneg hc.le (norm_nonneg k))]
    intro i
    have hki : |k i| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm k i
    have hval : |(ρ k - ρ 0 - D.mulVecLin.toContinuousLinearMap k) i| = |k i| ^ 2 := by
      fin_cases i <;>
        simp [ρ, hD1, LinearMap.coe_toContinuousLinearMap', sq_abs]
    rw [Real.norm_eq_abs, hval]
    calc |k i| ^ 2 = |k i| * |k i| := sq _
      _ ≤ ‖k‖ * ‖k‖ := mul_le_mul hki hki (abs_nonneg _) (norm_nonneg _)
      _ ≤ c * ‖k‖ := mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
  have hgrad₂ := hasGradientAt_shallowObjective (L := L₂) (θ_head := θ₂) (θ_s := θs)
    (hasDerivAt_id _) hρ
  have hPθ₂ : (rowProjMatrix D θ₁).kernelProj *ᵥ θ₂ = θ₂ := by
    refine (Matrix.kernelProj_mulVec_eq_self_iff_mulVec_eq_zero _ _).mpr ?_
    ext r; fin_cases r
    norm_num [rowProjMatrix_apply, hD1, θ₁, θ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hδbar : δbar = Matrix.vecMulVec θ₂ x := by
    change projectedUpdate 1 D (rowProjMatrix D θ₁).kernelProj θ₂ x = Matrix.vecMulVec θ₂ x
    rw [projectedUpdate_def, hPθ₂, hD1, Matrix.one_mulVec, one_smul]
  have hdot1 : (D *ᵥ θ₁) ⬝ᵥ (δbar *ᵥ x) = 0 := by
    rw [hD1, hδbar]
    norm_num [θ₁, θ₂, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
  have hinner : ⟪δbar, G₂⟫_ℝ = 2 := by
    rw [hδbar, Matrix.frobenius_real_inner_eq_sum_mul]
    norm_num [G₂, hD1, θ₂, x, Matrix.vecMulVec_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  refine ⟨hDidem, hmin, hρ, hgrad₂, hdot1, hinner, fun t ht ↦ ?_⟩
  have hf1_0 : f₁ θs = 0 := by
    simp [f₁, shallowObjective_apply, L₁, θs, ρ, θ₁, dotProduct, Fin.sum_univ_two]
  have hf2_0 : f₂ θs = 0 := by
    simp [f₂, shallowObjective_apply, L₂, θs, ρ, θ₂, dotProduct, Fin.sum_univ_two]
  have hf1_t : f₁ (θs - t • δbar) = 4 * t ^ 4 := by
    simp only [f₁, shallowObjective_apply, L₁, θs, zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec,
      hδbar]
    norm_num [ρ, θ₁, θ₂, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
    ring
  have hf2_t : f₂ (θs - t • δbar) = -2 * t := by
    simp only [f₂, shallowObjective_apply, L₂, θs, zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec,
      hδbar]
    norm_num [ρ, θ₂, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
    ring
  refine ⟨hf1_t, by rw [hf1_0, hf1_t]; positivity, ?_⟩
  rw [show nsCombine f₁ f₂ θs = 0 by simp [nsCombine_apply, hf1_0, hf2_0], nsCombine_apply,
    hf1_t, hf2_t]
  have htwo : 2 * Hyperreal.epsilon < ((4 * t ^ 3 : ℝ) : ℝ*) := by
    have hmul := mul_lt_mul_of_pos_left
      (Hyperreal.epsilon_lt_of_pos (by positivity : 0 < 2 * t ^ 3)) (by norm_num : (0 : ℝ*) < 2)
    have heq : (2 : ℝ*) * ((2 * t ^ 3 : ℝ) : ℝ*) = ((4 * t ^ 3 : ℝ) : ℝ*) := by
      exact_mod_cast (by ring : (2 : ℝ) * (2 * t ^ 3) = 4 * t ^ 3)
    rwa [heq] at hmul
  have hprod := mul_pos (Hyperreal.coe_pos.mpr ht) (sub_pos.mpr htwo)
  have halg : (t : ℝ*) * (((4 * t ^ 3 : ℝ) : ℝ*) - 2 * Hyperreal.epsilon) =
      ((4 * t ^ 4 : ℝ) : ℝ*) + Hyperreal.epsilon * ((-2 * t : ℝ) : ℝ*) := by
    have hc3 : ((4 * t ^ 3 : ℝ) : ℝ*) = 4 * (t : ℝ*) ^ 3 := by exact_mod_cast rfl
    have hc4 : ((4 * t ^ 4 : ℝ) : ℝ*) = 4 * (t : ℝ*) ^ 4 := by exact_mod_cast rfl
    have hc2 : ((-2 * t : ℝ) : ℝ*) = -2 * (t : ℝ*) := by exact_mod_cast rfl
    rw [hc3, hc4, hc2]; ring
  rwa [halg] at hprod

end TheoremFive

/-! ### 3. Constrained Frobenius optimality: faithful Corollary 2 -/

section CorollaryTwo

private lemma dotProduct_mulVec_self_le_frobenius_norm_sq {m d : ℕ} (Δ : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    (Δ *ᵥ x) ⬝ᵥ (Δ *ᵥ x) ≤ ‖Δ‖ ^ 2 * (x ⬝ᵥ x) := by
  have hrow : ∀ i : Fin m, ((Δ *ᵥ x) i) ^ 2 ≤ (Δ i ⬝ᵥ Δ i) * (x ⬝ᵥ x) := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ x
  have hfnorm : ‖Δ‖ ^ 2 = ∑ i : Fin m, Δ i ⬝ᵥ Δ i := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [dotProduct]
  calc (Δ *ᵥ x) ⬝ᵥ (Δ *ᵥ x) = ∑ i : Fin m, ((Δ *ᵥ x) i) ^ 2 := by simp only [dotProduct, sq]
    _ ≤ ∑ i : Fin m, (Δ i ⬝ᵥ Δ i) * (x ⬝ᵥ x) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ‖Δ‖ ^ 2 * (x ⬝ᵥ x) := by rw [← Finset.sum_mul, hfnorm]

/-- **Directional-kernel Frobenius Cauchy–Schwarz bound**: under `A *ᵥ (Δ *ᵥ x) = 0` and
`‖Δ‖ ≤ 1`, `⟪Δ, ℓ' • Matrix.vecMulVec v x⟫_ℝ ≤ ‖A.kernelProj * (ℓ' • Matrix.vecMulVec v x)‖`. -/
theorem frobenius_inner_le_norm_kernelProj_mul_of_mulVec {p m d : ℕ}
    (A : Matrix (Fin p) (Fin m) ℝ) {Δ : Matrix (Fin m) (Fin d) ℝ}
    (v : Fin m → ℝ) (x : Fin d → ℝ) (ℓ' : ℝ)
    (hker : A *ᵥ (Δ *ᵥ x) = 0) (hnorm : ‖Δ‖ ≤ 1) :
    ⟪Δ, ℓ' • Matrix.vecMulVec v x⟫_ℝ ≤ ‖A.kernelProj * (ℓ' • Matrix.vecMulVec v x)‖ := by
  let u : Fin m → ℝ := ℓ' • (A.kernelProj *ᵥ v)
  have hfix : A.kernelProj *ᵥ (Δ *ᵥ x) = Δ *ᵥ x :=
    (Matrix.kernelProj_mulVec_eq_self_iff_mulVec_eq_zero A (Δ *ᵥ x)).mpr hker
  have hpair : ⟪Δ, ℓ' • Matrix.vecMulVec v x⟫_ℝ = u ⬝ᵥ (Δ *ᵥ x) := by
    rw [frobenius_inner_smul_right, Matrix.frobenius_real_inner_eq_sum_mul]
    have h1' : (∑ i, ∑ j, Δ i j * Matrix.vecMulVec v x i j) = (Δ *ᵥ x) ⬝ᵥ v :=
      calc (∑ i, ∑ j, Δ i j * Matrix.vecMulVec v x i j) = ∑ i, (∑ j, Δ i j * x j) * v i :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [Matrix.vecMulVec_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (Δ *ᵥ x) ⬝ᵥ v := rfl
    have h2 : (Δ *ᵥ x) ⬝ᵥ v = (A.kernelProj *ᵥ v) ⬝ᵥ (Δ *ᵥ x) :=
      calc (Δ *ᵥ x) ⬝ᵥ v = v ⬝ᵥ (A.kernelProj *ᵥ (Δ *ᵥ x)) := by rw [dotProduct_comm, hfix]
        _ = (A.kernelProj *ᵥ v) ⬝ᵥ (Δ *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_kernelProj]
    rw [h1', h2]; dsimp [u]; rw [smul_dotProduct, smul_eq_mul]
  have hcs_u : (u ⬝ᵥ (Δ *ᵥ x)) ^ 2 ≤ (u ⬝ᵥ u) * ((Δ *ᵥ x) ⬝ᵥ (Δ *ᵥ x)) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (Δ *ᵥ x)
  have hpg : ‖A.kernelProj * (ℓ' • Matrix.vecMulVec v x)‖ ^ 2 = (u ⬝ᵥ u) * (x ⬝ᵥ x) := by
    rw [Matrix.mul_smul, mul_vecMulVec, ← Matrix.smul_vecMulVec, frobenius_norm_sq_vecMulVec]
  have hu_nonneg : 0 ≤ u ⬝ᵥ u := by simpa only [star_trivial] using dotProduct_star_self_nonneg u
  have hΔ_sq : ‖Δ‖ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by simpa only [star_trivial] using dotProduct_star_self_nonneg x
  have hle_sq : (u ⬝ᵥ (Δ *ᵥ x)) ^ 2 ≤ ‖A.kernelProj * (ℓ' • Matrix.vecMulVec v x)‖ ^ 2 := by
    calc (u ⬝ᵥ (Δ *ᵥ x)) ^ 2 ≤ (u ⬝ᵥ u) * ((Δ *ᵥ x) ⬝ᵥ (Δ *ᵥ x)) := hcs_u
      _ ≤ (u ⬝ᵥ u) * (‖Δ‖ ^ 2 * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le_frobenius_norm_sq Δ x) hu_nonneg
      _ ≤ (u ⬝ᵥ u) * (1 * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔ_sq hxx_nonneg) hu_nonneg
      _ = ‖A.kernelProj * (ℓ' • Matrix.vecMulVec v x)‖ ^ 2 := by rw [one_mul, hpg]
  rw [hpair]; exact le_of_sq_le_sq hle_sq (norm_nonneg _)

/-- **Faithful Corollary 2 (Constrained Frobenius Optimality)**: under `D * D = D`, `ℓ'₂ ≠ 0`,
`x ≠ 0`, and `P *ᵥ (D *ᵥ θ₂) ≠ 0`, `‖δbar‖⁻¹ • δbar` maximizes `⟪Δ, G₂⟫_ℝ` over both
`{Δ | A * Δ = 0 ∧ ‖Δ‖ ≤ 1}` and `{Δ | A *ᵥ (Δ *ᵥ x) = 0 ∧ ‖Δ‖ ≤ 1}`. -/
theorem corollary2_repaired_frobenius_max {m d : ℕ}
    {θ₁ θ₂ : Fin m → ℝ} {dρ : Fin m → ℝ} {x : Fin d → ℝ} {ℓ'₂ : ℝ}
    (hDidem : Matrix.diagonal dρ * Matrix.diagonal dρ = Matrix.diagonal dρ)
    (hℓ : ℓ'₂ ≠ 0) (hx : x ≠ 0)
    (hp : (rowProjMatrix (Matrix.diagonal dρ) θ₁).kernelProj *ᵥ
      (Matrix.diagonal dρ *ᵥ θ₂) ≠ 0) :
    let D := Matrix.diagonal dρ
    let A := rowProjMatrix D θ₁
    let P := A.kernelProj
    let G₂ := ℓ'₂ • Matrix.vecMulVec (D *ᵥ θ₂) x
    let δbar := projectedUpdate ℓ'₂ D P θ₂ x
    let δ₀ := ‖δbar‖⁻¹ • δbar
    δbar = P * G₂ ∧
      δ₀ = ‖P * G₂‖⁻¹ • (P * G₂) ∧
      A * δ₀ = 0 ∧
      A *ᵥ (δ₀ *ᵥ x) = 0 ∧
      ‖δ₀‖ = 1 ∧
      0 < ⟪δ₀, G₂⟫_ℝ ∧
      IsMaxOn (fun Δ ↦ ⟪Δ, G₂⟫_ℝ) {Δ : Matrix (Fin m) (Fin d) ℝ | A * Δ = 0 ∧ ‖Δ‖ ≤ 1} δ₀ ∧
      IsMaxOn (fun Δ ↦ ⟪Δ, G₂⟫_ℝ)
        {Δ : Matrix (Fin m) (Fin d) ℝ | A *ᵥ (Δ *ᵥ x) = 0 ∧ ‖Δ‖ ≤ 1} δ₀ := by
  classical
  intro D A P G₂ δbar δ₀
  have hcomm : Commute D P := commute_diagonal_rowProj hDidem θ₁
  have hcomm_vec : D *ᵥ (P *ᵥ θ₂) = P *ᵥ (D *ᵥ θ₂) := by
    rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec]
  have hδeq : δbar = P * G₂ := projectedUpdate_eq_kernelProj_mul hcomm ℓ'₂ θ₂ x
  have hδ₀_eq : δ₀ = ‖P * G₂‖⁻¹ • (P * G₂) := by
    change ‖δbar‖⁻¹ • δbar = ‖P * G₂‖⁻¹ • (P * G₂)
    rw [hδeq]
  have hPne : P * G₂ ≠ 0 := by
    rw [← hδeq]
    change ℓ'₂ • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ₂)) x ≠ 0
    rw [hcomm_vec]
    exact smul_vecMulVec_ne_zero hℓ hp hx
  obtain ⟨hker, hnorm, hpos, hmax⟩ := Matrix.isMaxOn_frobenius_inner_kernelProj_mul A G₂ hPne
  rw [← hδ₀_eq] at hker hnorm hpos hmax
  have hker_vec : A *ᵥ (δ₀ *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec, hker, Matrix.zero_mulVec]
  have hval : ⟪δ₀, G₂⟫_ℝ = ‖P * G₂‖ := by
    rw [hδ₀_eq]
    exact Matrix.frobenius_inner_smul_inv_norm_kernelProj_mul A G₂
  have hmax_vec : IsMaxOn (fun Δ ↦ ⟪Δ, G₂⟫_ℝ)
      {Δ : Matrix (Fin m) (Fin d) ℝ | A *ᵥ (Δ *ᵥ x) = 0 ∧ ‖Δ‖ ≤ 1} δ₀ := fun Δ hΔ ↦ by
    change ⟪Δ, G₂⟫_ℝ ≤ ⟪δ₀, G₂⟫_ℝ
    rw [hval]
    exact frobenius_inner_le_norm_kernelProj_mul_of_mulVec A (D *ᵥ θ₂) x ℓ'₂ hΔ.1 hΔ.2
  exact ⟨hδeq, hδ₀_eq, hker, hker_vec, hnorm, hpos, hmax, hmax_vec⟩

private lemma not_isLocalMin_of_continuousOn_injOn {L₁ : ℝ → ℝ} {y₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 y₀) (hcont : ContinuousOn L₁ s) (hinj : Set.InjOn L₁ s) :
    ¬ IsLocalMin L₁ y₀ := by
  intro hmin
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs hmin)
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hsub : Set.Icc (y₀ - δ) (y₀ + δ) ⊆ Metric.ball y₀ r := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hu1 : y₀ - r / 2 ≤ u := hu.1
    have hu2 : u ≤ y₀ + r / 2 := hu.2
    constructor <;> linarith
  have hleft_mem : y₀ - δ ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨le_rfl, by linarith⟩
  have hmid_mem : y₀ ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
  have hright_mem : y₀ + δ ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith, le_rfl⟩
  have hlt_l : L₁ y₀ < L₁ (y₀ - δ) := lt_of_le_of_ne (hr (hsub hleft_mem)).2 fun heq ↦
    (by linarith : y₀ ≠ y₀ - δ) (hinj (hr (hsub hmid_mem)).1 (hr (hsub hleft_mem)).1 heq)
  have hlt_r : L₁ y₀ < L₁ (y₀ + δ) := lt_of_le_of_ne (hr (hsub hright_mem)).2 fun heq ↦
    (by linarith : y₀ ≠ y₀ + δ) (hinj (hr (hsub hmid_mem)).1 (hr (hsub hright_mem)).1 heq)
  let v : ℝ := min (L₁ (y₀ - δ)) (L₁ (y₀ + δ))
  have hv_gt : L₁ y₀ < v := lt_min hlt_l hlt_r
  have hcont_l : ContinuousOn L₁ (Set.Icc (y₀ - δ) y₀) :=
    hcont.mono fun u hu ↦ (hr (hsub ⟨hu.1, by linarith [hu.2]⟩)).1
  have hcont_r : ContinuousOn L₁ (Set.Icc y₀ (y₀ + δ)) :=
    hcont.mono fun u hu ↦ (hr (hsub ⟨by linarith [hu.1], hu.2⟩)).1
  obtain ⟨u₁, hu₁, hL₁⟩ := intermediate_value_Icc' (by linarith) hcont_l ⟨hv_gt.le, min_le_left _ _⟩
  obtain ⟨u₂, hu₂, hL₂⟩ := intermediate_value_Icc (by linarith) hcont_r ⟨hv_gt.le, min_le_right _ _⟩
  have hu₁_lt : u₁ < y₀ := lt_of_le_of_ne hu₁.2 fun h ↦ (h ▸ hL₁ ▸ hv_gt).ne rfl
  have hu_ne : u₁ ≠ u₂ := (hu₁_lt.trans_le hu₂.1).ne
  exact hu_ne (hinj (hr (hsub ⟨hu₁.1, by linarith [hu₁.2]⟩)).1
    (hr (hsub ⟨by linarith [hu₂.1], hu₂.2⟩)).1 (hL₁.trans hL₂.symm))

/-- **Incompatibility of local minimum and local injectivity in `cor:secondary_grad_at_opt_12dnn`**:
whenever `ρ (θs *ᵥ x) ≠ 0`, a loss `L₁` that is continuous and locally injective on a neighborhood
`s ∈ 𝓝 (θ₁ ⬝ᵥ ρ (θs *ᵥ x))` cannot attain a local minimum of `(θ₁', θs') ↦ shallowObjective L₁ ρ
θ₁' θs' x` at `(θ₁, θs)`. -/
theorem corollary2_localMin_localInjective_incompatible {m d : ℕ}
    {L₁ : ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ₁ : Fin m → ℝ} {θs : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 (θ₁ ⬝ᵥ ρ (θs *ᵥ x)))
    (hcont : ContinuousOn L₁ s) (hinj : Set.InjOn L₁ s)
    (hz : ρ (θs *ᵥ x) ≠ 0) :
    ¬ IsLocalMin
      (fun p : (Fin m → ℝ) × Matrix (Fin m) (Fin d) ℝ ↦ shallowObjective L₁ ρ p.1 p.2 x)
      (θ₁, θs) := by
  intro hmin
  let z := ρ (θs *ᵥ x)
  let y₀ := θ₁ ⬝ᵥ z
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  let γ : ℝ → (Fin m → ℝ) × Matrix (Fin m) (Fin d) ℝ :=
    fun u ↦ (θ₁ + ((u - y₀) / z i₀) • Pi.single i₀ 1, θs)
  have hγ_cont : Continuous γ :=
    ((continuous_const.add (((continuous_id.sub continuous_const).div_const (z i₀)).smul
      continuous_const)).prodMk continuous_const)
  have hγ_y₀ : γ y₀ = (θ₁, θs) := by simp [γ]
  have hsingle : Pi.single i₀ (1 : ℝ) ⬝ᵥ z = z i₀ := by
    simp [dotProduct, Pi.single_apply]
  have hγ_eval : ∀ u : ℝ, shallowObjective L₁ ρ (γ u).1 (γ u).2 x = L₁ u := fun u ↦ by
    have hdot : (γ u).1 ⬝ᵥ z = u := by
      change (θ₁ + ((u - y₀) / z i₀) • Pi.single i₀ 1) ⬝ᵥ z = u
      rw [add_dotProduct, smul_dotProduct, hsingle, smul_eq_mul, div_mul_cancel₀ _ hi₀]
      dsimp [y₀]; ring
    simp only [shallowObjective_apply]
    exact congrArg L₁ hdot
  have hloc_L₁ : IsLocalMin L₁ y₀ := by
    have htend : Tendsto γ (𝓝 y₀) (𝓝 (θ₁, θs)) := hγ_y₀ ▸ hγ_cont.continuousAt.tendsto
    refine (htend.eventually hmin).mono fun u hu ↦ ?_
    change shallowObjective L₁ ρ θ₁ θs x ≤ shallowObjective L₁ ρ (γ u).1 (γ u).2 x at hu
    rwa [hγ_eval u] at hu
  exact not_isLocalMin_of_continuousOn_injOn hs hcont hinj hloc_L₁

private lemma continuous_sum_fin {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun t : ℝ ↦ ∑ i : Fin n, f i t) := by
  suffices ∀ s : Finset (Fin n), Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    have h0 : (fun t : ℝ ↦ ∑ i ∈ (∅ : Finset (Fin n)), f i t) = fun _ ↦ 0 := by ext; simp
    rw [h0]; exact continuous_const
  | cons a s ha ih =>
    have hcons : (fun t : ℝ ↦ ∑ i ∈ Finset.cons a s ha, f i t) =
        (f a + fun t : ℝ ↦ ∑ i ∈ s, f i t) := by ext t; exact Finset.sum_cons ha
    rw [hcons]; exact (hf a).add ih

/-- **Incompatibility of `θ_s`-only local minimum and local injectivity (`main.tex:666`)**:
even when `θ₁` is held fixed, if `ρ` is continuous and differentiable at `θs *ᵥ x` with
`x ≠ 0` and full-row-rank sensitivity `Matrix.diagonal dρ *ᵥ θ₁ ≠ 0`, a continuous loss `L₁`
locally injective on `s ∈ 𝓝 (θ₁ ⬝ᵥ ρ (θs *ᵥ x))` cannot attain a local minimum of
`θ ↦ shallowObjective L₁ ρ θ₁ θ x` at `θs`. -/
theorem corollary2_localMin_thetaS_localInjective_incompatible {m d : ℕ}
    {L₁ : ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ₁ : Fin m → ℝ} {dρ : Fin m → ℝ}
    {θs : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 (θ₁ ⬝ᵥ ρ (θs *ᵥ x)))
    (hcont : ContinuousOn L₁ s) (hinj : Set.InjOn L₁ s)
    (hρ_cont : Continuous ρ)
    (hρ : HasFDerivAt ρ (Matrix.diagonal dρ).mulVecLin.toContinuousLinearMap (θs *ᵥ x))
    (hx : x ≠ 0) (hv : Matrix.diagonal dρ *ᵥ θ₁ ≠ 0) :
    ¬ IsLocalMin (fun θ : Matrix (Fin m) (Fin d) ℝ ↦ shallowObjective L₁ ρ θ₁ θ x) θs := by
  intro hmin
  let v := Matrix.diagonal dρ *ᵥ θ₁
  let Δ := Matrix.vecMulVec v x
  let g : ℝ → ℝ := fun t ↦ θ₁ ⬝ᵥ ρ ((θs - t • Δ) *ᵥ x)
  have hmul_cont : Continuous (fun t : ℝ ↦ (θs - t • Δ) *ᵥ x) := by
    refine continuous_pi fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_sum_fin fun k ↦
      (continuous_const.sub (continuous_id.mul continuous_const)).mul continuous_const
  have hg_cont : Continuous g := by
    change Continuous (fun t : ℝ ↦ ∑ i : Fin m, θ₁ i * (ρ ((θs - t • Δ) *ᵥ x)) i)
    exact continuous_sum_fin fun i ↦
      continuous_const.mul ((continuous_apply i).comp (hρ_cont.comp hmul_cont))
  have hΔ_ne : Δ ≠ 0 := by simpa [Δ] using smul_vecMulVec_ne_zero one_ne_zero hv hx
  have hpos_sq : 0 < ⟪Δ, (1 : ℝ) • Δ⟫_ℝ := by
    rw [one_smul, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hΔ_ne)
  have ht_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < g 0 := by
    have hlt := eventually_lt_matrix_along_neg_grad (δ := Δ)
      (hasGradientAt_shallowObjective (L := id) (hasDerivAt_id _) hρ) hpos_sq
    simpa [g, shallowObjective_apply] using hlt
  have ht_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 < g (-t) := by
    have hlt := eventually_lt_matrix_along_neg_grad (δ := -Δ)
      (hasGradientAt_shallowObjective (L := fun u ↦ -u) (hasDerivAt_id _).neg hρ)
      (by
        rw [neg_smul, inner_neg_left, inner_neg_right, neg_neg]
        exact hpos_sq)
    refine hlt.mono fun t ht ↦ ?_
    simp only [shallowObjective_apply, neg_lt_neg_iff] at ht
    have hmat : θs - t • (-Δ) = θs - (-t) • Δ := by ext i j; simp
    simpa [g, hmat] using ht
  have hθ_cont : Continuous (fun t : ℝ ↦ θs - t • Δ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.sub (continuous_id.mul continuous_const)
  have h0_θ : θs - (0 : ℝ) • Δ = θs := by ext i j; simp
  have hev_min : ∀ᶠ t in 𝓝 (0 : ℝ), L₁ (g 0) ≤ L₁ (g t) := by
    refine ((h0_θ ▸ hθ_cont.continuousAt.tendsto).eventually hmin).mono fun t ht ↦ ?_
    simpa [g, h0_θ, shallowObjective_apply] using ht
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hev_min
  have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < r / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hr_pos))
  obtain ⟨t₀, ⟨⟨hg_lt, hg_gt⟩, ht₀_lt⟩, ht₀_pos⟩ :=
    (((ht_pos.and ht_neg).and hball).and self_mem_nhdsWithin).exists
  have hloc_L₁ : IsLocalMin L₁ (g 0) := by
    have hIoo : Set.Ioo (g t₀) (g (-t₀)) ∈ 𝓝 (g 0) := Ioo_mem_nhds hg_lt hg_gt
    refine Filter.mem_of_superset hIoo fun u hu ↦ ?_
    have ht₀_p : (0 : ℝ) < t₀ := ht₀_pos
    obtain ⟨t, ht_mem, rfl⟩ := intermediate_value_Icc' (by linarith)
      hg_cont.continuousOn ⟨hu.1.le, hu.2.le⟩
    refine hr ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht_mem.1, ht₀_lt], by linarith [ht_mem.2, ht₀_lt]⟩
  have hg0 : g 0 = θ₁ ⬝ᵥ ρ (θs *ᵥ x) := by simp [g]
  exact not_isLocalMin_of_continuousOn_injOn (hg0 ▸ hs) hcont hinj hloc_L₁

/-- Concrete `C^∞` shallow-network counterexample on `m = 2`, `d = 1` instantiating the mutual
incompatibility between local minimality of `f₁` and local injectivity of `L₁` in Corollary 2
(`main.tex:665-668`). -/
theorem corollary2_concrete_counterexample :
    let x : Fin 1 → ℝ := ![1]
    let ρ : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let θ₁ : Fin 2 → ℝ := ![1, 0]
    let θs : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![ ![1], ![0] ]
    let L_inj : ℝ → ℝ := id
    let L_quad : ℝ → ℝ := fun u ↦ (u - 1) ^ 2
    ContDiff ℝ ⊤ L_inj ∧ ContDiff ℝ ⊤ L_quad ∧ ρ (θs *ᵥ x) ≠ 0 ∧
      Set.InjOn L_inj Set.univ ∧
      ¬ IsLocalMin (fun p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 1) ℝ ↦
        shallowObjective L_inj ρ p.1 p.2 x) (θ₁, θs) ∧
      ¬ IsLocalMin (fun θ : Matrix (Fin 2) (Fin 1) ℝ ↦
        shallowObjective L_inj ρ θ₁ θ x) θs ∧
      IsMinOn (fun p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 1) ℝ ↦
        shallowObjective L_quad ρ p.1 p.2 x) Set.univ (θ₁, θs) ∧
      ∀ s ∈ 𝓝 (θ₁ ⬝ᵥ ρ (θs *ᵥ x)), ¬ Set.InjOn L_quad s := by
  intro x ρ θ₁ θs L_inj L_quad
  have hz : ρ (θs *ᵥ x) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [ρ, θs, x, Matrix.mulVec, dotProduct] at h0
  have hinj_id : Set.InjOn L_inj Set.univ := fun _ _ _ _ h ↦ h
  have hnot_joint := corollary2_localMin_localInjective_incompatible (L₁ := L_inj) (ρ := ρ)
    (θ₁ := θ₁) (θs := θs) (x := x) Filter.univ_mem continuousOn_id hinj_id hz
  have hD1 : Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp
  have hid_eq : ⇑(1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin.toContinuousLinearMap = ρ := by
    ext v i
    simp [ρ]
  have hρ_fderiv : HasFDerivAt ρ
      (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))).mulVecLin.toContinuousLinearMap (θs *ᵥ x) := by
    rw [hD1, ← hid_eq]
    exact (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin.toContinuousLinearMap.hasFDerivAt
  have hx_ne : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
  have hv_ne : Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *ᵥ θ₁ ≠ 0 := fun h ↦ by
    simpa [θ₁] using congrFun h 0
  have hnot_θs := corollary2_localMin_thetaS_localInjective_incompatible (L₁ := L_inj) (ρ := ρ)
    (θ₁ := θ₁) (θs := θs) (x := x) Filter.univ_mem continuousOn_id hinj_id continuous_id
    hρ_fderiv hx_ne hv_ne
  have hu0 : θ₁ ⬝ᵥ ρ (θs *ᵥ x) = 1 := by
    norm_num [ρ, θ₁, θs, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hquad_le : ∀ p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 1) ℝ,
      shallowObjective L_quad ρ θ₁ θs x ≤ shallowObjective L_quad ρ p.1 p.2 x := fun p ↦ by
    simp only [shallowObjective_apply, hu0]
    dsimp [L_quad]
    norm_num
    exact sq_nonneg _
  have hmin_quad : IsMinOn (fun p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 1) ℝ ↦
      shallowObjective L_quad ρ p.1 p.2 x) Set.univ (θ₁, θs) := fun p _ ↦ hquad_le p
  have hL_quad_smooth : ContDiff ℝ ⊤ L_quad := (contDiff_id.sub contDiff_const).pow 2
  refine ⟨contDiff_id, hL_quad_smooth, hz, hinj_id, hnot_joint, hnot_θs,
    hmin_quad, fun s hs hinj_q ↦ ?_⟩
  exact corollary2_localMin_localInjective_incompatible hs
    hL_quad_smooth.continuous.continuousOn hinj_q hz (Eventually.of_forall hquad_le)

/-- **Loss-space Corollary 2 under isolated minimum + local affinity (`main.tex:666-695`)**:
replacing local injectivity of `L₁` by the isolated-level-set condition
`∀ᶠ u in 𝓝 ŷ₁, L₁ u = L₁ ŷ₁ ↔ u = ŷ₁` together with local affinity of `ρ` near `θs *ᵥ x` yields
`(∀ᶠ t in 𝓝[>] 0, f₁(θs - t • Δ) = f₁ θs) ↔ A *ᵥ (Δ *ᵥ x) = 0` (`main.tex:674`) and proves that
`δ₀ := ‖δbar‖⁻¹ • δbar` maximizes `⟪Δ, G₂⟫_ℝ` over the loss-preserving Frobenius sphere. -/
theorem corollary2_repaired_isolated_min {m d : ℕ}
    {L₁ : ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ₁ θ₂ : Fin m → ℝ} {dρ : Fin m → ℝ}
    {θs : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ} {ℓ'₂ : ℝ}
    (hDidem : Matrix.diagonal dρ * Matrix.diagonal dρ = Matrix.diagonal dρ)
    (hℓ : ℓ'₂ ≠ 0) (hx : x ≠ 0)
    (hp : (rowProjMatrix (Matrix.diagonal dρ) θ₁).kernelProj *ᵥ
      (Matrix.diagonal dρ *ᵥ θ₂) ≠ 0)
    (hiso : ∀ᶠ u in 𝓝 (θ₁ ⬝ᵥ ρ (θs *ᵥ x)),
      L₁ u = L₁ (θ₁ ⬝ᵥ ρ (θs *ᵥ x)) ↔ u = θ₁ ⬝ᵥ ρ (θs *ᵥ x))
    (haff : ∀ᶠ k in 𝓝 (θs *ᵥ x),
      ρ k = ρ (θs *ᵥ x) + Matrix.diagonal dρ *ᵥ (k - θs *ᵥ x)) :
    let D := Matrix.diagonal dρ
    let A := rowProjMatrix D θ₁
    let P := A.kernelProj
    let G₂ := ℓ'₂ • Matrix.vecMulVec (D *ᵥ θ₂) x
    let δbar := projectedUpdate ℓ'₂ D P θ₂ x
    let δ₀ := ‖δbar‖⁻¹ • δbar
    let f₁ := fun θ ↦ shallowObjective L₁ ρ θ₁ θ x
    let Δ_feas : Set (Matrix (Fin m) (Fin d) ℝ) :=
      {Δ | (‖Δ‖ = 1 ∨ Δ = 0) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), f₁ (θs - t • Δ) = f₁ θs}
    (∀ Δ : Matrix (Fin m) (Fin d) ℝ,
        (∀ᶠ t in 𝓝[>] (0 : ℝ), f₁ (θs - t • Δ) = f₁ θs) ↔ A *ᵥ (Δ *ᵥ x) = 0) ∧
      δ₀ ∈ Δ_feas ∧
      IsMaxOn (fun Δ ↦ ⟪Δ, G₂⟫_ℝ) Δ_feas δ₀ := by
  intro D A P G₂ δbar δ₀ f₁ Δ_feas
  obtain ⟨_, _, _, hker_vec₀, hnorm₀, _, _, hmax_vec⟩ :=
    corollary2_repaired_frobenius_max hDidem hℓ hx hp
  have hiff : ∀ Δ : Matrix (Fin m) (Fin d) ℝ,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), f₁ (θs - t • Δ) = f₁ θs) ↔ A *ᵥ (Δ *ᵥ x) = 0 := fun Δ ↦ by
    let s : ℝ := (D *ᵥ θ₁) ⬝ᵥ (Δ *ᵥ x)
    have hA_iff : A *ᵥ (Δ *ᵥ x) = 0 ↔ s = 0 := by
      constructor
      · intro h0
        exact congrFun h0 0
      · intro hs0
        ext r
        fin_cases r
        exact hs0
    have htend_k : Tendsto (fun t : ℝ ↦ (θs - t • Δ) *ᵥ x) (𝓝[>] (0 : ℝ)) (𝓝 (θs *ᵥ x)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.mpr fun i ↦ ?_)
      have hsub : Tendsto (fun t : ℝ ↦ (θs *ᵥ x) i - t * (Δ *ᵥ x) i) (𝓝 (0 : ℝ))
          (𝓝 ((θs *ᵥ x) i - (0 : ℝ) * (Δ *ᵥ x) i)) :=
        tendsto_const_nhds.sub (tendsto_id.mul_const ((Δ *ᵥ x) i))
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        zero_mul, sub_zero] using hsub
    have hdot_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        θ₁ ⬝ᵥ ρ ((θs - t • Δ) *ᵥ x) = θ₁ ⬝ᵥ ρ (θs *ᵥ x) - t * s := by
      filter_upwards [htend_k.eventually haff] with t ht
      have hsub : (θs - t • Δ) *ᵥ x - θs *ᵥ x = -(t • (Δ *ᵥ x)) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_sub_cancel_left]
      have hsym : θ₁ ⬝ᵥ (D *ᵥ (Δ *ᵥ x)) = s := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (Matrix.isSymm_diagonal dρ).eq]
      rw [ht, hsub, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add, dotProduct_neg,
        dotProduct_smul, smul_eq_mul, hsym, sub_eq_add_neg]
    have htend_u : Tendsto (fun t : ℝ ↦ θ₁ ⬝ᵥ ρ (θs *ᵥ x) - t * s) (𝓝[>] (0 : ℝ))
        (𝓝 (θ₁ ⬝ᵥ ρ (θs *ᵥ x))) := by
      have hsub : Tendsto (fun t : ℝ ↦ θ₁ ⬝ᵥ ρ (θs *ᵥ x) - t * s) (𝓝 (0 : ℝ))
          (𝓝 (θ₁ ⬝ᵥ ρ (θs *ᵥ x) - (0 : ℝ) * s)) :=
        tendsto_const_nhds.sub (tendsto_id.mul_const s)
      simpa only [zero_mul, sub_zero] using tendsto_nhdsWithin_of_tendsto_nhds hsub
    have hev_step : ∀ᶠ t in 𝓝[>] (0 : ℝ), (f₁ (θs - t • Δ) = f₁ θs ↔ s = 0) := by
      filter_upwards [hdot_eq, htend_u.eventually hiso, self_mem_nhdsWithin] with t hdeq hi ht
      have ht_pos : (0 : ℝ) < t := ht
      simp only [f₁, shallowObjective_apply, hdeq]
      rw [hi]
      exact ⟨fun h ↦ by have hts : t * s = 0 := by linarith
                        exact (mul_eq_zero.mp hts).resolve_left ht_pos.ne',
        fun hs0 ↦ by rw [hs0, mul_zero, sub_zero]⟩
    rw [hA_iff]
    constructor
    · intro hfeq; exact ((hev_step.and hfeq).mono fun _ ⟨h1, h2⟩ ↦ h1.mp h2).exists.choose_spec
    · intro hs0; exact hev_step.mono fun _ h1 ↦ h1.mpr hs0
  have hδ₀_mem : δ₀ ∈ Δ_feas := ⟨Or.inl hnorm₀, (hiff δ₀).mpr hker_vec₀⟩
  refine ⟨hiff, hδ₀_mem, fun Δ hΔ ↦ hmax_vec ⟨(hiff Δ).mp hΔ.2, ?_⟩⟩
  exact hΔ.1.elim le_of_eq (fun h0 ↦ by simp [h0])

end CorollaryTwo

/-! ### 4. Multi-objective extension and hidden-dimension remark (`prop:mobj`) -/

section PropositionTwo

private lemma epsilonWeightedObj_lt_of_toLex_lt {U : Type*} {n : ℕ} (J : U → Fin n → ℝ)
    {u₁ u₂ : U} (h : toLex (J u₁) < toLex (J u₂)) :
    Multiobjective.epsilonWeightedObj J u₁ < Multiobjective.epsilonWeightedObj J u₂ := by
  refine (Multiobjective.nonArchWeightedObj_lt_iff_toLex_lt Hyperreal.coeRingHom
    (fun i ↦ pow_pos Hyperreal.epsilon_pos _) (fun i _ ↦ ?_) J u₁ u₂).mpr h
  have hdiv : Hyperreal.epsilon ^ (i.1 + 1) / Hyperreal.epsilon ^ i.1 = Hyperreal.epsilon := by
    rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero _ Hyperreal.epsilon_ne_zero)]
  simpa only [Fin.val_mk, hdiv] using Hyperreal.archimedeanClassMk_epsilon_pos

/-- **Faithful multi-objective Proposition 2**: under `D * D = D`, `A^{(i)} * D = A^{(i)}`,
`Commute D (A^{(i)}).kernelProj`, `δbar := projectedUpdate (ℓ' i) D P (θ_heads i) x` annihilates
all prior first-order sensitivities (`j < i`), achieves `⟪δbar, G i⟫_ℝ = ‖δbar‖ ^ 2 ≥ 0`, and
under local affinity strictly improves `Multiobjective.epsilonWeightedObj` whenever `δbar ≠ 0`. -/
theorem prop2_repaired_multiobjective {n m d : ℕ}
    {L : Fin n → ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ_heads : Fin n → Fin m → ℝ} {θs : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {ℓ' : Fin n → ℝ} {dρ : Fin m → ℝ} (i : Fin n)
    (hDidem : Matrix.diagonal dρ * Matrix.diagonal dρ = Matrix.diagonal dρ)
    (hL : ∀ j : Fin n, HasDerivAt (L j) (ℓ' j) (θ_heads j ⬝ᵥ ρ (θs *ᵥ x)))
    (hρ : HasFDerivAt ρ (Matrix.diagonal dρ).mulVecLin.toContinuousLinearMap (θs *ᵥ x)) :
    let D := Matrix.diagonal dρ
    let θ_prior : Fin i.1 → Fin m → ℝ := fun j ↦ θ_heads ⟨j.1, j.isLt.trans i.isLt⟩
    let A := multiRowProjMatrix D θ_prior
    let P := A.kernelProj
    let G : Fin n → Matrix (Fin m) (Fin d) ℝ := fun j ↦ ℓ' j • Matrix.vecMulVec (D *ᵥ θ_heads j) x
    let δbar := projectedUpdate (ℓ' i) D P (θ_heads i) x
    let f : Fin n → Matrix (Fin m) (Fin d) ℝ → ℝ :=
      fun j θ ↦ shallowObjective (L j) ρ (θ_heads j) θ x
    A * D = A ∧
      Commute D P ∧
      δbar = P * G i ∧
      (∀ j : Fin n, j < i →
        θ_heads j ⬝ᵥ (D *ᵥ (δbar *ᵥ x)) = 0 ∧
          ⟪δbar, G j⟫_ℝ = 0 ∧
          HasDerivAt (fun t : ℝ ↦ f j (θs - t • δbar)) 0 0) ∧
      ⟪δbar, G i⟫_ℝ = ‖δbar‖ ^ 2 ∧
      0 ≤ ⟪δbar, G i⟫_ℝ ∧
      (ℓ' i ≠ 0 → x ≠ 0 → P *ᵥ (D *ᵥ θ_heads i) ≠ 0 → 0 < ⟪δbar, G i⟫_ℝ) ∧
      ((∀ᶠ t in 𝓝[>] (0 : ℝ),
          ρ (θs *ᵥ x - t • (δbar *ᵥ x)) = ρ (θs *ᵥ x) - t • (D *ᵥ (δbar *ᵥ x))) →
        (∀ j : Fin n, j < i → ∀ᶠ t in 𝓝[>] (0 : ℝ), f j (θs - t • δbar) = f j θs) ∧
          (0 < ⟪δbar, G i⟫_ℝ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
            Multiobjective.epsilonWeightedObj (fun θ j ↦ f j θ) (θs - t • δbar) <
              Multiobjective.epsilonWeightedObj (fun θ j ↦ f j θ) θs)) := by
  intro D θ_prior A P G δbar f
  have hDsym : D.IsSymm := Matrix.isSymm_diagonal dρ
  have hAD : A * D = A := by
    change multiRowProjMatrix D θ_prior * D = multiRowProjMatrix D θ_prior
    rw [multiRowProjMatrix_eq_mul_of_isSymm hDsym θ_prior, Matrix.mul_assoc, hDidem]
  have hcomm : Commute D P := commute_diagonal_multiRowProj hDidem θ_prior
  have hcomm_vec : D *ᵥ (P *ᵥ θ_heads i) = P *ᵥ (D *ᵥ θ_heads i) := by
    rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec]
  have hδeq : δbar = P * G i := projectedUpdate_eq_kernelProj_mul hcomm (ℓ' i) (θ_heads i) x
  have hperp : ∀ j : Fin n, j < i → (D *ᵥ θ_heads j) ⬝ᵥ (P *ᵥ (D *ᵥ θ_heads i)) = 0 := by
    intro j hj
    have hrow := congrFun (Matrix.mulVec_kernelProj A (D *ᵥ θ_heads i)) ⟨j.1, hj⟩
    change (D *ᵥ θ_heads j) ⬝ᵥ (P *ᵥ (D *ᵥ θ_heads i)) = 0 at hrow; exact hrow
  have hprior : ∀ j : Fin n, j < i →
      θ_heads j ⬝ᵥ (D *ᵥ (δbar *ᵥ x)) = 0 ∧
        ⟪δbar, G j⟫_ℝ = 0 ∧
        HasDerivAt (fun t : ℝ ↦ f j (θs - t • δbar)) 0 0 := fun j hj ↦ by
    have hpair := shallow_vecMulVec_orth_pair dρ (θ_heads j) (P *ᵥ (D *ᵥ θ_heads i)) x
      (ℓ' j) (ℓ' i) (hperp j hj)
    have hdot_j : θ_heads j ⬝ᵥ (D *ᵥ (δbar *ᵥ x)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDsym.eq]
      change (D *ᵥ θ_heads j) ⬝ᵥ ((ℓ' i • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ_heads i)) x) *ᵥ x) = 0
      rw [hcomm_vec]; exact hpair.1
    have hinner_j : ⟪δbar, G j⟫_ℝ = 0 := by
      change ⟪ℓ' i • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ_heads i)) x,
        ℓ' j • Matrix.vecMulVec (D *ᵥ θ_heads j) x⟫_ℝ = 0
      rw [hcomm_vec]; exact hpair.2
    have hderiv_j : HasDerivAt (fun t : ℝ ↦ f j (θs - t • δbar)) 0 0 := by
      have hd := hasDerivAt_matrix_neg_smul (δ := δbar) (hasGradientAt_shallowObjective (hL j) hρ)
      rwa [real_inner_comm, hinner_j, neg_zero] at hd
    exact ⟨hdot_j, hinner_j, hderiv_j⟩
  have hinner_i : ⟪δbar, G i⟫_ℝ = ‖δbar‖ ^ 2 := by
    rw [hδeq, Matrix.frobenius_inner_kernelProj_mul_self_eq_norm_sq]
  have hpos_of_ne : ℓ' i ≠ 0 → x ≠ 0 → P *ᵥ (D *ᵥ θ_heads i) ≠ 0 → 0 < ⟪δbar, G i⟫_ℝ :=
    fun hℓ hx hp ↦ by
      have hδne : δbar ≠ 0 := by
        change ℓ' i • Matrix.vecMulVec (D *ᵥ (P *ᵥ θ_heads i)) x ≠ 0
        rw [hcomm_vec]; exact smul_vecMulVec_ne_zero hℓ hp hx
      rw [hinner_i]; exact sq_pos_of_pos (norm_pos_iff.mpr hδne)
  refine ⟨hAD, hcomm, hδeq, hprior, hinner_i, by rw [hinner_i]; positivity, hpos_of_ne,
    fun haff ↦ ?_⟩
  have hfeq : ∀ j : Fin n, j < i → ∀ᶠ t in 𝓝[>] (0 : ℝ), f j (θs - t • δbar) = f j θs := by
    intro j hj; filter_upwards [haff] with t ht
    simp only [f, shallowObjective_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, ht, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, (hprior j hj).1, mul_zero, sub_zero]
  refine ⟨hfeq, fun hpos_i ↦ ?_⟩
  have hf_i_lt :=
    eventually_lt_matrix_along_neg_grad (hasGradientAt_shallowObjective (hL i) hρ) hpos_i
  have hfeq_all := eventually_all.mpr fun j ↦ eventually_imp_distrib_left.mpr fun hj ↦ hfeq j hj
  filter_upwards [hfeq_all, hf_i_lt] with t ht_eq ht_lt
  exact epsilonWeightedObj_lt_of_toLex_lt (fun θ j ↦ f j θ) ⟨i, ht_eq, ht_lt⟩

/-- **Per-level readout head gradient independence and hyperreal descent (`main.tex:375-378`)**:
updating the level-`i` head `θ_heads i` along its own gradient `ℓ' i • ρ (θ_s *ᵥ x)` leaves all
other level objectives `j ≠ i` identically invariant while strictly decreasing level `i` and
`Multiobjective.epsilonWeightedObj` whenever `ℓ' i ≠ 0` and `ρ (θ_s *ᵥ x) ≠ 0`. -/
theorem head_update_invariance_and_descent {n m d : ℕ}
    {L : Fin n → ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ_heads : Fin n → Fin m → ℝ} {θs : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {ℓ' : Fin n → ℝ} (i : Fin n)
    (hL : HasDerivAt (L i) (ℓ' i) (θ_heads i ⬝ᵥ ρ (θs *ᵥ x))) :
    let z := ρ (θs *ᵥ x)
    let g_i := ℓ' i • z
    let θ_upd : ℝ → Fin n → Fin m → ℝ :=
      fun t ↦ Function.update θ_heads i (θ_heads i - t • g_i)
    let f : (Fin n → Fin m → ℝ) → Fin n → ℝ :=
      fun θ j ↦ shallowObjective (L j) ρ (θ j) θs x
    (∀ (j : Fin n), j ≠ i → ∀ t : ℝ, f (θ_upd t) j = f θ_heads j) ∧
      HasDerivAt (fun t : ℝ ↦ f (θ_upd t) i) (-(ℓ' i ^ 2 * (z ⬝ᵥ z))) 0 ∧
      (ℓ' i ≠ 0 → z ≠ 0 →
        ∀ᶠ t in 𝓝[>] (0 : ℝ),
          f (θ_upd t) i < f θ_heads i ∧
            Multiobjective.epsilonWeightedObj f (θ_upd t) <
              Multiobjective.epsilonWeightedObj f θ_heads) := by
  classical
  intro z g_i θ_upd f
  have hinv : ∀ (j : Fin n), j ≠ i → ∀ t : ℝ, f (θ_upd t) j = f θ_heads j := fun j hj t ↦ by
    simp [f, θ_upd, Function.update_of_ne hj]
  have hlin : HasDerivAt (fun t : ℝ ↦ (θ_heads i - t • g_i) ⬝ᵥ z) (-(g_i ⬝ᵥ z)) 0 := by
    have heq : (fun t : ℝ ↦ (θ_heads i - t • g_i) ⬝ᵥ z) =
        fun t ↦ θ_heads i ⬝ᵥ z - t * (g_i ⬝ᵥ z) := by
      ext t
      simp [sub_dotProduct, smul_dotProduct]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g_i ⬝ᵥ z)).const_sub (θ_heads i ⬝ᵥ z)
  have h0 : (θ_heads i - (0 : ℝ) • g_i) ⬝ᵥ z = θ_heads i ⬝ᵥ z := by simp
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (θ_upd t) i) (-(ℓ' i ^ 2 * (z ⬝ᵥ z))) 0 := by
    have hcomp := (h0 ▸ hL).comp (0 : ℝ) hlin
    have hfun : (fun t : ℝ ↦ f (θ_upd t) i) = fun t ↦ L i ((θ_heads i - t • g_i) ⬝ᵥ z) := by
      ext t
      simp [f, θ_upd, z, shallowObjective_apply]
    rw [hfun]
    refine hcomp.congr_deriv ?_
    dsimp [g_i]
    rw [smul_dotProduct, smul_eq_mul]
    ring
  refine ⟨hinv, hderiv, fun hℓ hz ↦ ?_⟩
  have hzz : 0 < z ⬝ᵥ z := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
    exact lt_of_lt_of_le (mul_self_pos.mpr hk)
      (Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (z r)) (Finset.mem_univ k))
  have hpos_rate : 0 < ℓ' i ^ 2 * (z ⬝ᵥ z) := mul_pos (sq_pos_of_ne_zero hℓ) hzz
  have hslope : (fun t : ℝ ↦ slope (fun s ↦ f (θ_upd s) i) 0 t) =
      fun t ↦ t⁻¹ * (f (θ_upd t) i - f θ_heads i) := by
    ext t
    have h0' : θ_upd 0 = θ_heads := by
      ext j r
      by_cases hj : j = i
      · subst hj
        simp [θ_upd]
      · simp [θ_upd, hj]
    rw [slope_def_field, h0', sub_zero, div_eq_inv_mul]
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (θ_upd t) i - f θ_heads i)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(ℓ' i ^ 2 * (z ⬝ᵥ z)))) := by
    simpa only [hslope] using (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  filter_upwards [htend.eventually (gt_mem_nhds (neg_lt_zero.mpr hpos_rate)),
    self_mem_nhdsWithin] with t hmul ht
  have ht_pos : (0 : ℝ) < t := ht
  have hfi_lt : f (θ_upd t) i < f θ_heads i := by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr hge)) hmul
  exact ⟨hfi_lt, epsilonWeightedObj_lt_of_toLex_lt f
    ⟨i, fun j hj ↦ hinv j hj.ne t, hfi_lt⟩⟩

/-- **Unconditional multi-objective Proposition 2 (arbitrary `C¹` activation)**: without assuming
`D * D = D`, projecting the post-Jacobian sensitivity `P *ᵥ (D *ᵥ θ_heads i)` via
`Δ := P * G i = ℓ' i • vecMulVec (P *ᵥ (D *ᵥ θ_heads i)) x` annihilates all prior sensitivities
(`j < i`), achieves `⟪Δ, G i⟫_ℝ = ‖Δ‖ ^ 2 ≥ 0`, and under local affinity strictly decreases
`Multiobjective.epsilonWeightedObj` whenever `Δ ≠ 0`. -/
theorem prop2_repaired_multiobjective_general_grad_proj {n m d : ℕ}
    {L : Fin n → ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ_heads : Fin n → Fin m → ℝ} {θs : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {ℓ' : Fin n → ℝ} {dρ : Fin m → ℝ} (i : Fin n)
    (hL : ∀ j : Fin n, HasDerivAt (L j) (ℓ' j) (θ_heads j ⬝ᵥ ρ (θs *ᵥ x)))
    (hρ : HasFDerivAt ρ (Matrix.diagonal dρ).mulVecLin.toContinuousLinearMap (θs *ᵥ x)) :
    let D := Matrix.diagonal dρ
    let θ_prior : Fin i.1 → Fin m → ℝ := fun j ↦ θ_heads ⟨j.1, j.isLt.trans i.isLt⟩
    let A := multiRowProjMatrix D θ_prior
    let P := A.kernelProj
    let G : Fin n → Matrix (Fin m) (Fin d) ℝ := fun j ↦ ℓ' j • Matrix.vecMulVec (D *ᵥ θ_heads j) x
    let Δ := ℓ' i • Matrix.vecMulVec (P *ᵥ (D *ᵥ θ_heads i)) x
    let f : Fin n → Matrix (Fin m) (Fin d) ℝ → ℝ :=
      fun j θ ↦ shallowObjective (L j) ρ (θ_heads j) θ x
    Δ = P * G i ∧
      (∀ j : Fin n, j < i →
        θ_heads j ⬝ᵥ (D *ᵥ (Δ *ᵥ x)) = 0 ∧
          ⟪Δ, G j⟫_ℝ = 0 ∧
          HasDerivAt (fun t : ℝ ↦ f j (θs - t • Δ)) 0 0) ∧
      ⟪Δ, G i⟫_ℝ = ‖Δ‖ ^ 2 ∧
      0 ≤ ⟪Δ, G i⟫_ℝ ∧
      (ℓ' i ≠ 0 → x ≠ 0 → P *ᵥ (D *ᵥ θ_heads i) ≠ 0 →
        0 < ⟪Δ, G i⟫_ℝ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), f i (θs - t • Δ) < f i θs) ∧
      ((∀ᶠ t in 𝓝[>] (0 : ℝ),
          ρ (θs *ᵥ x - t • (Δ *ᵥ x)) = ρ (θs *ᵥ x) - t • (D *ᵥ (Δ *ᵥ x))) →
        (∀ j : Fin n, j < i → ∀ᶠ t in 𝓝[>] (0 : ℝ), f j (θs - t • Δ) = f j θs) ∧
          (0 < ⟪Δ, G i⟫_ℝ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
            Multiobjective.epsilonWeightedObj (fun θ j ↦ f j θ) (θs - t • Δ) <
              Multiobjective.epsilonWeightedObj (fun θ j ↦ f j θ) θs)) := by
  intro D θ_prior A P G Δ f
  have hDsym : D.IsSymm := Matrix.isSymm_diagonal dρ
  have hΔeq : Δ = P * G i := by
    change ℓ' i • Matrix.vecMulVec (P *ᵥ (D *ᵥ θ_heads i)) x =
      P * (ℓ' i • Matrix.vecMulVec (D *ᵥ θ_heads i) x)
    rw [Matrix.mul_smul, mul_vecMulVec]
  have hperp : ∀ j : Fin n, j < i → (D *ᵥ θ_heads j) ⬝ᵥ (P *ᵥ (D *ᵥ θ_heads i)) = 0 := by
    intro j hj
    exact congrFun (Matrix.mulVec_kernelProj A (D *ᵥ θ_heads i)) ⟨j.1, hj⟩
  have hprior : ∀ j : Fin n, j < i →
      θ_heads j ⬝ᵥ (D *ᵥ (Δ *ᵥ x)) = 0 ∧
        ⟪Δ, G j⟫_ℝ = 0 ∧
        HasDerivAt (fun t : ℝ ↦ f j (θs - t • Δ)) 0 0 := fun j hj ↦ by
    have hpair := shallow_vecMulVec_orth_pair dρ (θ_heads j) (P *ᵥ (D *ᵥ θ_heads i)) x
      (ℓ' j) (ℓ' i) (hperp j hj)
    have hdot_j : θ_heads j ⬝ᵥ (D *ᵥ (Δ *ᵥ x)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDsym.eq]
      exact hpair.1
    have hderiv_j : HasDerivAt (fun t : ℝ ↦ f j (θs - t • Δ)) 0 0 := by
      have hd := hasDerivAt_matrix_neg_smul (δ := Δ) (hasGradientAt_shallowObjective (hL j) hρ)
      rwa [real_inner_comm, hpair.2, neg_zero] at hd
    exact ⟨hdot_j, hpair.2, hderiv_j⟩
  have hinner_i : ⟪Δ, G i⟫_ℝ = ‖Δ‖ ^ 2 := by
    rw [hΔeq, Matrix.frobenius_inner_kernelProj_mul_self_eq_norm_sq]
  refine ⟨hΔeq, hprior, hinner_i, by rw [hinner_i]; positivity, fun hℓ hx hp ↦ ?_, fun haff ↦ ?_⟩
  · have hpos : 0 < ⟪Δ, G i⟫_ℝ := by
      rw [hinner_i]
      exact sq_pos_of_pos (norm_pos_iff.mpr (smul_vecMulVec_ne_zero hℓ hp hx))
    exact ⟨hpos, eventually_lt_matrix_along_neg_grad (hasGradientAt_shallowObjective (hL i) hρ)
      hpos⟩
  · have hfeq : ∀ j : Fin n, j < i → ∀ᶠ t in 𝓝[>] (0 : ℝ), f j (θs - t • Δ) = f j θs := by
      intro j hj
      filter_upwards [haff] with t ht
      simp only [f, shallowObjective_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, ht,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, (hprior j hj).1, mul_zero, sub_zero]
    refine ⟨hfeq, fun hpos_i ↦ ?_⟩
    have hf_i_lt :=
      eventually_lt_matrix_along_neg_grad (hasGradientAt_shallowObjective (hL i) hρ) hpos_i
    have hfeq_all := eventually_all.mpr fun j ↦ eventually_imp_distrib_left.mpr fun hj ↦ hfeq j hj
    filter_upwards [hfeq_all, hf_i_lt] with t ht_eq ht_lt
    exact epsilonWeightedObj_lt_of_toLex_lt (fun θ j ↦ f j θ) ⟨i, ht_eq, ht_lt⟩

/-- Exact rank characterization of vanishing kernel projection: `A.kernelProj = 0 ↔ A.rank = m`
(`main.tex:763-765`). -/
theorem kernelProj_eq_zero_iff_rank_eq {i m : ℕ} (A : Matrix (Fin i) (Fin m) ℝ) :
    A.kernelProj = 0 ↔ A.rank = m := by
  constructor
  · intro h0
    have hsum := Matrix.rank_add_rank_kernelProj A
    rw [h0, Matrix.rank_zero, add_zero, Fintype.card_fin] at hsum
    exact hsum
  · intro hrk
    have h0 : A.kernelProj.rank = 0 := by
      rw [Matrix.rank_kernelProj, hrk]
      simp
    have hbot : LinearMap.range A.kernelProj.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by simpa [Matrix.rank] using h0)
    ext r c
    have hmul : A.kernelProj *ᵥ Pi.single c (1 : ℝ) = 0 :=
      (Submodule.mem_bot ℝ).mp (hbot ▸ LinearMap.mem_range_self _ _)
    simpa [Matrix.mulVec_single] using congrFun hmul r

/-- **Hidden-dimension rank remark (`main.tex:763-765`)**: for any `i × m` constraint matrix `A`,
`A.kernelProj ≠ 0 ↔ A.rank < m` (`i < m` suffices unconditionally), and when `A` has full row rank
(`Function.Injective A.vecMul`), `A.kernelProj ≠ 0 ↔ i < m`. -/
theorem prop2_hidden_dim_remark {i m : ℕ} (A : Matrix (Fin i) (Fin m) ℝ) :
    (i < m → A.kernelProj ≠ 0) ∧
      (A.kernelProj = 0 ↔ A.rank = m) ∧
      (A.kernelProj ≠ 0 ↔ A.rank < m) ∧
      (Function.Injective A.vecMul → (A.kernelProj ≠ 0 ↔ i < m)) := by
  have hle : A.rank ≤ m := by simpa using A.rank_le_card_width
  have hiff0 := kernelProj_eq_zero_iff_rank_eq A
  have hiff_ne : A.kernelProj ≠ 0 ↔ A.rank < m := by
    rw [ne_eq, hiff0]
    omega
  refine ⟨fun him ↦ Matrix.kernelProj_ne_zero_of_card_lt A (by simpa using him),
    hiff0, hiff_ne, fun hinj ↦ ?_⟩
  have hrk_i : A.rank = i := by simpa using (Matrix.rank_eq_card_iff_vecMul_injective A).mpr hinj
  rw [hiff_ne, hrk_i]

end PropositionTwo

end Papers.arxiv_2409_16956
