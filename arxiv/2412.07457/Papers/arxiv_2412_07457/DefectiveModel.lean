module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian L Burrows, "Solutions of
   time-dependent Schrodinger equations for model non-Hermitian quantum mechanical systems",
   arXiv:2412.07457 (v1), https://arxiv.org/abs/2412.07457. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MetricAmended
public import Papers.arxiv_2412_07457.MatrixModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Field

/-!
# Metric-Amended Observables, Biorthogonality, and Defective Model Solutions

Formalizes Section 2 (lines 142--202, equations (8)--(15)) of Burrows (`arXiv:2412.07457v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Self-adjointness of real-diagonal and Dyson-conjugated observables in
   `InnerProductSpace.MetricAmended` and matrix-level time-dependent Dyson cancellation
   `η⁻¹ h η - i η⁻¹ (dη/dt) = I` (equations (5)--(8)).
2. General biorthogonality (`star α₂ ≠ α₁ → v₂† v₁ = 0`), a complex-conjugate eigenvalue
   counterexample at `μ = 1 / 2`, and the perturbative continuity limit `ε → 0` (equation (9)).
3. The defective `μ = 1` case (`defectiveVec₁_def`, `defectiveVec₂_def`, orthogonal
   inner products `inner_toLp_defectiveVec₁_self`, `inner_toLp_defectiveVec₂_self`,
   `inner_toLp_defectiveVec₂_defectiveVec₁`, `inner_toLp_defectiveVec₁_defectiveVec₂`),
   eigenvalue uniqueness, 1D eigenspace, non-diagonalizability, coupled ODE equivalence, exact
   general solution, and stationary-state classification (equations (10)--(13)).
4. The analogous defective `μ = -1` case (`defectiveNegVec₁_def`, `defectiveNegVec₂_def`).
5. The perturbative decomposition around `μ = 1`, fixed-basis ODE equivalence for all `μ : ℝ`,
   eigenvalue continuity vs. eigenvector-basis singularity at `μ = 1`, and global existence and
   uniqueness of solutions to the Schrödinger equation for all `μ : ℝ` (equations (14)--(15)).
-/

public section

namespace Papers.arxiv_2412_07457

noncomputable section

open scoped Matrix InnerProductSpace Topology

/-! ### 1. Metric-Amended Hermitian Observables and Time-Dependent Dyson Reduction -/

private lemma continuous_diagCLM (c₀ c₁ : ℂ) :
    Continuous (fun u : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![c₀ * u 0, c₁ * u 1]) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> dsimp
    · exact continuous_const.mul (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℂ)).continuous
    · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℂ)).continuous

/-- Bounded diagonal operator `diag(c₀, c₁)` on `EuclideanSpace ℂ (Fin 2)`. -/
def diagCLM (c₀ c₁ : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) where
  toLinearMap :=
    { toFun := fun u ↦ WithLp.toLp 2 ![c₀ * u 0, c₁ * u 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  cont := continuous_diagCLM c₀ c₁

theorem diagCLM_def (c₀ c₁ : ℂ) :
    (diagCLM c₀ c₁ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) = fun u ↦
      WithLp.toLp 2 ![c₀ * u 0, c₁ * u 1] := by
  ext u i; rw [diagCLM]; rfl

@[simp] theorem diagCLM_apply_zero (c₀ c₁ : ℂ) (u : EuclideanSpace ℂ (Fin 2)) :
    diagCLM c₀ c₁ u 0 = c₀ * u 0 := by rw [diagCLM]; rfl

@[simp] theorem diagCLM_apply_one (c₀ c₁ : ℂ) (u : EuclideanSpace ℂ (Fin 2)) :
    diagCLM c₀ c₁ u 1 = c₁ * u 1 := by rw [diagCLM]; rfl

@[simp] theorem diagCLM_one_one :
    diagCLM 1 1 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext u i; fin_cases i <;> simp

theorem diagCLM_comp (a₀ a₁ b₀ b₁ : ℂ) :
    (diagCLM a₀ a₁).comp (diagCLM b₀ b₁) = diagCLM (a₀ * b₀) (a₁ * b₁) := by
  ext u i; fin_cases i <;> simp [mul_assoc]

theorem diagCLM_adjoint (c₀ c₁ : ℂ) :
    (diagCLM c₀ c₁).adjoint = diagCLM (starRingEnd ℂ c₀) (starRingEnd ℂ c₁) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, diagCLM_apply_zero,
    diagCLM_apply_one, map_mul]
  ring

theorem dysonMap_toContinuousLinearMap (μ τ t : ℝ) :
    (dysonMap μ τ t : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      diagCLM (dysonScalePos μ τ t : ℂ) (dysonScaleNeg μ τ t : ℂ) := by
  ext u i; fin_cases i <;> simp

theorem dysonMetric_dysonMap (μ τ t : ℝ) :
    InnerProductSpace.dysonMetric (dysonMap μ τ t) =
      diagCLM ((dysonScalePos μ τ t : ℂ) ^ 2) ((dysonScaleNeg μ τ t : ℂ) ^ 2) := by
  rw [InnerProductSpace.dysonMetric_def, dysonMap_toContinuousLinearMap, diagCLM_adjoint,
    Complex.conj_ofReal, Complex.conj_ofReal, diagCLM_comp, sq, sq]

/-- Every real-diagonal operator `diag(c₀, c₁)` (`c₀, c₁ : ℝ`) induces a self-adjoint observable
on `MetricAmended (dysonMetric (dysonMap μ τ t)) _` via `MetricAmended.conjIota`. -/
theorem isSelfAdjoint_conjIota_dysonMetric_diagCLM (μ τ t : ℝ) (c₀ c₁ : ℝ) :
    IsSelfAdjoint (InnerProductSpace.MetricAmended.conjIota
      (InnerProductSpace.dysonMetric (dysonMap μ τ t))
      (InnerProductSpace.isStrictlyPositive_dysonMetric (dysonMap μ τ t))
      (diagCLM (c₀ : ℂ) (c₁ : ℂ))) := by
  rw [InnerProductSpace.MetricAmended.isSelfAdjoint_conjIota_iff, diagCLM_adjoint,
    Complex.conj_ofReal, Complex.conj_ofReal, dysonMetric_dysonMap, diagCLM_comp, diagCLM_comp]
  congr 1 <;> ring

theorem dysonUnitary_conjIota_diagCLM (μ τ t : ℝ) (c₀ c₁ : ℂ)
    (u : InnerProductSpace.MetricAmended
      (InnerProductSpace.dysonMetric (dysonMap μ τ t))
      (InnerProductSpace.isStrictlyPositive_dysonMetric (dysonMap μ τ t))) :
    InnerProductSpace.MetricAmended.dysonUnitary (dysonMap μ τ t)
      (InnerProductSpace.MetricAmended.conjIota
        (InnerProductSpace.dysonMetric (dysonMap μ τ t))
        (InnerProductSpace.isStrictlyPositive_dysonMetric (dysonMap μ τ t))
        (diagCLM c₀ c₁) u) =
      diagCLM c₀ c₁ (InnerProductSpace.MetricAmended.dysonUnitary (dysonMap μ τ t) u) := by
  ext i; fin_cases i <;> simp <;> ring

/-- Any self-adjoint operator `H_phys` on `EuclideanSpace ℂ (Fin 2)` pulls back along `dysonMap`
to a quasi-Hermitian operator whose `conjIota` lift is self-adjoint in `MetricAmended`. -/
theorem dysonTransform_pullback_isSelfAdjoint (μ τ t : ℝ)
    {H_phys : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hH : IsSelfAdjoint H_phys) :
    let Ω := dysonMap μ τ t
    let A := (Ω.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
      (H_phys.comp (Ω : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    IsSelfAdjoint (InnerProductSpace.MetricAmended.conjIota (InnerProductSpace.dysonMetric Ω)
      (InnerProductSpace.isStrictlyPositive_dysonMetric Ω) A) := by
  intro Ω A
  rw [InnerProductSpace.MetricAmended.isSelfAdjoint_conjIota_iff_forall]
  intro x y
  simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    InnerProductSpace.inner_dysonMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact hH.isSymmetric.apply_clm (Ω x) (Ω y)

theorem dysonMap_at_tau (μ τ : ℝ) :
    dysonMap μ τ τ = ContinuousLinearEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext u i; fin_cases i <;> simp

theorem dysonMetric_at_tau (μ τ : ℝ) :
    InnerProductSpace.dysonMetric (dysonMap μ τ τ) = 1 := by
  rw [dysonMetric_dysonMap]; ext u i; fin_cases i <;> simp

/-- Matrix representation `η(t) = diag(r(t), s(t))` of the repaired Dyson map for `μ^2 < 1`. -/
def dysonMatrixRep (μ τ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dysonMatrix (fun s ↦ (dysonScalePos μ τ s : ℂ)) (fun s ↦ (dysonScaleNeg μ τ s : ℂ)) t

/-- Time derivative `dη/dt` of `dysonMatrixRep` for `μ^2 < 1`. -/
def dysonMatrixDeriv (μ τ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dysonMatrix
    (fun s ↦ ((dysonScalePos μ τ s * Real.sqrt (1 - μ ^ 2) : ℝ) : ℂ))
    (fun s ↦ ((-(dysonScaleNeg μ τ s * Real.sqrt (1 - μ ^ 2)) : ℝ) : ℂ)) t

theorem dysonMatrixRep_def (μ τ t : ℝ) : dysonMatrixRep μ τ t =
    dysonMatrix (fun s ↦ (dysonScalePos μ τ s : ℂ)) (fun s ↦ (dysonScaleNeg μ τ s : ℂ)) t := by
  rw [dysonMatrixRep]

theorem dysonMatrixDeriv_def (μ τ t : ℝ) : dysonMatrixDeriv μ τ t =
    dysonMatrix
      (fun s ↦ ((dysonScalePos μ τ s * Real.sqrt (1 - μ ^ 2) : ℝ) : ℂ))
      (fun s ↦ ((-(dysonScaleNeg μ τ s * Real.sqrt (1 - μ ^ 2)) : ℝ) : ℂ)) t := by
  rw [dysonMatrixDeriv]

@[simp] theorem dysonMatrixRep_apply_zero_zero (μ τ t : ℝ) :
    dysonMatrixRep μ τ t 0 0 = (dysonScalePos μ τ t : ℂ) := by
  rw [dysonMatrixRep_def, dysonMatrix_apply_zero_zero]

@[simp] theorem dysonMatrixRep_apply_one_one (μ τ t : ℝ) :
    dysonMatrixRep μ τ t 1 1 = (dysonScaleNeg μ τ t : ℂ) := by
  rw [dysonMatrixRep_def, dysonMatrix_apply_one_one]

theorem dysonMatrixRep_inv (μ τ t : ℝ) :
    (dysonMatrixRep μ τ t)⁻¹ =
      dysonMatrix (fun s ↦ (dysonScaleNeg μ τ s : ℂ)) (fun s ↦ (dysonScalePos μ τ s : ℂ)) t := by
  refine Matrix.inv_eq_left_inv ?_
  have hrs : (dysonScalePos μ τ t : ℂ) * (dysonScaleNeg μ τ t : ℂ) = 1 := by
    exact_mod_cast dysonScalePos_mul_dysonScaleNeg μ τ t
  have hsr : (dysonScaleNeg μ τ t : ℂ) * (dysonScalePos μ τ t : ℂ) = 1 := by rw [mul_comm, hrs]
  rw [dysonMatrixRep_def, dysonMatrix_def, dysonMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j
  · simpa using hsr
  · simp
  · simp
  · simpa using hrs

/-- Matrix-level time-dependent Dyson transformation `η⁻¹ h η - i η⁻¹ (dη/dt) = I` (Eq (8)). -/
theorem dysonMatrixRep_effective_eq_one {μ : ℝ} (hμ : μ ^ 2 < 1) (τ t : ℝ) :
    (dysonMatrixRep μ τ t)⁻¹ * Matrix.diagonal ![eigenvaluePos μ, eigenvalueNeg μ] *
        dysonMatrixRep μ τ t -
      Complex.I • ((dysonMatrixRep μ τ t)⁻¹ * dysonMatrixDeriv μ τ t) = 1 := by
  have hrs : (dysonScalePos μ τ t : ℂ) * (dysonScaleNeg μ τ t : ℂ) = 1 := by
    exact_mod_cast dysonScalePos_mul_dysonScaleNeg μ τ t
  have hsr : (dysonScaleNeg μ τ t : ℂ) * (dysonScalePos μ τ t : ℂ) = 1 := by rw [mul_comm, hrs]
  rw [dysonMatrixRep_inv, dysonMatrixRep_def, dysonMatrixDeriv_def, dysonMatrix_def,
    dysonMatrix_def, dysonMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.one_apply_eq]
    rw [eigenvaluePos_of_sq_lt_one hμ]; push_cast; linear_combination hsr
  · simp
  · simp
  · simp only [Fin.mk_one, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.one_apply_eq]
    rw [eigenvalueNeg_of_sq_lt_one hμ]; push_cast; linear_combination hrs

theorem modelHamiltonian_dyson_effective_eq_one {μ : ℝ} (hμ0 : μ ≠ 0) (hμ : μ ^ 2 < 1)
    (τ t : ℝ) :
    (dysonMatrixRep μ τ t)⁻¹ * ((eigenvecMatrix μ)⁻¹ * modelHamiltonian μ * eigenvecMatrix μ) *
        dysonMatrixRep μ τ t -
      Complex.I • ((dysonMatrixRep μ τ t)⁻¹ * dysonMatrixDeriv μ τ t) = 1 := by
  rw [eigenvecMatrix_diagonalization hμ0 (ne_of_lt hμ)]
  exact dysonMatrixRep_effective_eq_one hμ τ t

/-- On `MetricAmended (dysonMetric (dysonMap μ τ t)) _`, the transformed Hamiltonian
`h₁ = conjIota _ _ id` is self-adjoint, acts as `1`, and has real observable eigenvalue
`1 = (eigenvaluePos μ).re = (eigenvalueNeg μ).re` when `μ^2 < 1`. -/
theorem dysonEffective_observable_energies {μ : ℝ} (hμ : μ ^ 2 < 1) (τ t : ℝ) :
    let Θ := InnerProductSpace.dysonMetric (dysonMap μ τ t)
    let hΘ := InnerProductSpace.isStrictlyPositive_dysonMetric (dysonMap μ τ t)
    let h₁ := InnerProductSpace.MetricAmended.conjIota Θ hΘ
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
    IsSelfAdjoint h₁ ∧
      (∀ u, h₁ u = ((1 : ℝ) : ℂ) • u) ∧
      ((1 : ℝ) = (eigenvaluePos μ).re ∧ (1 : ℝ) = (eigenvalueNeg μ).re) := by
  refine ⟨isSelfAdjoint_conjIota_dysonMetric_id μ τ t, fun u ↦ ?_,
    ⟨(eigenvaluePos_re_of_sq_lt_one hμ).symm, (eigenvalueNeg_re_of_sq_lt_one hμ).symm⟩⟩
  simp

/-! ### 2. Biorthogonality and Perturbative Continuity Limit (Equation (9)) -/

private lemma inner_toLp_eq_dotProduct {n : Type*} [Fintype n] (v w : n → ℂ) :
    ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫_ℂ = star v ⬝ᵥ w := by
  simp only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, mul_comm]; rfl

/-- General biorthogonality for finite complex matrices: if `H *ᵥ v₁ = α₁ • v₁` and
`Hᴴ *ᵥ v₂ = α₂ • v₂` with `star α₂ ≠ α₁`, then `star v₂ ⬝ᵥ v₁ = 0`. -/
theorem biorthogonal_dotProduct {n : Type*} [Fintype n] {H : Matrix n n ℂ}
    {v₁ v₂ : n → ℂ} {α₁ α₂ : ℂ}
    (hv₁ : H *ᵥ v₁ = α₁ • v₁) (hv₂ : Hᴴ *ᵥ v₂ = α₂ • v₂) (hα : star α₂ ≠ α₁) :
    star v₂ ⬝ᵥ v₁ = 0 := by
  have h1 : star v₂ ⬝ᵥ (H *ᵥ v₁) = α₁ * (star v₂ ⬝ᵥ v₁) := by
    rw [hv₁, dotProduct_smul, smul_eq_mul]
  have h2 : star v₂ ⬝ᵥ (H *ᵥ v₁) = star α₂ * (star v₂ ⬝ᵥ v₁) := by
    calc star v₂ ⬝ᵥ (H *ᵥ v₁)
        = (star v₂ ᵥ* H) ⬝ᵥ v₁ := Matrix.dotProduct_mulVec (star v₂) H v₁
      _ = star (Hᴴ *ᵥ v₂) ⬝ᵥ v₁ := by
            congr 1; ext j
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      _ = star (α₂ • v₂) ⬝ᵥ v₁ := by rw [hv₂]
      _ = star α₂ * (star v₂ ⬝ᵥ v₁) := by rw [star_smul, smul_dotProduct, smul_eq_mul]
  have hmul : (star α₂ - α₁) * (star v₂ ⬝ᵥ v₁) = 0 := by rw [sub_mul, ← h2, ← h1, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hα)

/-- Inner-product form of `biorthogonal_dotProduct` in `EuclideanSpace ℂ n`. -/
theorem biorthogonal_inner {n : Type*} [Fintype n] {H : Matrix n n ℂ}
    {v₁ v₂ : n → ℂ} {α₁ α₂ : ℂ}
    (hv₁ : H *ᵥ v₁ = α₁ • v₁) (hv₂ : Hᴴ *ᵥ v₂ = α₂ • v₂) (hα : star α₂ ≠ α₁) :
    ⟪WithLp.toLp 2 v₂, WithLp.toLp 2 v₁⟫_ℂ = 0 := by
  rw [inner_toLp_eq_dotProduct]
  exact biorthogonal_dotProduct hv₁ hv₂ hα

/-- For real eigenvalues `α₁ ≠ α₂`, eigenvectors of `H` and `Hᴴ` are orthogonal. -/
theorem biorthogonal_real_eigenvalues {n : Type*} [Fintype n] {H : Matrix n n ℂ}
    {v₁ v₂ : n → ℂ} {α₁ α₂ : ℝ}
    (hv₁ : H *ᵥ v₁ = (α₁ : ℂ) • v₁) (hv₂ : Hᴴ *ᵥ v₂ = (α₂ : ℂ) • v₂) (hα : α₁ ≠ α₂) :
    star v₂ ⬝ᵥ v₁ = 0 := by
  have hne : star (α₂ : ℂ) ≠ (α₁ : ℂ) := by
    simpa [Complex.conj_ofReal] using mt Complex.ofReal_inj.mp hα.symm
  exact biorthogonal_dotProduct hv₁ hv₂ hne

private lemma modelHamiltonian_mulVec_eq (μ : ℝ) (v : Fin 2 → ℂ) :
    modelHamiltonian μ *ᵥ v =
      ![(1 - Complex.I) * v 0 + (μ : ℂ) * v 1, (μ : ℂ) * v 0 + (1 + Complex.I) * v 1] := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modelHamiltonian_apply_zero_zero,
    modelHamiltonian_apply_zero_one, modelHamiltonian_apply_one_zero,
    modelHamiltonian_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one, and_self]

private lemma modelHamiltonian_conjTranspose_mulVec_eq (μ : ℝ) (v : Fin 2 → ℂ) :
    (modelHamiltonian μ)ᴴ *ᵥ v =
      ![(1 + Complex.I) * v 0 + (μ : ℂ) * v 1, (μ : ℂ) * v 0 + (1 - Complex.I) * v 1] := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    modelHamiltonian_apply_zero_zero, modelHamiltonian_apply_zero_one,
    modelHamiltonian_apply_one_zero, modelHamiltonian_apply_one_one, Complex.star_def, map_sub,
    map_add, map_one, Complex.conj_I, sub_neg_eq_add, Complex.conj_ofReal, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← sub_eq_add_neg, and_self]

private lemma modelHamiltonian_conjTranspose_mulVec_star {μ : ℝ} {u : Fin 2 → ℂ} {lam : ℂ}
    (hu : modelHamiltonian μ *ᵥ u = lam • u) :
    (modelHamiltonian μ)ᴴ *ᵥ star u = star lam • star u := by
  ext i
  have hi := congrArg star (congrFun hu i)
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    (modelHamiltonian_isSymm μ).apply 0 i, (modelHamiltonian_isSymm μ).apply 1 i,
    mul_comm] using hi

/-- Witness showing that for non-real complex conjugate eigenvalues (`α₂ = star α₁ ≠ α₁`),
`H *ᵥ u₁ = α₁ • u₁` and `Hᴴ *ᵥ v₂ = α₂ • v₂` can have `star v₂ ⬝ᵥ u₁ ≠ 0`. -/
theorem biorthogonal_complex_conj_counterexample :
    let H := modelHamiltonian (1 / 2)
    let u₁ := eigenvecPos (1 / 2)
    let v₂ := star (eigenvecPos (1 / 2))
    H *ᵥ u₁ = eigenvaluePos (1 / 2) • u₁ ∧
      Hᴴ *ᵥ v₂ = eigenvalueNeg (1 / 2) • v₂ ∧
      eigenvaluePos (1 / 2) ≠ eigenvalueNeg (1 / 2) ∧
      star v₂ ⬝ᵥ u₁ ≠ 0 := by
  intro H u₁ v₂
  have hlt : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  have hconj_eig : star (eigenvaluePos (1 / 2)) = eigenvalueNeg (1 / 2) := by
    rw [eigenvaluePos_of_sq_lt_one hlt, eigenvalueNeg_of_sq_lt_one hlt]
    simp [sub_eq_add_neg]
  have hu₁ : H *ᵥ u₁ = eigenvaluePos (1 / 2) • u₁ := modelHamiltonian_mulVec_eigenvecPos (1 / 2)
  have hv₂ : Hᴴ *ᵥ v₂ = eigenvalueNeg (1 / 2) • v₂ :=
    hconj_eig ▸ modelHamiltonian_conjTranspose_mulVec_star hu₁
  have hne_eig : eigenvaluePos (1 / 2) ≠ eigenvalueNeg (1 / 2) := by
    intro h
    have him := congrArg Complex.im h
    rw [eigenvaluePos_im_of_sq_lt_one hlt, eigenvalueNeg_im_of_sq_lt_one hlt] at him
    have hs : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hdot : star v₂ ⬝ᵥ u₁ ≠ 0 := by
    have hval : star v₂ ⬝ᵥ u₁ =
        (((1 / 2 : ℝ) ^ 2 - (1 + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) ^ 2 : ℝ) : ℂ) := by
      simp only [v₂, star_star, u₁, dotProduct, Fin.sum_univ_two, eigenvecPos_zero,
        eigenvecPos_one, eigenvaluePos_of_sq_lt_one hlt]
      push_cast
      linear_combination (1 + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) ^ 2 * Complex.I_sq
    rw [hval, Ne, Complex.ofReal_eq_zero]
    have hs_pos : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  exact ⟨hu₁, hv₂, hne_eig, hdot⟩

private lemma tendsto_dotProduct_complex {n α : Type*} [Fintype n] {l : Filter α}
    {v w : α → n → ℂ} {u₁ u₂ : n → ℂ}
    (hv : Filter.Tendsto v l (𝓝 u₂)) (hw : Filter.Tendsto w l (𝓝 u₁)) :
    Filter.Tendsto (fun x ↦ star (v x) ⬝ᵥ w x) l (𝓝 (star u₂ ⬝ᵥ u₁)) := by
  simpa only [← inner_toLp_eq_dotProduct, Function.comp_apply] using
    ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℂ)).continuousAt.tendsto.comp hv).inner
      ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℂ)).continuousAt.tendsto.comp hw)

/-- General perturbative biorthogonality limit (equation (9)) for a parameter-dependent matrix
family `H s` along a `NeBot` filter `l`: if eventually `H s *ᵥ v₁ s = lam₁ s • v₁ s`,
`(H s)ᴴ *ᵥ v₂ s = lam₂ s • v₂ s`, and `star (lam₂ s) ≠ lam₁ s`, with `v₁ s → u₁` and
`v₂ s → u₂`, then `star u₂ ⬝ᵥ u₁ = 0`. -/
theorem biorthogonal_limit {n α : Type*} [Fintype n] {l : Filter α} [l.NeBot]
    {H : α → Matrix n n ℂ} {lam₁ lam₂ : α → ℂ} {v₁ v₂ : α → n → ℂ} {u₁ u₂ : n → ℂ}
    (hv₁ : ∀ᶠ s in l, H s *ᵥ v₁ s = lam₁ s • v₁ s)
    (hv₂ : ∀ᶠ s in l, (H s)ᴴ *ᵥ v₂ s = lam₂ s • v₂ s)
    (hne : ∀ᶠ s in l, star (lam₂ s) ≠ lam₁ s)
    (hlim₁ : Filter.Tendsto v₁ l (𝓝 u₁)) (hlim₂ : Filter.Tendsto v₂ l (𝓝 u₂)) :
    star u₂ ⬝ᵥ u₁ = 0 := by
  have hzero : ∀ᶠ s in l, star (v₂ s) ⬝ᵥ v₁ s = 0 :=
    (hv₁.and (hv₂.and hne)).mono fun _ ⟨h1, h2, h3⟩ ↦ biorthogonal_dotProduct h1 h2 h3
  exact tendsto_nhds_unique (tendsto_dotProduct_complex hlim₂ hlim₁)
    (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))

/-- Perturbative biorthogonality limit (equation (9)) for a real-parameterized family of matrices
`H ε` along `ε → 0` (`ε ≠ 0`): if eventually `H ε *ᵥ v₁ ε = lam ε • v₁ ε` and
`(H ε)ᴴ *ᵥ v₂ ε = (lam ε + ε) • v₂ ε` with `v₁ ε → u₁` and `v₂ ε → u₂`, then
`star u₂ ⬝ᵥ u₁ = 0`. -/
theorem biorthogonal_limit_real {n : Type*} [Fintype n] {H : ℝ → Matrix n n ℂ}
    {lam : ℝ → ℂ} {v₁ v₂ : ℝ → n → ℂ} {u₁ u₂ : n → ℂ}
    (hv₁ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), H ε *ᵥ v₁ ε = lam ε • v₁ ε)
    (hv₂ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (H ε)ᴴ *ᵥ v₂ ε = (lam ε + (ε : ℂ)) • v₂ ε)
    (hlim₁ : Filter.Tendsto v₁ (𝓝[≠] (0 : ℝ)) (𝓝 u₁))
    (hlim₂ : Filter.Tendsto v₂ (𝓝[≠] (0 : ℝ)) (𝓝 u₂)) :
    star u₂ ⬝ᵥ u₁ = 0 := by
  refine biorthogonal_limit hv₁ hv₂ ?_ hlim₁ hlim₂
  refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε (hε : ε ≠ 0) h ↦ ?_)
  have hre := congrArg Complex.re h
  rw [Complex.star_def, Complex.conj_re, Complex.add_re, Complex.ofReal_re] at hre
  exact hε (add_left_cancel (hre.trans (add_zero (lam ε).re).symm))

/-- Perturbative biorthogonality limit (equation (9)) for a complex-parameterized family of
matrices `H ε` along `ε → 0` (`ε ≠ 0`) when the eigenvalue branch `lam ε` is eventually real. -/
theorem biorthogonal_limit_complex {n : Type*} [Fintype n] {H : ℂ → Matrix n n ℂ}
    {lam : ℂ → ℂ} (hlam : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (lam ε).im = 0)
    {v₁ v₂ : ℂ → n → ℂ} {u₁ u₂ : n → ℂ}
    (hv₁ : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), H ε *ᵥ v₁ ε = lam ε • v₁ ε)
    (hv₂ : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (H ε)ᴴ *ᵥ v₂ ε = (lam ε + ε) • v₂ ε)
    (hlim₁ : Filter.Tendsto v₁ (𝓝[≠] (0 : ℂ)) (𝓝 u₁))
    (hlim₂ : Filter.Tendsto v₂ (𝓝[≠] (0 : ℂ)) (𝓝 u₂)) :
    star u₂ ⬝ᵥ u₁ = 0 := by
  refine biorthogonal_limit hv₁ hv₂ ?_ hlim₁ hlim₂
  filter_upwards [hlam, self_mem_nhdsWithin] with ε hε_im (hε : ε ≠ 0) h
  have hstar : star (lam ε) = lam ε := Complex.ext rfl (by simp [hε_im])
  rw [star_add, hstar, add_eq_left, star_eq_zero] at h
  exact hε h

/-- Inner-product form of `biorthogonal_limit_real` in `EuclideanSpace ℂ n`. -/
theorem biorthogonal_limit_inner {n : Type*} [Fintype n] {H : ℝ → Matrix n n ℂ}
    {lam : ℝ → ℂ} {v₁ v₂ : ℝ → n → ℂ} {u₁ u₂ : n → ℂ}
    (hv₁ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), H ε *ᵥ v₁ ε = lam ε • v₁ ε)
    (hv₂ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (H ε)ᴴ *ᵥ v₂ ε = (lam ε + (ε : ℂ)) • v₂ ε)
    (hlim₁ : Filter.Tendsto v₁ (𝓝[≠] (0 : ℝ)) (𝓝 u₁))
    (hlim₂ : Filter.Tendsto v₂ (𝓝[≠] (0 : ℝ)) (𝓝 u₂)) :
    ⟪WithLp.toLp 2 u₂, WithLp.toLp 2 u₁⟫_ℂ = 0 := by
  rw [inner_toLp_eq_dotProduct]
  exact biorthogonal_limit_real hv₁ hv₂ hlim₁ hlim₂

/-! ### 3. Defective `μ = 1` Case (Equations (10)--(13)) -/

/-- Unique eigenvector `u₁ = (1, i)ᵀ` of `modelHamiltonian 1`. -/
def defectiveVec₁ : Fin 2 → ℂ := ![1, Complex.I]

/-- Orthogonal companion vector `u₂ = (1, -i)ᵀ` (eigenvector of `(modelHamiltonian 1)ᴴ`). -/
def defectiveVec₂ : Fin 2 → ℂ := ![1, -Complex.I]

theorem defectiveVec₁_def : defectiveVec₁ = ![1, Complex.I] := by rw [defectiveVec₁]
theorem defectiveVec₂_def : defectiveVec₂ = ![1, -Complex.I] := by rw [defectiveVec₂]
@[simp] theorem defectiveVec₁_zero : defectiveVec₁ 0 = 1 := by rw [defectiveVec₁]; rfl
@[simp] theorem defectiveVec₁_one : defectiveVec₁ 1 = Complex.I := by rw [defectiveVec₁]; rfl
@[simp] theorem defectiveVec₂_zero : defectiveVec₂ 0 = 1 := by rw [defectiveVec₂]; rfl
@[simp] theorem defectiveVec₂_one : defectiveVec₂ 1 = -Complex.I := by rw [defectiveVec₂]; rfl

theorem eigenvecPos_at_one : eigenvecPos 1 = defectiveVec₁ := by ext i; fin_cases i <;> simp
theorem eigenvecNeg_at_one : eigenvecNeg 1 = defectiveVec₁ := by ext i; fin_cases i <;> simp
theorem star_defectiveVec₁ : star defectiveVec₁ = defectiveVec₂ := by ext i; fin_cases i <;> simp
theorem star_defectiveVec₂ : star defectiveVec₂ = defectiveVec₁ := by ext i; fin_cases i <;> simp

/-- Equation (10): `H(1) u₁ = u₁`. -/
theorem modelHamiltonian_one_mulVec_defectiveVec₁ :
    modelHamiltonian 1 *ᵥ defectiveVec₁ = (1 : ℂ) • defectiveVec₁ := by
  rw [modelHamiltonian_mulVec_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, defectiveVec₁_zero, defectiveVec₁_one,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨by push_cast; ring, by push_cast; ring_nf; rw [Complex.I_sq]; ring⟩

/-- Adjoint eigenvector property `(H(1))ᴴ u₂ = u₂`. -/
theorem modelHamiltonian_one_conjTranspose_mulVec_defectiveVec₂ :
    (modelHamiltonian 1)ᴴ *ᵥ defectiveVec₂ = (1 : ℂ) • defectiveVec₂ := by
  rw [modelHamiltonian_conjTranspose_mulVec_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, defectiveVec₂_zero, defectiveVec₂_one,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨by push_cast; ring, by push_cast; ring_nf; rw [Complex.I_sq]; ring⟩

/-- Equation (11): `H(1) u₂ = (1 - 2i, 2 - i)ᵀ`. -/
theorem modelHamiltonian_one_mulVec_defectiveVec₂ :
    modelHamiltonian 1 *ᵥ defectiveVec₂ = ![1 - 2 * Complex.I, 2 - Complex.I] := by
  rw [modelHamiltonian_mulVec_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, defectiveVec₂_zero, defectiveVec₂_one]
  refine ⟨by push_cast; ring, by push_cast; ring_nf; rw [Complex.I_sq]; ring⟩

/-- Expansion `H(1) u₂ = -2i u₁ + u₂` in the `{u₁, u₂}` basis. -/
theorem modelHamiltonian_one_mulVec_defectiveVec₂_basis :
    modelHamiltonian 1 *ᵥ defectiveVec₂ =
      (-2 * Complex.I) • defectiveVec₁ + (1 : ℂ) • defectiveVec₂ := by
  rw [modelHamiltonian_mulVec_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    defectiveVec₁_zero, defectiveVec₁_one, defectiveVec₂_zero, defectiveVec₂_one]
  refine ⟨by push_cast; ring, by push_cast; ring_nf; rw [Complex.I_sq]; ring⟩

theorem dotProduct_star_defectiveVec₁_self :
    star defectiveVec₁ ⬝ᵥ defectiveVec₁ = 2 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, defectiveVec₁_zero, defectiveVec₁_one]
  simp only [Complex.star_def, map_one, Complex.conj_I]
  linear_combination -Complex.I_sq

theorem dotProduct_star_defectiveVec₂_self :
    star defectiveVec₂ ⬝ᵥ defectiveVec₂ = 2 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, defectiveVec₂_zero, defectiveVec₂_one]
  simp only [Complex.star_def, map_one, map_neg, Complex.conj_I]
  linear_combination -Complex.I_sq

theorem dotProduct_star_defectiveVec₂_defectiveVec₁ :
    star defectiveVec₂ ⬝ᵥ defectiveVec₁ = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, defectiveVec₂_zero, defectiveVec₂_one,
    defectiveVec₁_zero, defectiveVec₁_one]
  simp only [Complex.star_def, map_one, map_neg, Complex.conj_I]
  linear_combination Complex.I_sq

theorem dotProduct_star_defectiveVec₁_defectiveVec₂ :
    star defectiveVec₁ ⬝ᵥ defectiveVec₂ = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, defectiveVec₁_zero, defectiveVec₁_one,
    defectiveVec₂_zero, defectiveVec₂_one]
  simp only [Complex.star_def, map_one, Complex.conj_I]
  linear_combination Complex.I_sq

theorem inner_toLp_defectiveVec₁_self :
    ⟪WithLp.toLp 2 defectiveVec₁, WithLp.toLp 2 defectiveVec₁⟫_ℂ = 2 := by
  rw [inner_toLp_eq_dotProduct, dotProduct_star_defectiveVec₁_self]

theorem inner_toLp_defectiveVec₂_self :
    ⟪WithLp.toLp 2 defectiveVec₂, WithLp.toLp 2 defectiveVec₂⟫_ℂ = 2 := by
  rw [inner_toLp_eq_dotProduct, dotProduct_star_defectiveVec₂_self]

theorem inner_toLp_defectiveVec₂_defectiveVec₁ :
    ⟪WithLp.toLp 2 defectiveVec₂, WithLp.toLp 2 defectiveVec₁⟫_ℂ = 0 := by
  rw [inner_toLp_eq_dotProduct, dotProduct_star_defectiveVec₂_defectiveVec₁]

theorem inner_toLp_defectiveVec₁_defectiveVec₂ :
    ⟪WithLp.toLp 2 defectiveVec₁, WithLp.toLp 2 defectiveVec₂⟫_ℂ = 0 := by
  rw [inner_toLp_eq_dotProduct, dotProduct_star_defectiveVec₁_defectiveVec₂]

/-- Matrix element `u₂† H(1) u₁ = 0` (line 177). -/
theorem dotProduct_star_defectiveVec₂_mulVec_defectiveVec₁ :
    star defectiveVec₂ ⬝ᵥ (modelHamiltonian 1 *ᵥ defectiveVec₁) = 0 := by
  rw [modelHamiltonian_one_mulVec_defectiveVec₁, dotProduct_smul,
    dotProduct_star_defectiveVec₂_defectiveVec₁, smul_zero]

/-- Matrix element `u₁† H(1) u₂ = -4i` (line 177). -/
theorem dotProduct_star_defectiveVec₁_mulVec_defectiveVec₂ :
    star defectiveVec₁ ⬝ᵥ (modelHamiltonian 1 *ᵥ defectiveVec₂) = -4 * Complex.I := by
  rw [modelHamiltonian_one_mulVec_defectiveVec₂_basis, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_star_defectiveVec₁_self,
    dotProduct_star_defectiveVec₁_defectiveVec₂, smul_eq_mul, smul_eq_mul]
  ring

/-- Matrix element `u₂† H(1) u₂ = 2` (line 177). -/
theorem dotProduct_star_defectiveVec₂_mulVec_defectiveVec₂ :
    star defectiveVec₂ ⬝ᵥ (modelHamiltonian 1 *ᵥ defectiveVec₂) = 2 := by
  rw [modelHamiltonian_one_mulVec_defectiveVec₂_basis, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_star_defectiveVec₂_defectiveVec₁,
    dotProduct_star_defectiveVec₂_self, smul_eq_mul, smul_eq_mul]
  ring

private lemma tendsto_eigenvalueGap_one :
    Filter.Tendsto eigenvalueGap (𝓝 (1 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous (fun μ : ℝ ↦ |μ ^ 2 - 1|) :=
    continuous_abs.comp ((continuous_pow 2).sub continuous_const)
  have hlt : ∀ᶠ μ : ℝ in 𝓝 (1 : ℝ), |μ ^ 2 - 1| < ε ^ 2 := by
    have ht : Filter.Tendsto (fun μ : ℝ ↦ |μ ^ 2 - 1|) (𝓝 (1 : ℝ)) (𝓝 0) := by
      convert hcont.continuousAt.tendsto using 2; norm_num
    exact (Metric.tendsto_nhds.mp ht (ε ^ 2) (sq_pos_of_pos hε)).mono fun μ h ↦ by
      simpa [Real.dist_eq, abs_nonneg] using h
  refine hlt.mono fun μ hμ ↦ ?_
  rw [dist_zero_right]
  have hnorm_sq : ‖eigenvalueGap μ‖ ^ 2 = |μ ^ 2 - 1| := by
    rw [← norm_pow, eigenvalueGap_sq, Complex.norm_real, Real.norm_eq_abs]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hnorm_sq.symm ▸ hμ)

theorem tendsto_eigenvaluePos_one :
    Filter.Tendsto eigenvaluePos (𝓝 (1 : ℝ)) (𝓝 1) := by
  rw [show eigenvaluePos = fun μ ↦ 1 + eigenvalueGap μ from funext eigenvaluePos_def]
  simpa using tendsto_const_nhds.add tendsto_eigenvalueGap_one

theorem tendsto_eigenvalueNeg_one :
    Filter.Tendsto eigenvalueNeg (𝓝 (1 : ℝ)) (𝓝 1) := by
  rw [show eigenvalueNeg = fun μ ↦ 1 - eigenvalueGap μ from funext eigenvalueNeg_def]
  simpa using tendsto_const_nhds.sub tendsto_eigenvalueGap_one

theorem tendsto_eigenvecPos_one :
    Filter.Tendsto eigenvecPos (𝓝 (1 : ℝ)) (𝓝 defectiveVec₁) := by
  rw [tendsto_pi_nhds, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · simp only [eigenvecPos_zero, defectiveVec₁_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto
  · simp only [eigenvecPos_one, defectiveVec₁_one, eigenvaluePos_def]
    simpa using tendsto_eigenvalueGap_one.add tendsto_const_nhds

theorem tendsto_eigenvecNeg_one :
    Filter.Tendsto eigenvecNeg (𝓝 (1 : ℝ)) (𝓝 defectiveVec₁) := by
  rw [tendsto_pi_nhds, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · simp only [eigenvecNeg_zero, defectiveVec₁_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto
  · simp only [eigenvecNeg_one, defectiveVec₁_one, eigenvalueNeg_def]
    simpa using tendsto_eigenvalueGap_one.neg.add tendsto_const_nhds

theorem tendsto_star_eigenvecPos_one :
    Filter.Tendsto (fun μ : ℝ ↦ star (eigenvecPos μ)) (𝓝 (1 : ℝ)) (𝓝 defectiveVec₂) := by
  rw [← star_defectiveVec₁, tendsto_pi_nhds]
  intro i
  exact continuous_star.continuousAt.tendsto.comp (tendsto_pi_nhds.mp tendsto_eigenvecPos_one i)

theorem biorthogonal_modelHamiltonian_gt_one {μ : ℝ} (hμ : 1 < μ) :
    star (star (eigenvecPos μ)) ⬝ᵥ eigenvecNeg μ = 0 := by
  have hsq : 1 < μ ^ 2 := by nlinarith
  have hv₁ : modelHamiltonian μ *ᵥ eigenvecNeg μ =
      ((1 - Real.sqrt (μ ^ 2 - 1) : ℝ) : ℂ) • eigenvecNeg μ := by
    rw [← eigenvalueNeg_of_one_le_sq hsq.le]
    exact modelHamiltonian_mulVec_eigenvecNeg μ
  have hv₂ : (modelHamiltonian μ)ᴴ *ᵥ star (eigenvecPos μ) =
      ((1 + Real.sqrt (μ ^ 2 - 1) : ℝ) : ℂ) • star (eigenvecPos μ) := by
    rw [← eigenvaluePos_of_one_le_sq hsq.le]
    have hconj : star (eigenvaluePos μ) = eigenvaluePos μ :=
      Complex.ext rfl (by simp [eigenvaluePos_im_of_one_le_sq hsq.le])
    exact hconj ▸ modelHamiltonian_conjTranspose_mulVec_star (modelHamiltonian_mulVec_eigenvecPos μ)
  have hne : (1 - Real.sqrt (μ ^ 2 - 1) : ℝ) ≠ 1 + Real.sqrt (μ ^ 2 - 1) := by
    have hs : 0 < Real.sqrt (μ ^ 2 - 1) := Real.sqrt_pos.mpr (sub_pos.mpr hsq)
    linarith
  exact biorthogonal_real_eigenvalues hv₁ hv₂ hne

/-- Any eigenvalue `E` of `modelHamiltonian 1` equals `1`. -/
theorem eq_one_of_modelHamiltonian_one_mulVec {v : Fin 2 → ℂ} (hv : v ≠ 0) {E : ℂ}
    (hE : modelHamiltonian 1 *ᵥ v = E • v) : E = 1 := by
  rw [modelHamiltonian_mulVec_eq] at hE
  have h0 : (1 - Complex.I) * v 0 + v 1 = E * v 0 := by simpa using congrFun hE 0
  have h1 : v 0 + (1 + Complex.I) * v 1 = E * v 1 := by simpa using congrFun hE 1
  have hv1 : v 1 = (E - 1 + Complex.I) * v 0 := by linear_combination h0
  have hsq : (E - 1) ^ 2 * v 0 = 0 := by
    have h2 : v 0 + (1 + Complex.I - E) * v 1 = 0 := by linear_combination h1
    rw [hv1] at h2
    have hid : v 0 + (1 + Complex.I - E) * ((E - 1 + Complex.I) * v 0) =
        -((E - 1) ^ 2 * v 0) := by
      calc v 0 + (1 + Complex.I - E) * ((E - 1 + Complex.I) * v 0)
          = (1 + (Complex.I - (E - 1)) * (Complex.I + (E - 1))) * v 0 := by ring
        _ = (1 + (Complex.I ^ 2 - (E - 1) ^ 2)) * v 0 := by ring
        _ = -((E - 1) ^ 2 * v 0) := by rw [Complex.I_sq]; ring
    rw [hid, neg_eq_zero] at h2
    exact h2
  have hv0 : v 0 ≠ 0 := fun hzero ↦ hv (funext (Fin.forall_fin_two.mpr
    ⟨by simp [hzero], by simp [hv1, hzero]⟩))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hv0))

/-- Every eigenvector of `modelHamiltonian 1` is a scalar multiple of `defectiveVec₁`. -/
theorem exists_smul_defectiveVec₁_of_mulVec {v : Fin 2 → ℂ} {E : ℂ}
    (hE : modelHamiltonian 1 *ᵥ v = E • v) : ∃ c : ℂ, v = c • defectiveVec₁ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  · have hE1 : E = 1 := eq_one_of_modelHamiltonian_one_mulVec hv hE
    rw [modelHamiltonian_mulVec_eq, hE1] at hE
    have h0 : (1 - Complex.I) * v 0 + v 1 = v 0 := by simpa using congrFun hE 0
    have hv1 : v 1 = Complex.I * v 0 := by linear_combination h0
    refine ⟨v 0, funext (Fin.forall_fin_two.mpr ⟨by simp, ?_⟩)⟩
    simp [hv1, mul_comm]

theorem eigenspace_modelHamiltonian_one_le_span (E : ℂ) :
    Module.End.eigenspace (Matrix.toLin' (modelHamiltonian 1)) E ≤
      Submodule.span ℂ {defectiveVec₁} := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
  obtain ⟨c, rfl⟩ := exists_smul_defectiveVec₁_of_mulVec hv
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem eigenspace_modelHamiltonian_one_one :
    Module.End.eigenspace (Matrix.toLin' (modelHamiltonian 1)) 1 =
      Submodule.span ℂ {defectiveVec₁} := by
  refine le_antisymm (eigenspace_modelHamiltonian_one_le_span 1) (Submodule.span_le.mpr ?_)
  rw [Set.singleton_subset_iff, SetLike.mem_coe, Module.End.mem_eigenspace_iff,
    Matrix.toLin'_apply]
  exact modelHamiltonian_one_mulVec_defectiveVec₁

theorem finrank_eigenspace_modelHamiltonian_one :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (modelHamiltonian 1)) 1) = 1 := by
  rw [eigenspace_modelHamiltonian_one_one]
  exact finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; simp at h0

theorem iSup_eigenspace_modelHamiltonian_one_ne_top :
    (⨆ E : ℂ, Module.End.eigenspace (Matrix.toLin' (modelHamiltonian 1)) E) ≠ ⊤ := by
  intro htop
  have hmem : defectiveVec₂ ∈ Submodule.span ℂ {defectiveVec₁} :=
    (iSup_le eigenspace_modelHamiltonian_one_le_span) (htop ▸ Submodule.mem_top)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 : c = 1 := by simpa using congrFun hc 0
  have h1 : c * Complex.I = -Complex.I := by simpa using congrFun hc 1
  rw [h0, one_mul] at h1
  have him := congrArg Complex.im h1
  simp at him
  linarith

theorem not_exists_linearIndependent_eigenvectors_one :
    ¬ ∃ (u₁ u₂ : Fin 2 → ℂ) (E₁ E₂ : ℂ),
      LinearIndependent ℂ ![u₁, u₂] ∧
        modelHamiltonian 1 *ᵥ u₁ = E₁ • u₁ ∧ modelHamiltonian 1 *ᵥ u₂ = E₂ • u₂ := by
  rintro ⟨u₁, u₂, E₁, E₂, hlin, hu₁, hu₂⟩
  obtain ⟨c₁, rfl⟩ := exists_smul_defectiveVec₁_of_mulVec hu₁
  obtain ⟨c₂, rfl⟩ := exists_smul_defectiveVec₁_of_mulVec hu₂
  have hdep : ∑ i : Fin 2, ![c₂, -c₁] i • ![c₁ • defectiveVec₁, c₂ • defectiveVec₁] i = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
    have hzero : c₂ * c₁ + -c₁ * c₂ = 0 := by ring
    rw [← add_smul, hzero, zero_smul]
  have hc := Fintype.linearIndependent_iff.mp hlin ![c₂, -c₁] hdep
  have hc1 : c₁ = 0 := neg_eq_zero.mp (hc 1)
  exact hlin.ne_zero 0 (by simp [hc1])

private lemma not_exists_similarity_diagonal_of_eigenvector_col
    (H : Matrix (Fin 2) (Fin 2) ℂ) (u₀ : Fin 2 → ℂ)
    (hcol : ∀ (v : Fin 2 → ℂ) (E : ℂ), H *ᵥ v = E • v → ∃ c : ℂ, v = c • u₀) :
    ¬ ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      IsUnit U ∧ U⁻¹ * H * U = Matrix.diagonal d := by
  rintro ⟨U, d, hU, hdiag⟩
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hmul : H * U = U * Matrix.diagonal d := by
    calc H * U
        = (U * U⁻¹) * (H * U) := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.one_mul]
      _ = U * ((U⁻¹ * H) * U) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d := by rw [hdiag]
  have hu₁ : H *ᵥ (fun i ↦ U i 0) = d 0 • (fun i ↦ U i 0) := by
    ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
      congrFun (congrFun hmul i) 0
  have hu₂ : H *ᵥ (fun i ↦ U i 1) = d 1 • (fun i ↦ U i 1) := by
    ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
      congrFun (congrFun hmul i) 1
  obtain ⟨c₁, hc₁⟩ := hcol _ _ hu₁
  obtain ⟨c₂, hc₂⟩ := hcol _ _ hu₂
  have hdet0 : U.det = 0 := by
    rw [Matrix.det_fin_two, congrFun hc₁ 0, congrFun hc₁ 1, congrFun hc₂ 0, congrFun hc₂ 1]
    simp; ring
  exact hdet.ne_zero hdet0

theorem not_exists_similarity_diagonal_one :
    ¬ ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      IsUnit U ∧ U⁻¹ * modelHamiltonian 1 * U = Matrix.diagonal d :=
  not_exists_similarity_diagonal_of_eigenvector_col (modelHamiltonian 1) defectiveVec₁
    fun _ _ h ↦ exists_smul_defectiveVec₁_of_mulVec h

theorem defective_coeff_eq_iff (a b : ℂ) (ψ₀ : Fin 2 → ℂ) :
    a • defectiveVec₁ + b • defectiveVec₂ = ψ₀ ↔
      a = (star defectiveVec₁ ⬝ᵥ ψ₀) / 2 ∧ b = (star defectiveVec₂ ⬝ᵥ ψ₀) / 2 := by
  constructor
  · rintro rfl
    simp only [dotProduct_add, dotProduct_smul, dotProduct_star_defectiveVec₁_self,
      dotProduct_star_defectiveVec₁_defectiveVec₂, dotProduct_star_defectiveVec₂_defectiveVec₁,
      dotProduct_star_defectiveVec₂_self, smul_eq_mul]
    constructor <;> ring
  · rintro ⟨rfl, rfl⟩
    ext i; fin_cases i
    · simp [dotProduct, Fin.sum_univ_two]; ring
    · change ((star defectiveVec₁ ⬝ᵥ ψ₀) / 2) * defectiveVec₁ 1 +
          ((star defectiveVec₂ ⬝ᵥ ψ₀) / 2) * defectiveVec₂ 1 = ψ₀ 1
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
        defectiveVec₁_zero, defectiveVec₁_one, defectiveVec₂_zero, defectiveVec₂_one,
        map_one, Complex.conj_I, map_neg, neg_neg]
      linear_combination -ψ₀ 1 * Complex.I_sq

theorem linearIndependent_defectiveVec :
    LinearIndependent ℂ ![defectiveVec₁, defectiveVec₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • defectiveVec₁ + c 1 • defectiveVec₂ = 0 := by
    simpa [Fin.sum_univ_two] using hc
  obtain ⟨h0, h1⟩ := (defective_coeff_eq_iff (c 0) (c 1) 0).mp hsum
  intro i; fin_cases i
  · simpa using h0
  · simpa using h1

theorem existsUnique_defective_coeff (ψ₀ : Fin 2 → ℂ) :
    ∃! p : ℂ × ℂ, p.1 • defectiveVec₁ + p.2 • defectiveVec₂ = ψ₀ := by
  simp_rw [defective_coeff_eq_iff]
  exact ⟨⟨(star defectiveVec₁ ⬝ᵥ ψ₀) / 2, (star defectiveVec₂ ⬝ᵥ ψ₀) / 2⟩,
    ⟨rfl, rfl⟩, fun p ⟨h1, h2⟩ ↦ Prod.ext h1 h2⟩

/-! ### 4. Perturbative Decomposition and Fixed-Basis ODE for All `μ` (Equations (14)--(15)) -/

/-- Off-diagonal swap matrix `[[0, 1], [1, 0]]` in the perturbative decomposition (Eq (14)). -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem swapMatrix_def : swapMatrix = !![0, 1; 1, 0] := by rw [swapMatrix]
@[simp] theorem swapMatrix_zero_zero : swapMatrix 0 0 = 0 := by rw [swapMatrix]; rfl
@[simp] theorem swapMatrix_zero_one : swapMatrix 0 1 = 1 := by rw [swapMatrix]; rfl
@[simp] theorem swapMatrix_one_zero : swapMatrix 1 0 = 1 := by rw [swapMatrix]; rfl
@[simp] theorem swapMatrix_one_one : swapMatrix 1 1 = 0 := by rw [swapMatrix]; rfl

/-- Equation (14): `H(μ) = H(1) + (μ - 1) [[0, 1], [1, 0]]`. -/
theorem modelHamiltonian_eq_one_add (μ : ℝ) :
    modelHamiltonian μ = modelHamiltonian 1 + ((μ : ℂ) - 1) • swapMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem swapMatrix_mulVec_defectiveVec₁ :
    swapMatrix *ᵥ defectiveVec₁ = Complex.I • defectiveVec₂ := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem swapMatrix_mulVec_defectiveVec₂ :
    swapMatrix *ᵥ defectiveVec₂ = (-Complex.I) • defectiveVec₁ := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem modelHamiltonian_mulVec_defectiveVec₁ (μ : ℝ) :
    modelHamiltonian μ *ᵥ defectiveVec₁ =
      (1 : ℂ) • defectiveVec₁ + (Complex.I * ((μ : ℂ) - 1)) • defectiveVec₂ := by
  rw [modelHamiltonian_eq_one_add, Matrix.add_mulVec, Matrix.smul_mulVec,
    modelHamiltonian_one_mulVec_defectiveVec₁, swapMatrix_mulVec_defectiveVec₁, smul_smul,
    mul_comm ((μ : ℂ) - 1) Complex.I]

theorem modelHamiltonian_mulVec_defectiveVec₂ (μ : ℝ) :
    modelHamiltonian μ *ᵥ defectiveVec₂ =
      (-Complex.I * ((μ : ℂ) + 1)) • defectiveVec₁ + (1 : ℂ) • defectiveVec₂ := by
  rw [modelHamiltonian_eq_one_add, Matrix.add_mulVec, Matrix.smul_mulVec,
    modelHamiltonian_one_mulVec_defectiveVec₂_basis, swapMatrix_mulVec_defectiveVec₂, smul_smul,
    add_assoc, add_comm ((1 : ℂ) • defectiveVec₂), ← add_assoc, ← add_smul]
  congr 1; congr 1; ring

private lemma I_mul_eq_iff (z w : ℂ) : Complex.I * z = w ↔ z = -Complex.I * w :=
  ⟨fun h ↦ by calc z = -(Complex.I * Complex.I) * z := by rw [Complex.I_mul_I]; ring
    _ = -Complex.I * (Complex.I * z) := by ring
    _ = -Complex.I * w := by rw [h],
   fun h ↦ by calc Complex.I * z = Complex.I * (-Complex.I * w) := by rw [h]
    _ = -(Complex.I * Complex.I) * w := by ring
    _ = w := by rw [Complex.I_mul_I]; ring⟩

/-- Equation (15): Fixed-basis coupled ODE equivalence in `{u₁, u₂}` for ALL `μ : ℝ`. -/
theorem fixedBasis_ode_iff (μ : ℝ) {a b : ℝ → ℂ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (ψ₀ : Fin 2 → ℂ) :
    IsSchrodingerSol (modelHamiltonian μ)
        (fun t ↦ a t • defectiveVec₁ + b t • defectiveVec₂) ψ₀ ↔
      a 0 • defectiveVec₁ + b 0 • defectiveVec₂ = ψ₀ ∧
        ∀ t : ℝ,
          deriv a t = -Complex.I * a t - ((μ : ℂ) + 1) * b t ∧
          deriv b t = ((μ : ℂ) - 1) * a t - Complex.I * b t := by
  let ψ : ℝ → Fin 2 → ℂ := fun t ↦ a t • defectiveVec₁ + b t • defectiveVec₂
  have hdiff : Differentiable ℝ ψ :=
    (ha.smul_const defectiveVec₁).add (hb.smul_const defectiveVec₂)
  rw [isSchrodingerSol_iff_differentiable_and_I_smul_deriv]
  refine and_congr_right fun _ ↦ ⟨fun ⟨_, hode⟩ t ↦ ?_, fun hode ↦ ⟨hdiff, fun t ↦ ?_⟩⟩
  · have hd : HasDerivAt ψ (deriv a t • defectiveVec₁ + deriv b t • defectiveVec₂) t :=
      ((ha t).hasDerivAt.smul_const defectiveVec₁).add
        ((hb t).hasDerivAt.smul_const defectiveVec₂)
    have hI : Complex.I • deriv ψ t =
        (Complex.I * deriv a t) • defectiveVec₁ + (Complex.I * deriv b t) • defectiveVec₂ := by
      rw [hd.deriv, smul_add, smul_smul, smul_smul]
    have hH : modelHamiltonian μ *ᵥ ψ t =
        (a t - Complex.I * ((μ : ℂ) + 1) * b t) • defectiveVec₁ +
        (Complex.I * ((μ : ℂ) - 1) * a t + b t) • defectiveVec₂ := by
      simp only [ψ, Matrix.mulVec_add, Matrix.mulVec_smul,
        modelHamiltonian_mulVec_defectiveVec₁, modelHamiltonian_mulVec_defectiveVec₂,
        smul_add, smul_smul]
      rw [add_add_add_comm]
      congr 1 <;> rw [← add_smul] <;> congr 1 <;> ring
    have heq : (Complex.I * deriv a t) • defectiveVec₁ +
        (Complex.I * deriv b t) • defectiveVec₂ =
        (a t - Complex.I * ((μ : ℂ) + 1) * b t) • defectiveVec₁ +
        (Complex.I * ((μ : ℂ) - 1) * a t + b t) • defectiveVec₂ := by
      rw [← hI, ← hH, hode t]
    have hcoeff := (defective_coeff_eq_iff (Complex.I * deriv a t) (Complex.I * deriv b t)
      ((a t - Complex.I * ((μ : ℂ) + 1) * b t) • defectiveVec₁ +
        (Complex.I * ((μ : ℂ) - 1) * a t + b t) • defectiveVec₂)).mp heq
    have hcoeff' := (defective_coeff_eq_iff (a t - Complex.I * ((μ : ℂ) + 1) * b t)
      (Complex.I * ((μ : ℂ) - 1) * a t + b t)
      ((a t - Complex.I * ((μ : ℂ) + 1) * b t) • defectiveVec₁ +
        (Complex.I * ((μ : ℂ) - 1) * a t + b t) • defectiveVec₂)).mp rfl
    have ha' := (I_mul_eq_iff _ _).mp (hcoeff.1.trans hcoeff'.1.symm)
    have hb' := (I_mul_eq_iff _ _).mp (hcoeff.2.trans hcoeff'.2.symm)
    refine ⟨?_, ?_⟩
    · rw [ha']; linear_combination (((μ : ℂ) + 1) * b t) * Complex.I_sq
    · rw [hb']; linear_combination -(((μ : ℂ) - 1) * a t) * Complex.I_sq
  · have hd : HasDerivAt ψ (deriv a t • defectiveVec₁ + deriv b t • defectiveVec₂) t :=
      ((ha t).hasDerivAt.smul_const defectiveVec₁).add
        ((hb t).hasDerivAt.smul_const defectiveVec₂)
    obtain ⟨ha', hb'⟩ := hode t
    rw [hd.deriv, smul_add, smul_smul, smul_smul, ha', hb']
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
      modelHamiltonian_mulVec_defectiveVec₁, modelHamiltonian_mulVec_defectiveVec₂,
      smul_add, smul_smul]
    rw [add_add_add_comm]
    congr 1 <;> rw [← add_smul] <;> congr 1
    · linear_combination -a t * Complex.I_sq
    · linear_combination -b t * Complex.I_sq

/-! ### 5. Exact Defective Solutions (`μ = ±1`), Stationary States, and Global Uniqueness -/

/-- Exact general solution `defectiveSol K₁ K₂ t` for `μ = 1` (equation (13)). -/
def defectiveSol (K₁ K₂ : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  (K₂ * Complex.exp (-Complex.I * (t : ℂ)) -
      2 * K₁ * (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) • defectiveVec₁ +
    (K₁ * Complex.exp (-Complex.I * (t : ℂ))) • defectiveVec₂

theorem defectiveSol_def (K₁ K₂ : ℂ) : defectiveSol K₁ K₂ = fun t : ℝ ↦
    (K₂ * Complex.exp (-Complex.I * (t : ℂ)) -
        2 * K₁ * (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) • defectiveVec₁ +
      (K₁ * Complex.exp (-Complex.I * (t : ℂ))) • defectiveVec₂ := by
  ext t i; rw [defectiveSol]

@[simp] theorem defectiveSol_apply (K₁ K₂ : ℂ) (t : ℝ) : defectiveSol K₁ K₂ t =
    (K₂ * Complex.exp (-Complex.I * (t : ℂ)) -
        2 * K₁ * (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) • defectiveVec₁ +
      (K₁ * Complex.exp (-Complex.I * (t : ℂ))) • defectiveVec₂ := by
  rw [defectiveSol]

theorem defectiveSol_zero (K₁ K₂ : ℂ) :
    defectiveSol K₁ K₂ 0 = K₂ • defectiveVec₁ + K₁ • defectiveVec₂ := by simp

/-- Equation (12): Coupled ODE equivalence for `μ = 1`. -/
theorem defective_ode_iff {a b : ℝ → ℂ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (ψ₀ : Fin 2 → ℂ) :
    IsSchrodingerSol (modelHamiltonian 1)
        (fun t ↦ a t • defectiveVec₁ + b t • defectiveVec₂) ψ₀ ↔
      a 0 • defectiveVec₁ + b 0 • defectiveVec₂ = ψ₀ ∧
        ∀ t : ℝ, deriv a t = -Complex.I * a t - 2 * b t ∧ deriv b t = -Complex.I * b t := by
  rw [fixedBasis_ode_iff 1 ha hb ψ₀]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  norm_num

private lemma hasDerivAt_exp_neg_I (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  simpa [mul_comm] using (by simpa using ht.const_mul (-Complex.I) :
    HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t).cexp

private lemma hasDerivAt_exp_pos_I (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  simpa [mul_comm] using (by simpa using ht.const_mul Complex.I :
    HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t).cexp

private lemma defective_coeff_hasDerivAt (K₁ K₂ : ℂ) (t : ℝ) :
    let a : ℝ → ℂ := fun s ↦ K₂ * Complex.exp (-Complex.I * (s : ℂ)) -
      2 * K₁ * (s : ℂ) * Complex.exp (-Complex.I * (s : ℂ))
    let b : ℝ → ℂ := fun s ↦ K₁ * Complex.exp (-Complex.I * (s : ℂ))
    HasDerivAt a (-Complex.I * a t - 2 * b t) t ∧ HasDerivAt b (-Complex.I * b t) t := by
  intro a b
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * K₁ * (s : ℂ)) (2 * K₁) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (2 * K₁)
  refine ⟨?_, ?_⟩
  · convert ((hasDerivAt_exp_neg_I t).const_mul K₂).sub
      (hlin.mul (hasDerivAt_exp_neg_I t)) using 1
    simp only [a, b]; ring
  · convert (hasDerivAt_exp_neg_I t).const_mul K₁ using 1
    simp only [b]; ring

/-- Equation (13): `defectiveSol K₁ K₂` solves `i ψ' = H(1) ψ` with `ψ(0) = K₂ u₁ + K₁ u₂`. -/
theorem isSchrodingerSol_defectiveSol (K₁ K₂ : ℂ) :
    IsSchrodingerSol (modelHamiltonian 1) (defectiveSol K₁ K₂)
      (K₂ • defectiveVec₁ + K₁ • defectiveVec₂) := by
  rw [defectiveSol_def]
  exact (defective_ode_iff
    (fun t ↦ (defective_coeff_hasDerivAt K₁ K₂ t).1.differentiableAt)
    (fun t ↦ (defective_coeff_hasDerivAt K₁ K₂ t).2.differentiableAt) _).mpr
    ⟨by simp, fun t ↦ ⟨(defective_coeff_hasDerivAt K₁ K₂ t).1.deriv,
      (defective_coeff_hasDerivAt K₁ K₂ t).2.deriv⟩⟩

private lemma exp_ode_unique {f : ℝ → ℂ} {lam : ℂ}
    (hf : ∀ t, HasDerivAt f (-Complex.I * lam * f t) t) (t : ℝ) :
    f t = Complex.exp (-Complex.I * lam * (t : ℂ)) * f 0 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * lam * (s : ℂ)) * f s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have ht : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * lam * (u : ℂ)))
        (Complex.exp (Complex.I * lam * (s : ℂ)) * (Complex.I * lam)) s := by
      simpa using (by simpa using ht.const_mul (Complex.I * lam) :
        HasDerivAt (fun u : ℝ ↦ Complex.I * lam * (u : ℂ)) (Complex.I * lam) s).cexp
    convert hexp.mul (hf s) using 1; ring
  have h0 : g t = f 0 := by
    simpa [g] using is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
      (fun s ↦ (hg s).deriv) t 0
  calc f t = Complex.exp (-Complex.I * lam * (t : ℂ)) * g t := by
        simp only [g, ← mul_assoc, ← Complex.exp_add]
        have : -Complex.I * lam * (t : ℂ) + Complex.I * lam * (t : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
    _ = Complex.exp (-Complex.I * lam * (t : ℂ)) * f 0 := by rw [h0]

private lemma coupled_defective_ode_unique {a b : ℝ → ℂ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hode : ∀ t : ℝ, deriv a t = -Complex.I * a t - 2 * b t ∧ deriv b t = -Complex.I * b t)
    (t : ℝ) :
    a t = a 0 * Complex.exp (-Complex.I * (t : ℂ)) -
        2 * b 0 * (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) ∧
      b t = b 0 * Complex.exp (-Complex.I * (t : ℂ)) := by
  have hb_eq : ∀ s : ℝ, b s = b 0 * Complex.exp (-Complex.I * (s : ℂ)) := fun s ↦ by
    simpa [mul_comm] using exp_ode_unique (lam := 1) (fun u ↦ by
      simpa [mul_one, (hode u).2] using (hb u).hasDerivAt) s
  let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ)) * a s + 2 * b 0 * (s : ℂ)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 := (hasDerivAt_exp_pos_I s).mul (ha s).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * b 0 * (u : ℂ)) (2 * b 0) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (2 * b 0)
    have hsum := h1.add h2
    rw [(hode s).1, hb_eq s] at hsum
    have hexp : Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (-Complex.I * (s : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (s : ℂ) + -Complex.I * (s : ℂ) = 0 by ring,
        Complex.exp_zero]
    convert hsum using 1; linear_combination 2 * b 0 * hexp
  have hg0 : g t = a 0 := by
    simpa [g] using is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
      (fun s ↦ (hg s).deriv) t 0
  have ha_eq : a t = a 0 * Complex.exp (-Complex.I * (t : ℂ)) -
      2 * b 0 * (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) := by
    have hexp : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (t : ℂ) + Complex.I * (t : ℂ) = 0 by ring,
        Complex.exp_zero]
    rw [← mul_one (a t), ← hexp]
    linear_combination Complex.exp (-Complex.I * (t : ℂ)) * hg0
  exact ⟨ha_eq, hb_eq t⟩

private lemma differentiable_dotProduct_left {v : Fin 2 → ℂ} {ψ : ℝ → Fin 2 → ℂ}
    (hψ : Differentiable ℝ ψ) : Differentiable ℝ (fun t ↦ (star v ⬝ᵥ ψ t) / 2) := by
  simp only [dotProduct, Fin.sum_univ_two]
  exact (((differentiable_pi.mp hψ 0).const_mul _).add
    ((differentiable_pi.mp hψ 1).const_mul _)).div_const 2

theorem eq_defectiveSol_of_isSchrodingerSol {ψ : ℝ → Fin 2 → ℂ} {ψ₀ : Fin 2 → ℂ}
    (hψ : IsSchrodingerSol (modelHamiltonian 1) ψ ψ₀) :
    ψ = defectiveSol ((star defectiveVec₂ ⬝ᵥ ψ₀) / 2) ((star defectiveVec₁ ⬝ᵥ ψ₀) / 2) := by
  let a : ℝ → ℂ := fun t ↦ (star defectiveVec₁ ⬝ᵥ ψ t) / 2
  let b : ℝ → ℂ := fun t ↦ (star defectiveVec₂ ⬝ᵥ ψ t) / 2
  have ha : Differentiable ℝ a := differentiable_dotProduct_left hψ.differentiable
  have hb : Differentiable ℝ b := differentiable_dotProduct_left hψ.differentiable
  have hdecomp : (fun t ↦ a t • defectiveVec₁ + b t • defectiveVec₂) = ψ :=
    funext fun t ↦ (defective_coeff_eq_iff (a t) (b t) (ψ t)).mpr ⟨rfl, rfl⟩
  have hode := ((defective_ode_iff ha hb ψ₀).mp (hdecomp.symm ▸ hψ)).2
  have ha0 : a 0 = (star defectiveVec₁ ⬝ᵥ ψ₀) / 2 := by simp [a, hψ.init]
  have hb0 : b 0 = (star defectiveVec₂ ⬝ᵥ ψ₀) / 2 := by simp [b, hψ.init]
  funext t
  obtain ⟨ha_t, hb_t⟩ := coupled_defective_ode_unique ha hb hode t
  rw [← hdecomp]
  dsimp only
  rw [ha_t, hb_t, ha0, hb0, defectiveSol_apply]

theorem existsUnique_isSchrodingerSol_one (ψ₀ : Fin 2 → ℂ) :
    ∃! ψ : ℝ → Fin 2 → ℂ, IsSchrodingerSol (modelHamiltonian 1) ψ ψ₀ := by
  obtain ⟨⟨K₂, K₁⟩, hK, _⟩ := existsUnique_defective_coeff ψ₀
  refine ⟨defectiveSol K₁ K₂, hK ▸ isSchrodingerSol_defectiveSol K₁ K₂, fun φ hφ ↦ ?_⟩
  obtain ⟨hK2, hK1⟩ := (defective_coeff_eq_iff K₂ K₁ ψ₀).mp hK
  rw [eq_defectiveSol_of_isSchrodingerSol hφ, hK1, hK2]

private lemma norm_exp_neg_I (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem norm_sq_defectiveSol (K₁ K₂ : ℂ) (t : ℝ) :
    ‖WithLp.toLp 2 (defectiveSol K₁ K₂ t)‖ ^ 2 =
      2 * ‖K₂ - 2 * K₁ * (t : ℂ)‖ ^ 2 + 2 * ‖K₁‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  set e := Complex.exp (-Complex.I * (t : ℂ))
  set w := K₂ - 2 * K₁ * (t : ℂ)
  have he : ‖e‖ = 1 := norm_exp_neg_I t
  have h0 : defectiveSol K₁ K₂ t 0 = (w + K₁) * e := by simp [w, e]; ring
  have h1 : defectiveSol K₁ K₂ t 1 = Complex.I * (w - K₁) * e := by simp [w, e]; ring
  have hn0 : ‖defectiveSol K₁ K₂ t 0‖ ^ 2 = Complex.normSq (w + K₁) := by
    rw [h0, norm_mul, he, mul_one, Complex.normSq_eq_norm_sq]
  have hn1 : ‖defectiveSol K₁ K₂ t 1‖ ^ 2 = Complex.normSq (w - K₁) := by
    rw [h1, norm_mul, norm_mul, Complex.norm_I, one_mul, he, mul_one, Complex.normSq_eq_norm_sq]
  rw [hn0, hn1, ← Complex.normSq_eq_norm_sq w, ← Complex.normSq_eq_norm_sq K₁]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem norm_defectiveSol_const_of_zero (K₂ : ℂ) (t : ℝ) :
    ‖WithLp.toLp 2 (defectiveSol 0 K₂ t)‖ = ‖WithLp.toLp 2 (defectiveSol 0 K₂ 0)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_defectiveSol, norm_sq_defectiveSol]
  simp

private lemma norm_defectiveSol_ge_abs {K₁ K₂ : ℂ} {t : ℝ} (ht : ‖K₂‖ ≤ 2 * ‖K₁‖ * |t|) :
    2 * ‖K₁‖ * |t| + -‖K₂‖ ≤ ‖WithLp.toLp 2 (defectiveSol K₁ K₂ t)‖ := by
  have hnonneg : 0 ≤ 2 * ‖K₁‖ * |t| + -‖K₂‖ := by linarith
  have hrev : 2 * ‖K₁‖ * |t| + -‖K₂‖ ≤ ‖K₂ - 2 * K₁ * (t : ℂ)‖ := by
    calc 2 * ‖K₁‖ * |t| + -‖K₂‖
        = ‖2 * K₁ * (t : ℂ)‖ - ‖K₂‖ := by
            simp [Complex.norm_real, Real.norm_eq_abs, mul_assoc, sub_eq_add_neg]
      _ ≤ ‖2 * K₁ * (t : ℂ) - K₂‖ := norm_sub_norm_le _ _
      _ = ‖K₂ - 2 * K₁ * (t : ℂ)‖ := norm_sub_rev _ _
  have hsq : (2 * ‖K₁‖ * |t| + -‖K₂‖) ^ 2 ≤ ‖WithLp.toLp 2 (defectiveSol K₁ K₂ t)‖ ^ 2 := by
    rw [norm_sq_defectiveSol]
    have h1 := pow_le_pow_left₀ hnonneg hrev 2
    nlinarith [sq_nonneg ‖K₂ - 2 * K₁ * (t : ℂ)‖, sq_nonneg ‖K₁‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem tendsto_norm_defectiveSol_atTop {K₁ : ℂ} (hK₁ : K₁ ≠ 0) (K₂ : ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (defectiveSol K₁ K₂ t)‖)
      Filter.atTop Filter.atTop := by
  have hc : 0 < 2 * ‖K₁‖ := mul_pos two_pos (norm_pos_iff.mpr hK₁)
  rw [Filter.tendsto_atTop]
  intro B
  refine Filter.eventually_atTop.mpr ⟨(max B 0 + ‖K₂‖) / (2 * ‖K₁‖), fun t ht ↦ ?_⟩
  have hmul : max B 0 + ‖K₂‖ ≤ 2 * ‖K₁‖ * t := (div_le_iff₀' hc).mp ht
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right
    (by linarith [le_max_right B 0, norm_nonneg K₂]) hc
  have hge := norm_defectiveSol_ge_abs (K₁ := K₁) (K₂ := K₂)
    (by rw [abs_of_nonneg ht0]; linarith [le_max_right B 0])
  rw [abs_of_nonneg ht0] at hge
  linarith [le_max_left B 0]

theorem tendsto_norm_defectiveSol_atBot {K₁ : ℂ} (hK₁ : K₁ ≠ 0) (K₂ : ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (defectiveSol K₁ K₂ t)‖)
      Filter.atBot Filter.atTop := by
  have hc : 0 < 2 * ‖K₁‖ := mul_pos two_pos (norm_pos_iff.mpr hK₁)
  rw [Filter.tendsto_atTop]
  intro B
  refine Filter.eventually_atBot.mpr ⟨-((max B 0 + ‖K₂‖) / (2 * ‖K₁‖)), fun t ht ↦ ?_⟩
  have hmul : max B 0 + ‖K₂‖ ≤ 2 * ‖K₁‖ * (-t) := (div_le_iff₀' hc).mp (le_neg.mp ht)
  have ht0 : t ≤ 0 := neg_nonneg.mp (nonneg_of_mul_nonneg_right
    (by linarith [le_max_right B 0, norm_nonneg K₂]) hc)
  have hge := norm_defectiveSol_ge_abs (K₁ := K₁) (K₂ := K₂)
    (by rw [abs_of_nonpos ht0]; linarith [le_max_right B 0])
  rw [abs_of_nonpos ht0] at hge
  linarith [le_max_left B 0]

/-- Stationary-state norm criterion for `μ = 1`: `‖ψ(t)‖ = ‖ψ(0)‖` for all `t` iff `K₁ = 0`. -/
theorem defectiveSol_norm_const_iff (K₁ K₂ : ℂ) :
    (∀ t : ℝ, ‖WithLp.toLp 2 (defectiveSol K₁ K₂ t)‖ =
        ‖WithLp.toLp 2 (defectiveSol K₁ K₂ 0)‖) ↔ K₁ = 0 := by
  refine ⟨fun h ↦ by_contra fun hK₁ ↦ ?_, fun hK₁ ↦ hK₁ ▸ norm_defectiveSol_const_of_zero K₂⟩
  have ht := tendsto_norm_defectiveSol_atTop hK₁ K₂
  simp_rw [h] at ht
  obtain ⟨_, ht'⟩ := (Filter.tendsto_atTop.mp ht
    (‖WithLp.toLp 2 (defectiveSol K₁ K₂ 0)‖ + 1)).exists
  linarith

/-- Stationary-state eigenvector criterion (Eq (13b)) for `μ = 1`: when `ψ₀ ≠ 0`, `H(1) ψ₀ = E ψ₀`
holds for some `E : ℂ` iff `K₁ = 0` (with `E = 1`). -/
theorem defectiveSol_stationary_eigenvector_iff {K₁ K₂ : ℂ}
    (hψ₀ : K₂ • defectiveVec₁ + K₁ • defectiveVec₂ ≠ 0) :
    (∃ E : ℂ, modelHamiltonian 1 *ᵥ (K₂ • defectiveVec₁ + K₁ • defectiveVec₂) =
        E • (K₂ • defectiveVec₁ + K₁ • defectiveVec₂)) ↔ K₁ = 0 := by
  refine ⟨fun ⟨E, hE⟩ ↦ ?_, fun hK₁ ↦ ⟨1, by
    rw [hK₁, zero_smul, add_zero, Matrix.mulVec_smul, modelHamiltonian_one_mulVec_defectiveVec₁,
      smul_comm]⟩⟩
  have hE1 : E = 1 := eq_one_of_modelHamiltonian_one_mulVec hψ₀ hE
  rw [hE1, one_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    modelHamiltonian_one_mulVec_defectiveVec₁, modelHamiltonian_one_mulVec_defectiveVec₂_basis,
    smul_add, smul_smul, smul_smul, one_smul, mul_one, ← add_assoc, ← add_smul] at hE
  have h0 := (defective_coeff_eq_iff (K₂ + K₁ * (-2 * Complex.I)) K₁
    (K₂ • defectiveVec₁ + K₁ • defectiveVec₂)).mp hE
  have h0' := (defective_coeff_eq_iff K₂ K₁ (K₂ • defectiveVec₁ + K₁ • defectiveVec₂)).mp rfl
  have hmul : (-2 * Complex.I) * K₁ = 0 := by linear_combination h0.1 - h0'.1
  exact (mul_eq_zero.mp hmul).resolve_left (by simp [Complex.I_ne_zero])

/-! ### 6. Analogous Defective Case `μ = -1` -/

/-- Unique eigenvector `v₁ = (1, -i)ᵀ` of `modelHamiltonian (-1)`. -/
def defectiveNegVec₁ : Fin 2 → ℂ := ![1, -Complex.I]

/-- Orthogonal companion vector `v₂ = (1, i)ᵀ` (eigenvector of `(modelHamiltonian (-1))ᴴ`). -/
def defectiveNegVec₂ : Fin 2 → ℂ := ![1, Complex.I]

theorem defectiveNegVec₁_def : defectiveNegVec₁ = ![1, -Complex.I] := by rw [defectiveNegVec₁]
theorem defectiveNegVec₂_def : defectiveNegVec₂ = ![1, Complex.I] := by rw [defectiveNegVec₂]
@[simp] theorem defectiveNegVec₁_zero : defectiveNegVec₁ 0 = 1 := by rw [defectiveNegVec₁]; rfl
@[simp] theorem defectiveNegVec₁_one : defectiveNegVec₁ 1 = -Complex.I := by
  rw [defectiveNegVec₁]; rfl
@[simp] theorem defectiveNegVec₂_zero : defectiveNegVec₂ 0 = 1 := by rw [defectiveNegVec₂]; rfl
@[simp] theorem defectiveNegVec₂_one : defectiveNegVec₂ 1 = Complex.I := by
  rw [defectiveNegVec₂]; rfl

theorem modelHamiltonian_neg_one_mulVec_defectiveNegVec₁ :
    modelHamiltonian (-1) *ᵥ defectiveNegVec₁ = (1 : ℂ) • defectiveNegVec₁ := by
  rw [modelHamiltonian_mulVec_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, defectiveNegVec₁_zero,
    defectiveNegVec₁_one, Pi.smul_apply, smul_eq_mul]
  refine ⟨by push_cast; ring, by push_cast; ring_nf; rw [Complex.I_sq]; ring⟩

theorem modelHamiltonian_neg_one_conjTranspose_mulVec_defectiveNegVec₂ :
    (modelHamiltonian (-1))ᴴ *ᵥ defectiveNegVec₂ = (1 : ℂ) • defectiveNegVec₂ := by
  rw [modelHamiltonian_conjTranspose_mulVec_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, defectiveNegVec₂_zero,
    defectiveNegVec₂_one, Pi.smul_apply, smul_eq_mul]
  refine ⟨by push_cast; ring, by push_cast; ring_nf; rw [Complex.I_sq]; ring⟩

theorem modelHamiltonian_neg_one_mulVec_defectiveNegVec₂ :
    modelHamiltonian (-1) *ᵥ defectiveNegVec₂ = ![1 - 2 * Complex.I, -2 + Complex.I] := by
  rw [modelHamiltonian_mulVec_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, defectiveNegVec₂_zero,
    defectiveNegVec₂_one]
  refine ⟨by push_cast; ring, by push_cast; ring_nf; rw [Complex.I_sq]; ring⟩

theorem modelHamiltonian_neg_one_mulVec_defectiveNegVec₂_basis :
    modelHamiltonian (-1) *ᵥ defectiveNegVec₂ =
      (-2 * Complex.I) • defectiveNegVec₁ + (1 : ℂ) • defectiveNegVec₂ := by
  rw [modelHamiltonian_mulVec_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    defectiveNegVec₁_zero, defectiveNegVec₁_one, defectiveNegVec₂_zero, defectiveNegVec₂_one]
  refine ⟨by push_cast; ring, by push_cast; ring_nf; rw [Complex.I_sq]; ring⟩

theorem eq_one_of_modelHamiltonian_neg_one_mulVec {v : Fin 2 → ℂ} (hv : v ≠ 0) {E : ℂ}
    (hE : modelHamiltonian (-1) *ᵥ v = E • v) : E = 1 := by
  rw [modelHamiltonian_mulVec_eq] at hE
  have h0 : (1 - Complex.I) * v 0 - v 1 = E * v 0 := by
    simpa [sub_eq_add_neg] using congrFun hE 0
  have h1 : -v 0 + (1 + Complex.I) * v 1 = E * v 1 := by
    simpa [sub_eq_add_neg] using congrFun hE 1
  have hv1 : v 1 = (1 - Complex.I - E) * v 0 := by linear_combination -h0
  have hsq : (E - 1) ^ 2 * v 0 = 0 := by
    have h2 : -v 0 + (1 + Complex.I - E) * v 1 = 0 := by linear_combination h1
    rw [hv1] at h2
    have hid : -v 0 + (1 + Complex.I - E) * ((1 - Complex.I - E) * v 0) =
        (E - 1) ^ 2 * v 0 := by
      calc -v 0 + (1 + Complex.I - E) * ((1 - Complex.I - E) * v 0)
          = (-1 + ((E - 1) - Complex.I) * ((E - 1) + Complex.I)) * v 0 := by ring
        _ = (-1 + ((E - 1) ^ 2 - Complex.I ^ 2)) * v 0 := by ring
        _ = (E - 1) ^ 2 * v 0 := by rw [Complex.I_sq]; ring
    rw [hid] at h2
    exact h2
  have hv0 : v 0 ≠ 0 := fun hzero ↦ hv (funext (Fin.forall_fin_two.mpr
    ⟨by simp [hzero], by simp [hv1, hzero]⟩))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hv0))

theorem exists_smul_defectiveNegVec₁_of_mulVec {v : Fin 2 → ℂ} {E : ℂ}
    (hE : modelHamiltonian (-1) *ᵥ v = E • v) : ∃ c : ℂ, v = c • defectiveNegVec₁ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  · have hE1 : E = 1 := eq_one_of_modelHamiltonian_neg_one_mulVec hv hE
    rw [modelHamiltonian_mulVec_eq, hE1] at hE
    have h0 : (1 - Complex.I) * v 0 - v 1 = v 0 := by
      simpa [sub_eq_add_neg] using congrFun hE 0
    have hv1 : v 1 = -Complex.I * v 0 := by linear_combination -h0
    refine ⟨v 0, funext (Fin.forall_fin_two.mpr ⟨by simp, ?_⟩)⟩
    simp [hv1, mul_comm]

theorem not_exists_similarity_diagonal_neg_one :
    ¬ ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      IsUnit U ∧ U⁻¹ * modelHamiltonian (-1) * U = Matrix.diagonal d :=
  not_exists_similarity_diagonal_of_eigenvector_col (modelHamiltonian (-1)) defectiveNegVec₁
    fun _ _ h ↦ exists_smul_defectiveNegVec₁_of_mulVec h

/-- Exact general solution `defectiveNegSol K₁ K₂ t` for `μ = -1`. -/
def defectiveNegSol (K₁ K₂ : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  (K₂ * Complex.exp (-Complex.I * (t : ℂ)) -
      2 * K₁ * (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) • defectiveNegVec₁ +
    (K₁ * Complex.exp (-Complex.I * (t : ℂ))) • defectiveNegVec₂

theorem defectiveNegSol_def (K₁ K₂ : ℂ) : defectiveNegSol K₁ K₂ = fun t : ℝ ↦
    (K₂ * Complex.exp (-Complex.I * (t : ℂ)) -
        2 * K₁ * (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) • defectiveNegVec₁ +
      (K₁ * Complex.exp (-Complex.I * (t : ℂ))) • defectiveNegVec₂ := by
  ext t i; rw [defectiveNegSol]
@[simp] theorem defectiveNegSol_apply (K₁ K₂ : ℂ) (t : ℝ) : defectiveNegSol K₁ K₂ t =
    (K₂ * Complex.exp (-Complex.I * (t : ℂ)) -
        2 * K₁ * (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) • defectiveNegVec₁ +
      (K₁ * Complex.exp (-Complex.I * (t : ℂ))) • defectiveNegVec₂ := by
  rw [defectiveNegSol]
theorem defectiveNegSol_zero (K₁ K₂ : ℂ) :
    defectiveNegSol K₁ K₂ 0 = K₂ • defectiveNegVec₁ + K₁ • defectiveNegVec₂ := by simp

private lemma defectiveNegVec_eq_defectiveVec :
    defectiveNegVec₁ = defectiveVec₂ ∧ defectiveNegVec₂ = defectiveVec₁ := ⟨rfl, rfl⟩

theorem defectiveNeg_ode_iff {a b : ℝ → ℂ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (ψ₀ : Fin 2 → ℂ) :
    IsSchrodingerSol (modelHamiltonian (-1))
        (fun t ↦ a t • defectiveNegVec₁ + b t • defectiveNegVec₂) ψ₀ ↔
      a 0 • defectiveNegVec₁ + b 0 • defectiveNegVec₂ = ψ₀ ∧
        ∀ t : ℝ, deriv a t = -Complex.I * a t - 2 * b t ∧ deriv b t = -Complex.I * b t := by
  have hswap : (fun t ↦ a t • defectiveNegVec₁ + b t • defectiveNegVec₂) =
      (fun t ↦ b t • defectiveVec₁ + a t • defectiveVec₂) := by
    ext t i; rw [defectiveNegVec_eq_defectiveVec.1, defectiveNegVec_eq_defectiveVec.2, add_comm]
  rw [hswap, fixedBasis_ode_iff (-1) hb ha ψ₀]
  have h0 : b 0 • defectiveVec₁ + a 0 • defectiveVec₂ =
      a 0 • defectiveNegVec₁ + b 0 • defectiveNegVec₂ := by
    rw [defectiveNegVec_eq_defectiveVec.1, defectiveNegVec_eq_defectiveVec.2, add_comm]
  rw [h0]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  norm_num
  rw [and_comm]
  refine and_congr ?_ ?_ <;> constructor <;> intro h <;> linear_combination h

theorem isSchrodingerSol_defectiveNegSol (K₁ K₂ : ℂ) :
    IsSchrodingerSol (modelHamiltonian (-1)) (defectiveNegSol K₁ K₂)
      (K₂ • defectiveNegVec₁ + K₁ • defectiveNegVec₂) := by
  rw [defectiveNegSol_def]
  exact (defectiveNeg_ode_iff
    (fun t ↦ (defective_coeff_hasDerivAt K₁ K₂ t).1.differentiableAt)
    (fun t ↦ (defective_coeff_hasDerivAt K₁ K₂ t).2.differentiableAt) _).mpr
    ⟨by simp, fun t ↦ ⟨(defective_coeff_hasDerivAt K₁ K₂ t).1.deriv,
      (defective_coeff_hasDerivAt K₁ K₂ t).2.deriv⟩⟩

theorem existsUnique_isSchrodingerSol_neg_one (ψ₀ : Fin 2 → ℂ) :
    ∃! ψ : ℝ → Fin 2 → ℂ, IsSchrodingerSol (modelHamiltonian (-1)) ψ ψ₀ := by
  obtain ⟨⟨K₁, K₂⟩, hK, _⟩ := existsUnique_defective_coeff ψ₀
  have hK' : K₂ • defectiveNegVec₁ + K₁ • defectiveNegVec₂ = ψ₀ := by
    rw [defectiveNegVec_eq_defectiveVec.1, defectiveNegVec_eq_defectiveVec.2, add_comm]
    exact hK
  refine ⟨defectiveNegSol K₁ K₂, hK' ▸ isSchrodingerSol_defectiveNegSol K₁ K₂, fun φ hφ ↦ ?_⟩
  let a : ℝ → ℂ := fun t ↦ (star defectiveVec₂ ⬝ᵥ φ t) / 2
  let b : ℝ → ℂ := fun t ↦ (star defectiveVec₁ ⬝ᵥ φ t) / 2
  have ha : Differentiable ℝ a := differentiable_dotProduct_left hφ.differentiable
  have hb : Differentiable ℝ b := differentiable_dotProduct_left hφ.differentiable
  have hdecomp : (fun t ↦ a t • defectiveNegVec₁ + b t • defectiveNegVec₂) = φ := by
    funext t
    rw [defectiveNegVec_eq_defectiveVec.1, defectiveNegVec_eq_defectiveVec.2, add_comm]
    exact (defective_coeff_eq_iff (b t) (a t) (φ t)).mpr ⟨rfl, rfl⟩
  have hode := ((defectiveNeg_ode_iff ha hb ψ₀).mp (hdecomp.symm ▸ hφ)).2
  obtain ⟨hK1, hK2⟩ := (defective_coeff_eq_iff K₁ K₂ ψ₀).mp hK
  have ha0 : a 0 = K₂ := by simp [a, hφ.init, hK2]
  have hb0 : b 0 = K₁ := by simp [b, hφ.init, hK1]
  funext t
  obtain ⟨ha_t, hb_t⟩ := coupled_defective_ode_unique ha hb hode t
  rw [← hdecomp]
  dsimp only
  rw [ha_t, hb_t, ha0, hb0, defectiveNegSol_apply]

/-! ### 7. Eigenvector Singularity at `μ = 1` and Global Existence for All `μ : ℝ` -/

/-- The expansion coefficient of `defectiveVec₂` in `{eigenvecPos μ, eigenvecNeg μ}` blows up
in norm as `μ → 1` (`μ ≠ 1`), witnessing the eigenvector singularity at `μ = 1` (line 187). -/
theorem tendsto_norm_eigenvecMatrix_inv_mulVec_defectiveVec₂ :
    Filter.Tendsto (fun μ : ℝ ↦ ‖((eigenvecMatrix μ)⁻¹ *ᵥ defectiveVec₂) 0‖)
      (𝓝[≠] (1 : ℝ)) Filter.atTop := by
  have hev_ne : ∀ᶠ μ : ℝ in 𝓝[≠] (1 : ℝ), μ ≠ 0 ∧ μ ≠ 1 ∧ μ ≠ -1 :=
    Filter.Eventually.and (nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero))
      (Filter.Eventually.and self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num))))
  have hformula : ∀ᶠ μ : ℝ in 𝓝[≠] (1 : ℝ),
      ‖((eigenvecMatrix μ)⁻¹ *ᵥ defectiveVec₂) 0‖ =
        ‖eigenvalueGap μ - Complex.I * ((μ : ℂ) + 1)‖ *
          (2 * |μ| * Real.sqrt |μ ^ 2 - 1|)⁻¹ := by
    refine hev_ne.mono fun μ ⟨hμ0, hμ1, hμm1⟩ ↦ ?_
    have hsq1 : μ ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.mp h).elim hμ1 hμm1
    have hdet : IsUnit (eigenvecMatrix μ).det := Ne.isUnit (eigenvecMatrix_det_ne_zero hμ0 hsq1)
    set p := (eigenvecMatrix μ)⁻¹ *ᵥ defectiveVec₂
    have hp : eigenvecMatrix μ *ᵥ p = defectiveVec₂ := by
      simp only [p, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hp0 : (μ : ℂ) * (p 0 + p 1) = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add] using congrFun hp 0
    have hp1 : (eigenvaluePos μ - 1 + Complex.I) * p 0 +
        (eigenvalueNeg μ - 1 + Complex.I) * p 1 = -Complex.I := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hp 1
    have hgap : eigenvalueGap μ * (2 * (μ : ℂ) * p 0) =
        eigenvalueGap μ - Complex.I * ((μ : ℂ) + 1) := by
      rw [eigenvaluePos_def, eigenvalueNeg_def] at hp1
      linear_combination (μ : ℂ) * hp1 + (eigenvalueGap μ - Complex.I) * hp0
    have hnorm_gap : ‖eigenvalueGap μ‖ = Real.sqrt |μ ^ 2 - 1| := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, eigenvalueGap_sq, Complex.norm_real,
        Real.norm_eq_abs]
    have hden_eq : ‖eigenvalueGap μ * (2 * (μ : ℂ))‖ = 2 * |μ| * Real.sqrt |μ ^ 2 - 1| := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, hnorm_gap]
      ring
    have hden_ne : 2 * |μ| * Real.sqrt |μ ^ 2 - 1| ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hμ0))
        (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (sub_ne_zero.mpr hsq1)))
    have hmul : 2 * |μ| * Real.sqrt |μ ^ 2 - 1| * ‖p 0‖ =
        ‖eigenvalueGap μ - Complex.I * ((μ : ℂ) + 1)‖ := by
      rw [← hden_eq, ← norm_mul, mul_assoc, hgap]
    rw [← hmul, mul_comm _ ‖p 0‖, mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
  refine Filter.Tendsto.congr' (hformula.mono fun _ h ↦ h.symm) ?_
  have hnum : Filter.Tendsto (fun μ : ℝ ↦ ‖eigenvalueGap μ - Complex.I * ((μ : ℂ) + 1)‖)
      (𝓝[≠] (1 : ℝ)) (𝓝 2) := by
    have ht : Filter.Tendsto (fun μ : ℝ ↦ eigenvalueGap μ - Complex.I * ((μ : ℂ) + 1))
        (𝓝[≠] (1 : ℝ)) (𝓝 (0 - Complex.I * ((1 : ℂ) + 1))) :=
      (tendsto_eigenvalueGap_one.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
          tendsto_const_nhds))
    have hnorm : ‖(0 : ℂ) - Complex.I * ((1 : ℂ) + 1)‖ = 2 := by
      rw [show (0 : ℂ) - Complex.I * ((1 : ℂ) + 1) = ((-2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; norm_num
    exact hnorm ▸ ht.norm
  have hden_pos : ∀ᶠ μ : ℝ in 𝓝[≠] (1 : ℝ), 0 < 2 * |μ| * Real.sqrt |μ ^ 2 - 1| :=
    hev_ne.mono fun μ ⟨hμ0, hμ1, hμm1⟩ ↦ mul_pos (mul_pos two_pos (abs_pos.mpr hμ0))
      (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ (sq_eq_one_iff.mp h).elim hμ1 hμm1)))
  have hden_zero : Filter.Tendsto (fun μ : ℝ ↦ 2 * |μ| * Real.sqrt |μ ^ 2 - 1|)
      (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun μ : ℝ ↦ 2 * |μ| * Real.sqrt |μ ^ 2 - 1|) := by fun_prop
    simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hnum.pos_mul_atTop two_pos
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hden_zero, hden_pos⟩))

/-- Exact diagonal solution for `μ = 0`: `H(0) = diag(1 - i, 1 + i)`. -/
def zeroCouplingSol (ψ₀ : Fin 2 → ℂ) (t : ℝ) : Fin 2 → ℂ :=
  ![ψ₀ 0 * Complex.exp (-Complex.I * (1 - Complex.I) * (t : ℂ)),
    ψ₀ 1 * Complex.exp (-Complex.I * (1 + Complex.I) * (t : ℂ))]

theorem zeroCouplingSol_def (ψ₀ : Fin 2 → ℂ) : zeroCouplingSol ψ₀ = fun t : ℝ ↦
    ![ψ₀ 0 * Complex.exp (-Complex.I * (1 - Complex.I) * (t : ℂ)),
      ψ₀ 1 * Complex.exp (-Complex.I * (1 + Complex.I) * (t : ℂ))] := by
  ext t i; rw [zeroCouplingSol]
@[simp] theorem zeroCouplingSol_apply (ψ₀ : Fin 2 → ℂ) (t : ℝ) : zeroCouplingSol ψ₀ t =
    ![ψ₀ 0 * Complex.exp (-Complex.I * (1 - Complex.I) * (t : ℂ)),
      ψ₀ 1 * Complex.exp (-Complex.I * (1 + Complex.I) * (t : ℂ))] := by
  rw [zeroCouplingSol]
theorem zeroCouplingSol_zero (ψ₀ : Fin 2 → ℂ) : zeroCouplingSol ψ₀ 0 = ψ₀ := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_exp_neg_I_mul_const (lam : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * lam * (s : ℂ)))
      (Complex.exp (-Complex.I * lam * (t : ℂ)) * (-Complex.I * lam)) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  exact (by simpa using ht.const_mul (-Complex.I * lam) :
    HasDerivAt (fun s : ℝ ↦ -Complex.I * lam * (s : ℂ)) (-Complex.I * lam) t).cexp

theorem isSchrodingerSol_zeroCouplingSol (ψ₀ : Fin 2 → ℂ) :
    IsSchrodingerSol (modelHamiltonian 0) (zeroCouplingSol ψ₀) ψ₀ := by
  rw [isSchrodingerSol_iff]
  refine ⟨zeroCouplingSol_zero ψ₀, fun t ↦ ?_⟩
  have h0 : HasDerivAt (fun s : ℝ ↦ zeroCouplingSol ψ₀ s 0)
      (ψ₀ 0 * (Complex.exp (-Complex.I * (1 - Complex.I) * (t : ℂ)) *
        (-Complex.I * (1 - Complex.I)))) t := by
    simpa only [zeroCouplingSol_apply, Matrix.cons_val_zero] using
      (hasDerivAt_exp_neg_I_mul_const (1 - Complex.I) t).const_mul (ψ₀ 0)
  have h1 : HasDerivAt (fun s : ℝ ↦ zeroCouplingSol ψ₀ s 1)
      (ψ₀ 1 * (Complex.exp (-Complex.I * (1 + Complex.I) * (t : ℂ)) *
        (-Complex.I * (1 + Complex.I)))) t := by
    simpa only [zeroCouplingSol_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using
      (hasDerivAt_exp_neg_I_mul_const (1 + Complex.I) t).const_mul (ψ₀ 1)
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · convert h0 using 1
    rw [modelHamiltonian_mulVec_eq]; simp; ring
  · convert h1 using 1
    rw [modelHamiltonian_mulVec_eq]; simp; ring

theorem existsUnique_isSchrodingerSol_zero (ψ₀ : Fin 2 → ℂ) :
    ∃! ψ : ℝ → Fin 2 → ℂ, IsSchrodingerSol (modelHamiltonian 0) ψ ψ₀ := by
  refine ⟨zeroCouplingSol ψ₀, isSchrodingerSol_zeroCouplingSol ψ₀, fun φ hφ ↦ ?_⟩
  have hode0 : ∀ s : ℝ, HasDerivAt (fun u ↦ φ u 0)
      (-Complex.I * (1 - Complex.I) * φ s 0) s := fun s ↦ by
    convert hasDerivAt_pi.mp (hφ.hasDerivAt s) 0 using 1
    rw [modelHamiltonian_mulVec_eq]; simp; ring
  have hode1 : ∀ s : ℝ, HasDerivAt (fun u ↦ φ u 1)
      (-Complex.I * (1 + Complex.I) * φ s 1) s := fun s ↦ by
    convert hasDerivAt_pi.mp (hφ.hasDerivAt s) 1 using 1
    rw [modelHamiltonian_mulVec_eq]; simp; ring
  funext t i; fin_cases i
  · have heq := exp_ode_unique hode0 t
    have hinit : φ 0 0 = ψ₀ 0 := congrFun hφ.init 0
    simp [zeroCouplingSol_apply, heq, hinit, mul_comm]
  · have heq := exp_ode_unique hode1 t
    have hinit : φ 0 1 = ψ₀ 1 := congrFun hφ.init 1
    simp [zeroCouplingSol_apply, heq, hinit, mul_comm]

/-- Global existence and uniqueness of solutions to `i ψ'(t) = H(μ) ψ(t), ψ(0) = ψ₀`
for ALL `μ : ℝ` (covering `μ = 0`, `μ = ±1`, and `μ ≠ 0, μ^2 ≠ 1`). -/
theorem existsUnique_isSchrodingerSol_all (μ : ℝ) (ψ₀ : Fin 2 → ℂ) :
    ∃! ψ : ℝ → Fin 2 → ℂ, IsSchrodingerSol (modelHamiltonian μ) ψ ψ₀ := by
  by_cases h0 : μ = 0
  · subst h0; exact existsUnique_isSchrodingerSol_zero ψ₀
  · by_cases h1 : μ ^ 2 = 1
    · rcases sq_eq_one_iff.mp h1 with rfl | rfl
      · exact existsUnique_isSchrodingerSol_one ψ₀
      · exact existsUnique_isSchrodingerSol_neg_one ψ₀
    · exact existsUnique_isSchrodingerSol h0 h1 ψ₀

/-- Non-vacuity witness demonstrating joint satisfiability of the metric-amended observable,
defective `μ = ±1` solutions, and zero-coupling solution. -/
theorem defectiveModel_nonvacuous :
    let Ω := dysonMap (1 / 2) 2 1
    let Θ := InnerProductSpace.dysonMetric Ω
    let hΘ := InnerProductSpace.isStrictlyPositive_dysonMetric Ω
    IsSelfAdjoint (InnerProductSpace.MetricAmended.conjIota Θ hΘ (diagCLM 2 (-3))) ∧
      IsSchrodingerSol (modelHamiltonian 1) (defectiveSol 1 0) defectiveVec₂ ∧
      IsSchrodingerSol (modelHamiltonian (-1)) (defectiveNegSol 1 0) defectiveNegVec₂ ∧
      IsSchrodingerSol (modelHamiltonian 0) (zeroCouplingSol defectiveVec₁) defectiveVec₁ := by
  refine ⟨?_, ?_, ?_, isSchrodingerSol_zeroCouplingSol defectiveVec₁⟩
  · simpa using isSelfAdjoint_conjIota_dysonMetric_diagCLM (1 / 2) 2 1 2 (-3)
  · simpa using isSchrodingerSol_defectiveSol 1 0
  · simpa using isSchrodingerSol_defectiveNegSol 1 0

/-- Non-vacuity witness for `biorthogonal_limit`, `biorthogonal_limit_real`,
`biorthogonal_limit_inner`, and `biorthogonal_limit_complex` at `modelHamiltonian 1`
with nonzero coalescing eigenvectors `defectiveVec₁` and `defectiveVec₂`. -/
theorem biorthogonal_limit_nonvacuous :
    let Hℝ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun ε ↦ modelHamiltonian (Real.sqrt (1 + ε ^ 2 / 4))
    let v₁ℝ : ℝ → Fin 2 → ℂ := fun ε ↦ ![(Real.sqrt (1 + ε ^ 2 / 4) : ℂ), -(ε / 2 : ℂ) + Complex.I]
    let v₂ℝ : ℝ → Fin 2 → ℂ := fun ε ↦ ![(Real.sqrt (1 + ε ^ 2 / 4) : ℂ), (ε / 2 : ℂ) - Complex.I]
    let Hℂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ε ↦
      modelHamiltonian 1 + (star ε / 2) • Matrix.of ![![1, Complex.I], ![-Complex.I, 1]]
    let v₂ℂ : ℂ → Fin 2 → ℂ := fun ε ↦ (1 + ε) • defectiveVec₂
    defectiveVec₁ ≠ 0 ∧ defectiveVec₂ ≠ 0 ∧ Hℝ 0 = modelHamiltonian 1 ∧
      Hℂ 0 = modelHamiltonian 1 ∧
      (∀ ε : ℝ, Hℝ ε *ᵥ v₁ℝ ε = (1 - (ε : ℂ) / 2) • v₁ℝ ε) ∧
      (∀ ε : ℝ, (Hℝ ε)ᴴ *ᵥ v₂ℝ ε = ((1 - (ε : ℂ) / 2) + (ε : ℂ)) • v₂ℝ ε) ∧
      Filter.Tendsto v₁ℝ (𝓝[≠] (0 : ℝ)) (𝓝 defectiveVec₁) ∧
      Filter.Tendsto v₂ℝ (𝓝[≠] (0 : ℝ)) (𝓝 defectiveVec₂) ∧
      (∀ ε : ℂ, Hℂ ε *ᵥ defectiveVec₁ = (1 : ℂ) • defectiveVec₁) ∧
      (∀ ε : ℂ, (Hℂ ε)ᴴ *ᵥ v₂ℂ ε = (1 + ε) • v₂ℂ ε) ∧
      Filter.Tendsto v₂ℂ (𝓝[≠] (0 : ℂ)) (𝓝 defectiveVec₂) := by
  intro Hℝ v₁ℝ v₂ℝ Hℂ v₂ℂ
  have hsq : ∀ ε : ℝ, (Real.sqrt (1 + ε ^ 2 / 4) : ℂ) ^ 2 = 1 + (ε : ℂ) ^ 2 / 4 := fun ε ↦ by
    exact_mod_cast Real.sq_sqrt (by positivity)
  have hc₁ : Continuous v₁ℝ := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  have hc₂ : Continuous v₂ℝ := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  have hcℂ : Continuous v₂ℂ := (continuous_const.add continuous_id).smul continuous_const
  refine ⟨fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0),
    fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0), by simp [Hℝ],
    by simp only [Hℂ, star_zero, zero_div, zero_smul, add_zero],
    fun ε ↦ ?_, fun ε ↦ ?_, ?_, ?_, fun ε ↦ ?_, fun ε ↦ ?_, ?_⟩
  · rw [modelHamiltonian_mulVec_eq, funext_iff, Fin.forall_fin_two]
    exact ⟨by simp [v₁ℝ]; ring, by simp [v₁ℝ]; linear_combination hsq ε + Complex.I_sq⟩
  · rw [modelHamiltonian_conjTranspose_mulVec_eq, funext_iff, Fin.forall_fin_two]
    exact ⟨by simp [v₂ℝ]; ring, by simp [v₂ℝ]; linear_combination hsq ε + Complex.I_sq⟩
  · simpa [v₁ℝ, defectiveVec₁] using (hc₁.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  · simpa [v₂ℝ, defectiveVec₂] using (hc₂.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  · rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp [Hℂ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination ((starRingEnd ℂ) ε / 2) * Complex.I_sq
    · linear_combination Complex.I_sq
  · rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;>
      simp [Hℂ, v₂ℂ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Complex.conj_I, map_ofNat]
    · linear_combination -(1 + ε) * (ε / 2) * Complex.I_sq
    · linear_combination (1 + ε) * Complex.I_sq
  · simpa [v₂ℂ] using (hcℂ.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds

end

end Papers.arxiv_2412_07457
