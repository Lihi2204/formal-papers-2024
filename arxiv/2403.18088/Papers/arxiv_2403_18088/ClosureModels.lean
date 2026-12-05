module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18088.ContinuousNavierStokes
public import Papers.arxiv_2403_18088.StaggeredGrid
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgrid-Scale Eddy-Viscosity Closure Models and Discrete Differential Polynomial Filters

This module formalizes the zero-closure baseline, discrete differential polynomial filters, and
continuous and discrete staggered-grid Smagorinsky eddy-viscosity closures under standard Lean
axioms from Syver Døving Agdestein and Benjamin Sanderse, *Discretize first, filter next: learning
divergence-consistent closure models for large-eddy simulation* (`arXiv:2403.18088v2`).

## Main declarations

- **No-closure baseline and discrete differential polynomial filters**:
  `noClosure`, `divOp_noClosure`, `velInner_noClosure`, `diffPolyFilter`,
  `velInner_diffPolyFilter_symm`, `diffOp_const`, `diffPolyFilter_const`.
- **Continuous Smagorinsky eddy-viscosity closure**:
  `contStrainTensor`, `contStrainTensor_transpose`, `trace_contStrainTensor`,
  `trace_contStrainTensor_mul_self`, `contStrainTensor_linear`, `contStrainTensor_of_skewSymm`,
  `contSmagorinskyViscosity`, `contSmagorinskyViscosity_nonneg`,
  `contSmagorinskyViscosity_of_skewSymm`, `contSmagorinskyClosure`,
  `contSmagorinskyClosure_of_skewSymm`.
- **Discrete staggered-grid Smagorinsky closure**:
  `discDiagStrain`, `discShearStrain`, `discCornerShearAvg`, `discCornerShearAvg_of_pair_eq`,
  `discCornerShearAvg_symm_shear`, `discCornerShearAvg_three_shared`,
  `discCenterEddyViscosity`, `discCornerEddyViscosity`, `discSmagorinskyClosure`,
  `discSmagorinskyClosure_zero_param`, `discSmagorinskyClosure_const`,
  `velInner_discSmagorinskyClosure_eq`, `velInner_discSmagorinskyClosure_nonpos`,
  `exists_divOp_discSmagorinskyClosure_ne_zero_uniform`,
  `exists_divOp_discSmagorinskyClosure_ne_zero`,
  `discCornerShearAvg_unitUniformGrid3D_centered`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Section 3.4.1: `diffPolyFilter`, `velInner_diffPolyFilter_symm`, `diffPolyFilter_const`.
  - Section 4.4.1 (`\label{sec:eddyviscosity}`, `\label{eq:smagorinsky_closure}`) and
    Section 5.2: `noClosure`, `contStrainTensor`, `contSmagorinskyViscosity`,
    `contSmagorinskyClosure`, `discSmagorinskyClosure`, `velInner_discSmagorinskyClosure_nonpos`.
  - Appendix B.5 (`\label{tab:smagcoeffs}`):
    `discSmagorinskyClosure_zero_param`, `exists_divOp_discSmagorinskyClosure_ne_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_18088

open scoped BigOperators Matrix

private abbrev euclidProj {d : ℕ} (α : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) α

/-! ### No-closure baseline and discrete differential polynomial filters -/

section BaselineAndPolyFilter
variable {d : ℕ}

/-- Zero baseline closure model $m_0(\bar{u}, \theta) = 0$. -/
def noClosure (G : StaggeredGrid d) (_u : G.VelocityField) (_θ : PUnit) : G.VelocityField := 0
lemma noClosure_def (G : StaggeredGrid d) (u : G.VelocityField) (θ : PUnit) :
    noClosure G u θ = 0 := rfl
@[simp, grind =] lemma noClosure_apply (G : StaggeredGrid d) (u : G.VelocityField) (θ : PUnit)
    (α : Fin d) (I : G.CellIdx) : noClosure G u θ α I = 0 := rfl
/-- The no-closure baseline is identically divergence-free. -/
theorem divOp_noClosure (G : StaggeredGrid d) (u : G.VelocityField) (θ : PUnit) :
    G.divOp (noClosure G u θ) = 0 := by rw [noClosure_def, map_zero]
/-- The no-closure baseline injects zero power in `G.velInner`. -/
theorem velInner_noClosure (G : StaggeredGrid d) (u : G.VelocityField) (θ : PUnit) :
    G.velInner u (noClosure G u θ) = 0 := by rw [noClosure_def, G.velInner_zero_right]

/-- Trias–Verstappen discrete differential polynomial filter
$\Phi = I + \sum_{i = 1}^m \gamma_i D_2(\nu)^i$ built from powers of `G.diffOp ν`. -/
def diffPolyFilter (G : StaggeredGrid d) (ν : ℝ) (m : ℕ) (γ : Fin m → ℝ) :
    G.VelocityField →ₗ[ℝ] G.VelocityField :=
  LinearMap.id + ∑ i : Fin m, γ i • (G.diffOp ν) ^ (i.1 + 1)
lemma diffPolyFilter_def (G : StaggeredGrid d) (ν : ℝ) (m : ℕ) (γ : Fin m → ℝ) :
    diffPolyFilter G ν m γ = LinearMap.id + ∑ i : Fin m, γ i • (G.diffOp ν) ^ (i.1 + 1) := rfl
lemma diffPolyFilter_eval (G : StaggeredGrid d) (ν : ℝ) (m : ℕ) (γ : Fin m → ℝ)
    (u : G.VelocityField) :
    diffPolyFilter G ν m γ u = u + ∑ i : Fin m, γ i • ((G.diffOp ν) ^ (i.1 + 1)) u := by
  rw [diffPolyFilter_def]; simp [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
@[simp, grind =] lemma diffPolyFilter_apply (G : StaggeredGrid d) (ν : ℝ) (m : ℕ) (γ : Fin m → ℝ)
    (u : G.VelocityField) (α : Fin d) (I : G.CellIdx) :
    diffPolyFilter G ν m γ u α I =
      u α I + ∑ i : Fin m, γ i * (((G.diffOp ν) ^ (i.1 + 1)) u α I) := by
  rw [diffPolyFilter_eval]; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
/-- A degree-zero discrete polynomial diffusion filter is the identity operator. -/
@[simp] theorem diffPolyFilter_zero_deg (G : StaggeredGrid d) (ν : ℝ) (γ : Fin 0 → ℝ) :
    diffPolyFilter G ν 0 γ = LinearMap.id := by rw [diffPolyFilter_def]; simp
/-- A discrete polynomial diffusion filter with zero coefficients is the identity operator. -/
@[simp] theorem diffPolyFilter_zero_coeff (G : StaggeredGrid d) (ν : ℝ) (m : ℕ) :
    diffPolyFilter G ν m 0 = LinearMap.id := by rw [diffPolyFilter_def]; simp

private lemma velInner_smul_right (G : StaggeredGrid d) (c : ℝ) (u v : G.VelocityField) :
    G.velInner u (c • v) = c * G.velInner u v := by
  simp only [G.velInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma velInner_smul_left (G : StaggeredGrid d) (c : ℝ) (u v : G.VelocityField) :
    G.velInner (c • u) v = c * G.velInner u v := by
  rw [G.velInner_comm, velInner_smul_right, G.velInner_comm]
private lemma velInner_sum_right {ι : Type*} (s : Finset ι) (G : StaggeredGrid d)
    (u : G.VelocityField) (f : ι → G.VelocityField) :
    G.velInner u (∑ i ∈ s, f i) = ∑ i ∈ s, G.velInner u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [G.velInner_zero_right]
  | @insert i s hi ih => rw [Finset.sum_insert hi, G.velInner_add_right, ih, Finset.sum_insert hi]
private lemma velInner_sum_left {ι : Type*} (s : Finset ι) (G : StaggeredGrid d)
    (f : ι → G.VelocityField) (v : G.VelocityField) :
    G.velInner (∑ i ∈ s, f i) v = ∑ i ∈ s, G.velInner (f i) v := by
  rw [G.velInner_comm, velInner_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ G.velInner_comm v (f i)
private lemma velInner_diffOp_pow_symm (G : StaggeredGrid d) (ν : ℝ) (k : ℕ)
    (u v : G.VelocityField) :
    G.velInner u (((G.diffOp ν) ^ k) v) = G.velInner (((G.diffOp ν) ^ k) u) v := by
  induction k generalizing u v with
  | zero => simp
  | succ k ih =>
      calc G.velInner u (((G.diffOp ν) ^ (k + 1)) v)
          = G.velInner u (G.diffOp ν (((G.diffOp ν) ^ k) v)) := by rw [pow_succ', mul_apply_eq_comp]
        _ = G.velInner (G.diffOp ν u) (((G.diffOp ν) ^ k) v) := G.velInner_diffOp_symm ν _ _
        _ = G.velInner (((G.diffOp ν) ^ k) (G.diffOp ν u)) v := ih _ _
        _ = G.velInner (((G.diffOp ν) ^ (k + 1)) u) v := by rw [pow_succ, mul_apply_eq_comp]

/-- The discrete differential polynomial filter `diffPolyFilter G ν m γ` is symmetric with
respect to `G.velInner`. -/
theorem velInner_diffPolyFilter_symm (G : StaggeredGrid d) (ν : ℝ) (m : ℕ) (γ : Fin m → ℝ)
    (u v : G.VelocityField) :
    G.velInner u (diffPolyFilter G ν m γ v) = G.velInner (diffPolyFilter G ν m γ u) v := by
  rw [diffPolyFilter_eval, diffPolyFilter_eval, G.velInner_add_right, G.velInner_add_left,
    velInner_sum_right, velInner_sum_left]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [velInner_smul_right, velInner_smul_left, velInner_diffOp_pow_symm]

private lemma diffAxis_const (G : StaggeredGrid d) (β α : Fin d) (c : Fin d → ℝ)
    (I : G.CellIdx) : G.diffAxis β α (fun γ _ ↦ c γ) I = 0 := by
  change (if β = α then
    ((c α - c α) / G.cellWidth α (I α + 1) - (c α - c α) / G.cellWidth α (I α)) /
      G.dualWidth α (I α)
  else
    ((c α - c α) / G.dualWidth β (I β) - (c α - c α) / G.dualWidth β (I β - 1)) /
      G.cellWidth β (I β)) = 0
  split_ifs <;> simp

/-- Every spatially uniform velocity field lies in the kernel of `G.diffOp ν`. -/
theorem diffOp_const (G : StaggeredGrid d) (ν : ℝ) (c : Fin d → ℝ) :
    G.diffOp ν (fun α _ ↦ c α) = 0 := by
  ext α I; rw [G.diffOp_apply]; simp [diffAxis_const]

/-- The discrete differential polynomial filter preserves spatially uniform velocity fields. -/
theorem diffPolyFilter_const (G : StaggeredGrid d) (ν : ℝ) (m : ℕ) (γ : Fin m → ℝ)
    (c : Fin d → ℝ) : diffPolyFilter G ν m γ (fun α _ ↦ c α) = fun α _ ↦ c α := by
  rw [diffPolyFilter_eval]
  have hpow : ∀ k : ℕ, ((G.diffOp ν) ^ (k + 1)) (fun α _ ↦ c α) = 0 := fun k ↦ by
    rw [pow_succ, mul_apply_eq_comp, diffOp_const, map_zero]
  simp [hpow]

end BaselineAndPolyFilter

/-! ### Continuous Smagorinsky eddy-viscosity closure -/

section ContinuousSmagorinsky
variable {d : ℕ}

/-- Continuous resolved strain-rate tensor
$\bar{S}(x) = \frac{1}{2}(\nabla \bar{u}(x) + \nabla \bar{u}(x)^\mathsf{T})$. -/
def contStrainTensor (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦
    (spatialPartial β (fun y ↦ u y α) x + spatialPartial α (fun y ↦ u y β) x) / 2

lemma contStrainTensor_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : contStrainTensor u x = Matrix.of fun α β ↦
      (spatialPartial β (fun y ↦ u y α) x + spatialPartial α (fun y ↦ u y β) x) / 2 := rfl

@[simp, grind =] lemma contStrainTensor_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (α β : Fin d) : contStrainTensor u x α β =
      (spatialPartial β (fun y ↦ u y α) x + spatialPartial α (fun y ↦ u y β) x) / 2 := rfl

/-- The continuous strain-rate tensor is symmetric: $\bar{S}(x)^\mathsf{T} = \bar{S}(x)$. -/
theorem contStrainTensor_transpose (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (contStrainTensor u x)ᵀ = contStrainTensor u x := by
  ext α β; simp only [Matrix.transpose_apply, contStrainTensor_apply]; ring

/-- The trace of the continuous strain-rate tensor equals `contDiv u x`. -/
theorem trace_contStrainTensor (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix.trace (contStrainTensor u x) = contDiv u x := by
  rw [Matrix.trace, contDiv_def]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Matrix.diag_apply, contStrainTensor_apply]; ring

/-- The trace $\mathrm{tr}(\bar{S}(x) \bar{S}(x))$ equals $\sum_{\alpha,\beta}
\bar{S}_{\alpha\beta}(x)^2$. -/
theorem trace_contStrainTensor_mul_self (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (contStrainTensor u x * contStrainTensor u x) =
      ∑ α : Fin d, ∑ β : Fin d, (contStrainTensor u x α β) ^ 2 := by
  rw [Matrix.trace]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hsym : contStrainTensor u x β α = contStrainTensor u x α β := by
    have ht := congrFun (congrFun (contStrainTensor_transpose u x) β) α
    simpa [Matrix.transpose_apply] using ht.symm
  rw [hsym, sq]

/-- For every velocity field $u$ and point $x$, $\mathrm{tr}(\bar{S}(x) \bar{S}(x)) \ge 0$. -/
theorem trace_contStrainTensor_mul_self_nonneg
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ Matrix.trace (contStrainTensor u x * contStrainTensor u x) := by
  rw [trace_contStrainTensor_mul_self]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The continuous strain-rate tensor vanishes on every spatially constant velocity field. -/
@[simp] theorem contStrainTensor_const (v : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : contStrainTensor (fun _ ↦ v) x = 0 := by ext α β; simp

/-- The continuous strain-rate tensor vanishes on the zero velocity field. -/
@[simp, grind =] theorem contStrainTensor_zero (x : EuclideanSpace ℝ (Fin d)) :
    contStrainTensor (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 :=
  contStrainTensor_const 0 x

private lemma spatialPartial_linear_coord (A : Matrix (Fin d) (Fin d) ℝ) (α β : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial β (fun y ↦ (WithLp.toLp 2 (A *ᵥ y.ofLp)) α) x = A α β := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (WithLp.toLp 2 (A *ᵥ y.ofLp)) α) =
      fun y ↦ ∑ γ : Fin d, A α γ * y γ := by ext y; rfl
  rw [hfun]
  have hdiff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ γ : Fin d, A α γ * y γ) x :=
    DifferentiableAt.fun_sum fun γ _ ↦
      (differentiableAt_const _).mul (euclidProj γ).differentiableAt
  rw [spatialPartial_eq_deriv β hdiff]
  have hline : (fun s : ℝ ↦ ∑ γ : Fin d, A α γ * (x + s • EuclideanSpace.single β (1 : ℝ)) γ) =
      fun s : ℝ ↦ (∑ γ : Fin d, A α γ * x γ) + s * A α β := by
    ext s
    have hterm : ∀ γ : Fin d,
        A α γ * (x + s • EuclideanSpace.single β (1 : ℝ)) γ =
          A α γ * x γ + (if γ = β then s * A α β else 0) := fun γ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs with hγβ
      · subst hγβ; ring
      · ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hline]
  have hd : HasDerivAt (fun s : ℝ ↦ (∑ γ : Fin d, A α γ * x γ) + s * A α β) (A α β) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A α β)).const_add (∑ γ : Fin d, A α γ * x γ)
  exact hd.deriv

/-- On a linear velocity field $u(y) = A y$, `contStrainTensor` equals $\frac{1}{2}(A +
A^\mathsf{T})$. -/
theorem contStrainTensor_linear (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    contStrainTensor (fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp)) x = (1 / 2 : ℝ) • (A + Aᵀ) := by
  ext α β
  simp only [contStrainTensor_apply, spatialPartial_linear_coord, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- Rigid-rotation invariance: `contStrainTensor` vanishes on skew-symmetric linear velocity
fields $u(y) = A y$ ($A^\mathsf{T} = -A$). -/
theorem contStrainTensor_of_skewSymm {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A)
    (x : EuclideanSpace ℝ (Fin d)) :
    contStrainTensor (fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp)) x = 0 := by
  rw [contStrainTensor_linear, hA, add_neg_cancel, smul_zero]

/-- Continuous Smagorinsky eddy viscosity
$\nu_t(x) = \theta^2 \bar{\Delta}^2 \sqrt{2 \mathrm{tr}(\bar{S}(x) \bar{S}(x))}$. -/
def contSmagorinskyViscosity (Δ θ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  θ ^ 2 * Δ ^ 2 * Real.sqrt (2 * Matrix.trace (contStrainTensor u x * contStrainTensor u x))
lemma contSmagorinskyViscosity_def (Δ θ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    contSmagorinskyViscosity Δ θ u x =
      θ ^ 2 * Δ ^ 2 * Real.sqrt (2 * Matrix.trace (contStrainTensor u x * contStrainTensor u x)) :=
  rfl
/-- The continuous Smagorinsky eddy viscosity is everywhere non-negative. -/
theorem contSmagorinskyViscosity_nonneg (Δ θ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ contSmagorinskyViscosity Δ θ u x := by rw [contSmagorinskyViscosity_def]; positivity
/-- The continuous Smagorinsky eddy viscosity vanishes when $\theta = 0$. -/
@[simp] theorem contSmagorinskyViscosity_zero_param (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    contSmagorinskyViscosity Δ 0 u x = 0 := by rw [contSmagorinskyViscosity_def]; simp
/-- The continuous Smagorinsky eddy viscosity vanishes on spatially constant velocity fields. -/
@[simp] theorem contSmagorinskyViscosity_const (Δ θ : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contSmagorinskyViscosity Δ θ (fun _ ↦ v) x = 0 := by rw [contSmagorinskyViscosity_def]; simp
/-- Rigid-rotation invariance: `contSmagorinskyViscosity` vanishes on skew-symmetric linear
velocity fields $u(y) = A y$ ($A^\mathsf{T} = -A$). -/
theorem contSmagorinskyViscosity_of_skewSymm (Δ θ : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = -A) (x : EuclideanSpace ℝ (Fin d)) :
    contSmagorinskyViscosity Δ θ (fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp)) x = 0 := by
  rw [contSmagorinskyViscosity_def, contStrainTensor_of_skewSymm hA]; simp

/-- Continuous Smagorinsky eddy-viscosity closure
$m(\bar{u}, \theta) = \nabla \cdot (2 \nu_t \bar{S})$ on $\mathbb{R}^d$. -/
def contSmagorinskyClosure (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦
    ∑ β : Fin d, spatialPartial β (fun y ↦ 2 * contSmagorinskyViscosity Δ θ u y *
      contStrainTensor u y α β) x)
lemma contSmagorinskyClosure_def (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    contSmagorinskyClosure Δ u θ x = WithLp.toLp 2 (fun α ↦
      ∑ β : Fin d, spatialPartial β (fun y ↦ 2 * contSmagorinskyViscosity Δ θ u y *
        contStrainTensor u y α β) x) := rfl
@[simp, grind =] lemma contSmagorinskyClosure_apply (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    contSmagorinskyClosure Δ u θ x α =
      ∑ β : Fin d, spatialPartial β (fun y ↦ 2 * contSmagorinskyViscosity Δ θ u y *
        contStrainTensor u y α β) x := rfl
/-- At $\theta = 0$, the continuous Smagorinsky closure vanishes identically. -/
@[simp] theorem contSmagorinskyClosure_zero_param (Δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    contSmagorinskyClosure Δ u 0 x = 0 := by ext α; simp
/-- The continuous Smagorinsky closure vanishes on every spatially constant velocity field. -/
@[simp] theorem contSmagorinskyClosure_const (Δ : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    contSmagorinskyClosure Δ (fun _ ↦ v) θ x = 0 := by ext α; simp
/-- Rigid-rotation invariance: `contSmagorinskyClosure` vanishes on skew-symmetric linear velocity
fields $u(y) = A y$ ($A^\mathsf{T} = -A$). -/
theorem contSmagorinskyClosure_of_skewSymm (Δ : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = -A) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    contSmagorinskyClosure Δ (fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp)) θ x = 0 := by
  ext α; simp only [contSmagorinskyClosure_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  have hzero : (fun y : EuclideanSpace ℝ (Fin d) ↦
      2 * contSmagorinskyViscosity Δ θ (fun z ↦ WithLp.toLp 2 (A *ᵥ z.ofLp)) y *
        contStrainTensor (fun z ↦ WithLp.toLp 2 (A *ᵥ z.ofLp)) y α β) = fun _ ↦ 0 := by
    ext y; rw [contSmagorinskyViscosity_of_skewSymm Δ θ hA y]; simp
  rw [hzero]; simp

end ContinuousSmagorinsky

/-! ### Discrete staggered-grid Smagorinsky eddy-viscosity closure -/

section DiscreteSmagorinsky
variable {d : ℕ}

/-- Cell-centered diagonal strain component
$S_{\alpha\alpha}(u)_I = (u^\alpha_I - u^\alpha_{I - 2 h_\alpha}) / |\Delta^\alpha_{I_\alpha}|$.
-/
def discDiagStrain (G : StaggeredGrid d) (u : G.VelocityField) (α : Fin d)
    (I : G.CellIdx) : ℝ := (u α I - u α (G.shiftNeg α I)) / G.cellWidth α (I α)
lemma discDiagStrain_def (G : StaggeredGrid d) (u : G.VelocityField) (α : Fin d)
    (I : G.CellIdx) :
    discDiagStrain G u α I = (u α I - u α (G.shiftNeg α I)) / G.cellWidth α (I α) := rfl
@[simp] lemma discDiagStrain_const (G : StaggeredGrid d) (c : Fin d → ℝ) (α : Fin d)
    (I : G.CellIdx) : discDiagStrain G (fun γ _ ↦ c γ) α I = 0 := by
  rw [discDiagStrain_def]; simp

/-- Corner/edge symmetric off-diagonal shear component at $(I + h_\alpha + h_\beta)$. -/
def discShearStrain (G : StaggeredGrid d) (u : G.VelocityField) (α β : Fin d)
    (I : G.CellIdx) : ℝ :=
  ((u α (G.shiftPos β I) - u α I) / G.dualWidth β (I β) +
    (u β (G.shiftPos α I) - u β I) / G.dualWidth α (I α)) / 2
lemma discShearStrain_def (G : StaggeredGrid d) (u : G.VelocityField) (α β : Fin d)
    (I : G.CellIdx) : discShearStrain G u α β I =
      ((u α (G.shiftPos β I) - u α I) / G.dualWidth β (I β) +
        (u β (G.shiftPos α I) - u β I) / G.dualWidth α (I α)) / 2 := rfl
lemma discShearStrain_symm (G : StaggeredGrid d) (u : G.VelocityField) (α β : Fin d)
    (I : G.CellIdx) : discShearStrain G u α β I = discShearStrain G u β α I := by
  simp only [discShearStrain_def]; ring
@[simp] lemma discShearStrain_const (G : StaggeredGrid d) (c : Fin d → ℝ) (α β : Fin d)
    (I : G.CellIdx) : discShearStrain G (fun γ _ ↦ c γ) α β I = 0 := by
  rw [discShearStrain_def]; simp

/-- Four-corner average of off-diagonal shear around pressure cell center `I`. -/
def discCenterShearAvg (G : StaggeredGrid d) (u : G.VelocityField) (γ δ : Fin d)
    (I : G.CellIdx) : ℝ :=
  (discShearStrain G u γ δ I + discShearStrain G u γ δ (G.shiftNeg γ I) +
    discShearStrain G u γ δ (G.shiftNeg δ I) +
    discShearStrain G u γ δ (G.shiftNeg γ (G.shiftNeg δ I))) / 4
@[simp] lemma discCenterShearAvg_const (G : StaggeredGrid d) (c : Fin d → ℝ) (γ δ : Fin d)
    (I : G.CellIdx) : discCenterShearAvg G (fun η _ ↦ c η) γ δ I = 0 := by simp [discCenterShearAvg]

/-- Cell-centered discrete strain-rate squared Frobenius norm at cell center `I`. -/
def discCenterStrainSq (G : StaggeredGrid d) (u : G.VelocityField) (I : G.CellIdx) : ℝ :=
  (∑ γ : Fin d, (discDiagStrain G u γ I) ^ 2) +
    ∑ γ : Fin d, ∑ δ ∈ Finset.univ.erase γ, (discCenterShearAvg G u γ δ I) ^ 2
@[simp] lemma discCenterStrainSq_const (G : StaggeredGrid d) (c : Fin d → ℝ) (I : G.CellIdx) :
    discCenterStrainSq G (fun γ _ ↦ c γ) I = 0 := by simp [discCenterStrainSq]

/-- Cell-centered Smagorinsky eddy viscosity $\nu_t^{\mathrm{center}}(I) =
\theta^2 \Delta^2 \sqrt{2 |S(I)|^2}$. -/
def discCenterEddyViscosity (G : StaggeredGrid d) (Δ θ : ℝ) (u : G.VelocityField)
    (I : G.CellIdx) : ℝ := θ ^ 2 * Δ ^ 2 * Real.sqrt (2 * discCenterStrainSq G u I)
lemma discCenterEddyViscosity_nonneg (G : StaggeredGrid d) (Δ θ : ℝ) (u : G.VelocityField)
    (I : G.CellIdx) : 0 ≤ discCenterEddyViscosity G Δ θ u I := by
  rw [discCenterEddyViscosity]; positivity
@[simp] lemma discCenterEddyViscosity_zero_param (G : StaggeredGrid d) (Δ : ℝ)
    (u : G.VelocityField) (I : G.CellIdx) : discCenterEddyViscosity G Δ 0 u I = 0 := by
  simp [discCenterEddyViscosity]
@[simp] lemma discCenterEddyViscosity_const (G : StaggeredGrid d) (Δ θ : ℝ) (c : Fin d → ℝ)
    (I : G.CellIdx) : discCenterEddyViscosity G Δ θ (fun γ _ ↦ c γ) I = 0 := by
  simp [discCenterEddyViscosity]

/-- Four-cell average of diagonal strain around corner/edge `(I + h_α + h_β)`. -/
def discCornerDiagAvg (G : StaggeredGrid d) (u : G.VelocityField) (α β γ : Fin d)
    (I : G.CellIdx) : ℝ :=
  (discDiagStrain G u γ I + discDiagStrain G u γ (G.shiftPos α I) +
    discDiagStrain G u γ (G.shiftPos β I) +
    discDiagStrain G u γ (G.shiftPos α (G.shiftPos β I))) / 4
private lemma shiftPos_comm (G : StaggeredGrid d) (α β : Fin d) (I : G.CellIdx) :
    G.shiftPos α (G.shiftPos β I) = G.shiftPos β (G.shiftPos α I) := by
  rw [G.shiftPos_def, G.shiftPos_def]; exact G.shift_comm α β 1 1 I
lemma discCornerDiagAvg_symm (G : StaggeredGrid d) (u : G.VelocityField) (α β γ : Fin d)
    (I : G.CellIdx) : discCornerDiagAvg G u α β γ I = discCornerDiagAvg G u β α γ I := by
  simp only [discCornerDiagAvg, shiftPos_comm G α β I]; ring
@[simp] lemma discCornerDiagAvg_const (G : StaggeredGrid d) (c : Fin d → ℝ) (α β γ : Fin d)
    (I : G.CellIdx) : discCornerDiagAvg G (fun η _ ↦ c η) α β γ I = 0 := by simp [discCornerDiagAvg]

/-- Off-diagonal shear evaluated symmetrically around corner/edge `(I + h_α + h_β)`. Since
`discShearStrain G u γ δ K` is centered at `K + h_γ + h_δ`, shifts in `P = {α, β} \ {γ, δ}` step
by `+1` and shifts in `Q = {γ, δ} \ {α, β}` step by `-1`, keeping the stencil centroid at
`I + h_α + h_β` in every dimension $d$. -/
def discCornerShearAvg (G : StaggeredGrid d) (u : G.VelocityField) (α β γ δ : Fin d)
    (I : G.CellIdx) : ℝ :=
  let P : Finset (Fin d) := ({α, β} : Finset (Fin d)) \ {γ, δ}
  let Q : Finset (Fin d) := ({γ, δ} : Finset (Fin d)) \ {α, β}
  ((P.powerset.card * Q.powerset.card : ℕ) : ℝ)⁻¹ *
    ∑ A ∈ P.powerset, ∑ B ∈ Q.powerset,
      discShearStrain G u γ δ
        (fun η ↦ I η + (if η ∈ A then (1 : ZMod (G.size η)) else 0) -
          (if η ∈ B then (1 : ZMod (G.size η)) else 0))

lemma discCornerShearAvg_symm (G : StaggeredGrid d) (u : G.VelocityField) (α β γ δ : Fin d)
    (I : G.CellIdx) : discCornerShearAvg G u α β γ δ I = discCornerShearAvg G u β α γ δ I := by
  simp only [discCornerShearAvg, Finset.pair_comm α β]

@[simp] lemma discCornerShearAvg_const (G : StaggeredGrid d) (c : Fin d → ℝ) (α β γ δ : Fin d)
    (I : G.CellIdx) : discCornerShearAvg G (fun η _ ↦ c η) α β γ δ I = 0 := by
  simp only [discCornerShearAvg, discShearStrain_const, Finset.sum_const_zero, mul_zero]

lemma discCornerShearAvg_of_pair_eq (G : StaggeredGrid d) (u : G.VelocityField)
    {α β γ δ : Fin d} (h : ({γ, δ} : Finset (Fin d)) = {α, β}) (I : G.CellIdx) :
    discCornerShearAvg G u α β γ δ I = discShearStrain G u γ δ I := by
  simp [discCornerShearAvg, h, sdiff_self]

lemma discCornerShearAvg_symm_shear (G : StaggeredGrid d) (u : G.VelocityField) (α β γ δ : Fin d)
    (I : G.CellIdx) : discCornerShearAvg G u α β γ δ I = discCornerShearAvg G u α β δ γ I := by
  simp only [discCornerShearAvg, Finset.pair_comm γ δ]
  congr 2; ext A; congr 1; ext B; exact discShearStrain_symm G u γ δ _

private lemma sum_powerset_singleton_real {α : Type*} (x : α)
    (f : Finset α → ℝ) : (∑ A ∈ ({x} : Finset α).powerset, f A) = f ∅ + f {x} := by
  classical
  change (∑ A ∈ (insert x ∅ : Finset α).powerset, f A) = f ∅ + f {x}
  rw [Finset.sum_powerset_insert (Finset.notMem_empty x), Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_singleton]
  rfl

lemma discCornerShearAvg_three_shared (G : StaggeredGrid d) (u : G.VelocityField)
    {s p q : Fin d} (hps : p ≠ s) (hqs : q ≠ s) (hpq : p ≠ q) (I : G.CellIdx) :
    discCornerShearAvg G u s p s q I =
      (discShearStrain G u s q I + discShearStrain G u s q (G.shiftPos p I) +
        discShearStrain G u s q (G.shiftNeg q I) +
        discShearStrain G u s q (G.shiftPos p (G.shiftNeg q I))) / 4 := by
  have hP : ({s, p} : Finset (Fin d)) \ {s, q} = {p} := by
    ext η; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | rfl, hns, _⟩
      · exact absurd rfl hns
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, hps, hpq⟩
  have hQ : ({s, q} : Finset (Fin d)) \ {s, p} = {q} := by
    ext η; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | rfl, hns, _⟩
      · exact absurd rfl hns
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, hqs, hpq.symm⟩
  rw [discCornerShearAvg, hP, hQ, Finset.card_powerset, Finset.card_powerset,
    Finset.card_singleton, Finset.card_singleton, sum_powerset_singleton_real p]
  simp_rw [sum_powerset_singleton_real q]
  have h00 : (fun η : Fin d ↦ I η + (if η ∈ (∅ : Finset (Fin d)) then (1 : ZMod (G.size η))
      else 0) - (if η ∈ (∅ : Finset (Fin d)) then (1 : ZMod (G.size η)) else 0)) = I := by
    ext η; simp
  have hp0 : (fun η : Fin d ↦ I η + (if η ∈ ({p} : Finset (Fin d)) then (1 : ZMod (G.size η))
      else 0) - (if η ∈ (∅ : Finset (Fin d)) then (1 : ZMod (G.size η)) else 0)) =
      G.shiftPos p I := by
    ext η; by_cases hη : η = p
    · subst hη; simp
    · simp [hη]
  have h0q : (fun η : Fin d ↦ I η + (if η ∈ (∅ : Finset (Fin d)) then (1 : ZMod (G.size η))
      else 0) - (if η ∈ ({q} : Finset (Fin d)) then (1 : ZMod (G.size η)) else 0)) =
      G.shiftNeg q I := by
    ext η; by_cases hη : η = q
    · subst hη; simp
    · simp [hη]
  have hpq' : (fun η : Fin d ↦ I η + (if η ∈ ({p} : Finset (Fin d)) then (1 : ZMod (G.size η))
      else 0) - (if η ∈ ({q} : Finset (Fin d)) then (1 : ZMod (G.size η)) else 0)) =
      G.shiftPos p (G.shiftNeg q I) := by
    ext η; by_cases hηp : η = p <;> by_cases hηq : η = q
    · subst hηp; exact absurd hηq hpq
    · subst hηp; simp [hpq]
    · subst hηq; simp [hpq.symm]
    · simp [hηp, hηq]
  rw [h00, hp0, h0q, hpq']
  norm_num; ring

/-- Corner/edge discrete strain-rate squared Frobenius norm at `(I + h_α + h_β)`. -/
def discCornerStrainSq (G : StaggeredGrid d) (u : G.VelocityField) (α β : Fin d)
    (I : G.CellIdx) : ℝ :=
  (∑ γ : Fin d, (discCornerDiagAvg G u α β γ I) ^ 2) +
    ∑ γ : Fin d, ∑ δ ∈ Finset.univ.erase γ, (discCornerShearAvg G u α β γ δ I) ^ 2
lemma discCornerStrainSq_symm (G : StaggeredGrid d) (u : G.VelocityField) (α β : Fin d)
    (I : G.CellIdx) : discCornerStrainSq G u α β I = discCornerStrainSq G u β α I := by
  simp only [discCornerStrainSq]; congr 1
  · exact Finset.sum_congr rfl fun γ _ ↦ by rw [discCornerDiagAvg_symm]
  · exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦
      by rw [discCornerShearAvg_symm]
@[simp] lemma discCornerStrainSq_const (G : StaggeredGrid d) (c : Fin d → ℝ) (α β : Fin d)
    (I : G.CellIdx) : discCornerStrainSq G (fun γ _ ↦ c γ) α β I = 0 := by simp [discCornerStrainSq]

/-- Corner/edge Smagorinsky eddy viscosity $\nu_t^{\mathrm{corner}}(\alpha, \beta, I) =
\theta^2 \Delta^2 \sqrt{2 |S(\alpha, \beta, I)|^2}$. -/
def discCornerEddyViscosity (G : StaggeredGrid d) (Δ θ : ℝ) (u : G.VelocityField)
    (α β : Fin d) (I : G.CellIdx) : ℝ :=
  θ ^ 2 * Δ ^ 2 * Real.sqrt (2 * discCornerStrainSq G u α β I)
lemma discCornerEddyViscosity_nonneg (G : StaggeredGrid d) (Δ θ : ℝ) (u : G.VelocityField)
    (α β : Fin d) (I : G.CellIdx) : 0 ≤ discCornerEddyViscosity G Δ θ u α β I := by
  rw [discCornerEddyViscosity]; positivity
lemma discCornerEddyViscosity_symm (G : StaggeredGrid d) (Δ θ : ℝ) (u : G.VelocityField)
    (α β : Fin d) (I : G.CellIdx) :
    discCornerEddyViscosity G Δ θ u α β I = discCornerEddyViscosity G Δ θ u β α I := by
  simp only [discCornerEddyViscosity, discCornerStrainSq_symm]
@[simp] lemma discCornerEddyViscosity_zero_param (G : StaggeredGrid d) (Δ : ℝ)
    (u : G.VelocityField) (α β : Fin d) (I : G.CellIdx) :
    discCornerEddyViscosity G Δ 0 u α β I = 0 := by simp [discCornerEddyViscosity]
@[simp] lemma discCornerEddyViscosity_const (G : StaggeredGrid d) (Δ θ : ℝ) (c : Fin d → ℝ)
    (α β : Fin d) (I : G.CellIdx) :
    discCornerEddyViscosity G Δ θ (fun γ _ ↦ c γ) α β I = 0 := by simp [discCornerEddyViscosity]

/-- Discrete staggered-grid Smagorinsky eddy-viscosity closure $m_{\mathrm{S}}(u, \theta)$
discretizing $\nabla \cdot (2 \nu_t \bar{S})$ in finite-volume conservative divergence form. -/
def discSmagorinskyClosure (G : StaggeredGrid d) (Δ : ℝ) (u : G.VelocityField) (θ : ℝ) :
    G.VelocityField :=
  fun α I ↦
    (2 * discCenterEddyViscosity G Δ θ u (G.shiftPos α I) *
        discDiagStrain G u α (G.shiftPos α I) -
      2 * discCenterEddyViscosity G Δ θ u I * discDiagStrain G u α I) / G.dualWidth α (I α) +
    ∑ β ∈ Finset.univ.erase α,
      (2 * discCornerEddyViscosity G Δ θ u α β I * discShearStrain G u α β I -
        2 * discCornerEddyViscosity G Δ θ u α β (G.shiftNeg β I) *
          discShearStrain G u α β (G.shiftNeg β I)) / G.cellWidth β (I β)
@[simp, grind =] lemma discSmagorinskyClosure_apply (G : StaggeredGrid d) (Δ : ℝ)
    (u : G.VelocityField) (θ : ℝ) (α : Fin d) (I : G.CellIdx) :
    discSmagorinskyClosure G Δ u θ α I =
      (2 * discCenterEddyViscosity G Δ θ u (G.shiftPos α I) *
          discDiagStrain G u α (G.shiftPos α I) -
        2 * discCenterEddyViscosity G Δ θ u I * discDiagStrain G u α I) / G.dualWidth α (I α) +
      ∑ β ∈ Finset.univ.erase α,
        (2 * discCornerEddyViscosity G Δ θ u α β I * discShearStrain G u α β I -
          2 * discCornerEddyViscosity G Δ θ u α β (G.shiftNeg β I) *
            discShearStrain G u α β (G.shiftNeg β I)) / G.cellWidth β (I β) := rfl
/-- Setting $\theta = 0$ recovers the zero no-closure baseline. -/
@[simp] theorem discSmagorinskyClosure_zero_param (G : StaggeredGrid d) (Δ : ℝ)
    (u : G.VelocityField) : discSmagorinskyClosure G Δ u 0 = 0 := by ext α I; simp
/-- The discrete Smagorinsky closure vanishes identically on spatially uniform velocity fields. -/
@[simp] theorem discSmagorinskyClosure_const (G : StaggeredGrid d) (Δ : ℝ) (c : Fin d → ℝ)
    (θ : ℝ) : discSmagorinskyClosure G Δ (fun α _ ↦ c α) θ = 0 := by ext α I; simp

/-- Staggered corner/edge control-volume measure associated with $(I + h_\alpha + h_\beta)$. -/
def discCornerVol (G : StaggeredGrid d) (α β : Fin d) (I : G.CellIdx) : ℝ :=
  (∏ γ ∈ (Finset.univ.erase α).erase β, G.cellWidth γ (I γ)) *
    G.dualWidth α (I α) * G.dualWidth β (I β)
lemma discCornerVol_nonneg (G : StaggeredGrid d) (α β : Fin d) (I : G.CellIdx) :
    0 ≤ discCornerVol G α β I :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun γ _ ↦ (G.cellWidth_pos γ (I γ)).le)
    (G.dualWidth_pos α (I α)).le) (G.dualWidth_pos β (I β)).le
lemma discCornerVol_symm (G : StaggeredGrid d) (α β : Fin d) (I : G.CellIdx) :
    discCornerVol G α β I = discCornerVol G β α I := by
  rw [discCornerVol, discCornerVol, Finset.erase_right_comm]; ring

private def cornerEdgeArea (G : StaggeredGrid d) (α β : Fin d) (I : G.CellIdx) : ℝ :=
  (∏ γ ∈ (Finset.univ.erase α).erase β, G.cellWidth γ (I γ)) * G.dualWidth α (I α)

private lemma cornerEdgeArea_shiftPos_other (G : StaggeredGrid d) {α β : Fin d} (hβα : β ≠ α)
    (I : G.CellIdx) : cornerEdgeArea G α β (G.shiftPos β I) = cornerEdgeArea G α β I := by
  rw [cornerEdgeArea, cornerEdgeArea]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun γ hγ ↦ ?_)
    (by rw [G.shiftPos_apply_of_ne hβα.symm])
  rw [G.shiftPos_apply_of_ne (Finset.ne_of_mem_erase hγ)]

private lemma velVol_eq_cornerEdgeArea_mul_cellWidth (G : StaggeredGrid d) {α β : Fin d}
    (hβα : β ≠ α) (I : G.CellIdx) :
    G.velVol α I = cornerEdgeArea G α β I * G.cellWidth β (I β) := by
  have hmem : β ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨hβα, Finset.mem_univ β⟩
  have hfa : G.faceArea α I =
      (∏ γ ∈ (Finset.univ.erase α).erase β, G.cellWidth γ (I γ)) * G.cellWidth β (I β) := by
    rw [G.faceArea_def]
    simpa [mul_comm] using
      (Finset.mul_prod_erase (Finset.univ.erase α) (fun γ ↦ G.cellWidth γ (I γ)) hmem).symm
  rw [G.velVol_def, hfa, cornerEdgeArea]; ring

private lemma sum_velVol_diagSmagorinsky (G : StaggeredGrid d) (Δ θ : ℝ)
    (u : G.VelocityField) (α : Fin d) :
    (∑ I : G.CellIdx, G.velVol α I * u α I *
      ((2 * discCenterEddyViscosity G Δ θ u (G.shiftPos α I) *
          discDiagStrain G u α (G.shiftPos α I) -
        2 * discCenterEddyViscosity G Δ θ u I *
          discDiagStrain G u α I) / G.dualWidth α (I α))) =
      -∑ I : G.CellIdx, G.cellVol I * (2 * discCenterEddyViscosity G Δ θ u I) *
        (discDiagStrain G u α I) ^ 2 := by
  have hterm : ∀ I : G.CellIdx,
      G.velVol α I * u α I *
        ((2 * discCenterEddyViscosity G Δ θ u (G.shiftPos α I) *
            discDiagStrain G u α (G.shiftPos α I) -
          2 * discCenterEddyViscosity G Δ θ u I *
            discDiagStrain G u α I) / G.dualWidth α (I α)) =
        G.faceArea α I * u α I *
          (2 * discCenterEddyViscosity G Δ θ u (G.shiftPos α I) *
            discDiagStrain G u α (G.shiftPos α I)) -
          G.faceArea α I * u α I *
            (2 * discCenterEddyViscosity G Δ θ u I * discDiagStrain G u α I) := fun I ↦ by
    rw [G.velVol_def]; have hd := G.dualWidth_ne_zero α (I α); field_simp
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [← G.sum_shiftNeg α (fun I ↦ G.faceArea α I * u α I *
    (2 * discCenterEddyViscosity G Δ θ u (G.shiftPos α I) *
      discDiagStrain G u α (G.shiftPos α I)))]
  simp only [G.faceArea_shiftNeg_same, G.shiftPos_shiftNeg]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hw := (G.cellWidth_pos α (I α)).ne'
  rw [← G.faceArea_mul_cellWidth α I, discDiagStrain_def]; field_simp; ring

private lemma sum_velVol_shearSmagorinsky_axis (G : StaggeredGrid d) (Δ θ : ℝ)
    (u : G.VelocityField) {α β : Fin d} (hβα : β ≠ α) :
    (∑ I : G.CellIdx, G.velVol α I * u α I *
      ((2 * discCornerEddyViscosity G Δ θ u α β I * discShearStrain G u α β I -
        2 * discCornerEddyViscosity G Δ θ u α β (G.shiftNeg β I) *
          discShearStrain G u α β (G.shiftNeg β I)) / G.cellWidth β (I β))) =
      -∑ I : G.CellIdx, discCornerVol G α β I *
        ((u α (G.shiftPos β I) - u α I) / G.dualWidth β (I β)) *
          (2 * discCornerEddyViscosity G Δ θ u α β I * discShearStrain G u α β I) := by
  have hterm : ∀ I : G.CellIdx,
      G.velVol α I * u α I *
        ((2 * discCornerEddyViscosity G Δ θ u α β I * discShearStrain G u α β I -
          2 * discCornerEddyViscosity G Δ θ u α β (G.shiftNeg β I) *
            discShearStrain G u α β (G.shiftNeg β I)) / G.cellWidth β (I β)) =
        cornerEdgeArea G α β I * u α I *
          (2 * discCornerEddyViscosity G Δ θ u α β I * discShearStrain G u α β I) -
          cornerEdgeArea G α β I * u α I *
            (2 * discCornerEddyViscosity G Δ θ u α β (G.shiftNeg β I) *
              discShearStrain G u α β (G.shiftNeg β I)) := fun I ↦ by
    rw [velVol_eq_cornerEdgeArea_mul_cellWidth G hβα I]
    have hw := (G.cellWidth_pos β (I β)).ne'; field_simp
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [← G.sum_shiftPos β (fun I ↦ cornerEdgeArea G α β I * u α I *
    (2 * discCornerEddyViscosity G Δ θ u α β (G.shiftNeg β I) *
      discShearStrain G u α β (G.shiftNeg β I)))]
  simp only [cornerEdgeArea_shiftPos_other G hβα, G.shiftNeg_shiftPos]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hd := G.dualWidth_ne_zero β (I β)
  rw [discCornerVol, cornerEdgeArea]; field_simp; ring

private lemma sum_erase_eq_sum_ite (f : Fin d → Fin d → ℝ) (hf : ∀ α, f α α = 0) :
    (∑ α : Fin d, ∑ β ∈ Finset.univ.erase α, f α β) = ∑ α : Fin d, ∑ β : Fin d, f α β := by
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (f α) (Finset.mem_univ α), hf α, zero_add]

/-- Exact discrete energy-dissipation identity for the staggered-grid Smagorinsky closure on any
periodic staggered grid (uniform or non-uniform). -/
theorem velInner_discSmagorinskyClosure_eq (G : StaggeredGrid d) (Δ : ℝ)
    (u : G.VelocityField) (θ : ℝ) :
    G.velInner u (discSmagorinskyClosure G Δ u θ) =
      -(∑ α : Fin d, ∑ I : G.CellIdx, G.cellVol I * (2 * discCenterEddyViscosity G Δ θ u I) *
          (discDiagStrain G u α I) ^ 2) -
        ∑ α : Fin d, ∑ β ∈ Finset.univ.erase α, ∑ I : G.CellIdx,
          discCornerVol G α β I * (2 * discCornerEddyViscosity G Δ θ u α β I) *
            (discShearStrain G u α β I) ^ 2 := by
  classical
  let df : Fin d → G.CellIdx → ℝ := fun α I ↦
    G.velVol α I * u α I * ((2 * discCenterEddyViscosity G Δ θ u (G.shiftPos α I) *
      discDiagStrain G u α (G.shiftPos α I) -
        2 * discCenterEddyViscosity G Δ θ u I * discDiagStrain G u α I) / G.dualWidth α (I α))
  let sf : Fin d → Fin d → G.CellIdx → ℝ := fun α β I ↦
    G.velVol α I * u α I * ((2 * discCornerEddyViscosity G Δ θ u α β I *
      discShearStrain G u α β I - 2 * discCornerEddyViscosity G Δ θ u α β (G.shiftNeg β I) *
        discShearStrain G u α β (G.shiftNeg β I)) / G.cellWidth β (I β))
  have hsplit : G.velInner u (discSmagorinskyClosure G Δ u θ) =
      (∑ α : Fin d, ∑ I : G.CellIdx, df α I) +
        ∑ α : Fin d, ∑ β ∈ Finset.univ.erase α, ∑ I : G.CellIdx, sf α β I := by
    rw [G.velInner_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [discSmagorinskyClosure_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_comm
  have hdiag : (∑ α : Fin d, ∑ I : G.CellIdx, df α I) = -(∑ α : Fin d, ∑ I : G.CellIdx,
      G.cellVol I * (2 * discCenterEddyViscosity G Δ θ u I) * (discDiagStrain G u α I) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ sum_velVol_diagSmagorinsky G Δ θ u α
  let A : Fin d → Fin d → ℝ := fun α β ↦
    if α = β then 0 else ∑ I : G.CellIdx,
      discCornerVol G α β I * ((u α (G.shiftPos β I) - u α I) / G.dualWidth β (I β)) *
        (2 * discCornerEddyViscosity G Δ θ u α β I * discShearStrain G u α β I)
  let B : Fin d → Fin d → ℝ := fun α β ↦
    if α = β then 0 else ∑ I : G.CellIdx,
      discCornerVol G α β I * (2 * discCornerEddyViscosity G Δ θ u α β I) *
        (discShearStrain G u α β I) ^ 2
  have hshear : (∑ α : Fin d, ∑ β ∈ Finset.univ.erase α, ∑ I : G.CellIdx, sf α β I) =
      -∑ α : Fin d, ∑ β : Fin d, A α β := by
    rw [← Finset.sum_neg_distrib]
    have h1 : (∑ α : Fin d, ∑ β ∈ Finset.univ.erase α, ∑ I : G.CellIdx, sf α β I) =
        ∑ α : Fin d, ∑ β ∈ Finset.univ.erase α, (-A α β) := by
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
      have hne := Finset.ne_of_mem_erase hβ
      rw [sum_velVol_shearSmagorinsky_axis G Δ θ u hne]; simp [A, hne.symm]
    rw [h1]; simp_rw [Finset.sum_neg_distrib]
    rw [← sum_erase_eq_sum_ite A (fun α ↦ by simp [A])]
  have hB_eq : (∑ α : Fin d, ∑ β ∈ Finset.univ.erase α, ∑ I : G.CellIdx,
      discCornerVol G α β I * (2 * discCornerEddyViscosity G Δ θ u α β I) *
        (discShearStrain G u α β I) ^ 2) = ∑ α : Fin d, ∑ β : Fin d, B α β := by
    rw [← sum_erase_eq_sum_ite B (fun α ↦ by simp [B])]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β hβ ↦ by
      simp [B, (Finset.ne_of_mem_erase hβ).symm]
  have hAB : (∑ α : Fin d, ∑ β : Fin d, A α β) = ∑ α : Fin d, ∑ β : Fin d, B α β := by
    have h2 : (∑ α : Fin d, ∑ β : Fin d, A α β) + (∑ α : Fin d, ∑ β : Fin d, A α β) =
        (∑ α : Fin d, ∑ β : Fin d, B α β) + (∑ α : Fin d, ∑ β : Fin d, B α β) := by
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib, ← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases h : α = β
      · simp [A, B, h]
      · simp only [A, B, h, Ne.symm h, ite_false, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [discCornerVol_symm G β α I, discCornerEddyViscosity_symm G Δ θ u β α I,
          discShearStrain_symm G u β α I, discShearStrain_def]; ring
    linarith
  rw [hsplit, hdiag, hshear, hAB, ← hB_eq, sub_eq_add_neg]

/-- Energy dissipation of the discrete Smagorinsky closure:
$\langle u, m_{\mathrm{S}}(u, \theta) \rangle_\Omega \le 0$ for all $u, \Delta, \theta$. -/
theorem velInner_discSmagorinskyClosure_nonpos (G : StaggeredGrid d) (Δ : ℝ)
    (u : G.VelocityField) (θ : ℝ) : G.velInner u (discSmagorinskyClosure G Δ u θ) ≤ 0 := by
  rw [velInner_discSmagorinskyClosure_eq]
  have h1 : 0 ≤ ∑ α : Fin d, ∑ I : G.CellIdx, G.cellVol I *
      (2 * discCenterEddyViscosity G Δ θ u I) * (discDiagStrain G u α I) ^ 2 :=
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun I _ ↦
      mul_nonneg (mul_nonneg (G.cellVol_pos I).le
        (mul_nonneg (by norm_num) (discCenterEddyViscosity_nonneg G Δ θ u I))) (sq_nonneg _)
  have h2 : 0 ≤ ∑ α : Fin d, ∑ β ∈ Finset.univ.erase α, ∑ I : G.CellIdx,
      discCornerVol G α β I * (2 * discCornerEddyViscosity G Δ θ u α β I) *
        (discShearStrain G u α β I) ^ 2 :=
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ Finset.sum_nonneg fun I _ ↦
      mul_nonneg (mul_nonneg (discCornerVol_nonneg G α β I)
        (mul_nonneg (by norm_num) (discCornerEddyViscosity_nonneg G Δ θ u α β I))) (sq_nonneg _)
  linarith

private abbrev grid4 {h : ℝ} (hh : 0 < h) : StaggeredGrid 2 :=
  StaggeredGrid.uniform 2 (fun _ ↦ 4) (fun _ ↦ by decide) (fun _ ↦ h) (fun _ ↦ hh)

private def streamPsi (G : StaggeredGrid 2) (h : ℝ) (I : G.CellIdx) : ℝ :=
  if I 0 = 0 ∧ I 1 = 0 then 4 * h else 0

private def streamVel (G : StaggeredGrid 2) (h : ℝ) : G.VelocityField :=
  fun α I ↦
    if α = 0 then streamPsi G h I - streamPsi G h (G.shiftNeg 1 I)
    else -(streamPsi G h I - streamPsi G h (G.shiftNeg 0 I))

private lemma divOp_streamVel_unif {n : Fin 2 → ℕ} (hn : ∀ α, 0 < n α)
    {h : ℝ} (hh : 0 < h) :
    (StaggeredGrid.uniform 2 n hn (fun _ ↦ h) (fun _ ↦ hh)).divOp
      (streamVel (StaggeredGrid.uniform 2 n hn (fun _ ↦ h) (fun _ ↦ hh)) h) = 0 := by
  ext I
  rw [StaggeredGrid.divOp_apply, Fin.sum_univ_two, StaggeredGrid.uniform_cellWidth,
    StaggeredGrid.uniform_cellWidth]
  have hcomm : (StaggeredGrid.uniform 2 n hn (fun _ ↦ h) (fun _ ↦ hh)).shiftNeg 1
      ((StaggeredGrid.uniform 2 n hn (fun _ ↦ h) (fun _ ↦ hh)).shiftNeg 0 I) =
      (StaggeredGrid.uniform 2 n hn (fun _ ↦ h) (fun _ ↦ hh)).shiftNeg 0
        ((StaggeredGrid.uniform 2 n hn (fun _ ↦ h) (fun _ ↦ hh)).shiftNeg 1 I) := by
    simp only [StaggeredGrid.shiftNeg_def]
    exact (StaggeredGrid.uniform 2 n hn (fun _ ↦ h) (fun _ ↦ hh)).shift_comm 1 0 (-1) (-1) I
  have h1_ne : (1 : Fin 2) ≠ 0 := by decide
  have hne : h ≠ 0 := hh.ne'
  simp only [streamVel, ite_true, h1_ne, ite_false, hcomm, Pi.zero_apply]
  field_simp; ring

private def grid4Pt (G : StaggeredGrid 2) (a b : ℤ) : G.CellIdx :=
  fun α ↦ ((if α = 0 then a else b : ℤ) : ZMod (G.size α))
private lemma grid4Pt_shiftPos0 (G : StaggeredGrid 2) (a b : ℤ) :
    G.shiftPos 0 (grid4Pt G a b) = grid4Pt G (a + 1) b := by ext γ; fin_cases γ <;> simp [grid4Pt]
private lemma grid4Pt_shiftNeg0 (G : StaggeredGrid 2) (a b : ℤ) :
    G.shiftNeg 0 (grid4Pt G a b) = grid4Pt G (a - 1) b := by ext γ; fin_cases γ <;> simp [grid4Pt]
private lemma grid4Pt_shiftPos1 (G : StaggeredGrid 2) (a b : ℤ) :
    G.shiftPos 1 (grid4Pt G a b) = grid4Pt G a (b + 1) := by ext γ; fin_cases γ <;> simp [grid4Pt]
private lemma grid4Pt_shiftNeg1 (G : StaggeredGrid 2) (a b : ℤ) :
    G.shiftNeg 1 (grid4Pt G a b) = grid4Pt G a (b - 1) := by ext γ; fin_cases γ <;> simp [grid4Pt]

private lemma streamPsi_grid4Pt {h : ℝ} (hh : 0 < h) (a b : ℤ) :
    streamPsi (grid4 hh) h (grid4Pt (grid4 hh) a b) =
      h * (if (4 : ℤ) ∣ a ∧ (4 : ℤ) ∣ b then 4 else 0) := by
  have h0 : (grid4Pt (grid4 hh) a b 0 = 0) ↔ (4 : ℤ) ∣ a := by
    simp only [grid4Pt, ite_true]; change (a : ZMod 4) = 0 ↔ (4 : ℤ) ∣ a
    exact ZMod.intCast_zmod_eq_zero_iff_dvd a 4
  have h1 : (grid4Pt (grid4 hh) a b 1 = 0) ↔ (4 : ℤ) ∣ b := by
    simp only [grid4Pt, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    change (b : ZMod 4) = 0 ↔ (4 : ℤ) ∣ b; exact ZMod.intCast_zmod_eq_zero_iff_dvd b 4
  have hcond : (grid4Pt (grid4 hh) a b 0 = 0 ∧ grid4Pt (grid4 hh) a b 1 = 0) ↔
      ((4 : ℤ) ∣ a ∧ (4 : ℤ) ∣ b) := and_congr h0 h1
  rw [streamPsi]
  by_cases hp : grid4Pt (grid4 hh) a b 0 = 0 ∧ grid4Pt (grid4 hh) a b 1 = 0
  · have hq := hcond.mp hp
    simp only [hp.1, hp.2, hq.1, hq.2, and_self, ite_true]; ring
  · have hq : ¬((4 : ℤ) ∣ a ∧ (4 : ℤ) ∣ b) := fun h ↦ hp (hcond.mpr h)
    simp only [hp, hq, ite_false]; ring

private lemma stream_diag_pt {h : ℝ} (hh : 0 < h) (a b : ℤ) :
    let f : ℤ → ℤ → ℝ := fun x y ↦ if (4 : ℤ) ∣ x ∧ (4 : ℤ) ∣ y then 4 else 0
    discDiagStrain (grid4 hh) (streamVel (grid4 hh) h) 0 (grid4Pt (grid4 hh) a b) =
      (f a b - f a (b - 1)) - (f (a - 1) b - f (a - 1) (b - 1)) ∧
    discDiagStrain (grid4 hh) (streamVel (grid4 hh) h) 1 (grid4Pt (grid4 hh) a b) =
      -((f a b - f (a - 1) b) - (f a (b - 1) - f (a - 1) (b - 1))) := by
  intro f
  have hne : h ≠ 0 := hh.ne'
  have hw0 : (grid4 hh).cellWidth 0 (grid4Pt (grid4 hh) a b 0) = h :=
    StaggeredGrid.uniform_cellWidth _ _ _ _ _ _ _
  have hw1 : (grid4 hh).cellWidth 1 (grid4Pt (grid4 hh) a b 1) = h :=
    StaggeredGrid.uniform_cellWidth _ _ _ _ _ _ _
  constructor
  · rw [discDiagStrain_def, hw0]
    simp only [streamVel, ite_true, grid4Pt_shiftNeg0, grid4Pt_shiftNeg1, streamPsi_grid4Pt hh]
    dsimp [f]; field_simp
  · rw [discDiagStrain_def, hw1]
    simp only [streamVel, show (1 : Fin 2) ≠ 0 by decide, ite_false, grid4Pt_shiftNeg0,
      grid4Pt_shiftNeg1, streamPsi_grid4Pt hh]
    dsimp [f]; field_simp; ring

private lemma stream_shear_pt {h : ℝ} (hh : 0 < h) (a b : ℤ) :
    let f : ℤ → ℤ → ℝ := fun x y ↦ if (4 : ℤ) ∣ x ∧ (4 : ℤ) ∣ y then 4 else 0
    discShearStrain (grid4 hh) (streamVel (grid4 hh) h) 0 1 (grid4Pt (grid4 hh) a b) =
      (((f a (b + 1) - f a b) - (f a b - f a (b - 1))) -
        ((f (a + 1) b - f a b) - (f a b - f (a - 1) b))) / 2 := by
  intro f
  have hne : h ≠ 0 := hh.ne'
  have hd0 : (grid4 hh).dualWidth 0 (grid4Pt (grid4 hh) a b 0) = h :=
    StaggeredGrid.uniform_dualWidth _ _ _ _ _ _ _
  have hd1 : (grid4 hh).dualWidth 1 (grid4Pt (grid4 hh) a b 1) = h :=
    StaggeredGrid.uniform_dualWidth _ _ _ _ _ _ _
  rw [discShearStrain_def, hd0, hd1]
  simp only [streamVel, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    grid4Pt_shiftPos0, grid4Pt_shiftPos1, grid4Pt_shiftNeg0, grid4Pt_shiftNeg1,
    add_sub_cancel_right, streamPsi_grid4Pt hh]
  dsimp [f]; field_simp; ring

/-- Non-divergence-freeness of the discrete Smagorinsky closure: on any $4 \times 4$ uniform 2D
staggered grid with $\Delta \neq 0$, there exist $u, \theta$ with $D u = 0$ and
$D(m_{\mathrm{S}}(u, \theta)) \neq 0$. -/
theorem exists_divOp_discSmagorinskyClosure_ne_zero_uniform {h : ℝ} (hh : 0 < h) {Δ : ℝ}
    (hΔ : Δ ≠ 0) :
    let G := StaggeredGrid.uniform 2 (fun _ ↦ 4) (fun _ ↦ by decide) (fun _ ↦ h) (fun _ ↦ hh)
    ∃ u : G.VelocityField, ∃ θ : ℝ,
      G.divOp u = 0 ∧ G.divOp (discSmagorinskyClosure G Δ u θ) ≠ 0 := by
  change ∃ u : (grid4 hh).VelocityField, ∃ θ : ℝ,
    (grid4 hh).divOp u = 0 ∧ (grid4 hh).divOp (discSmagorinskyClosure (grid4 hh) Δ u θ) ≠ 0
  let u := streamVel (grid4 hh) h; let pt := grid4Pt (grid4 hh)
  refine ⟨u, 1, divOp_streamVel_unif (fun _ ↦ by decide) hh, ?_⟩
  have hdiag := stream_diag_pt hh; have hshear := stream_shear_pt hh
  have hshear10 : ∀ a b : ℤ, discShearStrain (grid4 hh) u 1 0 (pt a b) =
      discShearStrain (grid4 hh) u 0 1 (pt a b) := fun a b ↦
    discShearStrain_symm (grid4 hh) u 1 0 _
  have hw : ∀ α i, (grid4 hh).cellWidth α i = h :=
    fun α i ↦ StaggeredGrid.uniform_cellWidth _ _ _ _ _ α i
  have hdw : ∀ α i, (grid4 hh).dualWidth α i = h :=
    fun α i ↦ StaggeredGrid.uniform_dualWidth _ _ _ _ _ α i
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hsq_01 : discCenterStrainSq (grid4 hh) u (pt 0 1) = 32 := by
    have havg01 : discCenterShearAvg (grid4 hh) u 0 1 (pt 0 1) = 0 := by
      rw [discCenterShearAvg, grid4Pt_shiftNeg0, grid4Pt_shiftNeg1, grid4Pt_shiftNeg0,
        hshear, hshear, hshear, hshear]; norm_num
    have havg10 : discCenterShearAvg (grid4 hh) u 1 0 (pt 0 1) = 0 := by
      rw [discCenterShearAvg, grid4Pt_shiftNeg1, grid4Pt_shiftNeg0, grid4Pt_shiftNeg1,
        hshear10, hshear10, hshear10, hshear10, hshear, hshear, hshear, hshear]; norm_num
    rw [discCenterStrainSq, Fin.sum_univ_two, Fin.sum_univ_two, he0, he1, Finset.sum_singleton,
      Finset.sum_singleton, havg01, havg10, (hdiag 0 1).1, (hdiag 0 1).2]; norm_num
  have hcsq_01 : discCornerStrainSq (grid4 hh) u 0 1 (pt 0 1) = 8 := by
    have hd0 : discCornerDiagAvg (grid4 hh) u 0 1 0 (pt 0 1) = 0 := by
      rw [discCornerDiagAvg, grid4Pt_shiftPos0, grid4Pt_shiftPos1, grid4Pt_shiftPos0,
        (hdiag 0 1).1, (hdiag (0 + 1) 1).1, (hdiag 0 (1 + 1)).1, (hdiag (0 + 1) (1 + 1)).1]
      norm_num
    have hd1 : discCornerDiagAvg (grid4 hh) u 0 1 1 (pt 0 1) = 0 := by
      rw [discCornerDiagAvg, grid4Pt_shiftPos0, grid4Pt_shiftPos1, grid4Pt_shiftPos0,
        (hdiag 0 1).2, (hdiag (0 + 1) 1).2, (hdiag 0 (1 + 1)).2, (hdiag (0 + 1) (1 + 1)).2]
      norm_num
    have hc01 : discCornerShearAvg (grid4 hh) u 0 1 0 1 (pt 0 1) =
        discShearStrain (grid4 hh) u 0 1 (pt 0 1) :=
      discCornerShearAvg_of_pair_eq (grid4 hh) u rfl (pt 0 1)
    have hc10 : discCornerShearAvg (grid4 hh) u 0 1 1 0 (pt 0 1) =
        discShearStrain (grid4 hh) u 1 0 (pt 0 1) :=
      discCornerShearAvg_of_pair_eq (grid4 hh) u (Finset.pair_comm 1 0) (pt 0 1)
    rw [discCornerStrainSq, Fin.sum_univ_two, Fin.sum_univ_two, he0, he1, Finset.sum_singleton,
      Finset.sum_singleton, hd0, hd1, hc01, hc10, hshear10, hshear]
    norm_num
  have hnu_c01 : discCenterEddyViscosity (grid4 hh) Δ 1 u (pt 0 1) = 8 * Δ ^ 2 := by
    rw [discCenterEddyViscosity, hsq_01, show (2 * 32 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  have hnu_k01 : discCornerEddyViscosity (grid4 hh) Δ 1 u 0 1 (pt 0 1) = 4 * Δ ^ 2 := by
    rw [discCornerEddyViscosity, hcsq_01, show (2 * 8 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  have hnu_k10 : discCornerEddyViscosity (grid4 hh) Δ 1 u 1 0 (pt 0 1) = 4 * Δ ^ 2 := by
    rw [discCornerEddyViscosity_symm]; exact hnu_k01
  have hm0_02 : discSmagorinskyClosure (grid4 hh) Δ u 1 0 (pt 0 2) = -(16 * Δ ^ 2) / h := by
    rw [discSmagorinskyClosure_apply, he0, Finset.sum_singleton, grid4Pt_shiftPos0,
      grid4Pt_shiftNeg1, hdw, hw, (hdiag (0 + 1) 2).1, (hdiag 0 2).1, hshear 0 2, hshear 0 (2 - 1),
      show (2 - 1 : ℤ) = 1 by norm_num, hnu_k01]
    norm_num; ring
  have hm0_32 :
      discSmagorinskyClosure (grid4 hh) Δ u 1 0 ((grid4 hh).shiftNeg 0 (pt 0 2)) = 0 := by
    rw [discSmagorinskyClosure_apply, grid4Pt_shiftNeg0, he0, Finset.sum_singleton,
      grid4Pt_shiftPos0, grid4Pt_shiftNeg1, (hdiag (0 - 1 + 1) 2).1, (hdiag (0 - 1) 2).1,
      hshear (0 - 1) 2, hshear (0 - 1) (2 - 1)]
    norm_num
  have hm1_02 : discSmagorinskyClosure (grid4 hh) Δ u 1 1 (pt 0 2) = 0 := by
    rw [discSmagorinskyClosure_apply, he1, Finset.sum_singleton, grid4Pt_shiftPos1,
      grid4Pt_shiftNeg0, (hdiag 0 (2 + 1)).2, (hdiag 0 2).2, hshear10, hshear 0 2, hshear10,
      hshear (0 - 1) 2]
    norm_num
  have hm1_01 :
      discSmagorinskyClosure (grid4 hh) Δ u 1 1 ((grid4 hh).shiftNeg 1 (pt 0 2)) =
        -(48 * Δ ^ 2) / h := by
    rw [discSmagorinskyClosure_apply, grid4Pt_shiftNeg1, he1, Finset.sum_singleton,
      grid4Pt_shiftPos1, grid4Pt_shiftNeg0, hdw, hw, (hdiag 0 (2 - 1 + 1)).2,
      (hdiag 0 (2 - 1)).2, hshear10, hshear 0 (2 - 1), hshear10, hshear (0 - 1) (2 - 1),
      show (2 - 1 : ℤ) = 1 by norm_num, hnu_c01, hnu_k10]
    norm_num; ring
  intro hdiv0
  have hpt : (grid4 hh).divOp (discSmagorinskyClosure (grid4 hh) Δ u 1) (pt 0 2) = 0 := by
    rw [hdiv0]; rfl
  rw [StaggeredGrid.divOp_apply, Fin.sum_univ_two, hw, hw, hm0_02, hm0_32, hm1_02, hm1_01] at hpt
  have hval : 32 * Δ ^ 2 / h ^ 2 = 0 := by
    have hne : h ≠ 0 := hh.ne'
    calc 32 * Δ ^ 2 / h ^ 2
        = (-(16 * Δ ^ 2) / h - 0) / h + (0 - -(48 * Δ ^ 2) / h) / h := by field_simp; ring
      _ = 0 := hpt
  have hpos : 0 < 32 * Δ ^ 2 / h ^ 2 := by positivity
  linarith

/-- Non-divergence-freeness of the discrete Smagorinsky closure on `unitUniformGrid2D 4`. -/
theorem exists_divOp_discSmagorinskyClosure_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) :
    let G := unitUniformGrid2D 4 (by decide)
    ∃ u : G.VelocityField, ∃ θ : ℝ,
      G.divOp u = 0 ∧ G.divOp (discSmagorinskyClosure G Δ u θ) ≠ 0 :=
  exists_divOp_discSmagorinskyClosure_ne_zero_uniform (by norm_num) hΔ

/-- In 3D, `discCornerShearAvg` at `(0, 1)`-edge `0` only samples `(0, 2)`-edges flanking
`(1/2, 1/2, 0)`, so a velocity supported at `I 0 = 2` evaluates to `0`. -/
theorem discCornerShearAvg_unitUniformGrid3D_centered :
    let G := unitUniformGrid3D 4 (by decide)
    let u : G.VelocityField := fun α I ↦ if α = 2 ∧ I 0 = 2 then 1 else 0
    discCornerShearAvg G u 0 1 0 2 0 = 0 := by
  intro G u
  rw [discCornerShearAvg_three_shared G u (by decide) (by decide) (by decide) 0]
  have hz : ∀ K : G.CellIdx, K 0 = 0 → discShearStrain G u 0 2 K = 0 := fun K hK ↦ by
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : ZMod (G.size 0)) ≠ 2 := by decide
    have h02z : (0 : ZMod (G.size 0)) ≠ 2 := by decide
    simp [discShearStrain_def, u, h02, hK, h12, h02z]
  rw [hz 0 rfl, hz (G.shiftPos 1 0) (by simp), hz (G.shiftNeg 2 0) (by simp),
    hz (G.shiftPos 1 (G.shiftNeg 2 0)) (by simp)]
  norm_num

end DiscreteSmagorinsky

end Papers.arxiv_2403_18088
