module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caldana, Paola F. Antonietti, Luca
   Dede', "Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of
   Conservation Laws using Physics-Informed Machine Learning", arXiv:2402.16517,
   https://arxiv.org/abs/2402.16517, DOI: https://doi.org/10.1016/j.jcp.2024.113476. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2402_16517.DiscontinuousGalerkin

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Algebraic Discontinuous Galerkin System, Adaptive CFL, and SSPRK3 Time Integration

Algebraic mass and stiffness assembly, equivalence with the weak
formulation, positive definiteness of broken `P^1` Legendre mass matrices, adaptive CFL time
stepping, and third-order Strong Stability Preserving Runge–Kutta (SSPRK3)
linear-invariant conservation for Matteo Caldana, Paola F. Antonietti, and Luca Dede',
*"Discovering Artificial Viscosity Models for Discontinuous Galerkin approximation of Conservation
Laws using Physics-Informed Machine Learning"* (`arXiv:2402.16517`,
*Journal of Computational Physics*, DOI `10.1016/j.jcp.2024.113476`).

## Main declarations

* **Algebraic formulation and Legendre `P^1` mass matrix**:
  `basisExpansion`, `dgMassMatrix`, `dgViscousVec`, `dgConvectiveVec`, `dgBoundaryVec`,
  `IsAlgebraicDGSol`, `dgMassMatrix_isSymm`, `dgMassMatrix_quadForm`,
  `dgMassMatrix_posSemidef`, `dgMassMatrix_posDef`, `isAlgebraicDGSol_iff_weak_on_span`,
  `localLegendreBasis1D_mem_brokenPolySubmodule`, `dgMassMatrix_localLegendreBasis1D_apply`,
  `dgMassMatrix_localLegendreBasis1D_posDef`, `dgMassMatrix_fourCells_posDef`.
* **Adaptive CFL timestep and SSPRK3 mass conservation**:
  `cflDenom_pos`, `cflTimeStep_pos`, `courantNumber_nonneg`,
  `courantNumber_cflTimeStep_le_cfl_div_sq`, `courantNumber_cflTimeStep_eq_cfl_div_sq_of_zero_visc`,
  `courantNumber_cflTimeStep_lt_cfl_div_sq_of_pos_visc`, `tendsto_cflTimeStep_atTop_nhds_zero`,
  `shuOsherStages_rk3_preserves_linearInvariant`.

## Source correspondence

* `main.tex`, Section 2.2 (`\label{sec:algebraic-form}`, lines 221–246), Section 2.3 (`lines
  247–258`),
  and Section 4.1 (`line 523`).

## Formalization Notes

* Line 226 of `main.tex` writes $\boldsymbol{U} : (0, T] \to \mathbb{R}^{m I}$ after already
  setting $I = \dim(\boldsymbol{V}_k^h)$ on line 222; since $\boldsymbol{\varphi}_i \in
  \boldsymbol{V}_k^h$ is vector-valued, the expansion $\sum_{i=1}^I U_i(t)\boldsymbol{\varphi}_i$
  and $I \times I$ mass matrix $[M]_{ij}$ take $\boldsymbol{U}(t) \in \mathbb{R}^I$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2402_16517

/-! ### 1. Algebraic Formulation and Legendre `P^1` Mass Matrix -/

section AlgebraicDG

/-- Finite element basis expansion `u_h = ∑_{i=1}^I U_i φ_i` (`main.tex:224`). -/
def basisExpansion {d m I : ℕ} (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (U : Fin I → ℝ) : EuclideanSpace ℝ (Fin d) → Fin m → ℝ := ∑ i : Fin I, U i • φ i
theorem basisExpansion_def {d m I : ℕ} (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (U : Fin I → ℝ) : basisExpansion φ U = ∑ i : Fin I, U i • φ i := rfl
@[simp, grind =] theorem basisExpansion_apply {d m I : ℕ}
    (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (U : Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    basisExpansion φ U x r = ∑ i : Fin I, U i * φ i x r := by simp [basisExpansion_def]
@[simp] theorem basisExpansion_zero {d m I : ℕ} (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    basisExpansion φ 0 = 0 := by ext x r; simp
theorem basisExpansion_mem_span {d m I : ℕ} (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (U : Fin I → ℝ) : basisExpansion φ U ∈ Submodule.span ℝ (Set.range φ) := by
  rw [basisExpansion_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (U i) (Submodule.subset_span ⟨i, rfl⟩)
/-- Discontinuous Galerkin `L^2(domain)` mass matrix `[M]_{ij} = (φ_i, φ_j)_Ω` (`main.tex:228`). -/
def dgMassMatrix {d m I : ℕ} (domain : Set (EuclideanSpace ℝ (Fin d)))
    (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : Matrix (Fin I) (Fin I) ℝ :=
  Matrix.of fun i j ↦ ∫ x in domain, (∑ r : Fin m, φ i x r * φ j x r) ∂vol
theorem dgMassMatrix_def {d m I : ℕ} (domain : Set (EuclideanSpace ℝ (Fin d)))
    (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : dgMassMatrix domain vol φ =
      Matrix.of fun i j ↦ ∫ x in domain, (∑ r : Fin m, φ i x r * φ j x r) ∂vol := rfl
@[simp, grind =] theorem dgMassMatrix_apply {d m I : ℕ} (domain : Set (EuclideanSpace ℝ (Fin d)))
    (vol : Measure (EuclideanSpace ℝ (Fin d))) (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (i j : Fin I) :
    dgMassMatrix domain vol φ i j = ∫ x in domain, (∑ r : Fin m, φ i x r * φ j x r) ∂vol := rfl
/-- Nonlinear viscous vector `[A(U)]_i = 𝒜_h(∑_j U_j φ_j, φ_i)` (`main.tex:232`). -/
def dgViscousVec {d m I : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (interiorFaces penaltyFaces : List (OrientedFace d m)) (τ : ℝ) (k : ℕ)
    (μ : (Fin m → ℝ) → ℝ) (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (U : Fin I → ℝ) :
    Fin I → ℝ :=
  fun i ↦ dgViscousForm vol cells interiorFaces penaltyFaces τ k μ (basisExpansion φ U) (φ i)
theorem dgViscousVec_def {d m I : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (interiorFaces penaltyFaces : List (OrientedFace d m)) (τ : ℝ) (k : ℕ)
    (μ : (Fin m → ℝ) → ℝ) (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (U : Fin I → ℝ) :
    dgViscousVec vol cells interiorFaces penaltyFaces τ k μ φ U = fun i ↦
      dgViscousForm vol cells interiorFaces penaltyFaces τ k μ (basisExpansion φ U) (φ i) := rfl
/-- Nonlinear convective vector `[B(U)]_i = ℬ_h(∑_j U_j φ_j, φ_i)` (`main.tex:233`). -/
def dgConvectiveVec {d m I : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d)))) (interiorFaces : List (OrientedFace d m))
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (U : Fin I → ℝ) : Fin I → ℝ :=
  fun i ↦ dgConvectiveForm vol cells interiorFaces f lam (basisExpansion φ U) (φ i)
theorem dgConvectiveVec_def {d m I : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d)))) (interiorFaces : List (OrientedFace d m))
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (U : Fin I → ℝ) :
    dgConvectiveVec vol cells interiorFaces f lam φ U =
      fun i ↦ dgConvectiveForm vol cells interiorFaces f lam (basisExpansion φ U) (φ i) := rfl
/-- Boundary condition vector `[I(U)]_i = ℐ_h(∑_j U_j φ_j, φ_i)` (`main.tex:234`). -/
def dgBoundaryVec {d m I : ℕ}
    (boundaryForm :
      (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ)
    (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (U : Fin I → ℝ) : Fin I → ℝ :=
  fun i ↦ boundaryForm (basisExpansion φ U) (φ i)
theorem dgBoundaryVec_def {d m I : ℕ}
    (boundaryForm :
      (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ)
    (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (U : Fin I → ℝ) :
    dgBoundaryVec boundaryForm φ U = fun i ↦ boundaryForm (basisExpansion φ U) (φ i) := rfl
/-- Algebraic ODE solution of Eq. (4) (`\label{eq:algebraic_form}`, `main.tex:238–244`). -/
def IsAlgebraicDGSol {d m I : ℕ} (domain : Set (EuclideanSpace ℝ (Fin d)))
    (vol : Measure (EuclideanSpace ℝ (Fin d))) (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (interiorFaces penaltyFaces : List (OrientedFace d m)) (T τ : ℝ) (k : ℕ)
    (μ : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ)
    (boundaryForm :
      (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ)
    (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (U₀ : Fin I → ℝ) (U : ℝ → Fin I → ℝ) :
    Prop :=
  0 < T ∧ U 0 = U₀ ∧ ∀ t ∈ Set.Ioc 0 T,
    (∀ i : Fin I, DifferentiableAt ℝ (fun s ↦ U s i) t) ∧
    (dgMassMatrix domain vol φ).mulVec (fun i ↦ deriv (fun s ↦ U s i) t) +
      dgViscousVec vol cells interiorFaces penaltyFaces τ k μ φ (U t) -
      dgConvectiveVec vol cells interiorFaces f lam φ (U t) +
      dgBoundaryVec boundaryForm φ (U t) = 0
@[grind =] theorem isAlgebraicDGSol_iff {d m I : ℕ} {domain : Set (EuclideanSpace ℝ (Fin d))}
    {vol : Measure (EuclideanSpace ℝ (Fin d))} {cells : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {interiorFaces penaltyFaces : List (OrientedFace d m)} {T τ : ℝ} {k : ℕ}
    {μ : (Fin m → ℝ) → ℝ} {f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ}
    {lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ}
    {boundaryForm :
      (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ}
    {φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ} {U₀ : Fin I → ℝ} {U : ℝ → Fin I → ℝ} :
    IsAlgebraicDGSol domain vol cells interiorFaces penaltyFaces T τ k μ f lam
        boundaryForm φ U₀ U ↔
      0 < T ∧ U 0 = U₀ ∧ ∀ t ∈ Set.Ioc 0 T,
        (∀ i : Fin I, DifferentiableAt ℝ (fun s ↦ U s i) t) ∧
        (dgMassMatrix domain vol φ).mulVec (fun i ↦ deriv (fun s ↦ U s i) t) +
          dgViscousVec vol cells interiorFaces penaltyFaces τ k μ φ (U t) -
          dgConvectiveVec vol cells interiorFaces f lam φ (U t) +
          dgBoundaryVec boundaryForm φ (U t) = 0 := Iff.rfl

/-- Symmetry `Mᵀ = M` of the discontinuous Galerkin mass matrix `dgMassMatrix`. -/
theorem dgMassMatrix_isSymm {d m I : ℕ} (domain : Set (EuclideanSpace ℝ (Fin d)))
    (vol : Measure (EuclideanSpace ℝ (Fin d))) (φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    (dgMassMatrix domain vol φ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dgMassMatrix_apply]
  congr 1; funext x; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Quadratic form identity `cᵀ M c = ∫_Ω ∑_r (∑_i c_i φ_i(x)_r)^2` for `dgMassMatrix`. -/
theorem dgMassMatrix_quadForm {d m I : ℕ} {domain : Set (EuclideanSpace ℝ (Fin d))}
    {vol : Measure (EuclideanSpace ℝ (Fin d))} {φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hint : ∀ i j : Fin I, IntegrableOn (fun x ↦ ∑ r : Fin m, φ i x r * φ j x r) domain vol)
    (c : Fin I → ℝ) :
    dotProduct c ((dgMassMatrix domain vol φ).mulVec c) =
      ∫ x in domain, (∑ r : Fin m, (basisExpansion φ c x r) ^ 2) ∂vol := by
  simp only [dotProduct, Matrix.mulVec, dgMassMatrix_apply]
  have hrow : ∀ i : Fin I,
      c i * (∑ j : Fin I, (∫ x in domain, (∑ r : Fin m, φ i x r * φ j x r) ∂vol) * c j) =
        ∫ x in domain, (∑ j : Fin I, c i * c j * ∑ r : Fin m, φ i x r * φ j x r) ∂vol := by
    intro i; rw [Finset.mul_sum]
    have hterm : ∀ j, c i * ((∫ x in domain, (∑ r, φ i x r * φ j x r) ∂vol) * c j) =
        ∫ x in domain, (c i * c j * ∑ r, φ i x r * φ j x r) ∂vol := fun j ↦ by
      rw [← mul_comm (c j), ← mul_assoc, ← integral_const_mul]
    simp_rw [hterm]
    exact (integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (c i * c j)).symm
  simp_rw [hrow]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (c i * c j)]
  congr 1; funext x; simp only [basisExpansion_apply, sq, Finset.sum_mul, Finset.mul_sum]
  calc (∑ i, ∑ j, ∑ r, c i * c j * (φ i x r * φ j x r))
      = ∑ i, ∑ r, ∑ j, c i * c j * (φ i x r * φ j x r) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, c i * c j * (φ i x r * φ j x r) := Finset.sum_comm
    _ = ∑ r, ∑ j, ∑ i, c i * φ i x r * (c j * φ j x r) := Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positive semidefiniteness of `dgMassMatrix` under pairwise `L^2` integrability. -/
theorem dgMassMatrix_posSemidef {d m I : ℕ} {domain : Set (EuclideanSpace ℝ (Fin d))}
    {vol : Measure (EuclideanSpace ℝ (Fin d))} {φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hint : ∀ i j : Fin I, IntegrableOn (fun x ↦ ∑ r : Fin m, φ i x r * φ j x r) domain vol) :
    (dgMassMatrix domain vol φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨dgMassMatrix_isSymm domain vol φ, fun c ↦ ?_⟩
  rw [star_trivial, dgMassMatrix_quadForm hint c]
  exact integral_nonneg fun x ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _

/-- Strict positive definiteness (`Matrix.PosDef`) of `dgMassMatrix` whenever `(φ_i)` has pairwise
integrable inner products and `L^2(domain)`-linearly independent expansion. -/
theorem dgMassMatrix_posDef {d m I : ℕ} {domain : Set (EuclideanSpace ℝ (Fin d))}
    {vol : Measure (EuclideanSpace ℝ (Fin d))} {φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hint : ∀ i j : Fin I, IntegrableOn (fun x ↦ ∑ r : Fin m, φ i x r * φ j x r) domain vol)
    (hind : ∀ c : Fin I → ℝ,
      (∫ x in domain, (∑ r : Fin m, (basisExpansion φ c x r) ^ 2) ∂vol) = 0 → c = 0) :
    (dgMassMatrix domain vol φ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨dgMassMatrix_isSymm domain vol φ, fun c hc ↦ ?_⟩
  rw [star_trivial, dgMassMatrix_quadForm hint c]
  exact lt_of_le_of_ne (integral_nonneg fun x ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
    fun hzero ↦ hc (hind c hzero.symm)

/-- **Equivalence of Algebraic and Semi-Discrete Weak Formulations**:
when `𝒜_h`, `ℬ_h`, and `ℐ_h` are linear in `v` and pairwise products `φ_i · φ_j` are integrable on
`domain`, `U` solves `IsAlgebraicDGSol` iff `u_h(t) = ∑_i U_i(t) φ_i` satisfies the weak balance on
`Submodule.span ℝ (Set.range φ)`. -/
theorem isAlgebraicDGSol_iff_weak_on_span {d m I : ℕ}
    {domain : Set (EuclideanSpace ℝ (Fin d))} {vol : Measure (EuclideanSpace ℝ (Fin d))}
    {cells : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {interiorFaces penaltyFaces : List (OrientedFace d m)} {T τ : ℝ} {k : ℕ}
    {μ : (Fin m → ℝ) → ℝ} {f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ}
    {lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ}
    {boundaryForm :
      (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ}
    {φ : Fin I → EuclideanSpace ℝ (Fin d) → Fin m → ℝ} {U₀ : Fin I → ℝ} {U : ℝ → Fin I → ℝ}
    (hint : ∀ i j : Fin I, IntegrableOn (fun x ↦ ∑ r : Fin m, φ i x r * φ j x r) domain vol)
    (hA_lin : ∀ u, IsLinearMap ℝ (dgViscousForm vol cells interiorFaces penaltyFaces τ k μ u))
    (hB_lin : ∀ u, IsLinearMap ℝ (dgConvectiveForm vol cells interiorFaces f lam u))
    (hI_lin : ∀ u, IsLinearMap ℝ (boundaryForm u)) :
    IsAlgebraicDGSol domain vol cells interiorFaces penaltyFaces T τ k μ f lam
        boundaryForm φ U₀ U ↔
      0 < T ∧ U 0 = U₀ ∧ ∀ t ∈ Set.Ioc 0 T,
        (∀ i : Fin I, DifferentiableAt ℝ (fun s ↦ U s i) t) ∧
        ∀ v ∈ Submodule.span ℝ (Set.range φ),
          (∫ x in domain,
              (∑ r : Fin m, deriv (fun s ↦ basisExpansion φ (U s) x r) t * v x r) ∂vol) +
            dgViscousForm vol cells interiorFaces penaltyFaces τ k μ (basisExpansion φ (U t)) v -
            dgConvectiveForm vol cells interiorFaces f lam (basisExpansion φ (U t)) v +
            boundaryForm (basisExpansion φ (U t)) v = 0 := by
  have hderiv_exp : ∀ t, (∀ i, DifferentiableAt ℝ (fun s ↦ U s i) t) → ∀ x r,
      deriv (fun s ↦ basisExpansion φ (U s) x r) t = ∑ i, deriv (fun s ↦ U s i) t * φ i x r :=
    fun t hdiff x r ↦ by
      have hs : HasDerivAt (∑ i : Fin I, fun s ↦ U s i * φ i x r)
          (∑ i, deriv (fun s ↦ U s i) t * φ i x r) t :=
        HasDerivAt.sum fun i _ ↦ (hdiff i).hasDerivAt.mul_const (φ i x r)
      simpa [basisExpansion_apply] using
        (hs.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [Finset.sum_apply])).deriv
  have htime_basis : ∀ t, (∀ i, DifferentiableAt ℝ (fun s ↦ U s i) t) → ∀ j,
      (∫ x in domain, ∑ r, deriv (fun s ↦ basisExpansion φ (U s) x r) t * φ j x r ∂vol) =
        ((dgMassMatrix domain vol φ).mulVec (fun i ↦ deriv (fun s ↦ U s i) t)) j := by
    intro t hdiff j
    have hpoint : (fun x ↦ ∑ r, deriv (fun s ↦ basisExpansion φ (U s) x r) t * φ j x r) =
        fun x ↦ ∑ i, deriv (fun s ↦ U s i) t * ∑ r, φ j x r * φ i x r := funext fun x ↦ by
      simp_rw [hderiv_exp t hdiff, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hpoint, integral_finsetSum Finset.univ fun i _ ↦ (hint j i).const_mul _]
    simp only [Matrix.mulVec, dotProduct, dgMassMatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, mul_comm]
  constructor
  · rintro ⟨hT, hU0, halg⟩; refine ⟨hT, hU0, fun t ht ↦ ?_⟩
    obtain ⟨hdiff, hvec⟩ := halg t ht; refine ⟨hdiff, fun v hv ↦ ?_⟩
    let D : EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
      fun x r ↦ deriv (fun s ↦ basisExpansion φ (U s) x r) t
    let uh := basisExpansion φ (U t)
    refine Submodule.span_induction (p := fun w _ ↦
        IntegrableOn (fun x ↦ ∑ r, D x r * w x r) domain vol ∧
        (∫ x in domain, ∑ r, D x r * w x r ∂vol) +
          dgViscousForm vol cells interiorFaces penaltyFaces τ k μ uh w -
          dgConvectiveForm vol cells interiorFaces f lam uh w + boundaryForm uh w = 0)
      (fun w hw ↦ ?_) ?_ (fun v₁ v₂ _ _ hv₁ hv₂ ↦ ?_) (fun c w _ hw ↦ ?_) hv |>.2
    · obtain ⟨j, rfl⟩ := hw
      have hpt : (fun x ↦ ∑ r, D x r * φ j x r) =
          fun x ↦ ∑ i, deriv (fun s ↦ U s i) t * ∑ r, φ i x r * φ j x r := funext fun x ↦ by
        simp_rw [D, hderiv_exp t hdiff, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      have hj := congrFun hvec j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dgViscousVec_def,
        dgConvectiveVec_def, dgBoundaryVec_def] at hj
      refine ⟨hpt ▸ integrable_finsetSum Finset.univ fun i _ ↦ (hint i j).const_mul _, ?_⟩
      rwa [htime_basis t hdiff j]
    · refine ⟨by simp, ?_⟩
      simp [(hA_lin _).map_zero, (hB_lin _).map_zero, (hI_lin _).map_zero]
    · have hpt : (fun x ↦ ∑ r, D x r * (v₁ + v₂) x r) =
          fun x ↦ (∑ r, D x r * v₁ x r) + ∑ r, D x r * v₂ x r := by
        funext x; simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      refine ⟨hpt ▸ hv₁.1.add hv₂.1, ?_⟩
      rw [hpt, integral_add hv₁.1 hv₂.1, (hA_lin _).map_add, (hB_lin _).map_add,
        (hI_lin _).map_add]
      linarith [hv₁.2, hv₂.2]
    · have hpt : (fun x ↦ ∑ r, D x r * (c • w) x r) = fun x ↦ c * ∑ r, D x r * w x r := by
        funext x; simp [Finset.mul_sum, mul_left_comm]
      refine ⟨hpt ▸ hw.1.const_mul c, ?_⟩
      rw [hpt, integral_const_mul, (hA_lin _).map_smul, (hB_lin _).map_smul,
        (hI_lin _).map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      linarith [mul_eq_zero_of_right c hw.2]
  · rintro ⟨hT, hU0, hweak⟩; refine ⟨hT, hU0, fun t ht ↦ ?_⟩
    obtain ⟨hdiff, hspan⟩ := hweak t ht; refine ⟨hdiff, funext fun j ↦ ?_⟩
    have hj := hspan (φ j) (Submodule.subset_span ⟨j, rfl⟩); rw [htime_basis t hdiff j] at hj
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dgViscousVec_def,
      dgConvectiveVec_def, dgBoundaryVec_def] using hj

private lemma localLegendreMode1D_of_mem {N : ℕ} {j : Fin N} (ℓ : Fin 2)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ uniformIntervalCell N j) :
    localLegendreMode1D N j ℓ x =
      if ℓ.1 = 0 then 1 else 2 * (N : ℝ) * x 0 - (2 * (j.1 : ℝ) + 1) := by
  rw [localLegendreMode1D_def]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim
private lemma localLegendreMode1D_of_not_mem {N : ℕ} {j : Fin N} (ℓ : Fin 2)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∉ uniformIntervalCell N j) :
    localLegendreMode1D N j ℓ x = 0 := by
  rw [localLegendreMode1D_def]; exact ite_eq_right_iff.mpr fun hmem ↦ (hx hmem).elim
private lemma uniformIntervalCell_disjoint {N : ℕ} {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    Disjoint (uniformIntervalCell N j₁) (uniformIntervalCell N j₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [mem_uniformIntervalCell_iff] at hx₁ hx₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : uniformIntervalNode N (j₁.1 + 1) ≤ uniformIntervalNode N j₂.1 := by
      rw [uniformIntervalNode_def, uniformIntervalNode_def]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j₁.1 + 1 ≤ j₂.1))
        (Nat.cast_nonneg N)
    linarith [hx₁.2, hx₂.1]
  · have hle : uniformIntervalNode N (j₂.1 + 1) ≤ uniformIntervalNode N j₁.1 := by
      rw [uniformIntervalNode_def, uniformIntervalNode_def]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j₂.1 + 1 ≤ j₁.1))
        (Nat.cast_nonneg N)
    linarith [hx₂.2, hx₁.1]
/-- Every local Legendre mode `localLegendreBasis1D N i` belongs to the broken polynomial space
`brokenVecPolySubmodule (uniformIntervalCells N) 1 1` of degree `k = 1`. -/
theorem localLegendreBasis1D_mem_brokenPolySubmodule (N : ℕ) (i : Fin (2 * N)) :
    localLegendreBasis1D N i ∈ brokenVecPolySubmodule (uniformIntervalCells N) 1 1 := by
  classical
  rw [mem_brokenVecPolySubmodule_iff]; intro _; rw [mem_brokenPolySubmodule_iff]
  let j₀ : Fin N := ⟨i.1 / 2, by omega⟩; let ℓ₀ : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
  refine ⟨fun x hx ↦ ?_, fun K hK ↦ ?_⟩
  · exact localLegendreMode1D_of_not_mem ℓ₀ (hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₀)))
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hK; by_cases hj : j = j₀
    · by_cases hℓ : ℓ₀.1 = 0
      · refine ⟨MvPolynomial.C 1, MvPolynomial.totalDegree_C (1 : ℝ) ▸ Nat.zero_le 1,
          fun x hx ↦ ?_⟩
        change MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.C 1) = localLegendreMode1D N j₀ ℓ₀ x
        rw [MvPolynomial.eval_C, localLegendreMode1D_of_mem ℓ₀ (hj ▸ hx),
          ite_eq_left_iff.mpr fun hne ↦ (hne hℓ).elim]
      · refine ⟨MvPolynomial.C (2 * (N : ℝ)) * MvPolynomial.X 0 +
            MvPolynomial.C (-(2 * (j₀.1 : ℝ) + 1)), ?_, fun x hx ↦ ?_⟩
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_mul _ _).trans ?_)
            ((MvPolynomial.totalDegree_C (-(2 * (j₀.1 : ℝ) + 1))).trans_le (Nat.zero_le 1)))
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
        · change MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.C (2 * (N : ℝ)) * MvPolynomial.X 0 +
            MvPolynomial.C (-(2 * (j₀.1 : ℝ) + 1))) = localLegendreMode1D N j₀ ℓ₀ x
          rw [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_C,
            localLegendreMode1D_of_mem ℓ₀ (hj ▸ hx), ite_eq_right_iff.mpr fun heq ↦ (hℓ heq).elim]
          ring
    · refine ⟨(0 : MvPolynomial (Fin 1) ℝ),
          (MvPolynomial.totalDegree_zero (R := ℝ)).symm ▸ Nat.zero_le 1, fun x hx ↦ ?_⟩
      change MvPolynomial.eval (fun k ↦ x k) (0 : MvPolynomial (Fin 1) ℝ) =
        localLegendreMode1D N j₀ ℓ₀ x
      have hdisj : x ∉ uniformIntervalCell N j₀ :=
        Set.disjoint_left.mp (uniformIntervalCell_disjoint hj) hx
      rw [map_zero, localLegendreMode1D_of_not_mem ℓ₀ hdisj]
private def finOneLinearIsometryEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0; invFun := pt1D; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv := pt1D_coord_zero; right_inv := pt1D_apply_zero
  norm_map' x := by change |x 0| = ‖x‖; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
private lemma integral_legendre_linear {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    (∫ ξ in uniformIntervalNode N j.1..uniformIntervalNode N (j.1 + 1),
        (2 * (N : ℝ) * ξ - (2 * (j.1 : ℝ) + 1))) = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  let G : ℝ → ℝ := fun ξ ↦ (N : ℝ) * ξ ^ 2 - (2 * (j.1 : ℝ) + 1) * ξ
  have hG : ∀ ξ : ℝ, HasDerivAt G (2 * (N : ℝ) * ξ - (2 * (j.1 : ℝ) + 1)) ξ := fun ξ ↦
    (((hasDerivAt_pow 2 ξ).const_mul (N : ℝ)).sub
      ((hasDerivAt_id ξ).const_mul (2 * (j.1 : ℝ) + 1))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hG ξ)
    (((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable _ _)]
  simp only [G, uniformIntervalNode_def]; push_cast; field_simp [hN_ne]; ring
private lemma integral_legendre_sq {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    (∫ ξ in uniformIntervalNode N j.1..uniformIntervalNode N (j.1 + 1),
        (2 * (N : ℝ) * ξ - (2 * (j.1 : ℝ) + 1)) *
          (2 * (N : ℝ) * ξ - (2 * (j.1 : ℝ) + 1))) = 1 / (3 * (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  let G : ℝ → ℝ := fun ξ ↦ (2 * (N : ℝ) * ξ - (2 * (j.1 : ℝ) + 1)) ^ 3 / (6 * (N : ℝ))
  have hG : ∀ ξ : ℝ, HasDerivAt G ((2 * (N : ℝ) * ξ - (2 * (j.1 : ℝ) + 1)) *
        (2 * (N : ℝ) * ξ - (2 * (j.1 : ℝ) + 1))) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun s ↦ 2 * (N : ℝ) * s - (2 * (j.1 : ℝ) + 1)) (2 * (N : ℝ)) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul (2 * (N : ℝ))).sub_const (2 * (j.1 : ℝ) + 1)
    exact (((hasDerivAt_pow 3 _).comp ξ hlin).div_const (6 * (N : ℝ))).congr_deriv
      (by field_simp [hN_ne]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hG ξ)
    ((((continuous_const.mul continuous_id).sub continuous_const).mul
      ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _)]
  simp only [G, uniformIntervalNode_def]; push_cast; field_simp [hN_ne]; ring
private lemma integral_legendre_cell {N : ℕ} (hN : 1 ≤ N) (j : Fin N) (m₁ m₂ : ℕ) :
    (∫ ξ in uniformIntervalNode N j.1..uniformIntervalNode N (j.1 + 1),
      (if m₁ = 0 then 1 else 2 * (N : ℝ) * ξ - (2 * (j.1 : ℝ) + 1)) *
        (if m₂ = 0 then 1 else 2 * (N : ℝ) * ξ - (2 * (j.1 : ℝ) + 1))) =
      if m₁ = 0 then if m₂ = 0 then 1 / (N : ℝ) else 0
      else if m₂ = 0 then 0 else 1 / (3 * (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  split_ifs with h₁ h₂
  · simp [intervalIntegral.integral_const, uniformIntervalNode_def]
    field_simp [hN_ne]; ring
  · simp only [one_mul]; exact integral_legendre_linear hN j
  · simp only [mul_one]; exact integral_legendre_linear hN j
  · exact integral_legendre_sq hN j

/-- Exact diagonal mass-matrix evaluation for the `2 N`-dimensional `P^1` broken Legendre basis on
`Ω = (0, 1) ⊂ ℝ^1`: mode `0` has mass `1 / N`, mode `1` has mass `1 / (3 N)`, and distinct modes
are `L^2`-orthogonal. -/
theorem dgMassMatrix_localLegendreBasis1D_apply {N : ℕ} (hN : 1 ≤ N) (i₁ i₂ : Fin (2 * N)) :
    dgMassMatrix {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} volume
        (localLegendreBasis1D N) i₁ i₂ =
      if i₁ = i₂ then (if i₁.1 % 2 = 0 then 1 / (N : ℝ) else 1 / (3 * (N : ℝ))) else 0 := by
  classical
  let Ω1 : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
  change dgMassMatrix Ω1 volume (localLegendreBasis1D N) i₁ i₂ = _
  rw [dgMassMatrix_apply]; simp_rw [Fin.sum_univ_one]
  let j₁ : Fin N := ⟨i₁.1 / 2, by omega⟩; let ℓ₁ : Fin 2 := ⟨i₁.1 % 2, Nat.mod_lt _ two_pos⟩
  let j₂ : Fin N := ⟨i₂.1 / 2, by omega⟩; let ℓ₂ : Fin 2 := ⟨i₂.1 % 2, Nat.mod_lt _ two_pos⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΩ1_meas : MeasurableSet Ω1 :=
    measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable
  by_cases hj : j₁ = j₂
  · have hcell_sub : uniformIntervalCell N j₁ ⊆ Ω1 := fun x hx ↦ by
      rw [mem_uniformIntervalCell_iff, uniformIntervalNode_def, uniformIntervalNode_def] at hx
      exact ⟨lt_of_le_of_lt (by positivity) hx.1,
        lt_of_lt_of_le hx.2 ((div_le_one hN_pos).mpr (by exact_mod_cast j₁.2))⟩
    have hcell_meas : MeasurableSet (uniformIntervalCell N j₁) :=
      measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable
    let g : ℝ → ℝ := fun ξ ↦
      (if ℓ₁.1 = 0 then 1 else 2 * (N : ℝ) * ξ - (2 * (j₁.1 : ℝ) + 1)) *
        (if ℓ₂.1 = 0 then 1 else 2 * (N : ℝ) * ξ - (2 * (j₁.1 : ℝ) + 1))
    have hind_eq : EqOn
        (fun x ↦ localLegendreBasis1D N i₁ x 0 * localLegendreBasis1D N i₂ x 0)
        ((uniformIntervalCell N j₁).indicator fun x ↦ g (x 0)) Ω1 := fun x _ ↦ by
      change localLegendreMode1D N j₁ ℓ₁ x * localLegendreMode1D N j₂ ℓ₂ x =
        (uniformIntervalCell N j₁).indicator (fun x ↦ g (x 0)) x
      by_cases hx : x ∈ uniformIntervalCell N j₁
      · have hjv : (j₂.1 : ℝ) = (j₁.1 : ℝ) := by exact_mod_cast (congrArg Fin.val hj).symm
        rw [Set.indicator_of_mem hx, localLegendreMode1D_of_mem ℓ₁ hx,
          localLegendreMode1D_of_mem ℓ₂ (hj ▸ hx)]; simp only [g, hjv]
      · rw [Set.indicator_of_notMem hx, localLegendreMode1D_of_not_mem ℓ₁ hx, zero_mul]
    rw [setIntegral_congr_fun hΩ1_meas hind_eq, setIntegral_indicator hcell_meas,
      Set.inter_eq_self_of_subset_right hcell_sub]
    have hpre : uniformIntervalCell N j₁ = finOneLinearIsometryEquiv ⁻¹'
        Set.Ioo (uniformIntervalNode N j₁.1) (uniformIntervalNode N (j₁.1 + 1)) := rfl
    have hmeas_pre := (finOneLinearIsometryEquiv.measurePreserving.setIntegral_preimage_emb
      finOneLinearIsometryEquiv.toHomeomorph.measurableEmbedding g
      (Set.Ioo (uniformIntervalNode N j₁.1) (uniformIntervalNode N (j₁.1 + 1)))).symm
    change (∫ x in uniformIntervalCell N j₁, g (finOneLinearIsometryEquiv x)) = _
    rw [hpre, ← hmeas_pre]
    have hab : uniformIntervalNode N j₁.1 ≤ uniformIntervalNode N (j₁.1 + 1) := by
      rw [uniformIntervalNode_def, uniformIntervalNode_def]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j₁.1) hN_pos.le
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    have hval := integral_legendre_cell hN j₁ (i₁.1 % 2) (i₂.1 % 2)
    have hij_iff : i₁ = i₂ ↔ i₁.1 % 2 = i₂.1 % 2 := ⟨fun h ↦ by rw [h], fun hm ↦ by
      have hdiv : i₁.1 / 2 = i₂.1 / 2 := congrArg Fin.val hj; exact Fin.ext (by omega)⟩
    change (∫ ξ in uniformIntervalNode N j₁.1..uniformIntervalNode N (j₁.1 + 1), g ξ) = _
    dsimp only [g, ℓ₁, ℓ₂]; rw [hval]
    by_cases hm₁ : i₁.1 % 2 = 0 <;> by_cases hm₂ : i₂.1 % 2 = 0
    · simp [hm₂, hij_iff.mpr (by omega)]
    · have hne : i₁ ≠ i₂ := fun h ↦ hm₂ (hij_iff.mp h ▸ hm₁)
      simp [hm₁, hm₂, hne]
    · have hne : i₁ ≠ i₂ := fun h ↦ hm₁ ((hij_iff.mp h).symm ▸ hm₂)
      simp [hm₁, hm₂, hne]
    · simp [hm₂, hij_iff.mpr (by omega)]
  · have hne_i : i₁ ≠ i₂ := fun heq ↦ hj (congrArg (fun k : Fin (2 * N) ↦
      (⟨k.1 / 2, by omega⟩ : Fin N)) heq)
    rw [ite_eq_right_iff.mpr fun heq ↦ (hne_i heq).elim]
    have hzero : EqOn (fun x ↦ localLegendreBasis1D N i₁ x 0 * localLegendreBasis1D N i₂ x 0)
        (fun _ ↦ 0) Ω1 := fun x _ ↦ by
      change localLegendreMode1D N j₁ ℓ₁ x * localLegendreMode1D N j₂ ℓ₂ x = 0
      by_cases hx₁ : x ∈ uniformIntervalCell N j₁
      · rw [localLegendreMode1D_of_not_mem ℓ₂
          (Set.disjoint_left.mp (uniformIntervalCell_disjoint hj) hx₁), mul_zero]
      · rw [localLegendreMode1D_of_not_mem ℓ₁ hx₁, zero_mul]
    rw [setIntegral_congr_fun hΩ1_meas hzero, integral_zero]

/-- **Positive Definiteness of the Broken `P^1` Legendre Mass Matrix (`N ≥ 1`)**: for every cell
count `1 ≤ N`, the `2 N × 2 N` mass matrix `dgMassMatrix` of `localLegendreBasis1D N` on
`(0, 1)` is diagonal with strictly positive entries `1 / N` and `1 / (3 N)`, hence `PosDef`. -/
theorem dgMassMatrix_localLegendreBasis1D_posDef {N : ℕ} (hN : 1 ≤ N) :
    (dgMassMatrix {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} volume
      (localLegendreBasis1D N)).PosDef := by
  have hdiag : dgMassMatrix {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} volume
      (localLegendreBasis1D N) = Matrix.diagonal fun i : Fin (2 * N) ↦
        if i.1 % 2 = 0 then 1 / (N : ℝ) else 1 / (3 * (N : ℝ)) := by
    ext i₁ i₂; rw [dgMassMatrix_localLegendreBasis1D_apply hN i₁ i₂, Matrix.diagonal_apply]
  rw [hdiag, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isSymm_diagonal _, fun c hc ↦ ?_⟩
  rw [dotProduct]; simp_rw [star_trivial, Matrix.mulVec_diagonal]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpos : ∀ i : Fin (2 * N),
      0 ≤ c i * ((if i.1 % 2 = 0 then 1 / (N : ℝ) else 1 / (3 * (N : ℝ))) * c i) := fun i ↦ by
    have hd : 0 ≤ (if i.1 % 2 = 0 then 1 / (N : ℝ) else 1 / (3 * (N : ℝ))) := by
      split_ifs <;> positivity
    nlinarith [sq_nonneg (c i)]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  have hterm : 0 < c i₀ * ((if i₀.1 % 2 = 0 then 1 / (N : ℝ) else 1 / (3 * (N : ℝ))) * c i₀) := by
    have hd : 0 < (if i₀.1 % 2 = 0 then 1 / (N : ℝ) else 1 / (3 * (N : ℝ))) := by
      split_ifs <;> positivity
    have hsq : 0 < c i₀ * c i₀ := mul_self_pos.mpr hi₀; nlinarith
  exact Finset.sum_pos' (fun i _ ↦ hpos i) ⟨i₀, Finset.mem_univ i₀, hterm⟩

/-- Concrete multi-element (`N = 4 ≥ 2` cells, `8` piecewise-linear degrees of freedom) witness:
`localLegendreBasis1D 4` lies in `brokenVecPolySubmodule (uniformIntervalCells 4) 1 1` and has a
strictly positive-definite `8 × 8` `L^2((0, 1))` mass matrix. -/
theorem dgMassMatrix_fourCells_posDef :
    (∀ i : Fin (2 * 4),
        localLegendreBasis1D 4 i ∈
          brokenVecPolySubmodule (uniformIntervalCells 4) 1 1) ∧
      (dgMassMatrix {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} volume
        (localLegendreBasis1D 4)).PosDef :=
  ⟨fun i ↦ localLegendreBasis1D_mem_brokenPolySubmodule 4 i,
    dgMassMatrix_localLegendreBasis1D_posDef (by omega)⟩

end AlgebraicDG

/-! ### 2. Adaptive CFL Timestep and SSPRK3 Mass Conservation -/

section CFLAndSSPRK3

/-- Strict positivity of `cflDenom k h Λ μMax` whenever `0 < h`, `1 ≤ k`, `0 ≤ Λ`, `0 ≤ μMax`,
and `0 < Λ ∨ 0 < μMax` (`main.tex:251`). -/
theorem cflDenom_pos {k : ℕ} {h Λ μMax : ℝ} (hh : 0 < h) (hk : 1 ≤ k)
    (hΛ : 0 ≤ Λ) (hμ : 0 ≤ μMax) (hpos : 0 < Λ ∨ 0 < μMax) : 0 < cflDenom k h Λ μMax := by
  rw [cflDenom_def]; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases hpos with hΛ_pos | hμ_pos
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
/-- Strict positivity of the adaptive CFL timestep `cflTimeStep cfl k h Λ μMax` from Eq. (5). -/
theorem cflTimeStep_pos {cfl : ℝ} {k : ℕ} {h Λ μMax : ℝ} (hcfl : 0 < cfl) (hh : 0 < h)
    (hk : 1 ≤ k) (hΛ : 0 ≤ Λ) (hμ : 0 ≤ μMax) (hpos : 0 < Λ ∨ 0 < μMax) :
    0 < cflTimeStep cfl k h Λ μMax := div_pos hcfl (cflDenom_pos hh hk hΛ hμ hpos)
/-- Nonnegativity of `courantNumber Λ dt h` for `0 ≤ Λ`, `0 ≤ dt`, and `0 < h` (`main.tex:256`). -/
theorem courantNumber_nonneg {Λ dt h : ℝ} (hΛ : 0 ≤ Λ) (hdt : 0 ≤ dt) (hh : 0 < h) :
    0 ≤ courantNumber Λ dt h := by rw [courantNumber_def]; positivity

private lemma cfl_adv_term_eq {cfl : ℝ} {k : ℕ} {h Λ : ℝ} (hh : 0 < h) (hk : 1 ≤ k) :
    cfl / (k : ℝ) ^ 2 * h * ((k : ℝ) ^ 2 / h * Λ) = Λ * cfl := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hh_ne : h ≠ 0 := hh.ne'; have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp [hh_ne, hk_ne]

/-- **Adaptive CFL Courant Bound**: under `0 < cfl`, `0 < h`, `1 ≤ k`, `0 ≤ Λ`, `0 ≤ μMax`, and
`0 < Λ ∨ 0 < μMax`, `C = Λ Δt / h ≤ cfl / k^2` (`main.tex:251–256`). -/
theorem courantNumber_cflTimeStep_le_cfl_div_sq {cfl : ℝ} {k : ℕ} {h Λ μMax : ℝ}
    (hcfl : 0 < cfl) (hh : 0 < h) (hk : 1 ≤ k) (hΛ : 0 ≤ Λ) (hμ : 0 ≤ μMax)
    (hpos : 0 < Λ ∨ 0 < μMax) :
    courantNumber Λ (cflTimeStep cfl k h Λ μMax) h ≤ cfl / (k : ℝ) ^ 2 := by
  have hden := cflDenom_pos hh hk hΛ hμ hpos
  rw [courantNumber_def, cflTimeStep_def, div_le_iff₀ hh,
    show Λ * (cfl / cflDenom k h Λ μMax) = (Λ * cfl) / cflDenom k h Λ μMax by ring,
    div_le_iff₀ hden, cflDenom_def]
  have hvisc_nn : 0 ≤ cfl / (k : ℝ) ^ 2 * h * ((k : ℝ) ^ 4 / h ^ 2 * μMax) := by positivity
  linarith [cfl_adv_term_eq (cfl := cfl) (Λ := Λ) hh hk]
/-- **Inviscid Courant Saturation**: when `μMax = 0` and `0 < Λ`, `courantNumber` at `cflTimeStep`
equals `cfl / k^2` identically. -/
theorem courantNumber_cflTimeStep_eq_cfl_div_sq_of_zero_visc (cfl : ℝ) {k : ℕ} {h Λ : ℝ}
    (hh : 0 < h) (hk : 1 ≤ k) (hΛ : 0 < Λ) :
    courantNumber Λ (cflTimeStep cfl k h Λ 0) h = cfl / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hh_ne : h ≠ 0 := hh.ne'; have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; have hΛ_ne : Λ ≠ 0 := hΛ.ne'
  rw [courantNumber_def, cflTimeStep_def, cflDenom_def]; field_simp [hh_ne, hk_ne, hΛ_ne]; ring
/-- **Strict Viscous Courant Reduction**: when `0 < cfl`, `0 < h`, `1 ≤ k`, `0 < Λ`, and
`0 < μMax`, positive artificial viscosity strictly reduces the Courant number below `cfl / k^2`. -/
theorem courantNumber_cflTimeStep_lt_cfl_div_sq_of_pos_visc {cfl : ℝ} {k : ℕ} {h Λ μMax : ℝ}
    (hcfl : 0 < cfl) (hh : 0 < h) (hk : 1 ≤ k) (hΛ : 0 < Λ) (hμ : 0 < μMax) :
    courantNumber Λ (cflTimeStep cfl k h Λ μMax) h < cfl / (k : ℝ) ^ 2 := by
  have hden := cflDenom_pos hh hk hΛ.le hμ.le (Or.inl hΛ)
  rw [courantNumber_def, cflTimeStep_def, div_lt_iff₀ hh,
    show Λ * (cfl / cflDenom k h Λ μMax) = (Λ * cfl) / cflDenom k h Λ μMax by ring,
    div_lt_iff₀ hden, cflDenom_def]
  have hvisc_pos : 0 < cfl / (k : ℝ) ^ 2 * h * ((k : ℝ) ^ 4 / h ^ 2 * μMax) := by positivity
  linarith [cfl_adv_term_eq (cfl := cfl) (Λ := Λ) hh hk]
/-- **Vanishing-Timestep Blow-Up Limit (`main.tex:523`)**: for fixed `cfl`, `0 < h`, `1 ≤ k`, and
`Λ`, sending `μMax → +∞` drives `cflTimeStep cfl k h Λ μMax → 0`. -/
theorem tendsto_cflTimeStep_atTop_nhds_zero (cfl : ℝ) {k : ℕ} {h : ℝ} (hh : 0 < h)
    (hk : 1 ≤ k) (Λ : ℝ) : Tendsto (fun μMax ↦ cflTimeStep cfl k h Λ μMax) atTop (nhds 0) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcoeff_pos : 0 < (k : ℝ) ^ 4 / h ^ 2 := by positivity
  have hden_atTop : Tendsto (fun μMax ↦ cflDenom k h Λ μMax) atTop atTop := by
    simp only [cflDenom_def]
    exact tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop hcoeff_pos tendsto_id)
  simpa only [cflTimeStep_def] using tendsto_const_nhds.div_atTop hden_atTop
/-- **SSPRK3 Preservation of Linear Invariants**: for any real vector space `E`, linear functional
`ℓ : E →ₗ[ℝ] ℝ`, and semi-discrete RHS `F : E → E` with `∀ u, ℓ (F u) = 0`, all stages `0 ≤ i ≤ 3`
(and the full step `i = 3`) of `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F dt u` conserve
`ℓ`. -/
theorem shuOsherStages_rk3_preserves_linearInvariant {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {F : E → E} (hF : ∀ u : E, ℓ (F u) = 0) (dt : ℝ) (u : E) :
    (∀ i ≤ 3, ℓ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F dt u i) = ℓ u) ∧
      ℓ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F dt u 3) = ℓ u := by
  have h1 := shuOsherRK3Tableau_isStageSolution F dt u
  rw [ButcherTableau.isStageSolution_iff_forall] at h1
  have hstage : ∀ j : Fin 3, ℓ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F dt u j) = ℓ u :=
    fun j ↦ by rw [← h1 j, map_add, map_smul, map_sum]; simp [hF]
  have hout : ℓ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F dt u 3) = ℓ u := by
    rw [shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply, map_add, map_smul, map_sum]
    simp [hF]
  refine ⟨fun i hi ↦ ?_, hout⟩
  interval_cases i <;> [exact hstage 0; exact hstage 1; exact hstage 2; exact hout]

end CFLAndSSPRK3

end Papers.arxiv_2402_16517
