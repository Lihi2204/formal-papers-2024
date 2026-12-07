module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younes Belkouchi, Jean-Christophe Pesquet,
   Audrey Repetti, Hugues Talbot, "Learning truly monotone operators with applications to
   nonlinear inverse problems", arXiv:2404.00390 (v2), https://arxiv.org/abs/2404.00390v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.Halpern
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Learning Truly Monotone Operators

Core mathematical problem formulations, operators, spectral quantities, regularization penalties,
measurement models, and smoothed total variation definitions for Belkouchi, Pesquet, Repetti, and
Talbot, *Learning truly monotone operators with applications to nonlinear inverse problems*
(`arXiv:2404.00390v2`), stated on canonical Euclidean, monotone-operator, subdifferential,
Gâteaux-derivative, and Hermitian-matrix carriers.

## Main declarations

- Monotone inclusion problems & projected FBF iteration:
  `Papers.arxiv_2404_00390.IsMainInclusionSol`,
  `Papers.arxiv_2404_00390.IsTsengInclusionSol`,
  `Papers.arxiv_2404_00390.IsProjectedFBFSeq`.
- Spectral & Jacobian quantities and training penalty:
  `Papers.arxiv_2404_00390.maxAbsEigenvalue`,
  `Papers.arxiv_2404_00390.jacobianMatrix`,
  `Papers.arxiv_2404_00390.symmJacobian`,
  `Papers.arxiv_2404_00390.monotonePenalty`,
  `Papers.arxiv_2404_00390.penalSet`.
- Nonlinear inverse problems, saturation & smoothed total variation:
  `Papers.arxiv_2404_00390.IsDirectInverseSol`,
  `Papers.arxiv_2404_00390.IsLeastSquaresInverseSol`,
  `Papers.arxiv_2404_00390.saturationScalar`,
  `Papers.arxiv_2404_00390.saturationOp`,
  `Papers.arxiv_2404_00390.measurementOp`,
  `Papers.arxiv_2404_00390.measurementAff`,
  `Papers.arxiv_2404_00390.measurementLin`,
  `Papers.arxiv_2404_00390.smoothTV`,
  `Papers.arxiv_2404_00390.smoothTVGradRepaired`,
  `Papers.arxiv_2404_00390.smoothTVGradPaper`.

## Source correspondence

Corresponds to `arXiv:2404.00390v2` (`main_learning_monotone.tex`):
- `\label{prob:main}`, `\eqref{e:incmain}`: `IsMainInclusionSol`.
- `\label{prob:difincT}`, `\eqref{e:difincT}`: `IsTsengInclusionSol`.
- `\label{a:FBF}`, `\label{a:FBF-pnp}`: `IsProjectedFBFSeq`.
- Section 1 Notation & Section 3.1–3.2 (`\eqref{e:penalizationraw}`): `maxAbsEigenvalue`,
  `jacobianMatrix`, `symmJacobian`, `monotonePenalty`, `penalSet`.
- Section 4.1–4.2 (`\eqref{e:generalF}`, `\eqref{e:generalFaff}`, `\eqref{e:generalFlinear}`,
  `\eqref{e:maininverse}`, `\eqref{e:maininverse-leastsquares}`): `measurementOp`,
  `measurementAff`, `measurementLin`, `IsDirectInverseSol`, `IsLeastSquaresInverseSol`.
- Appendix A (`\label{Sec:SaturationFunction}`, `\eqref{e:SaturationUpsilonDef}`):
  `saturationScalar`, `saturationOp`.
- Appendix C: `smoothTV`, `smoothTVGradRepaired`, `smoothTVGradPaper`.

## Formalization Notes

Appendix C (`main_learning_monotone.tex:2307`) places the normalization denominator outside the
adjoint operators in the smoothed TV gradient formula (`smoothTVGradPaper`); the exact gradient is
`smoothTVGradRepaired` (disproved and repaired in `ModelsAndSmoothTV.lean`, documented in
`README.md#formalization-notes`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00390

/-! ### Monotone Inclusion Problems and Projected FBF Iteration -/

section InclusionProblems

/-- Solution predicate for the constrained monotone inclusion problem
$0 \in A(\hat{x}) + \partial h(\hat{x}) + N_C(\hat{x})$ on $\mathbb{R}^n$. -/
def IsMainInclusionSol {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈
    MonotoneOperator.opAdd
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun A)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ (h x : EReal))))
      (VariationalAnalysis.convexNormalCone C) xHat

/-- Definitional unfolding of `IsMainInclusionSol`. -/
theorem isMainInclusionSol_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsMainInclusionSol C h A xHat =
      ((0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun A)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (fun x ↦ (h x : EReal))))
          (VariationalAnalysis.convexNormalCone C) xHat) := rfl

/-- Characterization of `IsMainInclusionSol`. -/
@[simp, grind =]
theorem isMainInclusionSol_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xHat : EuclideanSpace ℝ (Fin n)} :
    IsMainInclusionSol C h A xHat ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun A)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (fun x ↦ (h x : EReal))))
          (VariationalAnalysis.convexNormalCone C) xHat := Iff.rfl

/-- Solution predicate for Tseng's composite monotone inclusion problem:
$\hat{x} \in C$ and $0 \in B(\hat{x}) + \partial f(\hat{x})$ on $\mathbb{R}^n$. -/
def IsTsengInclusionSol {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EReal)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  xHat ∈ C ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      MonotoneOperator.opAdd (MonotoneOperator.ofFun B)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) xHat

/-- Definitional unfolding of `IsTsengInclusionSol`. -/
theorem isTsengInclusionSol_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EReal)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsTsengInclusionSol C f B xHat =
      (xHat ∈ C ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          MonotoneOperator.opAdd (MonotoneOperator.ofFun B)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) xHat) := rfl

/-- Characterization of `IsTsengInclusionSol`. -/
@[simp, grind =]
theorem isTsengInclusionSol_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xHat : EuclideanSpace ℝ (Fin n)} :
    IsTsengInclusionSol C f B xHat ↔
      xHat ∈ C ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          MonotoneOperator.opAdd (MonotoneOperator.ofFun B)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) xHat := Iff.rfl

/-- Projected forward–backward–forward iteration:
$a_k = A(x_k) + \nabla h(x_k)$, $z_k = P_C(x_k - \gamma_k a_k)$, and
$x_{k+1} = P_C(z_k - \gamma_k(A(z_k) + \nabla h(z_k) - a_k))$. -/
def IsProjectedFBFSeq {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ : ℕ → ℝ) (x z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ,
    let a := A (x k) + gradient h (x k)
    z k = Metric.nearestPointProj C (x k - γ k • a) ∧
    x (k + 1) = Metric.nearestPointProj C (z k - γ k • (A (z k) + gradient h (z k) - a))

/-- Definitional unfolding of `IsProjectedFBFSeq`. -/
theorem isProjectedFBFSeq_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ : ℕ → ℝ) (x z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsProjectedFBFSeq C h A γ x z =
      (∀ k : ℕ,
        z k = Metric.nearestPointProj C (x k - γ k • (A (x k) + gradient h (x k))) ∧
        x (k + 1) = Metric.nearestPointProj C
          (z k - γ k • (A (z k) + gradient h (z k) - (A (x k) + gradient h (x k))))) := rfl

/-- Characterization of `IsProjectedFBFSeq`. -/
@[simp, grind =]
theorem isProjectedFBFSeq_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℕ → ℝ} {x z : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsProjectedFBFSeq C h A γ x z ↔
      ∀ k : ℕ,
        z k = Metric.nearestPointProj C (x k - γ k • (A (x k) + gradient h (x k))) ∧
        x (k + 1) = Metric.nearestPointProj C
          (z k - γ k • (A (z k) + gradient h (z k) - (A (x k) + gradient h (x k)))) := Iff.rfl

end InclusionProblems

/-! ### Spectral Quantities, Jacobians, and Monotonicity Penalty -/

section SpectralAndPenalty

/-- Maximum absolute value $\overline{\lambda}_{\max}(M) = \max_i |\lambda_i(M)|$ of the real
eigenvalues of a Hermitian matrix $M$ on a nonempty finite index type. -/
noncomputable def maxAbsEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ |hM.eigenvalues i|)

/-- Definitional unfolding of `maxAbsEigenvalue`. -/
theorem maxAbsEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    maxAbsEigenvalue hM =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ |hM.eigenvalues i|) := rfl

/-- Standard Euclidean basis matrix representation of a continuous linear map on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def jacobianMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix L =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap := rfl

/-- Symmetric part $J^{\mathrm{s}} = \frac{1}{2}(J + J^\top)$ of the Jacobian matrix of a
continuous linear map `L` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def symmJacobian {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.symmPart (jacobianMatrix L)

/-- Definitional unfolding of `symmJacobian`. -/
theorem symmJacobian_def {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    symmJacobian L = Matrix.symmPart (jacobianMatrix L) := rfl

/-- `symmJacobian L` is always Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_symmJacobian {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (symmJacobian L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symmPart (jacobianMatrix L))

/-- Monotonicity training penalty $\mathcal{P}(T, \varepsilon, x) =
-\min\{1 + \lambda_{\min}(J_{R_T}^{\mathrm{s}}(x)), \varepsilon\}$ for a Gâteaux-differentiable
operator $T$ on $\mathbb{R}^n$ ($n \ge 1$) with reflected operator $R_T = 2T - \mathrm{Id}$. -/
noncomputable def monotonePenalty {n : ℕ} [NeZero n]
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -min (1 + (isHermitian_symmJacobian
      (gateauxDeriv ℝ (Optimization.reflectOp T) x)).minEigenvalue) ε

/-- Definitional unfolding of `monotonePenalty`. -/
theorem monotonePenalty_def {n : ℕ} [NeZero n]
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    monotonePenalty T ε x =
      -min (1 + (isHermitian_symmJacobian
        (gateauxDeriv ℝ (Optimization.reflectOp T) x)).minEigenvalue) ε := rfl

/-- Convex-combination penalization dataset
$\mathbb{D}_{\mathrm{penal}} = \{\nu x + (1 - \nu) y \mid (x, y) \in \mathbb{D}_{\mathrm{train}},
\nu \in [0, 1]\}$. -/
def penalSet {n : ℕ}
    (Dtrain : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {xTilde | ∃ p ∈ Dtrain, ∃ ν ∈ Set.Icc (0 : ℝ) 1, xTilde = ν • p.1 + (1 - ν) • p.2}

/-- Definitional unfolding of `penalSet`. -/
theorem penalSet_def {n : ℕ}
    (Dtrain : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    penalSet Dtrain =
      {xTilde | ∃ p ∈ Dtrain, ∃ ν ∈ Set.Icc (0 : ℝ) 1, xTilde = ν • p.1 + (1 - ν) • p.2} := rfl

/-- Membership characterization for `penalSet`. -/
@[simp, grind =]
theorem mem_penalSet_iff {n : ℕ}
    {Dtrain : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {xTilde : EuclideanSpace ℝ (Fin n)} :
    xTilde ∈ penalSet Dtrain ↔
      ∃ p ∈ Dtrain, ∃ ν ∈ Set.Icc (0 : ℝ) 1, xTilde = ν • p.1 + (1 - ν) • p.2 := Iff.rfl

end SpectralAndPenalty

/-! ### Nonlinear Inverse Problems, Saturation Model, and Smoothed Total Variation -/

section InverseProblemAndModels

/-- Direct regularized monotone inclusion problem for nonlinear inversion:
$0 \in F_\theta(\hat{x}) - y + \varrho \nabla r(\hat{x}) + N_C(\hat{x})$. -/
def IsDirectInverseSol {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (ϱ : ℝ) (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈
    MonotoneOperator.opAdd
      (MonotoneOperator.ofFun (fun x ↦ Fθ x - y + ϱ • gradient r x))
      (VariationalAnalysis.convexNormalCone C) xHat

/-- Definitional unfolding of `IsDirectInverseSol`. -/
theorem isDirectInverseSol_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (ϱ : ℝ) (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsDirectInverseSol C Fθ y ϱ r xHat =
      ((0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (MonotoneOperator.ofFun (fun x ↦ Fθ x - y + ϱ • gradient r x))
          (VariationalAnalysis.convexNormalCone C) xHat) := rfl

/-- Characterization of `IsDirectInverseSol`. -/
@[simp, grind =]
theorem isDirectInverseSol_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} :
    IsDirectInverseSol C Fθ y ϱ r xHat ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (MonotoneOperator.ofFun (fun x ↦ Fθ x - y + ϱ • gradient r x))
          (VariationalAnalysis.convexNormalCone C) xHat := Iff.rfl

/-- Least-squares regularized monotone inclusion problem:
$0 \in (F^{\mathrm{lin}})^\top F_\theta(\tilde{x}) - (F^{\mathrm{lin}})^\top y +
\varrho \nabla r(\tilde{x}) + N_C(\tilde{x})$. -/
def IsLeastSquaresInverseSol {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (ϱ : ℝ) (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xTilde : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈
    MonotoneOperator.opAdd
      (MonotoneOperator.ofFun
        (fun x ↦ Flin.adjoint (Fθ x) - Flin.adjoint y + ϱ • gradient r x))
      (VariationalAnalysis.convexNormalCone C) xTilde

/-- Definitional unfolding of `IsLeastSquaresInverseSol`. -/
theorem isLeastSquaresInverseSol_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (ϱ : ℝ) (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xTilde : EuclideanSpace ℝ (Fin n)) :
    IsLeastSquaresInverseSol C Flin Fθ y ϱ r xTilde =
      ((0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (MonotoneOperator.ofFun
            (fun x ↦ Flin.adjoint (Fθ x) - Flin.adjoint y + ϱ • gradient r x))
          (VariationalAnalysis.convexNormalCone C) xTilde) := rfl

/-- Characterization of `IsLeastSquaresInverseSol`. -/
@[simp, grind =]
theorem isLeastSquaresInverseSol_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xTilde : EuclideanSpace ℝ (Fin n)} :
    IsLeastSquaresInverseSol C Flin Fθ y ϱ r xTilde ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (MonotoneOperator.ofFun
            (fun x ↦ Flin.adjoint (Fθ x) - Flin.adjoint y + ϱ • gradient r x))
          (VariationalAnalysis.convexNormalCone C) xTilde := Iff.rfl

/-- Scalar saturation function $\psi_\delta(x) = \frac{\tanh(\delta(2x - 1)) + 1}{2}$. -/
noncomputable def saturationScalar (δ x : ℝ) : ℝ :=
  (Real.tanh (δ * (2 * x - 1)) + 1) / 2

/-- Definitional unfolding of `saturationScalar`. -/
theorem saturationScalar_def (δ x : ℝ) :
    saturationScalar δ x = (Real.tanh (δ * (2 * x - 1)) + 1) / 2 := rfl

/-- Coordinatewise saturation operator $S_\delta : \mathbb{R}^n \to \mathbb{R}^n$ with
$(S_\delta(x))_i = \psi_\delta(x_i)$. -/
noncomputable def saturationOp {n : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ saturationScalar δ (x.ofLp i)

/-- Definitional unfolding of `saturationOp`. -/
theorem saturationOp_def {n : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    saturationOp δ x = WithLp.toLp 2 fun i : Fin n ↦ saturationScalar δ (x.ofLp i) := rfl

/-- Coordinate evaluation of `saturationOp`. -/
@[simp, grind =]
theorem saturationOp_apply {n : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (saturationOp δ x).ofLp i = saturationScalar δ (x.ofLp i) := rfl

/-- Nonlinear composite measurement operator $F(x) = \frac{1}{K} \sum_{k=1}^K S_\delta(L_k x)$. -/
noncomputable def measurementOp {n K : ℕ} (δ : ℝ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 / (K : ℝ)) • ∑ k : Fin K, saturationOp δ (L k x)

/-- Definitional unfolding of `measurementOp`. -/
theorem measurementOp_def {n K : ℕ} (δ : ℝ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    measurementOp δ L x = (1 / (K : ℝ)) • ∑ k : Fin K, saturationOp δ (L k x) := rfl

/-- Linear approximation $F^{\mathrm{lin}}(x) = \frac{\delta}{K} \sum_{k=1}^K L_k x$ as a
continuous linear map on $\mathbb{R}^n$. -/
noncomputable def measurementLin {n K : ℕ} (δ : ℝ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (δ / (K : ℝ)) • ∑ k : Fin K, L k

/-- Definitional unfolding of `measurementLin`. -/
theorem measurementLin_def {n K : ℕ} (δ : ℝ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    measurementLin δ L = (δ / (K : ℝ)) • ∑ k : Fin K, L k := rfl

/-- Pointwise evaluation of `measurementLin`. -/
@[simp, grind =]
theorem measurementLin_apply {n K : ℕ} (δ : ℝ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    measurementLin δ L x = (δ / (K : ℝ)) • ∑ k : Fin K, L k x := by
  simp [measurementLin_def]

/-- First-order affine approximation
$F^{\mathrm{aff}}(x) = \frac{\delta}{K} \sum_{k=1}^K L_k x + \frac{1 - \delta}{2} \mathbf{1}$. -/
noncomputable def measurementAff {n K : ℕ} (δ : ℝ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  measurementLin δ L x + WithLp.toLp 2 (fun _ : Fin n ↦ (1 - δ) / 2)

/-- Definitional unfolding of `measurementAff`. -/
theorem measurementAff_def {n K : ℕ} (δ : ℝ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    measurementAff δ L x =
      measurementLin δ L x + WithLp.toLp 2 (fun _ : Fin n ↦ (1 - δ) / 2) := rfl

/-- Smoothed total variation regularization
$r(x) = \sum_{i=1}^n \sqrt{[\nabla_h x]_i^2 + [\nabla_v x]_i^2 + \varepsilon}$. -/
noncomputable def smoothTV {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε)

/-- Definitional unfolding of `smoothTV`. -/
theorem smoothTV_def {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothTV Dh Dv ε x =
      ∑ i : Fin n, Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε) := rfl

/-- Exact gradient of the smoothed total variation functional `smoothTV`:
$\nabla r(x) = \nabla_h^\top(D^{-1} \nabla_h x) + \nabla_v^\top(D^{-1} \nabla_v x)$, where
$D_i(x) = \sqrt{[\nabla_h x]_i^2 + [\nabla_v x]_i^2 + \varepsilon}$. -/
noncomputable def smoothTVGradRepaired {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Dh.adjoint (WithLp.toLp 2 fun i : Fin n ↦
      (Dh x).ofLp i / Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε)) +
    Dv.adjoint (WithLp.toLp 2 fun i : Fin n ↦
      (Dv x).ofLp i / Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε))

/-- Definitional unfolding of `smoothTVGradRepaired`. -/
theorem smoothTVGradRepaired_def {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothTVGradRepaired Dh Dv ε x =
      Dh.adjoint (WithLp.toLp 2 fun i : Fin n ↦
          (Dh x).ofLp i / Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε)) +
        Dv.adjoint (WithLp.toLp 2 fun i : Fin n ↦
          (Dv x).ofLp i / Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε)) := rfl

/-- Variant smoothed total variation gradient expression dividing by
$\sqrt{[\nabla_h x]_i^2 + [\nabla_v x]_i^2 + \varepsilon}$ outside the adjoint operators. -/
noncomputable def smoothTVGradPaper {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (Dh.adjoint (Dh x) + Dv.adjoint (Dv x)).ofLp i /
      Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε)

/-- Definitional unfolding of `smoothTVGradPaper`. -/
theorem smoothTVGradPaper_def {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothTVGradPaper Dh Dv ε x =
      WithLp.toLp 2 fun i : Fin n ↦
        (Dh.adjoint (Dh x) + Dv.adjoint (Dv x)).ofLp i /
          Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε) := rfl

/-- Coordinate evaluation of `smoothTVGradPaper`. -/
@[simp, grind =]
theorem smoothTVGradPaper_apply {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (smoothTVGradPaper Dh Dv ε x).ofLp i =
      (Dh.adjoint (Dh x) + Dv.adjoint (Dv x)).ofLp i /
        Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε) := rfl

end InverseProblemAndModels

end Papers.arxiv_2404_00390
