module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v3), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LaxPair
public import PaperLib.Analysis.PDE.ZeroCurvature
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Shared Definitions for `arXiv:2404.18247v3`

Shared mathematical definitions and basic API for the 2D dimensional reduction, modified
Breitenlohner–Maison linear system, 1D effective Lagrangians and Hamiltonians, and explicit Lax
pairs in Cardoso–Mayorga Peña–Nampuri (`arXiv:2404.18247v3`).

## Main declarations

- `Papers.arxiv_2404_18247.hodgeStar2D`: 2D Hodge star operator with signature parameter
  `lam` (`lam ^ 2 = 1`).
- `Papers.arxiv_2404_18247.curvature2D`, `Papers.arxiv_2404_18247.divCurrent2D`,
  `Papers.arxiv_2404_18247.potential2D`: 2D gauge curvature, covariant divergence residual, and
  potential `calV = rhot * exp(twoSigma) * W`.
- `Papers.arxiv_2404_18247.FlatFieldEqs2D`: flat 2D metric equations of motion.
- `Papers.arxiv_2404_18247.bmSpectralCurve`, `Papers.arxiv_2404_18247.bmTauReal`,
  `Papers.arxiv_2404_18247.bmOpL`, `Papers.arxiv_2404_18247.bmOpM`,
  `Papers.arxiv_2404_18247.modBmOpM`: Breitenlohner–Maison spectral curve and differential Lax
  operators for `V = 0` and `V ≠ 0`.
- `Papers.arxiv_2404_18247.cosetMatrixSL2`: `SL(2, ℝ)/SO(2)` symmetric space matrix `M(Δ, B̃)`.
- `Papers.arxiv_2404_18247.noScalarLagrangian`, `Papers.arxiv_2404_18247.noScalarHamiltonian`,
  `Papers.arxiv_2404_18247.oneScalarLagrangian`,
  `Papers.arxiv_2404_18247.oneScalarHamiltonian`: effective 1D Lagrangians and Hamiltonians on
  `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v3`):
  Sections 2, 2.1, 3, 4, 5, and Appendices A and B.
-/

public section

namespace Papers.arxiv_2404_18247

open Matrix

/-! ### 1. 2D Hodge Star, Curvature, and Field Equations -/

section TwoDimReduction

/-- The 2D Hodge star on a 1-form `(ω_ρ, ω_v)` with metric `ds₂² = lam dρ² + dv²` (`lam = ±1`),
defined by `⋆ dρ = -lam dv`, `⋆ dv = dρ`. -/
def hodgeStar2D {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (lam : R) (ω : E × E) : E × E :=
  (ω.2, -(lam • ω.1))

theorem hodgeStar2D_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (lam : R) (ω : E × E) :
    hodgeStar2D lam ω = (ω.2, -(lam • ω.1)) := by
  rfl

@[simp]
theorem hodgeStar2D_fst {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (lam : R) (ω : E × E) :
    (hodgeStar2D lam ω).1 = ω.2 := by
  rfl

@[simp]
theorem hodgeStar2D_snd {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (lam : R) (ω : E × E) :
    (hodgeStar2D lam ω).2 = -(lam • ω.1) := by
  rfl

/-- Componentwise 2D gauge curvature `F_{ρv} = ∂_ρ A_v - ∂_v A_ρ + [A_ρ, A_v]`. -/
def curvature2D {ι R : Type*} [Fintype ι] [CommRing R]
    (A_ρ A_v A_v_ρ A_ρ_v : Matrix ι ι R) : Matrix ι ι R :=
  A_v_ρ - A_ρ_v + adCommutator A_ρ A_v

theorem curvature2D_def {ι R : Type*} [Fintype ι] [CommRing R]
    (A_ρ A_v A_v_ρ A_ρ_v : Matrix ι ι R) :
    curvature2D A_ρ A_v A_v_ρ A_ρ_v = A_v_ρ - A_ρ_v + adCommutator A_ρ A_v := by
  rfl

/-- Covariant 2D divergence expression
`lam ∂_ρ A_ρ + ∂_v A_v + (lam ∂_ρ rhot / rhot) A_ρ + (∂_v rhot / rhot) A_v`. -/
noncomputable def divCurrent2D {ι R : Type*} [Field R]
    (lam rhot rhot_ρ rhot_v : R) (A_ρ A_v A_ρ_ρ A_v_v : Matrix ι ι R) : Matrix ι ι R :=
  lam • A_ρ_ρ + A_v_v + (lam * rhot_ρ / rhot) • A_ρ + (rhot_v / rhot) • A_v

theorem divCurrent2D_def {ι R : Type*} [Field R]
    (lam rhot rhot_ρ rhot_v : R) (A_ρ A_v A_ρ_ρ A_v_v : Matrix ι ι R) :
    divCurrent2D lam rhot rhot_ρ rhot_v A_ρ A_v A_ρ_ρ A_v_v =
      lam • A_ρ_ρ + A_v_v + (lam * rhot_ρ / rhot) • A_ρ + (rhot_v / rhot) • A_v := by
  rfl

/-- 2D effective potential `calV(rhot, twoSigma, W) = rhot * exp(twoSigma) * W`. -/
noncomputable def potential2D (rhot twoSigma W : ℝ) : ℝ :=
  rhot * Real.exp twoSigma * W

theorem potential2D_def (rhot twoSigma W : ℝ) :
    potential2D rhot twoSigma W = rhot * Real.exp twoSigma * W := by
  rfl

/-- Partial derivative `∂_ρ f(ρ, v)` of a two-variable function at `(ρ, v)`. -/
noncomputable def partialRho {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) (ρ v : ℝ) : F :=
  deriv (fun x ↦ f x v) ρ

theorem partialRho_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) (ρ v : ℝ) :
    partialRho f ρ v = deriv (fun x ↦ f x v) ρ := by
  rfl

/-- Partial derivative `∂_v f(ρ, v)` of a two-variable function at `(ρ, v)`. -/
noncomputable def partialV {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) (ρ v : ℝ) : F :=
  deriv (fun y ↦ f ρ y) v

theorem partialV_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) (ρ v : ℝ) :
    partialV f ρ v = deriv (fun y ↦ f ρ y) v := by
  rfl

/-- Componentwise `ρ`-partial derivative `∂_ρ A(ρ, v)` of a matrix field. -/
noncomputable def matPartialRho {m n 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] (A : ℝ → ℝ → Matrix m n 𝕜) (ρ v : ℝ) : Matrix m n 𝕜 :=
  entrywiseDeriv (fun x ↦ A x v) ρ

theorem matPartialRho_def {m n 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] (A : ℝ → ℝ → Matrix m n 𝕜) (ρ v : ℝ) :
    matPartialRho A ρ v = entrywiseDeriv (fun x ↦ A x v) ρ := by
  rfl

/-- Componentwise `v`-partial derivative `∂_v A(ρ, v)` of a matrix field. -/
noncomputable def matPartialV {m n 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] (A : ℝ → ℝ → Matrix m n 𝕜) (ρ v : ℝ) : Matrix m n 𝕜 :=
  entrywiseDeriv (fun y ↦ A ρ y) v

theorem matPartialV_def {m n 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] (A : ℝ → ℝ → Matrix m n 𝕜) (ρ v : ℝ) :
    matPartialV A ρ v = entrywiseDeriv (fun y ↦ A ρ y) v := by
  rfl

/-- Flat-metric 2D field equations (Appendix A) for 2D fields `(rhot, twoSigma, calV)` and
matrix currents `(A_ρ, A_v)` at `(ρ, v)` with standing nondegeneracy `rhot ρ v ≠ 0`. -/
structure FlatFieldEqs2D {ι : Type*} [Fintype ι] (lam : ℝ)
    (rhot twoSigma calV : ℝ → ℝ → ℝ) (A_ρ A_v : ℝ → ℝ → Matrix ι ι ℝ)
    (ρ v : ℝ) : Prop where
  /-- Standing nondegeneracy condition `rhot ρ v ≠ 0`. -/
  rhot_ne_zero : rhot ρ v ≠ 0
  /-- Scalar dilaton equation `lam ∂_ρ² rhot + ∂_v² rhot = -calV`. -/
  eqRhot :
    lam * partialRho (partialRho rhot) ρ v + partialV (partialV rhot) ρ v = -calV ρ v
  /-- Conformal factor equation
  `lam ∂_ρ²(2Σ) + ∂_v²(2Σ) = -(1/4) Tr(lam A_ρ² + A_v²) - calV / rhot`. -/
  eqSigma :
    lam * partialRho (partialRho twoSigma) ρ v + partialV (partialV twoSigma) ρ v =
      -(1 / 4 : ℝ) * (lam • (A_ρ ρ v * A_ρ ρ v) + A_v ρ v * A_v ρ v).trace -
        calV ρ v / rhot ρ v
  /-- `(ρ, ρ)` Einstein constraint equation. -/
  eqRhoRho :
    partialRho rhot ρ v * partialRho twoSigma ρ v -
        lam * partialV rhot ρ v * partialV twoSigma ρ v +
        2 * lam * partialV (partialV rhot) ρ v -
        (1 / 4 : ℝ) * rhot ρ v * (A_ρ ρ v * A_ρ ρ v - lam • (A_v ρ v * A_v ρ v)).trace +
        lam * calV ρ v = 0
  /-- `(v, v)` Einstein constraint equation. -/
  eqVV :
    partialV rhot ρ v * partialV twoSigma ρ v -
        lam * partialRho rhot ρ v * partialRho twoSigma ρ v +
        2 * lam * partialRho (partialRho rhot) ρ v -
        (1 / 4 : ℝ) * rhot ρ v * (A_v ρ v * A_v ρ v - lam • (A_ρ ρ v * A_ρ ρ v)).trace +
        calV ρ v = 0
  /-- `(ρ, v)` Einstein constraint equation. -/
  eqRhoV :
    partialRho rhot ρ v * partialV twoSigma ρ v +
        partialV rhot ρ v * partialRho twoSigma ρ v -
        2 * partialRho (partialV rhot) ρ v -
        (1 / 2 : ℝ) * rhot ρ v * (A_ρ ρ v * A_v ρ v).trace = 0

/-- Curved-metric 2D field equations (Appendix A) for symmetric metric `g` with inverse
`ginv`, scalar curvature `R₂`, gradient and covariant Hessian data for `rhot` and `2Σ`, matrix
currents `A : Fin 2 → Matrix ι ι ℝ`, and potential `calV`. -/
structure CurvedFieldEqs2D {ι : Type*} [Fintype ι]
    (g ginv : Matrix (Fin 2) (Fin 2) ℝ) (rhot R₂ calV : ℝ)
    (dRhot dS : Fin 2 → ℝ) (hessRhot hessS : Matrix (Fin 2) (Fin 2) ℝ)
    (A : Fin 2 → Matrix ι ι ℝ) : Prop where
  /-- Standing nondegeneracy `rhot ≠ 0`. -/
  rhot_ne_zero : rhot ≠ 0
  /-- Inverse metric relation `g * ginv = 1`. -/
  metric_inv : g * ginv = 1
  /-- Symmetry `gᵀ = g`. -/
  metric_symm : g.IsSymm
  /-- Dilaton equation `□ rhot = -calV`. -/
  eqRhot : ∑ μ : Fin 2, ∑ ν : Fin 2, ginv μ ν * hessRhot μ ν = -calV
  /-- Conformal factor equation `□(2Σ) = R₂ - (1/4) g^{μν} Tr(A_μ A_ν) - calV / rhot`. -/
  eqSigma :
    ∑ μ : Fin 2, ∑ ν : Fin 2, ginv μ ν * hessS μ ν =
      R₂ - (1 / 4 : ℝ) * ∑ μ : Fin 2, ∑ ν : Fin 2, ginv μ ν * (A μ * A ν).trace -
        calV / rhot
  /-- Curved 2D metric Einstein equations (Appendix A) for all `(μ, ν)`. -/
  eqMetric (μ ν : Fin 2) :
    dRhot μ * dS ν + dRhot ν * dS μ -
        g μ ν * (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * dRhot σ * dS τ) +
        2 * g μ ν * (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * hessRhot σ τ) -
        2 * hessRhot μ ν -
        (1 / 2 : ℝ) * rhot * ((A μ * A ν).trace -
          (1 / 2 : ℝ) * g μ ν *
            (∑ σ : Fin 2, ∑ τ : Fin 2, ginv σ τ * (A σ * A τ).trace)) +
        g μ ν * calV = 0

end TwoDimReduction

/-! ### 2. Spectral Curve and Breitenlohner–Maison Lax Operators -/

section SpectralOperators

/-- Breitenlohner–Maison spectral curve equation
`rhot * τ² + 2 * lam * (ω - vt) * τ - lam * rhot = 0`. -/
def bmSpectralCurve {R : Type*} [CommRing R] (lam rhot vt ω τ : R) : Prop :=
  rhot * τ ^ 2 + 2 * lam * (ω - vt) * τ - lam * rhot = 0

@[simp]
theorem bmSpectralCurve_iff {R : Type*} [CommRing R] (lam rhot vt ω τ : R) :
    bmSpectralCurve lam rhot vt ω τ ↔
      rhot * τ ^ 2 + 2 * lam * (ω - vt) * τ - lam * rhot = 0 := by
  rfl

/-- Real spectral-parameter branches `τ_± = (-lam (ω - vt) ± sqrt((ω - vt)² + lam rhot²)) / rhot`
indexed by `sgn : ℝ` (typically `sgn = 1` or `sgn = -1`). -/
noncomputable def bmTauReal (lam sgn ω rhot vt : ℝ) : ℝ :=
  (-lam * (ω - vt) + sgn * Real.sqrt ((ω - vt) ^ 2 + lam * rhot ^ 2)) / rhot

theorem bmTauReal_def (lam sgn ω rhot vt : ℝ) :
    bmTauReal lam sgn ω rhot vt =
      (-lam * (ω - vt) + sgn * Real.sqrt ((ω - vt) ^ 2 + lam * rhot ^ 2)) / rhot := by
  rfl

/-- Action of the first Breitenlohner–Maison differential operator
`L X = -∂_v X + τ (∂_ρ X + A_ρ X)` in terms of point values and first partials. -/
def bmOpL {ι R : Type*} [Fintype ι] [Ring R]
    (τ : R) (A_ρ X X_ρ X_v : Matrix ι ι R) : Matrix ι ι R :=
  -X_v + τ • (X_ρ + A_ρ * X)

theorem bmOpL_def {ι R : Type*} [Fintype ι] [Ring R]
    (τ : R) (A_ρ X X_ρ X_v : Matrix ι ι R) :
    bmOpL τ A_ρ X X_ρ X_v = -X_v + τ • (X_ρ + A_ρ * X) := by
  rfl

/-- Action of the second Breitenlohner–Maison differential operator (`V = 0`)
`M X = lam ∂_ρ X + τ (∂_v X + A_v X)` in terms of point values and first partials. -/
def bmOpM {ι R : Type*} [Fintype ι] [Ring R]
    (lam τ : R) (A_v X X_ρ X_v : Matrix ι ι R) : Matrix ι ι R :=
  lam • X_ρ + τ • (X_v + A_v * X)

theorem bmOpM_def {ι R : Type*} [Fintype ι] [Ring R]
    (lam τ : R) (A_v X X_ρ X_v : Matrix ι ι R) :
    bmOpM lam τ A_v X X_ρ X_v = lam • X_ρ + τ • (X_v + A_v * X) := by
  rfl

/-- Action of the modified Breitenlohner–Maison differential operator (`V ≠ 0`)
`M_mod X = lam ∂_ρ X + τ ∂_v X + Ω X`. -/
def modBmOpM {ι R : Type*} [Fintype ι] [Ring R]
    (lam τ : R) (Ω X X_ρ X_v : Matrix ι ι R) : Matrix ι ι R :=
  lam • X_ρ + τ • X_v + Ω * X

theorem modBmOpM_def {ι R : Type*} [Fintype ι] [Ring R]
    (lam τ : R) (Ω X X_ρ X_v : Matrix ι ι R) :
    modBmOpM lam τ Ω X X_ρ X_v = lam • X_ρ + τ • X_v + Ω * X := by
  rfl

/-- The `SL(2, ℝ)/SO(2)` symmetric-space representative `M(Δ, B̃)`. -/
noncomputable def cosetMatrixSL2 (Δ Bt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matrixTwo (Δ + Bt ^ 2 / Δ) (Bt / Δ) (Bt / Δ) (1 / Δ)

theorem cosetMatrixSL2_def (Δ Bt : ℝ) :
    cosetMatrixSL2 Δ Bt = matrixTwo (Δ + Bt ^ 2 / Δ) (Bt / Δ) (Bt / Δ) (1 / Δ) := by
  rfl

@[simp]
theorem cosetMatrixSL2_zero_zero (Δ Bt : ℝ) :
    cosetMatrixSL2 Δ Bt 0 0 = Δ + Bt ^ 2 / Δ := by
  simp [cosetMatrixSL2, matrixTwo_zero_zero]

@[simp]
theorem cosetMatrixSL2_zero_one (Δ Bt : ℝ) :
    cosetMatrixSL2 Δ Bt 0 1 = Bt / Δ := by
  simp [cosetMatrixSL2, matrixTwo_zero_one]

@[simp]
theorem cosetMatrixSL2_one_zero (Δ Bt : ℝ) :
    cosetMatrixSL2 Δ Bt 1 0 = Bt / Δ := by
  simp [cosetMatrixSL2, matrixTwo_one_zero]

@[simp]
theorem cosetMatrixSL2_one_one (Δ Bt : ℝ) :
    cosetMatrixSL2 Δ Bt 1 1 = 1 / Δ := by
  simp [cosetMatrixSL2, matrixTwo_one_one]

/-- Radial metric factor `f(r) = 1 - 2 m / r + r² / L²` of `AdS₄`-Schwarzschild. -/
noncomputable def adsSchwarzschildFactor (m L r : ℝ) : ℝ :=
  1 - 2 * m / r + r ^ 2 / L ^ 2

theorem adsSchwarzschildFactor_def (m L r : ℝ) :
    adsSchwarzschildFactor m L r = 1 - 2 * m / r + r ^ 2 / L ^ 2 := by
  rfl

/-- Explicit `AdS₄` radial coordinate transformation `ρ(r)` satisfying `ρ(c) = 0`. -/
noncomputable def adsRhoOfR (L c r : ℝ) : ℝ :=
  Real.log (1 + Real.sqrt (1 + c ^ 2 / L ^ 2)) + Real.log (r / c) -
    Real.log (1 + Real.sqrt (1 + r ^ 2 / L ^ 2))

theorem adsRhoOfR_def (L c r : ℝ) :
    adsRhoOfR L c r =
      Real.log (1 + Real.sqrt (1 + c ^ 2 / L ^ 2)) + Real.log (r / c) -
        Real.log (1 + Real.sqrt (1 + r ^ 2 / L ^ 2)) := by
  rfl

end SpectralOperators

/-! ### 3. Effective 1D Lagrangians and Hamiltonians -/

section Models1D

/-- Two-degree-of-freedom configuration space `ℝ²` as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Config2 := EuclideanSpace ℝ (Fin 2)

/-- Three-degree-of-freedom configuration space `ℝ³` as `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Config3 := EuclideanSpace ℝ (Fin 3)

/-- Effective bulk 1D Lagrangian density for the no-scalar model:
`L(q, v) = -v₀ v₁ + Q₀² / (4 q₁²) - (3 / 4) h₀² q₁²`, where `q = (A, B)` and `v = (A', B')`. -/
noncomputable def noScalarLagrangian (Q₀ h₀ : ℝ) (x : Config2 × Config2) : ℝ :=
  -(x.2 0 * x.2 1) + Q₀ ^ 2 / (4 * (x.1 1) ^ 2) - (3 / 4 : ℝ) * h₀ ^ 2 * (x.1 1) ^ 2

theorem noScalarLagrangian_def (Q₀ h₀ : ℝ) (x : Config2 × Config2) :
    noScalarLagrangian Q₀ h₀ x =
      -(x.2 0 * x.2 1) + Q₀ ^ 2 / (4 * (x.1 1) ^ 2) - (3 / 4 : ℝ) * h₀ ^ 2 * (x.1 1) ^ 2 := by
  rfl

/-- Canonical Hamiltonian for the no-scalar model:
`H(q, p) = -p₀ p₁ - Q₀² / (4 q₁²) + (3 / 4) h₀² q₁²`. -/
noncomputable def noScalarHamiltonian (Q₀ h₀ : ℝ) (z : Config2 × Config2) : ℝ :=
  -(z.2 0 * z.2 1) - Q₀ ^ 2 / (4 * (z.1 1) ^ 2) + (3 / 4 : ℝ) * h₀ ^ 2 * (z.1 1) ^ 2

theorem noScalarHamiltonian_def (Q₀ h₀ : ℝ) (z : Config2 × Config2) :
    noScalarHamiltonian Q₀ h₀ z =
      -(z.2 0 * z.2 1) - Q₀ ^ 2 / (4 * (z.1 1) ^ 2) + (3 / 4 : ℝ) * h₀ ^ 2 * (z.1 1) ^ 2 := by
  rfl

/-- Rescaled no-scalar Lagrangian:
`L(q, v) = v₀² - v₁² + (1 / 4) Q₀² exp(2 q₀) - (3 / 4) h₀² exp(-2 q₀ + 4 q₁)`,
where `q = (U, ψ)`. -/
noncomputable def noScalarRescaledLagrangian (Q₀ h₀ : ℝ) (x : Config2 × Config2) : ℝ :=
  (x.2 0) ^ 2 - (x.2 1) ^ 2 + (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * x.1 0) -
    (3 / 4 : ℝ) * h₀ ^ 2 * Real.exp (-2 * x.1 0 + 4 * x.1 1)

theorem noScalarRescaledLagrangian_def (Q₀ h₀ : ℝ) (x : Config2 × Config2) :
    noScalarRescaledLagrangian Q₀ h₀ x =
      (x.2 0) ^ 2 - (x.2 1) ^ 2 + (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * x.1 0) -
        (3 / 4 : ℝ) * h₀ ^ 2 * Real.exp (-2 * x.1 0 + 4 * x.1 1) := by
  rfl

/-- One-scalar Lagrangian density in `(A, B, C)` coordinates:
`L((A, B, C), (A', B', C')) = -(1/2) A' B' - (1/2) (A' B + A B') C' + (1/2) A B C'²`
`+ Q₀² / (2 B²) - (2 h₀ h₁ B exp C + (1/2) h₀² exp(2 C) + (1/2) h₁² B²)`. -/
noncomputable def oneScalarLagrangian (Q₀ h₀ h₁ : ℝ) (x : Config3 × Config3) : ℝ :=
  -(1 / 2 : ℝ) * x.2 0 * x.2 1 -
    (1 / 2 : ℝ) * (x.2 0 * x.1 1 + x.1 0 * x.2 1) * x.2 2 +
    (1 / 2 : ℝ) * x.1 0 * x.1 1 * (x.2 2) ^ 2 +
    (1 / 2 : ℝ) * Q₀ ^ 2 / (x.1 1) ^ 2 -
    (2 * h₀ * h₁ * x.1 1 * Real.exp (x.1 2) +
      (1 / 2 : ℝ) * h₀ ^ 2 * Real.exp (2 * x.1 2) +
      (1 / 2 : ℝ) * h₁ ^ 2 * (x.1 1) ^ 2)

theorem oneScalarLagrangian_def (Q₀ h₀ h₁ : ℝ) (x : Config3 × Config3) :
    oneScalarLagrangian Q₀ h₀ h₁ x =
      -(1 / 2 : ℝ) * x.2 0 * x.2 1 -
        (1 / 2 : ℝ) * (x.2 0 * x.1 1 + x.1 0 * x.2 1) * x.2 2 +
        (1 / 2 : ℝ) * x.1 0 * x.1 1 * (x.2 2) ^ 2 +
        (1 / 2 : ℝ) * Q₀ ^ 2 / (x.1 1) ^ 2 -
        (2 * h₀ * h₁ * x.1 1 * Real.exp (x.1 2) +
          (1 / 2 : ℝ) * h₀ ^ 2 * Real.exp (2 * x.1 2) +
          (1 / 2 : ℝ) * h₁ ^ 2 * (x.1 1) ^ 2) := by
  rfl

/-- Canonical Hamiltonian for the one-scalar model in `(A, B, C)` phase-space coordinates. -/
noncomputable def oneScalarHamiltonian (Q₀ h₀ h₁ : ℝ) (z : Config3 × Config3) : ℝ :=
  -(3 / 2 : ℝ) * z.2 0 * z.2 1 +
    (z.1 0 * z.2 0 * (z.1 0 * z.2 0 - 2 * z.2 2) +
      z.1 1 * z.2 1 * (z.1 1 * z.2 1 - 2 * z.2 2) + (z.2 2) ^ 2) /
      (4 * z.1 0 * z.1 1) -
    Q₀ ^ 2 / (2 * (z.1 1) ^ 2) +
    (2 * h₀ * h₁ * z.1 1 * Real.exp (z.1 2) +
      (1 / 2 : ℝ) * h₀ ^ 2 * Real.exp (2 * z.1 2) +
      (1 / 2 : ℝ) * h₁ ^ 2 * (z.1 1) ^ 2)

theorem oneScalarHamiltonian_def (Q₀ h₀ h₁ : ℝ) (z : Config3 × Config3) :
    oneScalarHamiltonian Q₀ h₀ h₁ z =
      -(3 / 2 : ℝ) * z.2 0 * z.2 1 +
        (z.1 0 * z.2 0 * (z.1 0 * z.2 0 - 2 * z.2 2) +
          z.1 1 * z.2 1 * (z.1 1 * z.2 1 - 2 * z.2 2) + (z.2 2) ^ 2) /
          (4 * z.1 0 * z.1 1) -
        Q₀ ^ 2 / (2 * (z.1 1) ^ 2) +
        (2 * h₀ * h₁ * z.1 1 * Real.exp (z.1 2) +
          (1 / 2 : ℝ) * h₀ ^ 2 * Real.exp (2 * z.1 2) +
          (1 / 2 : ℝ) * h₁ ^ 2 * (z.1 1) ^ 2) := by
  rfl

/-- Rescaled one-scalar Lagrangian in `(U, φ, ψ)` coordinates. -/
noncomputable def oneScalarRescaledLagrangian (Q₀ h₀ h₁ : ℝ) (x : Config3 × Config3) : ℝ :=
  (x.2 0) ^ 2 + (x.2 1) ^ 2 - (x.2 2) ^ 2 +
    (1 / 2 : ℝ) * Q₀ ^ 2 * Real.exp (2 * x.1 0 + 2 * x.1 1) -
    Real.exp (-2 * x.1 0 + 4 * x.1 2) *
      (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (x.1 1) + h₁ * Real.exp (-x.1 1)) ^ 2)

theorem oneScalarRescaledLagrangian_def (Q₀ h₀ h₁ : ℝ) (x : Config3 × Config3) :
    oneScalarRescaledLagrangian Q₀ h₀ h₁ x =
      (x.2 0) ^ 2 + (x.2 1) ^ 2 - (x.2 2) ^ 2 +
        (1 / 2 : ℝ) * Q₀ ^ 2 * Real.exp (2 * x.1 0 + 2 * x.1 1) -
        Real.exp (-2 * x.1 0 + 4 * x.1 2) *
          (h₀ * h₁ + (1 / 2 : ℝ) * (h₀ * Real.exp (x.1 1) + h₁ * Real.exp (-x.1 1)) ^ 2) := by
  rfl

end Models1D

end Papers.arxiv_2404_18247
