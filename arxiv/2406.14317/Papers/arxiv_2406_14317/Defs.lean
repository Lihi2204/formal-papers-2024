module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Maximum-Principle-Preserving Implicit DGSEM

Definitions and foundational algebraic/analytic structures for the 2D discontinuous Galerkin
spectral element method (DGSEM) with backward Euler and space-time implicit discretizations and
local graph viscosity for nonlinear scalar conservation laws (`arXiv:2406.14317`).

## Main declarations

- **Entropy pairs & two-point EC fluxes**: `IsStrictConvexEntropy`, `entropyVar`, `entropyInv`,
  `fluxPotential`, `canonEntropyFlux`, `ecFlux`, `IsECFlux`, `ecTimeFlux`, `ecTimePotential`,
  `entropyRatioBound`, `IsSmoothEntropyPair`, `kruzkovEntropy`, `kruzkovFlux`,
  `ecNumEntropyFlux`.
- **Lipschitz physical & monotone interface fluxes**: `IsFluxLipschitzOn`,
  `IsMonotoneInterfaceFlux`.
- **2D DGSEM mesh & discrete operators**: `EdgeSide`, `edgeNode`, `DGSEMMesh`,
  `maxOffDiagDiffRatio`, `dgsemCellMeasure`, `dgsemCellAverage`, `outerTrace`, `dgsemResidual`,
  `dgsemGraphViscosity`, `IsBackwardEulerDGSEMSolution`, `spaceTimeTimeOp`,
  `IsSpaceTimeDGSEMSolution`.

## Source correspondence

- `article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
  - `eq:flux_lipschitz_cst` (L193), `eq:DGSEM_num_sol`–`eq:cell-average` (L253–441),
  - `eq:entropy_conserv_flux` (L450), `eq:condition_on_dkappa` (L595),
  - `eq:fully-discr_DGSEM` (L550), `eq:graph_viscosity` (L561), `th:ES_BE_DGSEM_noGV` (L582),
  - `eq:space_time_DGSEM` (L820), `eq:stDGSEM_time_discr` (L826), `eq:EC_time_flux` (L831–840).

## Formalization Notes

See `Papers/arxiv-2406.14317/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2406_14317

open scoped InnerProductSpace RealInnerProductSpace Topology NNReal
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Physical Fluxes, Interface Fluxes, and Convex Entropies -/

/-- A 2D vector flux `f : ℝ → EuclideanSpace ℝ (Fin 2)` has directional Lipschitz constant at most
`Lf ≥ 0` on `[m, M]`. -/
def IsFluxLipschitzOn (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M Lf : ℝ) : Prop :=
  0 ≤ Lf ∧ ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
    ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
      |⟪f uR - f uL, n⟫_ℝ| ≤ Lf * |uR - uL|

theorem isFluxLipschitzOn_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M Lf : ℝ) :
    IsFluxLipschitzOn f m M Lf =
      (0 ≤ Lf ∧ ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
        ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
          |⟪f uR - f uL, n⟫_ℝ| ≤ Lf * |uR - uL|) := by rfl

@[simp, grind =]
theorem isFluxLipschitzOn_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M Lf : ℝ) :
    IsFluxLipschitzOn f m M Lf ↔
      (0 ≤ Lf ∧ ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
        ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
          |⟪f uR - f uL, n⟫_ℝ| ≤ Lf * |uR - uL|) := by rfl

/-- A scalar entropy `ϑ : ℝ → ℝ` is strictly convex and `C²` with `ϑ''(u) > 0` everywhere. -/
def IsStrictConvexEntropy (ϑ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ϑ ∧ ∀ u : ℝ, 0 < deriv (deriv ϑ) u

theorem isStrictConvexEntropy_def (ϑ : ℝ → ℝ) :
    IsStrictConvexEntropy ϑ = (ContDiff ℝ 2 ϑ ∧ ∀ u : ℝ, 0 < deriv (deriv ϑ) u) := by rfl

@[simp, grind =]
theorem isStrictConvexEntropy_iff (ϑ : ℝ → ℝ) :
    IsStrictConvexEntropy ϑ ↔ ContDiff ℝ 2 ϑ ∧ ∀ u : ℝ, 0 < deriv (deriv ϑ) u := by rfl

/-- Entropy variable `v(u) = ϑ'(u)`. -/
noncomputable def entropyVar (ϑ : ℝ → ℝ) (u : ℝ) : ℝ := deriv ϑ u

theorem entropyVar_def (ϑ : ℝ → ℝ) : entropyVar ϑ = deriv ϑ := by rfl

@[simp, grind =]
theorem entropyVar_apply (ϑ : ℝ → ℝ) (u : ℝ) : entropyVar ϑ u = deriv ϑ u := by rfl

/-- Inverse mapping `u(v)` of the entropy variable `v = ϑ'`. -/
noncomputable def entropyInv (ϑ : ℝ → ℝ) (w : ℝ) : ℝ := Function.invFun (entropyVar ϑ) w

theorem entropyInv_def (ϑ : ℝ → ℝ) : entropyInv ϑ = Function.invFun (entropyVar ϑ) := by rfl

@[simp, grind =]
theorem entropyInv_apply (ϑ : ℝ → ℝ) (w : ℝ) :
    entropyInv ϑ w = Function.invFun (entropyVar ϑ) w := by rfl

/-- Spatial entropy flux potential `ψ(u) = ∫_0^u ϑ''(w) f(w) dw` (equals `v(u) f(u) - g(u)` when
`g'(u) = v(u) f'(u)`). -/
noncomputable def fluxPotential (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ∫ w in (0 : ℝ)..u, deriv (deriv ϑ) w • f w

theorem fluxPotential_def (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    fluxPotential ϑ f = fun u ↦ ∫ w in (0 : ℝ)..u, deriv (deriv ϑ) w • f w := by rfl

@[simp, grind =]
theorem fluxPotential_apply (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    fluxPotential ϑ f u = ∫ w in (0 : ℝ)..u, deriv (deriv ϑ) w • f w := by rfl

/-- Spatial entropy flux `g(u) = v(u) f(u) - ψ(u)`. -/
noncomputable def canonEntropyFlux (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  entropyVar ϑ u • f u - fluxPotential ϑ f u

theorem canonEntropyFlux_def (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    canonEntropyFlux ϑ f = fun u ↦ entropyVar ϑ u • f u - fluxPotential ϑ f u := by rfl

@[simp, grind =]
theorem canonEntropyFlux_apply (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    canonEntropyFlux ϑ f u = entropyVar ϑ u • f u - fluxPotential ϑ f u := by rfl

/-- Entropy-conservative (EC) two-point spatial numerical flux `h_ec(uL, uR, n)` defined from the
Tadmor integral representation (matching `(vR - vL) h_ec = (ψR - ψL) · n`). -/
noncomputable def ecFlux (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ θ in (0 : ℝ)..1,
    ⟪f (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ

theorem ecFlux_def (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ecFlux ϑ f = fun uL uR n ↦
      ∫ θ in (0 : ℝ)..1,
        ⟪f (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ := by rfl

@[simp, grind =]
theorem ecFlux_apply (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    ecFlux ϑ f uL uR n =
      ∫ θ in (0 : ℝ)..1,
        ⟪f (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ := by rfl

/-- Predicate expressing that `hEc` is a consistent entropy-conservative two-point flux for
`(ϑ, f)` on `[m, M]`: `hEc u u n = ⟪f u, n⟫_ℝ` and
`(v(uR) - v(uL)) * hEc uL uR n = ⟪∫ w in uL..uR, ϑ''(w) • f(w), n⟫_ℝ`. -/
def IsECFlux (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M : ℝ)
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), hEc u u n = ⟪f u, n⟫_ℝ) ∧
    (∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2),
      (entropyVar ϑ uR - entropyVar ϑ uL) * hEc uL uR n =
        ⟪∫ w in uL..uR, deriv (deriv ϑ) w • f w, n⟫_ℝ)

theorem isECFlux_def (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M : ℝ)
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsECFlux ϑ f m M hEc =
      ((∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), hEc u u n = ⟪f u, n⟫_ℝ) ∧
        (∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2),
          (entropyVar ϑ uR - entropyVar ϑ uL) * hEc uL uR n =
            ⟪∫ w in uL..uR, deriv (deriv ϑ) w • f w, n⟫_ℝ)) := by rfl

@[simp, grind =]
theorem isECFlux_iff (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M : ℝ)
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsECFlux ϑ f m M hEc ↔
      ((∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), hEc u u n = ⟪f u, n⟫_ℝ) ∧
        (∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2),
          (entropyVar ϑ uR - entropyVar ϑ uL) * hEc uL uR n =
            ⟪∫ w in uL..uR, deriv (deriv ϑ) w • f w, n⟫_ℝ)) := by rfl

/-- Time entropy-conservative two-point flux `U_ec(uL, uR)`. -/
noncomputable def ecTimeFlux (ϑ : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1,
    entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)

theorem ecTimeFlux_def (ϑ : ℝ → ℝ) :
    ecTimeFlux ϑ = fun uL uR ↦
      ∫ θ in (0 : ℝ)..1,
        entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) := by rfl

@[simp, grind =]
theorem ecTimeFlux_apply (ϑ : ℝ → ℝ) (uL uR : ℝ) :
    ecTimeFlux ϑ uL uR =
      ∫ θ in (0 : ℝ)..1,
        entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL) := by rfl

/-- Time entropy potential `ψ_t(u) = v(u) u - ϑ(u)`. -/
noncomputable def ecTimePotential (ϑ : ℝ → ℝ) (u : ℝ) : ℝ :=
  entropyVar ϑ u * u - ϑ u

theorem ecTimePotential_def (ϑ : ℝ → ℝ) :
    ecTimePotential ϑ = fun u ↦ entropyVar ϑ u * u - ϑ u := by rfl

@[simp, grind =]
theorem ecTimePotential_apply (ϑ : ℝ → ℝ) (u : ℝ) :
    ecTimePotential ϑ u = entropyVar ϑ u * u - ϑ u := by rfl

/-- Entropy ratio constant `L_u := sup_{m ≤ uR ≠ uL ≤ M} ϑ''(uR) (uR - uL) / (v(uR) - v(uL))`.
-/
noncomputable def entropyRatioBound (ϑ : ℝ → ℝ) (m M : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ uR ∈ Set.Icc m M, ∃ uL ∈ Set.Icc m M, uR ≠ uL ∧
    r = deriv (deriv ϑ) uR * (uR - uL) / (entropyVar ϑ uR - entropyVar ϑ uL) }

theorem entropyRatioBound_def (ϑ : ℝ → ℝ) (m M : ℝ) :
    entropyRatioBound ϑ m M =
      sSup { r : ℝ | ∃ uR ∈ Set.Icc m M, ∃ uL ∈ Set.Icc m M, uR ≠ uL ∧
        r = deriv (deriv ϑ) uR * (uR - uL) / (entropyVar ϑ uR - entropyVar ϑ uL) } := by rfl

/-- A `C²` convex entropy pair `(η, q)` compatible with physical flux `f` on `[m, M]`: `η'' ≥ 0` on
`[m, M]` and `q(b) - q(a) = η'(b) f(b) - η'(a) f(a) - ∫_a^b η''(w) f(w) dw`. -/
def IsSmoothEntropyPair (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M : ℝ)
    (η : ℝ → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiff ℝ 2 η ∧ (∀ u ∈ Set.Icc m M, 0 ≤ deriv (deriv η) u) ∧
    ∀ a ∈ Set.Icc m M, ∀ b ∈ Set.Icc m M,
      q b - q a = deriv η b • f b - deriv η a • f a -
        ∫ w in a..b, deriv (deriv η) w • f w

theorem isSmoothEntropyPair_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M : ℝ)
    (η : ℝ → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSmoothEntropyPair f m M η q =
      (ContDiff ℝ 2 η ∧ (∀ u ∈ Set.Icc m M, 0 ≤ deriv (deriv η) u) ∧
        ∀ a ∈ Set.Icc m M, ∀ b ∈ Set.Icc m M,
          q b - q a = deriv η b • f b - deriv η a • f a -
            ∫ w in a..b, deriv (deriv η) w • f w) := by rfl

@[simp, grind =]
theorem isSmoothEntropyPair_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M : ℝ)
    (η : ℝ → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSmoothEntropyPair f m M η q ↔
      (ContDiff ℝ 2 η ∧ (∀ u ∈ Set.Icc m M, 0 ≤ deriv (deriv η) u) ∧
        ∀ a ∈ Set.Icc m M, ∀ b ∈ Set.Icc m M,
          q b - q a = deriv η b • f b - deriv η a • f a -
            ∫ w in a..b, deriv (deriv η) w • f w) := by rfl

/-- Kružkov scalar entropy `η_K(u) = |u - K|`. -/
def kruzkovEntropy (K u : ℝ) : ℝ := |u - K|

theorem kruzkovEntropy_def (K : ℝ) : kruzkovEntropy K = fun u ↦ |u - K| := by rfl

@[simp, grind =]
theorem kruzkovEntropy_apply (K u : ℝ) : kruzkovEntropy K u = |u - K| := by rfl

/-- Kružkov entropy flux `q_K(u) = sgn(u - K) (f(u) - f(K))`. -/
noncomputable def kruzkovFlux (f : ℝ → EuclideanSpace ℝ (Fin 2)) (K u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (if K ≤ u then (1 : ℝ) else -1) • (f u - f K)

theorem kruzkovFlux_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (K : ℝ) :
    kruzkovFlux f K = fun u ↦ (if K ≤ u then (1 : ℝ) else -1) • (f u - f K) := by rfl

@[simp, grind =]
theorem kruzkovFlux_apply (f : ℝ → EuclideanSpace ℝ (Fin 2)) (K u : ℝ) :
    kruzkovFlux f K u = (if K ≤ u then (1 : ℝ) else -1) • (f u - f K) := by rfl

/-- Interface numerical entropy flux `G_{ec}(uL, uR, n)` appearing in unlimited EC DGSEM schemes:
`(1 / 2) * h(uL, uR, n) * (v(uL) + v(uR)) - (1 / 2) * ⟪ψ(uL) + ψ(uR), n⟫_ℝ`. -/
noncomputable def ecNumEntropyFlux (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * hIf uL uR n * (entropyVar ϑ uL + entropyVar ϑ uR) -
    (1 / 2 : ℝ) * ⟪fluxPotential ϑ f uL + fluxPotential ϑ f uR, n⟫_ℝ

theorem ecNumEntropyFlux_def (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ecNumEntropyFlux ϑ f hIf = fun uL uR n ↦
      (1 / 2 : ℝ) * hIf uL uR n * (entropyVar ϑ uL + entropyVar ϑ uR) -
        (1 / 2 : ℝ) * ⟪fluxPotential ϑ f uL + fluxPotential ϑ f uR, n⟫_ℝ := by rfl

@[simp, grind =]
theorem ecNumEntropyFlux_apply (ϑ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    ecNumEntropyFlux ϑ f hIf uL uR n =
      (1 / 2 : ℝ) * hIf uL uR n * (entropyVar ϑ uL + entropyVar ϑ uR) -
        (1 / 2 : ℝ) * ⟪fluxPotential ϑ f uL + fluxPotential ϑ f uR, n⟫_ℝ := by rfl

/-- Monotone, conservative, consistent, Lipschitz interface two-point numerical flux `h` on
`[m, M]` with one-sided Lipschitz constants `L₁, L₂ ≥ 0`. -/
def IsMonotoneInterfaceFlux (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M L₁ L₂ : ℝ)
    (h : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 ≤ L₁ ∧ 0 ≤ L₂ ∧
    (∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → h u u n = ⟪f u, n⟫_ℝ) ∧
    (∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
      h uL uR n = -h uR uL (-n)) ∧
    (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uR ∈ Set.Icc m M,
      MonotoneOn (fun uL ↦ h uL uR n) (Set.Icc m M)) ∧
    (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uL ∈ Set.Icc m M,
      AntitoneOn (fun uR ↦ h uL uR n) (Set.Icc m M)) ∧
    (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
      ∀ u₁ ∈ Set.Icc m M, ∀ u₂ ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
        |h u₁ uR n - h u₂ uR n| ≤ L₁ * |u₁ - u₂|) ∧
    (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
      ∀ uL ∈ Set.Icc m M, ∀ u₁ ∈ Set.Icc m M, ∀ u₂ ∈ Set.Icc m M,
        |h uL u₁ n - h uL u₂ n| ≤ L₂ * |u₁ - u₂|)

theorem isMonotoneInterfaceFlux_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M L₁ L₂ : ℝ)
    (h : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsMonotoneInterfaceFlux f m M L₁ L₂ h =
      (0 ≤ L₁ ∧ 0 ≤ L₂ ∧
        (∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → h u u n = ⟪f u, n⟫_ℝ) ∧
        (∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
          h uL uR n = -h uR uL (-n)) ∧
        (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uR ∈ Set.Icc m M,
          MonotoneOn (fun uL ↦ h uL uR n) (Set.Icc m M)) ∧
        (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uL ∈ Set.Icc m M,
          AntitoneOn (fun uR ↦ h uL uR n) (Set.Icc m M)) ∧
        (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
          ∀ u₁ ∈ Set.Icc m M, ∀ u₂ ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
            |h u₁ uR n - h u₂ uR n| ≤ L₁ * |u₁ - u₂|) ∧
        (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
          ∀ uL ∈ Set.Icc m M, ∀ u₁ ∈ Set.Icc m M, ∀ u₂ ∈ Set.Icc m M,
            |h uL u₁ n - h uL u₂ n| ≤ L₂ * |u₁ - u₂|)) := by rfl

@[simp, grind =]
theorem isMonotoneInterfaceFlux_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (m M L₁ L₂ : ℝ)
    (h : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsMonotoneInterfaceFlux f m M L₁ L₂ h ↔
      (0 ≤ L₁ ∧ 0 ≤ L₂ ∧
        (∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → h u u n = ⟪f u, n⟫_ℝ) ∧
        (∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
          h uL uR n = -h uR uL (-n)) ∧
        (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uR ∈ Set.Icc m M,
          MonotoneOn (fun uL ↦ h uL uR n) (Set.Icc m M)) ∧
        (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ uL ∈ Set.Icc m M,
          AntitoneOn (fun uR ↦ h uL uR n) (Set.Icc m M)) ∧
        (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
          ∀ u₁ ∈ Set.Icc m M, ∀ u₂ ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
            |h u₁ uR n - h u₂ uR n| ≤ L₁ * |u₁ - u₂|) ∧
        (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
          ∀ uL ∈ Set.Icc m M, ∀ u₁ ∈ Set.Icc m M, ∀ u₂ ∈ Set.Icc m M,
            |h uL u₁ n - h uL u₂ n| ≤ L₂ * |u₁ - u₂|)) := by rfl

/-! ### 2. 2D DGSEM Mesh, Metric Identities, and Regularity -/

/-- The four boundary edges of a reference quadrilateral element in 2D. -/
inductive EdgeSide : Type
  | left
  | right
  | bottom
  | top
  deriving DecidableEq, Repr

/-- Equivalence between the four boundary edge sides and `Fin 4`. -/
def edgeSideEquivFin : EdgeSide ≃ Fin 4 where
  toFun
    | .left => 0
    | .right => 1
    | .bottom => 2
    | .top => 3
  invFun
    | 0 => .left
    | 1 => .right
    | 2 => .bottom
    | 3 => .top
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype EdgeSide := Fintype.ofEquiv (Fin 4) edgeSideEquivFin.symm

/-- Nodal index `(i, j)` in a `(p + 1) × (p + 1)` element matching node `k` on boundary edge `e`.
-/
def edgeNode (p : ℕ) (e : EdgeSide) (k : Fin (p + 1)) : Fin (p + 1) × Fin (p + 1) :=
  match e with
  | .left => (0, k)
  | .right => (Fin.last p, k)
  | .bottom => (k, 0)
  | .top => (k, Fin.last p)

theorem edgeNode_def (p : ℕ) (e : EdgeSide) (k : Fin (p + 1)) :
    edgeNode p e k = match e with
      | .left => (0, k)
      | .right => (Fin.last p, k)
      | .bottom => (k, 0)
      | .top => (k, Fin.last p) := by rfl

@[simp, grind =]
theorem edgeNode_left (p : ℕ) (k : Fin (p + 1)) : edgeNode p .left k = (0, k) := by rfl

@[simp, grind =]
theorem edgeNode_right (p : ℕ) (k : Fin (p + 1)) : edgeNode p .right k = (Fin.last p, k) := by rfl

@[simp, grind =]
theorem edgeNode_bottom (p : ℕ) (k : Fin (p + 1)) : edgeNode p .bottom k = (k, 0) := by rfl

@[simp, grind =]
theorem edgeNode_top (p : ℕ) (k : Fin (p + 1)) : edgeNode p .top k = (k, Fin.last p) := by rfl

/-- Maximum ratio `max_{k ≠ l} |D^p_{kl}| / ω_l` appearing in graph-viscosity thresholds. -/
noncomputable def maxOffDiagDiffRatio (p : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))).sup fun kl ↦
    if kl.1 ≠ kl.2 then ‖gllDiffMatrix p kl.1 kl.2 / gllRefWeights p kl.2‖₊ else 0 : ℝ≥0) : ℝ)

theorem maxOffDiagDiffRatio_def (p : ℕ) :
    maxOffDiagDiffRatio p =
      (((Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))).sup fun kl ↦
        if kl.1 ≠ kl.2 then ‖gllDiffMatrix p kl.1 kl.2 / gllRefWeights p kl.2‖₊ else 0 : ℝ≥0) :
        ℝ) := by rfl

theorem maxOffDiagDiffRatio_nonneg (p : ℕ) : 0 ≤ maxOffDiagDiffRatio p :=
  NNReal.coe_nonneg _

theorem div_le_maxOffDiagDiffRatio {p : ℕ} (hp : 1 ≤ p) {k l : Fin (p + 1)} (hkl : k ≠ l) :
    |gllDiffMatrix p k l| / gllRefWeights p l ≤ maxOffDiagDiffRatio p := by
  have hw : 0 < gllRefWeights p l := gllRefWeights_pos hp l
  have hle : ‖gllDiffMatrix p k l / gllRefWeights p l‖₊ ≤
      (Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))).sup fun kl ↦
        if kl.1 ≠ kl.2 then ‖gllDiffMatrix p kl.1 kl.2 / gllRefWeights p kl.2‖₊ else 0 := by
    have hmem : (k, l) ∈ (Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))) := Finset.mem_univ _
    have h1 := Finset.le_sup (f := fun kl : Fin (p + 1) × Fin (p + 1) ↦
      if kl.1 ≠ kl.2 then ‖gllDiffMatrix p kl.1 kl.2 / gllRefWeights p kl.2‖₊ else 0) hmem
    simpa [hkl] using h1
  rw [← abs_of_pos hw, ← abs_div, ← Real.norm_eq_abs, ← coe_nnNorm, maxOffDiagDiffRatio_def]
  exact NNReal.coe_le_coe.mpr hle

/-- Regular curvilinear 2D DGSEM mesh indexed by `K` at polynomial degree `p ≥ 1`, encoding
discrete metric identities, watertight face-volume relations, neighbor pairing, regularity bounds,
and disjoint physical elements in `ℝ²`. -/
structure DGSEMMesh (K : Type*) (p : ℕ) where
  /-- Polynomial degree `p ≥ 1`. -/
  hp : 1 ≤ p
  /-- Mesh size `h > 0`. -/
  h : ℝ
  h_pos : 0 < h
  /-- Mesh regularity constant `β > 0`. -/
  β : ℝ
  β_pos : 0 < β
  /-- Volume quadrature Jacobian `J_κ^{ij}` at node `(i, j)`. -/
  jac : K → Fin (p + 1) → Fin (p + 1) → ℝ
  /-- Averaged ξ-metric vector `n_κ^{(ik)j}`. -/
  nXi : K → Fin (p + 1) → Fin (p + 1) → Fin (p + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Averaged η-metric vector `n_κ^{i(jk)}`. -/
  nEta : K → Fin (p + 1) → Fin (p + 1) → Fin (p + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Face quadrature Jacobian `J_e^k`. -/
  faceJac : K → EdgeSide → Fin (p + 1) → ℝ
  /-- Unit outward normal vector `n_e^k` on boundary face `e` at node `k`. -/
  faceNormal : K → EdgeSide → Fin (p + 1) → EuclideanSpace ℝ (Fin 2)
  faceNormal_norm : ∀ κ e k, ‖faceNormal κ e k‖ = 1
  /-- Watertight interface neighbor pairing `(κ', e', k') = opp (κ, e, k)`. -/
  opp : K × EdgeSide × Fin (p + 1) → K × EdgeSide × Fin (p + 1)
  opp_involutive : Function.Involutive opp
  opp_faceJac : ∀ κ e k, faceJac (opp (κ, e, k)).1 (opp (κ, e, k)).2.1 (opp (κ, e, k)).2.2 =
    faceJac κ e k
  opp_faceNormal : ∀ κ e k,
    faceNormal (opp (κ, e, k)).1 (opp (κ, e, k)).2.1 (opp (κ, e, k)).2.2 = -faceNormal κ e k
  /-- Neighbor pairing preserves the 1D GLL face quadrature weight (`ω_{k'} = ω_k`). -/
  opp_weight : ∀ κ e k, gllRefWeights p (opp (κ, e, k)).2.2 = gllRefWeights p k
  /-- Symmetry `n_κ^{(ik)j} = n_κ^{(ki)j}` and `n_κ^{i(jk)} = n_κ^{i(kj)}`. -/
  nXi_symm : ∀ κ i k j, nXi κ i k j = nXi κ k i j
  nEta_symm : ∀ κ i j k, nEta κ i j k = nEta κ i k j
  /-- Discrete contravariant metric identity `∑_k D_{ik} n^{(ik)j} + D_{jk} n^{i(jk)} = 0`. -/
  metric_id : ∀ κ i j,
    (∑ k : Fin (p + 1), gllDiffMatrix p i k • nXi κ i k j) +
      (∑ k : Fin (p + 1), gllDiffMatrix p j k • nEta κ i j k) = 0
  /-- Watertight volume-face metric identities at element boundaries. -/
  link_right : ∀ κ j,
    nXi κ (Fin.last p) (Fin.last p) j = faceJac κ .right j • faceNormal κ .right j
  link_left : ∀ κ j,
    nXi κ 0 0 j = -(faceJac κ .left j • faceNormal κ .left j)
  link_top : ∀ κ i,
    nEta κ i (Fin.last p) (Fin.last p) = faceJac κ .top i • faceNormal κ .top i
  link_bottom : ∀ κ i,
    nEta κ i 0 0 = -(faceJac κ .bottom i • faceNormal κ .bottom i)
  /-- Regularity bounds on Jacobians and metric vectors (`d = 2`). -/
  jac_lower : ∀ κ i j, β / 4 * h ^ 2 ≤ jac κ i j
  faceJac_pos : ∀ κ e k, 0 < faceJac κ e k
  faceJac_upper : ∀ κ e k, faceJac κ e k ≤ h / (8 * β)
  nXi_pos : ∀ κ i k j, 0 < ‖nXi κ i k j‖
  nXi_upper : ∀ κ i k j, ‖nXi κ i k j‖ ≤ h / (8 * β)
  nEta_pos : ∀ κ i j k, 0 < ‖nEta κ i j k‖
  nEta_upper : ∀ κ i j k, ‖nEta κ i j k‖ ≤ h / (8 * β)
  /-- Disjoint physical cells in `ℝ²` used for exponential weighted `L¹` uniqueness. -/
  cell : K → Set (EuclideanSpace ℝ (Fin 2))
  /-- Element barycenter `x_κ ∈ ℝ²` used to center mesh regularity balls. -/
  barycenter : K → EuclideanSpace ℝ (Fin 2)
  cell_measurable : ∀ κ, MeasurableSet (cell κ)
  cell_disjoint : Pairwise (fun κ₁ κ₂ ↦ Disjoint (cell κ₁) (cell κ₂))
  cell_subset_ball : ∀ κ, cell κ ⊆ Metric.ball (barycenter κ) h
  opp_cell_subset_ball : ∀ κ e k, cell (opp (κ, e, k)).1 ⊆ Metric.ball (barycenter κ) (2 * h)
  cell_volume_eq : ∀ κ, MeasureTheory.volume (cell κ) =
    ENNReal.ofReal (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      gllRefWeights p i * gllRefWeights p j * jac κ i j)

/-! ### 3. Discrete DGSEM Operators and Schemes -/

section Schemes

variable {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)

/-- Discrete cell measure `|κ| = ∑_{i, j} ω_i ω_j J_κ^{ij}`. -/
noncomputable def dgsemCellMeasure (κ : K) : ℝ :=
  ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j

theorem dgsemCellMeasure_def (κ : K) :
    dgsemCellMeasure mesh κ =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j := by rfl

theorem dgsemCellMeasure_pos (κ : K) : 0 < dgsemCellMeasure mesh κ := by
  rw [dgsemCellMeasure_def]
  refine Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
    Finset.univ_nonempty
  have hwi : 0 < gllRefWeights p i := gllRefWeights_pos mesh.hp i
  have hwj : 0 < gllRefWeights p j := gllRefWeights_pos mesh.hp j
  have hj : 0 < mesh.jac κ i j := by
    have hlow := mesh.jac_lower κ i j
    have hpos : 0 < mesh.β / 4 * mesh.h ^ 2 :=
      mul_pos (div_pos mesh.β_pos (by norm_num)) (pow_pos mesh.h_pos 2)
    linarith
  exact mul_pos (mul_pos hwi hwj) hj

/-- Discrete cell average `⟨u⟩_κ = ∑_{i,j} ω_i ω_j (J_κ^{ij} / |κ|) U_κ^{ij}`. -/
noncomputable def dgsemCellAverage (κ : K) (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) : ℝ :=
  ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
    gllRefWeights p i * gllRefWeights p j * (mesh.jac κ i j / dgsemCellMeasure mesh κ) * U κ i j

theorem dgsemCellAverage_def (κ : K) (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    dgsemCellAverage mesh κ U =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j * (mesh.jac κ i j / dgsemCellMeasure mesh κ) *
          U κ i j := by rfl

/-- Outer trace value `u_h^+(x_e^k)` on face `(e, k)` of element `κ`. -/
def outerTrace (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (e : EdgeSide) (k : Fin (p + 1)) : ℝ :=
  let (κ', e', k') := mesh.opp (κ, e, k)
  let (i', j') := edgeNode p e' k'
  U κ' i' j'

theorem outerTrace_def (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (e : EdgeSide) (k : Fin (p + 1)) :
    outerTrace mesh U κ e k =
      let (κ', e', k') := mesh.opp (κ, e, k)
      let (i', j') := edgeNode p e' k'
      U κ' i' j' := by rfl

/-- Semi-discrete DGSEM spatial residual `R_κ^{ij}(u_h)`. -/
noncomputable def dgsemResidual
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (i j : Fin (p + 1)) : ℝ :=
  2 * (gllRefWeights p j *
        ∑ k : Fin (p + 1), stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
          hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) +
      gllRefWeights p i *
        ∑ k : Fin (p + 1), stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k *
          hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k)) +
    ∑ e : EdgeSide, ∑ k : Fin (p + 1),
      if (i, j) = edgeNode p e k then
        gllRefWeights p k * mesh.faceJac κ e k *
          (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
            ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)
      else 0

theorem dgsemResidual_def
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (i j : Fin (p + 1)) :
    dgsemResidual mesh f hEc hIf U κ i j =
      2 * (gllRefWeights p j *
            ∑ k : Fin (p + 1), stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k *
              hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) +
          gllRefWeights p i *
            ∑ k : Fin (p + 1), stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) j k *
              hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k)) +
        ∑ e : EdgeSide, ∑ k : Fin (p + 1),
          if (i, j) = edgeNode p e k then
            gllRefWeights p k * mesh.faceJac κ e k *
              (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
                ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)
          else 0 := by rfl

/-- Local spatial graph viscosity operator `V_κ^{ij}(u_h)`. -/
noncomputable def dgsemGraphViscosity (d : K → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (i j : Fin (p + 1)) : ℝ :=
  d κ * gllRefWeights p i * gllRefWeights p j *
    ∑ k : Fin (p + 1),
      ((gllRefWeights p k / 2) * ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j) +
        (gllRefWeights p k / 2) * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k))

theorem dgsemGraphViscosity_def (d : K → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (κ : K) (i j : Fin (p + 1)) :
    dgsemGraphViscosity mesh d U κ i j =
      d κ * gllRefWeights p i * gllRefWeights p j *
        ∑ k : Fin (p + 1),
          ((gllRefWeights p k / 2) * ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j) +
            (gllRefWeights p k / 2) * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k)) := by rfl

/-- Backward Euler implicit DGSEM relation at step `n` for target state `UNext` given previous
state `UPrev`, time step `dt > 0`, and cell viscosity coefficients `d : K → ℝ`. -/
def IsBackwardEulerDGSEMSolution
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (dt : ℝ) (d : K → ℝ)
    (UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ) : Prop :=
  ∀ κ : K, ∀ i j : Fin (p + 1),
    gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j * ((UNext κ i j - UPrev κ i j) / dt) +
      dgsemResidual mesh f hEc hIf UNext κ i j + dgsemGraphViscosity mesh d UNext κ i j = 0

theorem isBackwardEulerDGSEMSolution_def
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (dt : ℝ) (d : K → ℝ)
    (UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext =
      ∀ κ : K, ∀ i j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
            ((UNext κ i j - UPrev κ i j) / dt) +
          dgsemResidual mesh f hEc hIf UNext κ i j + dgsemGraphViscosity mesh d UNext κ i j =
          0 := by rfl

@[simp, grind =]
theorem isBackwardEulerDGSEMSolution_iff
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (dt : ℝ) (d : K → ℝ)
    (UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext ↔
      ∀ κ : K, ∀ i j : Fin (p + 1),
        gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
            ((UNext κ i j - UPrev κ i j) / dt) +
          dgsemResidual mesh f hEc hIf UNext κ i j + dgsemGraphViscosity mesh d UNext κ i j =
          0 := by rfl

/-- Space-time DGSEM temporal discretization operator `T_κ^r` at nodal values `u : Fin (q+1) → ℝ`
with previous time-slab end value `uPrev`, time polynomial degree `q`, and time graph viscosity
`dn`. -/
noncomputable def spaceTimeTimeOp (q : ℕ) (uEc : ℝ → ℝ → ℝ) (dn : ℝ) (uPrev : ℝ)
    (u : Fin (q + 1) → ℝ) (r : Fin (q + 1)) : ℝ :=
  (∑ m : Fin (q + 1),
      2 * stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m * uEc (u r) (u m)) +
    (if r = 0 then u 0 - uPrev else 0) +
    dn * gllRefWeights q r * ∑ m : Fin (q + 1), gllRefWeights q m * (u r - u m)

theorem spaceTimeTimeOp_def (q : ℕ) (uEc : ℝ → ℝ → ℝ) (dn : ℝ) (uPrev : ℝ)
    (u : Fin (q + 1) → ℝ) (r : Fin (q + 1)) :
    spaceTimeTimeOp q uEc dn uPrev u r =
      (∑ m : Fin (q + 1),
          2 * stiffnessMatrix (gllRefWeights q) (gllDiffMatrix q) r m * uEc (u r) (u m)) +
        (if r = 0 then u 0 - uPrev else 0) +
        dn * gllRefWeights q r * ∑ m : Fin (q + 1), gllRefWeights q m * (u r - u m) := by rfl

/-- Space-time DGSEM implicit scheme for time slab `U : K → Fin (p+1) → Fin (p+1) → Fin (q+1) → ℝ`
given previous slab end state `UPrev : K → Fin (p+1) → Fin (p+1) → ℝ`. -/
def IsSpaceTimeDGSEMSolution (q : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uEc : ℝ → ℝ → ℝ)
    (dt dn : ℝ) (d : K → ℝ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ) : Prop :=
  ∀ κ : K, ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1),
    gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
        spaceTimeTimeOp q uEc dn (UPrev κ i j) (U κ i j) r +
      (gllRefWeights q r * dt / 2) *
        (dgsemResidual mesh f hEc hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j +
          dgsemGraphViscosity mesh d (fun κ' i' j' ↦ U κ' i' j' r) κ i j) = 0

theorem isSpaceTimeDGSEMSolution_def (q : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uEc : ℝ → ℝ → ℝ)
    (dt dn : ℝ) (d : K → ℝ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ) :
    IsSpaceTimeDGSEMSolution mesh q f hEc hIf uEc dt dn d UPrev U =
      ∀ κ : K, ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1),
        gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
            spaceTimeTimeOp q uEc dn (UPrev κ i j) (U κ i j) r +
          (gllRefWeights q r * dt / 2) *
            (dgsemResidual mesh f hEc hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j +
              dgsemGraphViscosity mesh d (fun κ' i' j' ↦ U κ' i' j' r) κ i j) = 0 := by rfl

@[simp, grind =]
theorem isSpaceTimeDGSEMSolution_iff (q : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uEc : ℝ → ℝ → ℝ)
    (dt dn : ℝ) (d : K → ℝ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ) :
    IsSpaceTimeDGSEMSolution mesh q f hEc hIf uEc dt dn d UPrev U ↔
      ∀ κ : K, ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1),
        gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
            spaceTimeTimeOp q uEc dn (UPrev κ i j) (U κ i j) r +
          (gllRefWeights q r * dt / 2) *
            (dgsemResidual mesh f hEc hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j +
              dgsemGraphViscosity mesh d (fun κ' i' j' ↦ U κ' i' j' r) κ i j) = 0 := by rfl

end Schemes

end Papers.arxiv_2406_14317
