module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v2), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_16513.MinkowskiExamples

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Boosted and Rotating Observers in 4D Minkowski Spacetime

This module formalizes Sections 4.1.1 and 4.1.2 of Blixt, Jiménez Cano, and Wojnar,
*Foliation-generating observers under Lorentz transformations* (`arXiv:2408.16513v2`), covering
the spacetime-dependent `tx`-boosted observer and the off-axis rotating observer on open chart
domains of 4D Minkowski spacetime under standard Lean axioms.

## Main declarations

* `minkowskiBoostMatrix`, `minkowskiBoostedObserver`: the `tx`-boost matrix with rapidity `λ`
  and the induced observer field `\tilde{u} = (cosh λ, -sinh λ, 0, 0)`, its acceleration,
  expansion, spatial projector, vorticity, extrinsic curvature, shear, foliation characterization
  (`∂_y λ = ∂_z λ = 0`), and a concrete foliation that is non-minimal, non-umbilical, and
  non-geodesic.
* `cylDomain4`, `cylRadius`, `minkowskiRotatingObserver`: the off-axis cylindrical domain
  `{x ∈ ℝ⁴ | 0 < x₁² + x₂²}`, the unit rotating observer `\tilde{u} = (√2, -y/ρ, x/ρ, 0)`, its
  acceleration, vanishing expansion, nonvanishing vorticity, shear, non-foliation, and the Lorentz
  matrix decomposition `minkowskiRotBoostMatrix = minkowskiXYRotMatrix * minkowskiTYBoostMatrix`.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v2`):
  - Sec. 4.1.1, Eqs. `\eqref{boost1}`–`\eqref{boosted_proj}` & Prop. `\ref{result:boosted}`
    (lines 375–452): `minkowskiBoostMatrix`, `minkowskiBoostedObserver`,
    `minkowskiBoostedObserver_accel`, `minkowskiBoostedObserver_expansion`,
    `minkowskiBoostedObserver_vorticity_basis`, `minkowskiBoostedObserver_shear_basis`,
    `minkowskiBoostedObserver_isDistFoliation_iff`,
    `minkowskiBoostedObserver_isInvolutiveDistribution_iff`,
    `minkowskiBoostedObserver_extrinsicCurv_of_foliation`,
    `minkowskiBoostedObserver_shear_of_foliation`,
    `minkowskiBoostedObserver_foliation_nonMinimal_nonUmbilical_nonGeodesic`.
  - Sec. 2.2.3, Eq. `\eqref{rot}` (line 230): `rotatingTypoVec_norm_eq_neg_three`.
  - Sec. 4.1.2, Eqs. `\eqref{urot}`–`\eqref{boost2}` (lines 456–492): `cylDomain4`, `cylRadius`,
    `minkowskiRotatingObserver`, `minkowskiRotatingObserver_accel`,
    `minkowskiRotatingObserver_expansion`, `minkowskiRotatingObserver_vorticity_basis`,
    `minkowskiRotatingObserver_shear_basis`, `minkowskiRotatingObserver_vorticity_ne_zero`,
    `minkowskiRotatingObserver_not_isDistFoliation`, `minkowskiXYRotMatrix`,
    `minkowskiTYBoostMatrix`, `minkowskiRotBoostMatrix`, `minkowskiRotBoostMatrix_eq_mul`.

## Formalization notes

* Sec. 4.1.1, Eq. (396) (line 396): the printed `x`-component of `\tilde{\dot{u}}` has
  `-cosh²(λ) λ_t - cosh(λ) sinh(λ) λ_x`, whereas the true Levi-Civita acceleration has
  `+cosh(λ) sinh(λ) λ_x` (`minkowskiBoostedObserver_accel`,
  `minkowskiBoostedObserver_accel_paperSign_false`).
* Sec. 2.2.3, Eq. `\eqref{rot}` (line 230): the printed `0`-component is `2`, giving squared
  Minkowski norm `-3 ≠ -1` (`rotatingTypoVec_norm_eq_neg_three`); Sec. 4.1.2, Eq. `\eqref{urot}`
  (line 460) and Eq. `\eqref{boost2}` yield `√2` (`minkowskiRotBoostMatrix_mulVec_e0`), matching
  the published kinematic tensors.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology VectorField
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

/-! ### 1. Boosted Observer in Minkowski Spacetime and Foliation Characterization -/

section BoostedObserver

/-- Standard `tx`-boost matrix with rapidity `r`:
`[[cosh r, -sinh r, 0, 0], [-sinh r, cosh r, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]`. -/
def minkowskiBoostMatrix (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![Real.cosh r, -Real.sinh r, 0, 0], ![-Real.sinh r, Real.cosh r, 0, 0],
    ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- `minkowskiBoostMatrix r` is a Lorentz matrix preserving `minkowskiMatrix4`. -/
theorem minkowskiBoostMatrix_lorentz (r : ℝ) :
    (minkowskiBoostMatrix r)ᵀ * minkowskiMatrix4 * minkowskiBoostMatrix r = minkowskiMatrix4 := by
  have hcs : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  rw [minkowskiMatrix4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiBoostMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;>
    linarith [hcs]

/-- Action of `minkowskiBoostMatrix r` on `(1, 0, 0, 0)`. -/
theorem minkowskiBoostMatrix_mulVec_e0 (r : ℝ) :
    (minkowskiBoostMatrix r).mulVec ![1, 0, 0, 0] = ![Real.cosh r, -Real.sinh r, 0, 0] := by
  ext i; fin_cases i <;> simp [minkowskiBoostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Coordinate components `(cosh(λ x), -sinh(λ x), 0, 0)` of the boosted Minkowski observer. -/
def minkowskiBoostedVec (lam : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.cosh (lam x), -Real.sinh (lam x), 0, 0]

private theorem contDiffOn_minkowskiBoostedVec {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {lam : (Fin 4 → ℝ) → ℝ} (hlam : ContDiffOn ℝ ∞ lam U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ minkowskiBoostedVec lam x i) U := by
  fin_cases i
  · exact hlam.cosh
  · exact hlam.sinh.neg
  · exact contDiffOn_const
  · exact contDiffOn_const

/-- The spacetime-dependent `tx`-boosted observer `\tilde{u} = (cosh λ, -sinh λ, 0, 0)` on an open
subset `U ⊆ ℝ⁴`. -/
def minkowskiBoostedObserver (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) :
    ObserverField (minkowskiMetric4 U) where
  toContMDiffSection :=
    chartVecSection U (minkowskiBoostedVec lam) (contDiffOn_minkowskiBoostedVec hlam)
  norm_sq x := by
    have hcs : Real.cosh (lam x.1) ^ 2 - Real.sinh (lam x.1) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (lam x.1)
    change minkowskiMetric4 U x
      (chartVecSection U (minkowskiBoostedVec lam) (contDiffOn_minkowskiBoostedVec hlam) x)
      (chartVecSection U (minkowskiBoostedVec lam) (contDiffOn_minkowskiBoostedVec hlam) x) = -1
    rw [minkowskiMetric4_apply, chartTangentEquiv_chartVecSection]
    simp only [minkowskiBoostedVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [hcs]

/-- Coordinate components of `minkowskiBoostedObserver`. -/
@[simp]
theorem chartTangentEquiv_minkowskiBoostedObserver (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U) :
    chartTangentEquiv U x (minkowskiBoostedObserver U lam hlam x) =
      ![Real.cosh (lam x.1), -Real.sinh (lam x.1), 0, 0] :=
  chartTangentEquiv_chartVecSection U (minkowskiBoostedVec lam)
    (contDiffOn_minkowskiBoostedVec hlam) x

/-- `minkowskiBoostedObserver` arises by applying `minkowskiBoostMatrix (lam x)` to `(1, 0, 0, 0)`
and decomposes as `\tilde{u} = f u + b` with `f = cosh ∘ lam` and `b = (0, -sinh ∘ lam, 0, 0)`. -/
theorem minkowskiBoostedObserver_decomp (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U) :
    chartTangentEquiv U x (minkowskiBoostedObserver U lam hlam x) =
        (minkowskiBoostMatrix (lam x.1)).mulVec ![1, 0, 0, 0] ∧
      chartTangentEquiv U x (minkowskiBoostedObserver U lam hlam x) =
        Real.cosh (lam x.1) • ![1, 0, 0, 0] + ![0, -Real.sinh (lam x.1), 0, 0] := by
  rw [chartTangentEquiv_minkowskiBoostedObserver, minkowskiBoostMatrix_mulVec_e0]
  exact ⟨rfl, by ext i; fin_cases i <;> simp⟩

private theorem partialDeriv_minkowskiBoostedVec {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {lam : (Fin 4 → ℝ) → ℝ} (hlam : ContDiffOn ℝ ∞ lam U) (x : U) (μ ν : Fin 4) :
    partialDeriv (fun y ↦ minkowskiBoostedVec lam y μ) ν x.1 =
      if μ = 0 then Real.sinh (lam x.1) * partialDeriv lam ν x.1
      else if μ = 1 then -Real.cosh (lam x.1) * partialDeriv lam ν x.1
      else 0 := by
  have hdiff : DifferentiableAt ℝ lam x.1 :=
    (hlam.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  fin_cases μ
  · change partialDeriv (fun y ↦ Real.cosh (lam y)) ν x.1 = _
    rw [partialDeriv_comp_scalar Real.differentiableAt_cosh hdiff, Real.deriv_cosh]; simp
  · change partialDeriv (fun y ↦ -Real.sinh (lam y)) ν x.1 = _
    rw [partialDeriv_neg, partialDeriv_comp_scalar Real.differentiableAt_sinh hdiff,
      Real.deriv_sinh]; simp
  · simp [minkowskiBoostedVec]
  · simp [minkowskiBoostedVec]

/-- Acceleration vector of `minkowskiBoostedObserver`:
`\tilde{\dot{u}}^μ = (cosh λ sinh λ λ_t - sinh² λ λ_x, -cosh² λ λ_t + cosh λ sinh λ λ_x, 0, 0)`. -/
theorem minkowskiBoostedObserver_accel (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U) :
    chartTangentEquiv U x ((minkowskiBoostedObserver U lam hlam).accel x) =
      ![Real.cosh (lam x.1) * Real.sinh (lam x.1) * partialDeriv lam 0 x.1 -
          Real.sinh (lam x.1) ^ 2 * partialDeriv lam 1 x.1,
        -Real.cosh (lam x.1) ^ 2 * partialDeriv lam 0 x.1 +
          Real.cosh (lam x.1) * Real.sinh (lam x.1) * partialDeriv lam 1 x.1, 0, 0] := by
  ext μ
  rw [ObserverField.accel_def]
  change chartTangentEquiv U x
    ((minkowskiMetric4 U).leviCivitaConnection
      (chartVecSection U (minkowskiBoostedVec lam) (contDiffOn_minkowskiBoostedVec hlam)) x
      (minkowskiBoostedObserver U lam hlam x)) μ = _
  rw [minkowskiMetric4_covDeriv_coord, chartTangentEquiv_minkowskiBoostedObserver,
    Fin.sum_univ_four]
  simp only [partialDeriv_minkowskiBoostedVec hlam x μ]
  fin_cases μ <;> simp <;> ring

/-- For `λ(x) = x₁` at `(0, 1, 0, 0)`, the printed sign `-cosh²(λ) λ_t - cosh(λ) sinh(λ) λ_x` in
the `x`-component of `\tilde{\dot{u}}` differs from the actual Levi-Civita acceleration. -/
theorem minkowskiBoostedObserver_accel_paperSign_false :
    let lam : (Fin 4 → ℝ) → ℝ := fun y ↦ y 1
    let hlam : ContDiffOn ℝ ∞ lam (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) :=
      (contDiff_coord4 1).contDiffOn
    let x : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) := ⟨![0, 1, 0, 0], trivial⟩
    chartTangentEquiv ⊤ x ((minkowskiBoostedObserver ⊤ lam hlam).accel x) 1 ≠
      -Real.cosh (lam x.1) ^ 2 * partialDeriv lam 0 x.1 -
        Real.cosh (lam x.1) * Real.sinh (lam x.1) * partialDeriv lam 1 x.1 := by
  intro lam hlam x
  rw [minkowskiBoostedObserver_accel]
  have hd0 : partialDeriv lam 0 x.1 = 0 := by simp [lam]
  have hd1 : partialDeriv lam 1 x.1 = 1 := by simp [lam]
  have hprod : 0 < Real.cosh 1 * Real.sinh 1 :=
    mul_pos (Real.cosh_pos 1) (Real.sinh_pos_iff.mpr one_pos)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hd0, hd1, lam, x]
  intro heq; linarith

/-- Expansion scalar of `minkowskiBoostedObserver`:
`\tilde{\Theta} = sinh(λ) λ_t - cosh(λ) λ_x`. -/
theorem minkowskiBoostedObserver_expansion (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U) :
    (minkowskiBoostedObserver U lam hlam).expansion x =
      Real.sinh (lam x.1) * partialDeriv lam 0 x.1 -
        Real.cosh (lam x.1) * partialDeriv lam 1 x.1 := by
  rw [ObserverField.expansion_def]
  change divVec (minkowskiMetric4 U).leviCivitaConnection
    (chartVecSection U (minkowskiBoostedVec lam) (contDiffOn_minkowskiBoostedVec hlam)) x = _
  rw [minkowskiMetric4_divVec, Fin.sum_univ_four]
  simp only [partialDeriv_minkowskiBoostedVec hlam x]; norm_num; ring

/-- Induced spatial projector `\tilde{h}_{μν}` of `minkowskiBoostedObserver` in the Cartesian
coordinate basis. -/
theorem minkowskiBoostedObserver_spatialProj_basis (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U) (μ ν : Fin 4) :
    (minkowskiBoostedObserver U lam hlam).spatialProj x
        (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      Matrix.of
        ![![Real.sinh (lam x.1) ^ 2, Real.sinh (lam x.1) * Real.cosh (lam x.1), 0, 0],
          ![Real.sinh (lam x.1) * Real.cosh (lam x.1), Real.cosh (lam x.1) ^ 2, 0, 0],
          ![0, 0, 1, 0], ![0, 0, 0, 1]] μ ν := by
  have hcs : Real.cosh (lam x.1) ^ 2 - Real.sinh (lam x.1) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (lam x.1)
  rw [ObserverField.spatialProj_apply, minkowskiMetric4_apply_basis,
    minkowskiMetric4_apply_basis_right, minkowskiMetric4_apply_basis_right,
    chartTangentEquiv_minkowskiBoostedObserver, minkowskiMatrix4_eq]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.diagonal] <;> linarith [hcs]

private theorem minkowskiBoostedObserver_covAccel4
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (lam : (Fin 4 → ℝ) → ℝ)
    (hlam : ContDiffOn ℝ ∞ lam U) (x : U) (μ ν : Fin 4) :
    let θ := Real.sinh (lam x.1) * partialDeriv lam 0 x.1 -
      Real.cosh (lam x.1) * partialDeriv lam 1 x.1
    covAccel4 (minkowskiBoostedObserver U lam hlam) x μ ν =
      Matrix.of
        ![![Real.sinh (lam x.1) ^ 2 * θ, Real.sinh (lam x.1) * Real.cosh (lam x.1) * θ,
            -Real.sinh (lam x.1) * partialDeriv lam 2 x.1,
            -Real.sinh (lam x.1) * partialDeriv lam 3 x.1],
          ![Real.sinh (lam x.1) * Real.cosh (lam x.1) * θ, Real.cosh (lam x.1) ^ 2 * θ,
            -Real.cosh (lam x.1) * partialDeriv lam 2 x.1,
            -Real.cosh (lam x.1) * partialDeriv lam 3 x.1],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] μ ν := by
  intro θ
  have hcs : Real.cosh (lam x.1) ^ 2 - Real.sinh (lam x.1) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (lam x.1)
  rw [covAccel4_def]
  change minkowskiMetric4 U x
      ((minkowskiMetric4 U).leviCivitaConnection
        (chartVecSection U (minkowskiBoostedVec lam) (contDiffOn_minkowskiBoostedVec hlam)) x
        (chartCoordBasis U x ν))
      (chartCoordBasis U x μ) + _ = _
  rw [minkowskiMetric4_covDeriv_basis, partialDeriv_minkowskiBoostedVec hlam,
    minkowskiMetric4_apply_basis_right, minkowskiMetric4_apply_basis_right,
    minkowskiBoostedObserver_accel, chartTangentEquiv_minkowskiBoostedObserver,
    minkowskiMatrix4_eq]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.diagonal, θ]
  · linear_combination Real.sinh (lam x.1) * partialDeriv lam 0 x.1 * hcs
  · linear_combination Real.sinh (lam x.1) * partialDeriv lam 1 x.1 * hcs
  · linear_combination Real.cosh (lam x.1) * partialDeriv lam 0 x.1 * hcs
  · linear_combination Real.cosh (lam x.1) * partialDeriv lam 1 x.1 * hcs

/-- Vorticity tensor `\tilde{\omega}_{μν}` of `minkowskiBoostedObserver` in the Cartesian
coordinate basis. -/
theorem minkowskiBoostedObserver_vorticity_basis (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U) (μ ν : Fin 4) :
    (minkowskiBoostedObserver U lam hlam).vorticity x
        (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      -(1 / 2 : ℝ) * Matrix.of
        ![![0, 0, Real.sinh (lam x.1) * partialDeriv lam 2 x.1,
            Real.sinh (lam x.1) * partialDeriv lam 3 x.1],
          ![0, 0, Real.cosh (lam x.1) * partialDeriv lam 2 x.1,
            Real.cosh (lam x.1) * partialDeriv lam 3 x.1],
          ![-Real.sinh (lam x.1) * partialDeriv lam 2 x.1,
            -Real.cosh (lam x.1) * partialDeriv lam 2 x.1, 0, 0],
          ![-Real.sinh (lam x.1) * partialDeriv lam 3 x.1,
            -Real.cosh (lam x.1) * partialDeriv lam 3 x.1, 0, 0]] μ ν := by
  rw [vorticity_basis_eq_covAccel4, minkowskiBoostedObserver_covAccel4,
    minkowskiBoostedObserver_covAccel4]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.of_apply]

/-- Extrinsic curvature `K_{μν}` of `minkowskiBoostedObserver` in the Cartesian coordinate basis
for general smooth rapidity `lam`. -/
theorem minkowskiBoostedObserver_extrinsicCurv_basis (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U) (μ ν : Fin 4) :
    let θ := (minkowskiBoostedObserver U lam hlam).expansion x
    (minkowskiBoostedObserver U lam hlam).extrinsicCurv x
        (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      Matrix.of
        ![![Real.sinh (lam x.1) ^ 2 * θ, Real.sinh (lam x.1) * Real.cosh (lam x.1) * θ,
            -(1 / 2 : ℝ) * Real.sinh (lam x.1) * partialDeriv lam 2 x.1,
            -(1 / 2 : ℝ) * Real.sinh (lam x.1) * partialDeriv lam 3 x.1],
          ![Real.sinh (lam x.1) * Real.cosh (lam x.1) * θ, Real.cosh (lam x.1) ^ 2 * θ,
            -(1 / 2 : ℝ) * Real.cosh (lam x.1) * partialDeriv lam 2 x.1,
            -(1 / 2 : ℝ) * Real.cosh (lam x.1) * partialDeriv lam 3 x.1],
          ![-(1 / 2 : ℝ) * Real.sinh (lam x.1) * partialDeriv lam 2 x.1,
            -(1 / 2 : ℝ) * Real.cosh (lam x.1) * partialDeriv lam 2 x.1, 0, 0],
          ![-(1 / 2 : ℝ) * Real.sinh (lam x.1) * partialDeriv lam 3 x.1,
            -(1 / 2 : ℝ) * Real.cosh (lam x.1) * partialDeriv lam 3 x.1, 0, 0]] μ ν := by
  intro θ
  have hθ : θ = Real.sinh (lam x.1) * partialDeriv lam 0 x.1 -
      Real.cosh (lam x.1) * partialDeriv lam 1 x.1 :=
    minkowskiBoostedObserver_expansion U lam hlam x
  rw [extrinsicCurv_basis_eq_covAccel4, minkowskiBoostedObserver_covAccel4,
    minkowskiBoostedObserver_covAccel4, hθ]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.of_apply] <;> ring

/-- Shear tensor `\tilde{\sigma}_{μν}` of `minkowskiBoostedObserver` in the Cartesian coordinate
basis for general smooth rapidity `lam`. -/
theorem minkowskiBoostedObserver_shear_basis (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U) (μ ν : Fin 4) :
    let θ := (minkowskiBoostedObserver U lam hlam).expansion x
    (minkowskiBoostedObserver U lam hlam).shear x
        (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      Matrix.of
        ![![(2 / 3 : ℝ) * Real.sinh (lam x.1) ^ 2 * θ,
            (2 / 3 : ℝ) * Real.cosh (lam x.1) * Real.sinh (lam x.1) * θ,
            -(1 / 2 : ℝ) * Real.sinh (lam x.1) * partialDeriv lam 2 x.1,
            -(1 / 2 : ℝ) * Real.sinh (lam x.1) * partialDeriv lam 3 x.1],
          ![(2 / 3 : ℝ) * Real.cosh (lam x.1) * Real.sinh (lam x.1) * θ,
            (2 / 3 : ℝ) * Real.cosh (lam x.1) ^ 2 * θ,
            -(1 / 2 : ℝ) * Real.cosh (lam x.1) * partialDeriv lam 2 x.1,
            -(1 / 2 : ℝ) * Real.cosh (lam x.1) * partialDeriv lam 3 x.1],
          ![-(1 / 2 : ℝ) * Real.sinh (lam x.1) * partialDeriv lam 2 x.1,
            -(1 / 2 : ℝ) * Real.cosh (lam x.1) * partialDeriv lam 2 x.1, -(1 / 3 : ℝ) * θ, 0],
          ![-(1 / 2 : ℝ) * Real.sinh (lam x.1) * partialDeriv lam 3 x.1,
            -(1 / 2 : ℝ) * Real.cosh (lam x.1) * partialDeriv lam 3 x.1,
            0, -(1 / 3 : ℝ) * θ]] μ ν := by
  intro θ
  rw [shear_apply_eq_extrinsicCurv_sub, minkowskiBoostedObserver_extrinsicCurv_basis,
    minkowskiBoostedObserver_spatialProj_basis]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.of_apply, θ] <;> ring

/-- Necessary and sufficient condition for the `tx`-boosted observer `minkowskiBoostedObserver` in
4D Minkowski spacetime to generate a spatial foliation: `∂_y λ = 0` and `∂_z λ = 0` everywhere on
`U`. -/
theorem minkowskiBoostedObserver_isDistFoliation_iff (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) :
    (minkowskiBoostedObserver U lam hlam).almostProduct.IsDistFoliation ↔
      ∀ x ∈ U, partialDeriv lam 2 x = 0 ∧ partialDeriv lam 3 x = 0 := by
  rw [(minkowskiBoostedObserver U lam hlam).spatialDist_isDistFoliation_iff]
  constructor
  · intro hω x hx
    let p : U := ⟨x, hx⟩
    have h12 := congrArg
      (fun B ↦ B (chartCoordBasis U p 1) (chartCoordBasis U p 2)) (hω p)
    have h13 := congrArg
      (fun B ↦ B (chartCoordBasis U p 1) (chartCoordBasis U p 3)) (hω p)
    simp only [minkowskiBoostedObserver_vorticity_basis U lam hlam p,
      LinearMap.zero_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val, p] at h12 h13
    have hc : Real.cosh (lam x) ≠ 0 := (Real.cosh_pos (lam x)).ne'
    have hm2 : Real.cosh (lam x) * partialDeriv lam 2 x = 0 := by linarith
    have hm3 : Real.cosh (lam x) * partialDeriv lam 3 x = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hm2).resolve_left hc, (mul_eq_zero.mp hm3).resolve_left hc⟩
  · intro hd p
    obtain ⟨hd2, hd3⟩ := hd p.1 p.2
    refine bilinear_eq_zero_of_chartCoordBasis _ fun μ ν ↦ ?_
    rw [minkowskiBoostedObserver_vorticity_basis, hd2, hd3]
    fin_cases μ <;> fin_cases ν <;> simp [Matrix.of_apply]

/-- Frobenius-involutivity form of `minkowskiBoostedObserver_isDistFoliation_iff`. -/
theorem minkowskiBoostedObserver_isInvolutiveDistribution_iff
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) :
    IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) (minkowskiBoostedObserver U lam hlam).spatialDist ↔
      ∀ x ∈ U, partialDeriv lam 2 x = 0 ∧ partialDeriv lam 3 x = 0 := by
  rw [(minkowskiBoostedObserver U lam hlam).spatialDist_isInvolutiveDistribution_iff,
    ← (minkowskiBoostedObserver U lam hlam).spatialDist_isDistFoliation_iff,
    minkowskiBoostedObserver_isDistFoliation_iff]

/-- Under the foliation condition `∂_y λ = ∂_z λ = 0`, the extrinsic curvature `K_{μν}` of
`minkowskiBoostedObserver` reduces to a rank-one `tx`-block scaled by `sinh(λ) λ_t - cosh(λ) λ_x`.
-/
theorem minkowskiBoostedObserver_extrinsicCurv_of_foliation
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U)
    (h2 : partialDeriv lam 2 x.1 = 0) (h3 : partialDeriv lam 3 x.1 = 0) (μ ν : Fin 4) :
    (minkowskiBoostedObserver U lam hlam).extrinsicCurv x
        (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      (Real.sinh (lam x.1) * partialDeriv lam 0 x.1 -
          Real.cosh (lam x.1) * partialDeriv lam 1 x.1) *
        Matrix.of
          ![![Real.sinh (lam x.1) ^ 2, Real.sinh (lam x.1) * Real.cosh (lam x.1), 0, 0],
            ![Real.sinh (lam x.1) * Real.cosh (lam x.1), Real.cosh (lam x.1) ^ 2, 0, 0],
            ![0, 0, 0, 0], ![0, 0, 0, 0]] μ ν := by
  rw [minkowskiBoostedObserver_extrinsicCurv_basis, minkowskiBoostedObserver_expansion, h2, h3]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.of_apply] <;> ring

/-- Under the foliation condition `∂_y λ = ∂_z λ = 0`, the shear tensor `\tilde{\sigma}_{μν}` of
`minkowskiBoostedObserver` simplifies to `(1/3) \tilde{\Theta}` times a block-diagonal `4 × 4`
matrix. -/
theorem minkowskiBoostedObserver_shear_of_foliation
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → ℝ) (hlam : ContDiffOn ℝ ∞ lam U) (x : U)
    (h2 : partialDeriv lam 2 x.1 = 0) (h3 : partialDeriv lam 3 x.1 = 0) (μ ν : Fin 4) :
    (minkowskiBoostedObserver U lam hlam).shear x
        (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      (1 / 3 : ℝ) * (minkowskiBoostedObserver U lam hlam).expansion x *
        Matrix.of
          ![![2 * Real.sinh (lam x.1) ^ 2,
              2 * Real.cosh (lam x.1) * Real.sinh (lam x.1), 0, 0],
            ![2 * Real.cosh (lam x.1) * Real.sinh (lam x.1),
              2 * Real.cosh (lam x.1) ^ 2, 0, 0],
            ![0, 0, -1, 0], ![0, 0, 0, -1]] μ ν := by
  rw [minkowskiBoostedObserver_shear_basis, h2, h3]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.of_apply] <;> ring

/-- Concrete boosted observer (`λ(x) = x₁` on `ℝ⁴`) generating a genuine spatial foliation that is
neither minimal, umbilical, nor geodesic. -/
theorem minkowskiBoostedObserver_foliation_nonMinimal_nonUmbilical_nonGeodesic :
    let lam : (Fin 4 → ℝ) → ℝ := fun x ↦ x 1
    let hlam : ContDiffOn ℝ ∞ lam (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) :=
      (contDiff_coord4 1).contDiffOn
    let u := minkowskiBoostedObserver ⊤ lam hlam
    u.almostProduct.IsDistFoliation ∧
      ¬ u.almostProduct.IsDistMinimal ∧
      ¬ u.almostProduct.IsDistUmbilical 3 ∧
      ¬ u.almostProduct.IsDistGeodesic := by
  intro lam hlam u
  have hfol : u.almostProduct.IsDistFoliation := by
    rw [minkowskiBoostedObserver_isDistFoliation_iff]; intro x _; simp [lam]
  let p₀ : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) := ⟨0, trivial⟩
  have hθ : u.expansion p₀ = -1 := by rw [minkowskiBoostedObserver_expansion]; simp [lam, p₀]
  have hmin : ¬ u.almostProduct.IsDistMinimal := by
    rw [u.spatialDist_isDistMinimal_iff]; intro hall; linarith [hall p₀]
  have humb : ¬ u.almostProduct.IsDistUmbilical 3 := by
    have h3 : (3 : ℕ) = Module.finrank ℝ (Fin 4 → ℝ) - 1 := by
      rw [Module.finrank_pi, Fintype.card_fin]
    rw [h3, u.spatialDist_isDistUmbilical_iff]
    intro hall
    have hσ := congrArg
      (fun B ↦ B (chartCoordBasis ⊤ p₀ 1) (chartCoordBasis ⊤ p₀ 1)) (hall p₀)
    have hd2 : partialDeriv lam 2 p₀.1 = 0 := by simp [lam]
    have hd3 : partialDeriv lam 3 p₀.1 = 0 := by simp [lam]
    rw [minkowskiBoostedObserver_shear_of_foliation ⊤ lam hlam p₀ hd2 hd3 1 1, hθ] at hσ
    simp [lam, p₀] at hσ
  have hgeo : ¬ u.almostProduct.IsDistGeodesic := by
    rw [u.spatialDist_isDistGeodesic_iff]; intro h; linarith [h.2 p₀]
  exact ⟨hfol, hmin, humb, hgeo⟩

end BoostedObserver

/-! ### 2. Rotating Observer in Minkowski Spacetime -/

section RotatingObserver

/-- Off-axis open cylindrical domain `{x ∈ ℝ⁴ | 0 < x₁² + x₂²}` where the cylindrical radius
`ρ = √(x₁² + x₂²)` is smooth and strictly positive. -/
def cylDomain4 : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | 0 < x 1 ^ 2 + x 2 ^ 2}
  is_open' := isOpen_lt continuous_const
    (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2))

/-- Membership characterization for `cylDomain4`. -/
@[simp]
theorem mem_cylDomain4_iff {x : Fin 4 → ℝ} : x ∈ cylDomain4 ↔ 0 < x 1 ^ 2 + x 2 ^ 2 := Iff.rfl

/-- Sample point `(0, 1, 0, 0)` witnessing that `cylDomain4` is nonempty. -/
theorem mem_cylDomain4_sample : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈ cylDomain4 := by
  rw [mem_cylDomain4_iff]; norm_num

instance : Nonempty cylDomain4 := ⟨⟨![0, 1, 0, 0], mem_cylDomain4_sample⟩⟩

/-- Cylindrical radial coordinate `ρ(x) = √(x₁² + x₂²)`. -/
def cylRadius (x : Fin 4 → ℝ) : ℝ := √(x 1 ^ 2 + x 2 ^ 2)

/-- Positivity `0 < cylRadius x` on `cylDomain4`. -/
theorem cylRadius_pos {x : Fin 4 → ℝ} (hx : x ∈ cylDomain4) : 0 < cylRadius x :=
  Real.sqrt_pos.mpr hx

/-- Identity `cylRadius x ^ 2 = x₁² + x₂²` on `cylDomain4`. -/
theorem cylRadius_sq {x : Fin 4 → ℝ} (hx : x ∈ cylDomain4) :
    cylRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 :=
  Real.sq_sqrt hx.le

/-- On `cylDomain4`, the vector `(2, -y/ρ, x/ρ, 0)` has Minkowski norm squared `-3 ≠ -1`. -/
theorem rotatingTypoVec_norm_eq_neg_three (x : cylDomain4) :
    let v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
      (chartTangentEquiv cylDomain4 x).symm ![2, -x.1 2 / cylRadius x.1, x.1 1 / cylRadius x.1, 0]
    minkowskiMetric4 cylDomain4 x v v = -3 := by
  intro v
  have hne : cylRadius x.1 ≠ 0 := (cylRadius_pos x.2).ne'
  have hsq : cylRadius x.1 ^ 2 = x.1 1 ^ 2 + x.1 2 ^ 2 := cylRadius_sq x.2
  rw [minkowskiMetric4_apply, (chartTangentEquiv cylDomain4 x).apply_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hne]; linarith [hsq]

/-- Coordinate components `(√2, -x₂ / ρ, x₁ / ρ, 0)` of the unit rotating observer in 4D Minkowski
spacetime. -/
def minkowskiRotatingVec (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![√2, -x 2 / cylRadius x, x 1 / cylRadius x, 0]

private theorem contDiffOn_cylRadius : ContDiffOn ℝ ∞ cylRadius cylDomain4 :=
  (((contDiff_coord4 1).pow 2).add ((contDiff_coord4 2).pow 2)).contDiffOn.sqrt fun _ hx ↦ hx.ne'

private theorem contDiffOn_minkowskiRotatingVec (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ minkowskiRotatingVec x i) cylDomain4 := by
  have hne : ∀ x ∈ (cylDomain4 : Set (Fin 4 → ℝ)), cylRadius x ≠ 0 :=
    fun _ hx ↦ (cylRadius_pos hx).ne'
  fin_cases i
  · exact contDiffOn_const
  · exact (contDiff_coord4 2).neg.contDiffOn.div contDiffOn_cylRadius hne
  · exact (contDiff_coord4 1).contDiffOn.div contDiffOn_cylRadius hne
  · exact contDiffOn_const

/-- The unit **rotating observer** `\tilde{u} = (√2, -y/ρ, x/ρ, 0)` on `cylDomain4` in 4D Minkowski
spacetime. -/
def minkowskiRotatingObserver : ObserverField (minkowskiMetric4 cylDomain4) where
  toContMDiffSection :=
    chartVecSection cylDomain4 minkowskiRotatingVec contDiffOn_minkowskiRotatingVec
  norm_sq x := by
    have hne : cylRadius x.1 ≠ 0 := (cylRadius_pos x.2).ne'
    have hsq : cylRadius x.1 ^ 2 = x.1 1 ^ 2 + x.1 2 ^ 2 := cylRadius_sq x.2
    have h2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
    change minkowskiMetric4 cylDomain4 x
      (chartVecSection cylDomain4 minkowskiRotatingVec contDiffOn_minkowskiRotatingVec x)
      (chartVecSection cylDomain4 minkowskiRotatingVec contDiffOn_minkowskiRotatingVec x) = -1
    rw [minkowskiMetric4_apply, chartTangentEquiv_chartVecSection]
    simp only [minkowskiRotatingVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_mul, h2]
    field_simp [hne]; linarith [hsq]

/-- Coordinate components of `minkowskiRotatingObserver`. -/
@[simp]
theorem chartTangentEquiv_minkowskiRotatingObserver (x : cylDomain4) :
    chartTangentEquiv cylDomain4 x (minkowskiRotatingObserver x) = minkowskiRotatingVec x.1 :=
  chartTangentEquiv_chartVecSection cylDomain4 minkowskiRotatingVec
    contDiffOn_minkowskiRotatingVec x

private theorem partialDeriv_cylRadiusSq (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv (fun y : Fin 4 → ℝ ↦ y 1 ^ 2 + y 2 ^ 2) μ x =
      if μ = 1 then 2 * x 1 else if μ = 2 then 2 * x 2 else 0 := by
  have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hd2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 2) x :=
    differentiableAt_pi.mp differentiableAt_id 2
  have hsq : (fun y : Fin 4 → ℝ ↦ y 1 ^ 2 + y 2 ^ 2) = fun y ↦ y 1 * y 1 + y 2 * y 2 := by
    funext y; ring
  rw [hsq, partialDeriv_add (f := fun y ↦ y 1 * y 1) (g := fun y ↦ y 2 * y 2)
      (hd1.mul hd1) (hd2.mul hd2),
    partialDeriv_mul (f := fun y ↦ y 1) (g := fun y ↦ y 1) hd1 hd1,
    partialDeriv_mul (f := fun y ↦ y 2) (g := fun y ↦ y 2) hd2 hd2,
    partialDeriv_proj, partialDeriv_proj]
  fin_cases μ <;> simp <;> ring

private theorem partialDeriv_minkowskiRotatingVec (x : cylDomain4) (μ ν : Fin 4) :
    let ρ := cylRadius x.1
    partialDeriv (fun y ↦ minkowskiRotatingVec y μ) ν x.1 =
      Matrix.of ![![0, 0, 0, 0],
        ![0, x.1 1 * x.1 2 / ρ ^ 3, -x.1 1 ^ 2 / ρ ^ 3, 0],
        ![0, x.1 2 ^ 2 / ρ ^ 3, -x.1 1 * x.1 2 / ρ ^ 3, 0],
        ![0, 0, 0, 0]] μ ν := by
  intro ρ
  have hs_pos : 0 < x.1 1 ^ 2 + x.1 2 ^ 2 := x.2
  have hρ_ne : ρ ≠ 0 := (cylRadius_pos x.2).ne'
  have hs_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1 ^ 2 + y 2 ^ 2) x.1 :=
    ((differentiableAt_pi.mp differentiableAt_id 1).pow 2).add
      ((differentiableAt_pi.mp differentiableAt_id 2).pow 2)
  have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x.1 :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hd2_neg : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ -y 2) x.1 :=
    (differentiableAt_pi.mp differentiableAt_id 2).fun_neg
  fin_cases μ
  · fin_cases ν <;> simp [minkowskiRotatingVec]
  · change partialDeriv (fun y : Fin 4 → ℝ ↦ -y 2 / √(y 1 ^ 2 + y 2 ^ 2)) ν x.1 = _
    rw [partialDeriv_div_sqrt hd2_neg hs_diff hs_pos, partialDeriv_neg, partialDeriv_proj,
      partialDeriv_cylRadiusSq]
    fin_cases ν <;> simp [ρ, cylRadius]
    · field_simp [hρ_ne]
    · field_simp [hρ_ne]; ring
  · change partialDeriv (fun y : Fin 4 → ℝ ↦ y 1 / √(y 1 ^ 2 + y 2 ^ 2)) ν x.1 = _
    rw [partialDeriv_div_sqrt hd1 hs_diff hs_pos, partialDeriv_proj, partialDeriv_cylRadiusSq]
    fin_cases ν <;> simp [ρ, cylRadius]
    · field_simp [hρ_ne]; ring
    · field_simp [hρ_ne]
  · fin_cases ν <;> simp [minkowskiRotatingVec]

/-- Acceleration vector of `minkowskiRotatingObserver`:
`\tilde{\dot{u}}^μ = (0, -x / ρ², -y / ρ², 0)`. -/
theorem minkowskiRotatingObserver_accel (x : cylDomain4) :
    chartTangentEquiv cylDomain4 x (minkowskiRotatingObserver.accel x) =
      ![0, -x.1 1 / cylRadius x.1 ^ 2, -x.1 2 / cylRadius x.1 ^ 2, 0] := by
  have hρ_ne : cylRadius x.1 ≠ 0 := (cylRadius_pos x.2).ne'
  have hρ_sq : cylRadius x.1 ^ 2 = x.1 1 ^ 2 + x.1 2 ^ 2 := cylRadius_sq x.2
  ext μ
  rw [ObserverField.accel_def]
  change chartTangentEquiv cylDomain4 x
    ((minkowskiMetric4 cylDomain4).leviCivitaConnection
      (chartVecSection cylDomain4 minkowskiRotatingVec contDiffOn_minkowskiRotatingVec) x
      (minkowskiRotatingObserver x)) μ = _
  rw [minkowskiMetric4_covDeriv_coord, chartTangentEquiv_minkowskiRotatingObserver,
    Fin.sum_univ_four]
  simp only [partialDeriv_minkowskiRotatingVec x μ]
  fin_cases μ
  · simp [minkowskiRotatingVec]
  · simp [minkowskiRotatingVec]; field_simp [hρ_ne]; linear_combination x.1 1 * hρ_sq
  · simp [minkowskiRotatingVec]; field_simp [hρ_ne]; linear_combination x.1 2 * hρ_sq
  · simp [minkowskiRotatingVec]

/-- Expansion scalar of `minkowskiRotatingObserver`: `\tilde{\Theta} = 0`. -/
@[simp]
theorem minkowskiRotatingObserver_expansion (x : cylDomain4) :
    minkowskiRotatingObserver.expansion x = 0 := by
  rw [ObserverField.expansion_def]
  change divVec (minkowskiMetric4 cylDomain4).leviCivitaConnection
    (chartVecSection cylDomain4 minkowskiRotatingVec contDiffOn_minkowskiRotatingVec) x = 0
  rw [minkowskiMetric4_divVec, Fin.sum_univ_four]
  simp [partialDeriv_minkowskiRotatingVec]; ring

private theorem minkowskiRotatingObserver_covAccel4 (x : cylDomain4) (μ ν : Fin 4) :
    let ρ := cylRadius x.1
    covAccel4 minkowskiRotatingObserver x μ ν =
      Matrix.of ![![0, 0, 0, 0],
        ![√2 * x.1 1 / ρ ^ 2, 2 * x.1 1 * x.1 2 / ρ ^ 3, -2 * x.1 1 ^ 2 / ρ ^ 3, 0],
        ![√2 * x.1 2 / ρ ^ 2, 2 * x.1 2 ^ 2 / ρ ^ 3, -2 * x.1 1 * x.1 2 / ρ ^ 3, 0],
        ![0, 0, 0, 0]] μ ν := by
  intro ρ
  have hρ_ne : ρ ≠ 0 := (cylRadius_pos x.2).ne'
  rw [covAccel4_def]
  change minkowskiMetric4 cylDomain4 x
      ((minkowskiMetric4 cylDomain4).leviCivitaConnection
        (chartVecSection cylDomain4 minkowskiRotatingVec contDiffOn_minkowskiRotatingVec) x
        (chartCoordBasis cylDomain4 x ν))
      (chartCoordBasis cylDomain4 x μ) + _ = _
  rw [minkowskiMetric4_covDeriv_basis, partialDeriv_minkowskiRotatingVec,
    minkowskiMetric4_apply_basis_right, minkowskiMetric4_apply_basis_right,
    minkowskiRotatingObserver_accel, chartTangentEquiv_minkowskiRotatingObserver,
    minkowskiMatrix4_eq]
  fin_cases μ <;> fin_cases ν <;> simp [minkowskiRotatingVec, Matrix.diagonal, ρ] <;>
    field_simp [hρ_ne] <;> ring

/-- Vorticity tensor `\tilde{\omega}_{μν}` of `minkowskiRotatingObserver` in the Cartesian
coordinate basis. -/
theorem minkowskiRotatingObserver_vorticity_basis (x : cylDomain4) (μ ν : Fin 4) :
    minkowskiRotatingObserver.vorticity x
        (chartCoordBasis cylDomain4 x μ) (chartCoordBasis cylDomain4 x ν) =
      -(√2 * cylRadius x.1 ^ 2)⁻¹ * Matrix.of
        ![![0, x.1 1, x.1 2, 0],
          ![-x.1 1, 0, √2 * cylRadius x.1, 0],
          ![-x.1 2, -√2 * cylRadius x.1, 0, 0],
          ![0, 0, 0, 0]] μ ν := by
  have hρ_ne : cylRadius x.1 ≠ 0 := (cylRadius_pos x.2).ne'
  have hρ_sq : cylRadius x.1 ^ 2 = x.1 1 ^ 2 + x.1 2 ^ 2 := cylRadius_sq x.2
  have hsqrt2_ne : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrt2_sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [vorticity_basis_eq_covAccel4, minkowskiRotatingObserver_covAccel4,
    minkowskiRotatingObserver_covAccel4]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.of_apply] <;>
    field_simp [hρ_ne, hsqrt2_ne] <;>
    first | linear_combination x.1 1 * hsqrt2_sq | linear_combination x.1 2 * hsqrt2_sq |
      linear_combination -hρ_sq | linear_combination hρ_sq

/-- Shear tensor `\tilde{\sigma}_{μν}` of `minkowskiRotatingObserver` in the Cartesian coordinate
basis. -/
theorem minkowskiRotatingObserver_shear_basis (x : cylDomain4) (μ ν : Fin 4) :
    minkowskiRotatingObserver.shear x
        (chartCoordBasis cylDomain4 x μ) (chartCoordBasis cylDomain4 x ν) =
      (√2 * cylRadius x.1 ^ 3)⁻¹ * Matrix.of
        ![![0, x.1 1 * cylRadius x.1, x.1 2 * cylRadius x.1, 0],
          ![x.1 1 * cylRadius x.1, 2 * √2 * x.1 1 * x.1 2,
            √2 * (x.1 2 ^ 2 - x.1 1 ^ 2), 0],
          ![x.1 2 * cylRadius x.1, √2 * (x.1 2 ^ 2 - x.1 1 ^ 2),
            -2 * √2 * x.1 1 * x.1 2, 0],
          ![0, 0, 0, 0]] μ ν := by
  have hρ_ne : cylRadius x.1 ≠ 0 := (cylRadius_pos x.2).ne'
  have hsqrt2_ne : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  rw [shear_apply_eq_extrinsicCurv_sub, minkowskiRotatingObserver_expansion,
    extrinsicCurv_basis_eq_covAccel4, minkowskiRotatingObserver_covAccel4,
    minkowskiRotatingObserver_covAccel4]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.of_apply] <;>
    field_simp [hρ_ne, hsqrt2_ne] <;>
    first | ring1 | simp only [pow_two, h2]

/-- The vorticity of `minkowskiRotatingObserver` is nonzero at every point of `cylDomain4`. -/
theorem minkowskiRotatingObserver_vorticity_ne_zero (x : cylDomain4) :
    minkowskiRotatingObserver.vorticity x ≠ 0 := by
  intro hω
  have h12 := congrArg
    (fun B ↦ B (chartCoordBasis cylDomain4 x 1) (chartCoordBasis cylDomain4 x 2)) hω
  rw [minkowskiRotatingObserver_vorticity_basis x 1 2, LinearMap.zero_apply,
    LinearMap.zero_apply] at h12
  have hρ_pos : 0 < cylRadius x.1 := cylRadius_pos x.2
  have hρ_ne : cylRadius x.1 ≠ 0 := hρ_pos.ne'
  have hsqrt2_ne : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at h12
  have hval : -(√2 * cylRadius x.1 ^ 2)⁻¹ * (√2 * cylRadius x.1) = -(cylRadius x.1)⁻¹ := by
    field_simp [hρ_ne, hsqrt2_ne]
  rw [hval] at h12
  linarith [inv_pos.mpr hρ_pos]

/-- `minkowskiRotatingObserver` does not generate a spatial foliation on `cylDomain4`. -/
theorem minkowskiRotatingObserver_not_isDistFoliation :
    ¬ minkowskiRotatingObserver.almostProduct.IsDistFoliation := by
  rw [minkowskiRotatingObserver.spatialDist_isDistFoliation_iff]
  exact fun hall ↦ minkowskiRotatingObserver_vorticity_ne_zero
    ⟨![0, 1, 0, 0], mem_cylDomain4_sample⟩ (hall ⟨![0, 1, 0, 0], mem_cylDomain4_sample⟩)

/-- The spatial distribution of `minkowskiRotatingObserver` is not Frobenius involutive on
`cylDomain4`. -/
theorem minkowskiRotatingObserver_not_isInvolutiveDistribution :
    ¬ IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) minkowskiRotatingObserver.spatialDist := by
  rw [minkowskiRotatingObserver.spatialDist_isInvolutiveDistribution_iff]
  exact fun hall ↦ minkowskiRotatingObserver_vorticity_ne_zero
    ⟨![0, 1, 0, 0], mem_cylDomain4_sample⟩ (hall ⟨![0, 1, 0, 0], mem_cylDomain4_sample⟩)

/-- Pure `xy`-plane spatial rotation matrix aligning `(0, 1, 0)` with `(-y/ρ, x/ρ, 0)`. -/
def minkowskiXYRotMatrix (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, x 1 / cylRadius x, -x 2 / cylRadius x, 0],
    ![0, x 2 / cylRadius x, x 1 / cylRadius x, 0], ![0, 0, 0, 1]]

/-- Constant `ty`-direction Lorentz boost matrix with `cosh α = √2` and `sinh α = 1`. -/
def minkowskiTYBoostMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![√2, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, √2, 0], ![0, 0, 0, 1]]

/-- Combined Lorentz matrix `ξ^μ_ν` mapping `(1, 0, 0, 0)` to `minkowskiRotatingVec x`. -/
def minkowskiRotBoostMatrix (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (cylRadius x)⁻¹ • Matrix.of
    ![![√2 * cylRadius x, 0, cylRadius x, 0], ![-x 2, x 1, -√2 * x 2, 0],
      ![x 1, x 2, √2 * x 1, 0], ![0, 0, 0, cylRadius x]]

/-- `minkowskiXYRotMatrix x` is a Lorentz matrix at every `x ∈ cylDomain4`. -/
theorem minkowskiXYRotMatrix_lorentz {x : Fin 4 → ℝ} (hx : x ∈ cylDomain4) :
    (minkowskiXYRotMatrix x)ᵀ * minkowskiMatrix4 * minkowskiXYRotMatrix x = minkowskiMatrix4 := by
  have hρ_ne : cylRadius x ≠ 0 := (cylRadius_pos hx).ne'
  have hρ_sq : cylRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 := cylRadius_sq hx
  rw [minkowskiMatrix4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiXYRotMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]
  · field_simp [hρ_ne]; linarith [hρ_sq]
  · field_simp [hρ_ne]; ring
  · field_simp [hρ_ne]; ring
  · field_simp [hρ_ne]; linarith [hρ_sq]

/-- `minkowskiTYBoostMatrix` is a Lorentz matrix. -/
theorem minkowskiTYBoostMatrix_lorentz :
    minkowskiTYBoostMatrixᵀ * minkowskiMatrix4 * minkowskiTYBoostMatrix = minkowskiMatrix4 := by
  have h2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  rw [minkowskiMatrix4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiTYBoostMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;>
    linarith [h2]

/-- On `cylDomain4`, `minkowskiRotBoostMatrix x` factors as the `xy`-plane rotation composed with
the `ty`-direction boost. -/
theorem minkowskiRotBoostMatrix_eq_mul {x : Fin 4 → ℝ} (hx : x ∈ cylDomain4) :
    minkowskiRotBoostMatrix x = minkowskiXYRotMatrix x * minkowskiTYBoostMatrix := by
  have hρ_ne : cylRadius x ≠ 0 := (cylRadius_pos hx).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiRotBoostMatrix, minkowskiXYRotMatrix, minkowskiTYBoostMatrix,
      Matrix.mul_apply, Fin.sum_univ_four]
  all_goals field_simp [hρ_ne]

/-- `minkowskiRotBoostMatrix x` preserves `minkowskiMatrix4` at every `x ∈ cylDomain4`. -/
theorem minkowskiRotBoostMatrix_lorentz {x : Fin 4 → ℝ} (hx : x ∈ cylDomain4) :
    (minkowskiRotBoostMatrix x)ᵀ * minkowskiMatrix4 * minkowskiRotBoostMatrix x =
      minkowskiMatrix4 := by
  rw [minkowskiRotBoostMatrix_eq_mul hx, Matrix.transpose_mul]
  calc minkowskiTYBoostMatrixᵀ * (minkowskiXYRotMatrix x)ᵀ * minkowskiMatrix4 *
        (minkowskiXYRotMatrix x * minkowskiTYBoostMatrix)
      = minkowskiTYBoostMatrixᵀ *
          ((minkowskiXYRotMatrix x)ᵀ * minkowskiMatrix4 * minkowskiXYRotMatrix x) *
          minkowskiTYBoostMatrix := by simp only [Matrix.mul_assoc]
    _ = minkowskiTYBoostMatrixᵀ * minkowskiMatrix4 * minkowskiTYBoostMatrix := by
        rw [minkowskiXYRotMatrix_lorentz hx]
    _ = minkowskiMatrix4 := minkowskiTYBoostMatrix_lorentz

/-- Applying `minkowskiRotBoostMatrix x` to `(1, 0, 0, 0)` yields the rotating observer
`\tilde{u}^μ = ξ^μ_ν u^ν` on `cylDomain4`. -/
theorem minkowskiRotBoostMatrix_mulVec_e0 (x : cylDomain4) :
    (minkowskiRotBoostMatrix x.1).mulVec ![1, 0, 0, 0] =
      chartTangentEquiv cylDomain4 x (minkowskiRotatingObserver x) := by
  have hρ_ne : cylRadius x.1 ≠ 0 := (cylRadius_pos x.2).ne'
  rw [chartTangentEquiv_minkowskiRotatingObserver]
  ext i
  fin_cases i <;>
    simp [minkowskiRotBoostMatrix, minkowskiRotatingVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  all_goals field_simp [hρ_ne]

end RotatingObserver

end Papers.arxiv_2408_16513
