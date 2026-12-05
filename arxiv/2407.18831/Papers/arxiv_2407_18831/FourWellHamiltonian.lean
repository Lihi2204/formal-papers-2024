module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Jiménez López and Víctor José García Garrido, "Learning the Chaotic and Regular Nature of
Trajectories in Hamiltonian Systems with Lagrangian descriptors", arXiv:2407.18831 (2024),
https://arxiv.org/abs/2407.18831. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Dynamics.Flow.PoincareSection
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Geometry.Symplectic.Hamiltonian.Stability
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Four-Well Hamiltonian System: Potential, Flow, and Poincaré Section (`arXiv:2407.18831`)

This module formalizes the two-degree-of-freedom four-well Hamiltonian system from Appendix A of
Javier Jiménez López and Víctor José García Garrido, *Learning the Chaotic and Regular Nature of
Trajectories in Hamiltonian Systems with Lagrangian descriptors* (`arXiv:2407.18831v1`, lines
501–540), on the symplectic phase space `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`
with coordinates `(q, p) = ((x, y), (p_x, p_y))` and symplectic form `TauCeti.stdSymplecticForm`.

## Main declarations

* `fourWellPotential`, `fourWellHamiltonian`, `fourWellGrad`,
  `fourWellVectorField`, `fourWellPrintedVectorField`: potential energy surface,
  Hamiltonian, exact potential gradient, repaired Hamilton's equations, and as-printed equations.
* `contDiff_fourWellPotential`, `contDiff_fourWellHamiltonian`,
  `contDiff_fourWellVectorField`, `hamiltonianVectorField_fourWellHamiltonian`:
  smoothness (`ContDiff ℝ ⊤`) and exact Hamilton's equations via `TauCeti.stdSymplecticForm`.
* `fourWellPotential_ge_half_quartic`, `tendsto_fourWellPotential_cobounded`,
  `isCompact_sublevel_fourWellHamiltonian`, `isProperMap_fourWellHamiltonian`,
  `existsUnique_globalForward_fourWell`: coercivity, compact energy sublevels, properness,
  and global forward existence, uniqueness, and energy conservation on `[0, ∞)` for `β ≥ 0`.
* `fourWellSectionProj`, `fourWellPoincareSection`,
  `isPosTransverseTo_fourWellSection_iff`,
  `eventually_crossing_fourWellPoincareSection`: the Poincaré section `y = 0, p_y ≥ 0`.
* `erratum_fourwell_ham_eqs_printed`,
  `exists_integralCurve_fourWellPrintedVectorField_not_conserves_energy`: counterexample
  showing the as-printed equations fail Hamilton's equations and energy conservation.

## Source correspondence

From `manuscript.tex` (`arXiv:2407.18831v1`, lines 501–540):
`\label{fourwells_ham}` (`fourWellHamiltonian`), `\label{pes_fourwells}`
(`fourWellPotential`), Hamilton's equations lines 513–518 (`fourWellVectorField`,
`fourWellPrintedVectorField`), and Poincaré section `y = 0, p_y ≥ 0` line 539
(`fourWellPoincareSection`). See `Papers.arxiv_2407_18831.FourWellEquilibria` for the
critical-point, Hessian, Morse-index, Lyapunov-stability, and Table 1 regime analysis.

## Formalization Notes

In `arXiv:2407.18831v1` (`manuscript.tex`, lines 516–517), the
printed equations for `ṗ_x` and `ṗ_y` read `-4 x^3 + 2 α x + δ - 2 β y^2` and
`-4 y^3 + 2 y - 2 β x^2`, omitting `x` from `-2 β x y^2` and `y` from `-2 β x^2 y`. At
`α = β = δ = 1`, `z₀ = ((2, 1), (1, 1))`, the printed vector field disagrees with `X_H` and gives
energy derivative `2 ≠ 0` (`erratum_fourwell_ham_eqs_printed`).
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2407_18831
open Dynamics

/-! ### 1. Potential, Hamiltonian, Vector Fields, Smoothness, and Hamilton's Equations -/

/-- The four-well potential `V(x, y) = x^4 - α x^2 - δ x + y^4 - y^2 + β x^2 y^2`. -/
def fourWellPotential (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q 0 ^ 4 - α * q 0 ^ 2 - δ * q 0 + q 1 ^ 4 - q 1 ^ 2 + β * q 0 ^ 2 * q 1 ^ 2

theorem fourWellPotential_def (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellPotential α β δ q =
      q 0 ^ 4 - α * q 0 ^ 2 - δ * q 0 + q 1 ^ 4 - q 1 ^ 2 + β * q 0 ^ 2 * q 1 ^ 2 := rfl

@[simp, grind =]
theorem fourWellPotential_apply (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellPotential α β δ q =
      q 0 ^ 4 - α * q 0 ^ 2 - δ * q 0 + q 1 ^ 4 - q 1 ^ 2 + β * q 0 ^ 2 * q 1 ^ 2 := rfl

/-- The four-well Hamiltonian `H(q, p) = (p_x^2 + p_y^2) / 2 + V(q)`. -/
noncomputable def fourWellHamiltonian (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.2 1 ^ 2) + fourWellPotential α β δ z.1

theorem fourWellHamiltonian_def (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    fourWellHamiltonian α β δ z =
      (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.2 1 ^ 2) + fourWellPotential α β δ z.1 := rfl

@[simp, grind =]
theorem fourWellHamiltonian_apply (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    fourWellHamiltonian α β δ z =
      (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.2 1 ^ 2) + fourWellPotential α β δ z.1 := rfl

/-- The exact Euclidean gradient `(∂_x V, ∂_y V)` of `fourWellPotential`. -/
noncomputable def fourWellGrad (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4 * q 0 ^ 3 - 2 * α * q 0 - δ + 2 * β * q 0 * q 1 ^ 2,
    4 * q 1 ^ 3 - 2 * q 1 + 2 * β * q 0 ^ 2 * q 1]

theorem fourWellGrad_def (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellGrad α β δ q =
      WithLp.toLp 2 ![4 * q 0 ^ 3 - 2 * α * q 0 - δ + 2 * β * q 0 * q 1 ^ 2,
        4 * q 1 ^ 3 - 2 * q 1 + 2 * β * q 0 ^ 2 * q 1] := rfl

@[simp, grind =]
theorem fourWellGrad_apply_zero (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellGrad α β δ q 0 = 4 * q 0 ^ 3 - 2 * α * q 0 - δ + 2 * β * q 0 * q 1 ^ 2 := rfl

@[simp, grind =]
theorem fourWellGrad_apply_one (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellGrad α β δ q 1 = 4 * q 1 ^ 3 - 2 * q 1 + 2 * β * q 0 ^ 2 * q 1 := rfl

/-- Repaired Hamiltonian vector field of the four-well system. -/
noncomputable def fourWellVectorField (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (z.2, WithLp.toLp 2 ![-4 * z.1 0 ^ 3 + 2 * α * z.1 0 + δ - 2 * β * z.1 0 * z.1 1 ^ 2,
    -4 * z.1 1 ^ 3 + 2 * z.1 1 - 2 * β * z.1 0 ^ 2 * z.1 1])

theorem fourWellVectorField_def (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    fourWellVectorField α β δ z =
      (z.2, WithLp.toLp 2 ![-4 * z.1 0 ^ 3 + 2 * α * z.1 0 + δ - 2 * β * z.1 0 * z.1 1 ^ 2,
        -4 * z.1 1 ^ 3 + 2 * z.1 1 - 2 * β * z.1 0 ^ 2 * z.1 1]) := rfl

@[simp, grind =]
theorem fourWellVectorField_fst (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (fourWellVectorField α β δ z).1 = z.2 := rfl

@[simp, grind =]
theorem fourWellVectorField_snd_zero (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (fourWellVectorField α β δ z).2 0 =
      -4 * z.1 0 ^ 3 + 2 * α * z.1 0 + δ - 2 * β * z.1 0 * z.1 1 ^ 2 := rfl

@[simp, grind =]
theorem fourWellVectorField_snd_one (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (fourWellVectorField α β δ z).2 1 =
      -4 * z.1 1 ^ 3 + 2 * z.1 1 - 2 * β * z.1 0 ^ 2 * z.1 1 := rfl

/-- The momentum component of `fourWellVectorField` equals `-fourWellGrad`. -/
theorem fourWellVectorField_snd_eq_neg_grad (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (fourWellVectorField α β δ z).2 = -fourWellGrad α β δ z.1 := by
  ext i; fin_cases i <;> dsimp [fourWellVectorField, fourWellGrad] <;> ring

/-- As-printed vector field from `arXiv:2407.18831v1` lines 513–518 (omitting `x` and `y` in the
coupling terms `-2 β y^2` and `-2 β x^2`). -/
noncomputable def fourWellPrintedVectorField (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (z.2, WithLp.toLp 2 ![-4 * z.1 0 ^ 3 + 2 * α * z.1 0 + δ - 2 * β * z.1 1 ^ 2,
    -4 * z.1 1 ^ 3 + 2 * z.1 1 - 2 * β * z.1 0 ^ 2])

theorem fourWellPrintedVectorField_def (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    fourWellPrintedVectorField α β δ z =
      (z.2, WithLp.toLp 2 ![-4 * z.1 0 ^ 3 + 2 * α * z.1 0 + δ - 2 * β * z.1 1 ^ 2,
        -4 * z.1 1 ^ 3 + 2 * z.1 1 - 2 * β * z.1 0 ^ 2]) := rfl

@[simp, grind =]
theorem fourWellPrintedVectorField_fst (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (fourWellPrintedVectorField α β δ z).1 = z.2 := rfl

@[simp, grind =]
theorem fourWellPrintedVectorField_snd_zero (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (fourWellPrintedVectorField α β δ z).2 0 =
      -4 * z.1 0 ^ 3 + 2 * α * z.1 0 + δ - 2 * β * z.1 1 ^ 2 := rfl

@[simp, grind =]
theorem fourWellPrintedVectorField_snd_one (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (fourWellPrintedVectorField α β δ z).2 1 =
      -4 * z.1 1 ^ 3 + 2 * z.1 1 - 2 * β * z.1 0 ^ 2 := rfl

private noncomputable abbrev e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable abbrev e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private theorem contDiff_coord (i : Fin 2) :
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The four-well potential is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_fourWellPotential (α β δ : ℝ) :
    ContDiff ℝ ⊤ (fourWellPotential α β δ) := by
  have hx := contDiff_coord 0; have hy := contDiff_coord 1
  unfold fourWellPotential
  exact (((((hx.pow 4).sub (contDiff_const.mul (hx.pow 2))).sub (contDiff_const.mul hx)).add
    (hy.pow 4)).sub (hy.pow 2)).add ((contDiff_const.mul (hx.pow 2)).mul (hy.pow 2))

/-- The four-well Hamiltonian is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_fourWellHamiltonian (α β δ : ℝ) :
    ContDiff ℝ ⊤ (fourWellHamiltonian α β δ) := by
  have hp0 := (contDiff_coord 0).comp
    (contDiff_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 2)))
  have hp1 := (contDiff_coord 1).comp
    (contDiff_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 2)))
  exact ((contDiff_const (c := (1 / 2 : ℝ))).mul ((hp0.pow 2).add (hp1.pow 2))).add
    ((contDiff_fourWellPotential α β δ).comp contDiff_fst)

private theorem contDiff_twoCoordVec {f0 f1 : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf0 : ContDiff ℝ ⊤ f0) (hf1 : ContDiff ℝ ⊤ f1) :
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![f0 q, f1 q]) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![f0 q, f1 q]) =
      fun q ↦ f0 q • e0 + f1 q • e1 := by ext q i; fin_cases i <;> simp [e0, e1]
  rw [heq]
  exact (hf0.smul (contDiff_const (c := e0))).add (hf1.smul (contDiff_const (c := e1)))

/-- The repaired four-well vector field is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_fourWellVectorField (α β δ : ℝ) :
    ContDiff ℝ ⊤ (fourWellVectorField α β δ) := by
  have hx := contDiff_coord 0; have hy := contDiff_coord 1
  have h0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦
      -4 * q 0 ^ 3 + 2 * α * q 0 + δ - 2 * β * q 0 * q 1 ^ 2) :=
    (((contDiff_const.mul (hx.pow 3)).add (contDiff_const.mul hx)).add contDiff_const).sub
      ((contDiff_const.mul hx).mul (hy.pow 2))
  have h1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦
      -4 * q 1 ^ 3 + 2 * q 1 - 2 * β * q 0 ^ 2 * q 1) :=
    ((contDiff_const.mul (hy.pow 3)).add (contDiff_const.mul hy)).sub
      ((contDiff_const.mul (hx.pow 2)).mul hy)
  exact contDiff_snd.prodMk ((contDiff_twoCoordVec h0 h1).comp contDiff_fst)

/-- The printed vector field of the source preprint is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_fourWellPrintedVectorField (α β δ : ℝ) :
    ContDiff ℝ ⊤ (fourWellPrintedVectorField α β δ) := by
  have hx := contDiff_coord 0; have hy := contDiff_coord 1
  have h0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦
      -4 * q 0 ^ 3 + 2 * α * q 0 + δ - 2 * β * q 1 ^ 2) :=
    (((contDiff_const.mul (hx.pow 3)).add (contDiff_const.mul hx)).add contDiff_const).sub
      (contDiff_const.mul (hy.pow 2))
  have h1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦
      -4 * q 1 ^ 3 + 2 * q 1 - 2 * β * q 0 ^ 2) :=
    ((contDiff_const.mul (hy.pow 3)).add (contDiff_const.mul hy)).sub
      (contDiff_const.mul (hx.pow 2))
  exact contDiff_snd.prodMk ((contDiff_twoCoordVec h0 h1).comp contDiff_fst)

private theorem hasFDerivAt_fourWellPotential_clm (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fourWellPotential α β δ)
      ((4 * q 0 ^ 3 - 2 * α * q 0 - δ + 2 * β * q 0 * q 1 ^ 2) •
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (4 * q 1 ^ 3 - 2 * q 1 + 2 * β * q 0 ^ 2 * q 1) •
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
  have dx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := q)
  have dy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := q)
  refine ((((((dx.pow 4).sub ((dx.pow 2).const_mul α)).sub (dx.const_mul δ)).add
    (dy.pow 4)).sub (dy.pow 2)).add (((dx.pow 2).const_mul β).mul (dy.pow 2))).congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

/-- The four-well potential has exact gradient `fourWellGrad`. -/
theorem hasGradientAt_fourWellPotential (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fourWellPotential α β δ) (fourWellGrad α β δ q) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_fourWellPotential_clm α β δ q).congr_fderiv ?_
  ext v; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The gradient of `fourWellPotential` is `fourWellGrad`. -/
theorem gradient_fourWellPotential (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fourWellPotential α β δ) q = fourWellGrad α β δ q :=
  (hasGradientAt_fourWellPotential α β δ q).gradient

/-- Explicit formula for the Fréchet derivative of `fourWellPotential`. -/
theorem fderiv_fourWellPotential_apply (α β δ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fourWellPotential α β δ) q v =
      (4 * q 0 ^ 3 - 2 * α * q 0 - δ + 2 * β * q 0 * q 1 ^ 2) * v 0 +
        (4 * q 1 ^ 3 - 2 * q 1 + 2 * β * q 0 ^ 2 * q 1) * v 1 := by
  rw [(hasFDerivAt_fourWellPotential_clm α β δ q).fderiv]; simp [smul_eq_mul]

/-- Characterization of critical points of `fourWellPotential`. -/
theorem fderiv_fourWellPotential_eq_zero_iff (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fourWellPotential α β δ) q = 0 ↔
      4 * q 0 ^ 3 - 2 * α * q 0 - δ + 2 * β * q 0 * q 1 ^ 2 = 0 ∧
        4 * q 1 ^ 3 - 2 * q 1 + 2 * β * q 0 ^ 2 * q 1 = 0 := by
  have hiff : fderiv ℝ (fourWellPotential α β δ) q = 0 ↔
      ∇ (fourWellPotential α β δ) q = 0 := by simp [gradient]
  rw [hiff, gradient_fourWellPotential]
  constructor
  · intro h0
    exact ⟨by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0,
      by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simpa using ‹_›

/-- Fréchet derivative of `fourWellHamiltonian` in terms of partial gradients. -/
theorem hasFDerivAt_fourWellHamiltonian (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fourWellHamiltonian α β δ)
      ((innerSL ℝ (fourWellGrad α β δ z.1)).coprod (innerSL ℝ z.2)) z := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
  have hkin : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (w.2 0 ^ 2 + w.2 1 ^ 2))
      ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ _ _)) z := by
    refine (((hp0.pow 2).add (hp1.pow 2)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', PiLp.proj_apply, Function.comp_apply, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
    ring
  have hpot := ((hasGradientAt_fourWellPotential α β δ z.1).hasFDerivAt).comp z
    (hasFDerivAt_fst (p := z))
  refine (hkin.add hpot).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coprod_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  ring

/-- Explicit evaluation of `fderiv ℝ (fourWellHamiltonian α β δ) z v`. -/
theorem fderiv_fourWellHamiltonian_apply (α β δ : ℝ)
    (z v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fourWellHamiltonian α β δ) z v =
      (4 * z.1 0 ^ 3 - 2 * α * z.1 0 - δ + 2 * β * z.1 0 * z.1 1 ^ 2) * v.1 0 +
        (4 * z.1 1 ^ 3 - 2 * z.1 1 + 2 * β * z.1 0 ^ 2 * z.1 1) * v.1 1 +
        z.2 0 * v.2 0 + z.2 1 * v.2 1 := by
  rw [(hasFDerivAt_fourWellHamiltonian α β δ z).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, fourWellGrad_apply_zero, fourWellGrad_apply_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- **Exact Hamilton's equations**: `X_H = fourWellVectorField` under `stdSymplecticForm`. -/
theorem hamiltonianVectorField_fourWellHamiltonian (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (fourWellHamiltonian α β δ) z = fourWellVectorField α β δ z := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_fourWellHamiltonian α β δ z)]
  ext i
  · rfl
  · exact (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i)
      (fourWellVectorField_snd_eq_neg_grad α β δ z)).symm

@[simp]
theorem fderiv_fourWellHamiltonian_apply_fourWellVectorField (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fourWellHamiltonian α β δ) z (fourWellVectorField α β δ z) = 0 := by
  rw [← hamiltonianVectorField_fourWellHamiltonian]
  exact (TauCeti.stdSymplecticForm).fderiv_apply_hamiltonianVectorField
    (fourWellHamiltonian α β δ) z

/-- **Conservation of energy**: `fourWellHamiltonian` is constant along any integral curve of
`fourWellVectorField` on a preconnected set of times. -/
theorem fourWellHamiltonian_eq_of_hasDerivWithinAt (α β δ : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (fourWellVectorField α β δ (γ t)) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    fourWellHamiltonian α β δ (γ t) = fourWellHamiltonian α β δ (γ t₀) :=
  (TauCeti.stdSymplecticForm).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs
    (fun r hr ↦ by rw [hamiltonianVectorField_fourWellHamiltonian]; exact hγ r hr)
    (fun r _ ↦ (contDiff_fourWellHamiltonian α β δ).differentiable (by simp) (γ r))
    ht₀ ht

/-! ### 2. Coercivity, Compact Energy Sublevels, and Global Completeness (`β ≥ 0`) -/

/-- Explicit quartic lower bound for `fourWellPotential` when `β ≥ 0`. -/
theorem fourWellPotential_ge_half_quartic {α β δ : ℝ} (hβ : 0 ≤ β)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * (q 0 ^ 4 + q 1 ^ 4) - (α ^ 2 + (1 / 2 : ℝ) * δ ^ 2 + 3 / 4) ≤
      fourWellPotential α β δ q := by
  rw [fourWellPotential_apply]
  have hcross : 0 ≤ β * q 0 ^ 2 * q 1 ^ 2 := by positivity
  have h1 : 0 ≤ (1 / 2 : ℝ) * (q 1 ^ 2 - 1) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 4 : ℝ) * (q 0 ^ 2 - 2 * α) ^ 2 := by positivity
  have h3 : 0 ≤ (1 / 4 : ℝ) * (q 0 ^ 2 - 1) ^ 2 := by positivity
  have h4 : 0 ≤ (1 / 2 : ℝ) * (q 0 - δ) ^ 2 := by positivity
  linarith

/-- Norm-quartic coercivity lower bound for `fourWellPotential` when `β ≥ 0`. -/
theorem fourWellPotential_ge_quarter_norm_pow_four {α β δ : ℝ} (hβ : 0 ≤ β)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (1 / 4 : ℝ) * ‖q‖ ^ 4 - (α ^ 2 + (1 / 2 : ℝ) * δ ^ 2 + 3 / 4) ≤
      fourWellPotential α β δ q := by
  have hnorm : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hpow4 : ‖q‖ ^ 4 ≤ 2 * (q 0 ^ 4 + q 1 ^ 4) := by
    have hsq : 0 ≤ (q 0 ^ 2 - q 1 ^ 2) ^ 2 := sq_nonneg _
    have hq : ‖q‖ ^ 4 = (‖q‖ ^ 2) ^ 2 := by ring
    rw [hq, hnorm]; linarith
  linarith [fourWellPotential_ge_half_quartic (α := α) (δ := δ) hβ q]

/-- For `β ≥ 0`, `fourWellPotential α β δ q → +∞` as `‖q‖ → ∞`. -/
theorem tendsto_fourWellPotential_cobounded {α β δ : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fourWellPotential α β δ) (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) atTop := by
  set C : ℝ := α ^ 2 + (1 / 2 : ℝ) * δ ^ 2 + 3 / 4
  have hpow : Tendsto (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * ‖q‖ ^ 4 - C)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) atTop :=
    (((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_norm_cobounded_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 4)).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono (fourWellPotential_ge_quarter_norm_pow_four (α := α) (δ := δ) hβ) hpow

/-- Every energy sublevel `{z | fourWellHamiltonian α β δ z ≤ E}` is compact when `β ≥ 0`. -/
theorem isCompact_sublevel_fourWellHamiltonian {α β δ : ℝ} (hβ : 0 ≤ β) (E : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      fourWellHamiltonian α β δ z ≤ E} := by
  let C : ℝ := α ^ 2 + (1 / 2 : ℝ) * δ ^ 2 + 3 / 4
  have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      fourWellHamiltonian α β δ z ≤ E} :=
    isClosed_le (contDiff_fourWellHamiltonian α β δ).continuous continuous_const
  let M : ℝ := max (E + C) 0
  let R : ℝ := Real.sqrt (max (4 * M + 1) (2 * M))
  have hsub : {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      fourWellHamiltonian α β δ z ≤ E} ⊆ Metric.closedBall 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpot : (1 / 4 : ℝ) * ‖z.1‖ ^ 4 - C ≤ fourWellPotential α β δ z.1 :=
      fourWellPotential_ge_quarter_norm_pow_four (α := α) (δ := δ) hβ z.1
    have hp_sq : z.2 0 ^ 2 + z.2 1 ^ 2 = ‖z.2‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hkin_nn : 0 ≤ (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.2 1 ^ 2) := by positivity
    have h4nn : 0 ≤ (1 / 4 : ℝ) * ‖z.1‖ ^ 4 := by positivity
    have hH : (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.2 1 ^ 2) + fourWellPotential α β δ z.1 ≤ E := hz
    have h1 : (1 / 4 : ℝ) * ‖z.1‖ ^ 4 ≤ M := le_trans (by linarith) (le_max_left _ _)
    have h2 : (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤ M := by
      rw [← hp_sq]; exact le_trans (by linarith) (le_max_left _ _)
    have hq_sq : ‖z.1‖ ^ 2 ≤ 4 * M + 1 := by
      have hM : 0 ≤ M := le_max_right _ _; nlinarith only [h1, hM, sq_nonneg (‖z.1‖ ^ 2 - 1)]
    have hp_le : ‖z.2‖ ^ 2 ≤ 2 * M := by linarith
    change max ‖z.1‖ ‖z.2‖ ≤ R
    refine Real.le_sqrt_of_sq_le ?_
    rcases le_total ‖z.1‖ ‖z.2‖ with h12 | h21
    · rw [max_eq_right h12]; exact hp_le.trans (le_max_right _ _)
    · rw [max_eq_left h21]; exact hq_sq.trans (le_max_left _ _)
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2) ×
    EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset hclosed hsub

/-- For `β ≥ 0`, `fourWellHamiltonian α β δ` is a proper map. -/
theorem isProperMap_fourWellHamiltonian {α β δ : ℝ} (hβ : 0 ≤ β) :
    IsProperMap (fourWellHamiltonian α β δ) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(contDiff_fourWellHamiltonian α β δ).continuous, fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨E, hE⟩ := hK.bddAbove
    exact (isCompact_sublevel_fourWellHamiltonian hβ E).of_isClosed_subset
      (hK.isClosed.preimage (contDiff_fourWellHamiltonian α β δ).continuous) (fun _ hz ↦ hE hz)

/-- **Global forward existence, uniqueness, and energy conservation** on `[0, ∞)` for `β ≥ 0`. -/
theorem existsUnique_globalForward_fourWell {α β δ : ℝ} (hβ : 0 ≤ β)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      γ 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        fourWellHamiltonian α β δ (γ t) = fourWellHamiltonian α β δ z₀ ∧
          HasDerivAt γ (fourWellVectorField α β δ (γ t)) t) ∧
      ∀ η : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        η 0 = z₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt η (fourWellVectorField α β δ (η t)) (Ici 0) t) →
        EqOn η γ (Ici 0) := by
  have hv : ContDiffOn ℝ 1 (fourWellVectorField α β δ) univ :=
    ((contDiff_fourWellVectorField α β δ).of_le (by simp)).contDiffOn
  have hK : IsCompact
      {z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) |
        (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z =
          (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z₀ ∧
          fourWellHamiltonian α β δ z ≤ fourWellHamiltonian α β δ z₀} := by
    convert isCompact_sublevel_fourWellHamiltonian (α := α) (δ := δ) hβ
      (fourWellHamiltonian α β δ z₀) using 1
    ext z; simp
  obtain ⟨γ, hγ0, hγ, huniq⟩ :=
    ODE.existsUnique_globalForward_of_lyapunov_compactSublevel isOpen_univ hv
      (W' := fun z ↦ ((innerSL ℝ (fourWellGrad α β δ z.1)).coprod (innerSL ℝ z.2)))
      (fun z _ ↦ hasFDerivAt_fourWellHamiltonian α β δ z)
      (fun z _ ↦ by
        rw [← (hasFDerivAt_fourWellHamiltonian α β δ z).fderiv,
          fderiv_fourWellHamiltonian_apply_fourWellVectorField])
      (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (fun _ _ ↦ rfl) (mem_univ z₀) hK
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun η hη0 hη ↦ huniq η hη0 fun t ht ↦ ⟨mem_univ _, hη t ht⟩⟩
  have hcons := fourWellHamiltonian_eq_of_hasDerivWithinAt α β δ isPreconnected_Ici
    (fun s hs ↦ (hγ s hs).2.2.2.hasDerivWithinAt) (le_rfl : (0 : ℝ) ∈ Ici 0) ht
  rw [hγ0] at hcons
  exact ⟨hcons, (hγ t ht).2.2.2⟩

/-! ### 3. Poincaré Surface of Section `y = 0, p_y ≥ 0` -/

/-- Projection `z ↦ z.1 1` (the `y`-coordinate) defining the hyperplane section. -/
noncomputable def fourWellSectionProj :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)

theorem fourWellSectionProj_def :
    fourWellSectionProj =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _) := rfl

@[simp, grind =] theorem fourWellSectionProj_apply
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : fourWellSectionProj z = z.1 1 := rfl

/-- The Poincaré surface of section `y = 0, p_y ≥ 0` from `arXiv:2407.18831v1` (line 539). -/
noncomputable def fourWellPoincareSection :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  Dynamics.poincareSection fourWellSectionProj.toLinearMap 0 ∩ {z | 0 ≤ z.2 1}

theorem fourWellPoincareSection_def :
    fourWellPoincareSection =
      Dynamics.poincareSection fourWellSectionProj.toLinearMap 0 ∩ {z | 0 ≤ z.2 1} := rfl

@[simp, grind =] theorem mem_fourWellPoincareSection_iff
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    z ∈ fourWellPoincareSection ↔ z.1 1 = 0 ∧ 0 ≤ z.2 1 := Iff.rfl

theorem isClosed_fourWellPoincareSection : IsClosed fourWellPoincareSection :=
  (Dynamics.isClosed_poincareSection fourWellSectionProj 0).inter
    (isClosed_le continuous_const ((contDiff_coord 1).continuous.comp continuous_snd))

theorem isCompact_fourWellPoincareSection_sublevel {α β δ : ℝ} (hβ : 0 ≤ β) (E : ℝ) :
    IsCompact {z ∈ fourWellPoincareSection | fourWellHamiltonian α β δ z ≤ E} :=
  (isCompact_sublevel_fourWellHamiltonian hβ E).of_isClosed_subset
    (isClosed_fourWellPoincareSection.inter
      (isClosed_le (contDiff_fourWellHamiltonian α β δ).continuous continuous_const))
    (fun _ hz ↦ hz.2)

theorem isPosTransverseTo_fourWellSection_iff (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    Dynamics.IsPosTransverseTo fourWellSectionProj.toLinearMap 0
        (fourWellVectorField α β δ) z ↔ z.1 1 = 0 ∧ 0 < z.2 1 := by
  simp [Dynamics.isPosTransverseTo_iff]

/-- Trajectories crossing `fourWellPoincareSection` with `p_y > 0` cross strictly from
`y < 0` to `y > 0` and avoid the section on a punctured neighborhood of the crossing time. -/
theorem eventually_crossing_fourWellPoincareSection {α β δ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : HasDerivAt γ (fourWellVectorField α β δ (γ t₀)) t₀)
    (hmem : γ t₀ ∈ fourWellPoincareSection) (hpy : 0 < (γ t₀).2 1) :
    (∀ᶠ t in 𝓝[<] t₀, (γ t).1 1 < 0) ∧
      (∀ᶠ t in 𝓝[>] t₀, 0 < (γ t).1 1) ∧
      (∀ᶠ t in 𝓝[≠] t₀, γ t ∉ fourWellPoincareSection) := by
  have hpos : Dynamics.IsPosTransverseTo fourWellSectionProj.toLinearMap 0
      (fourWellVectorField α β δ) (γ t₀) :=
    (isPosTransverseTo_fourWellSection_iff α β δ (γ t₀)).2
      ⟨(mem_fourWellPoincareSection_iff.1 hmem).1, hpy⟩
  obtain ⟨hlt, hgt⟩ :=
    Dynamics.eventually_lt_and_gt_of_isPosTransverseTo (ℓ := fourWellSectionProj) hγ hpos
  have hne :=
    Dynamics.eventually_notMem_poincareSection_nhdsNE_of_isTransverseTo (ℓ := fourWellSectionProj)
      hγ hpos.isTransverseTo
  refine ⟨hlt, hgt, ?_⟩
  filter_upwards [hne] with t ht hmem_t
  exact ht (mem_fourWellPoincareSection_iff.1 hmem_t).1

/-! ### 4. Erratum 4 Counterexample (`arXiv:2407.18831v1`, lines 516–517) -/

/-- **Erratum 4 counterexample**: at `α = 1`, `β = 1`, `δ = 1`, `z₀ = ((2, 1), (1, 1))`,
`fourWellPrintedVectorField 1 1 1` disagrees with `X_H`, yields energy derivative `2 ≠ 0`, and
strictly increases energy past `t = 0` along any integral curve through `z₀`. -/
theorem erratum_fourwell_ham_eqs_printed :
    let z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      (WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 1])
    fourWellPrintedVectorField 1 1 1 z₀ ≠
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (fourWellHamiltonian 1 1 1) z₀ ∧
      fderiv ℝ (fourWellHamiltonian 1 1 1) z₀ (fourWellPrintedVectorField 1 1 1 z₀) = 2 ∧
      (2 : ℝ) ≠ 0 ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        γ 0 = z₀ → HasDerivAt γ (fourWellPrintedVectorField 1 1 1 (γ 0)) 0 →
        HasDerivAt (fun t ↦ fourWellHamiltonian 1 1 1 (γ t)) 2 0 ∧
          ∀ᶠ t in 𝓝[>] 0, fourWellHamiltonian 1 1 1 z₀ < fourWellHamiltonian 1 1 1 (γ t) := by
  intro z₀
  have hdiff : fourWellPrintedVectorField 1 1 1 z₀ ≠
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (fourWellHamiltonian 1 1 1) z₀ := by
    rw [hamiltonianVectorField_fourWellHamiltonian]
    intro heq
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ w.2 0)
      heq
    simp [z₀] at hcoord
  have hderiv_val :
      fderiv ℝ (fourWellHamiltonian 1 1 1) z₀ (fourWellPrintedVectorField 1 1 1 z₀) = 2 := by
    rw [fderiv_fourWellHamiltonian_apply]
    simp only [fourWellPrintedVectorField_fst, fourWellPrintedVectorField_snd_zero,
      fourWellPrintedVectorField_snd_one, z₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  refine ⟨hdiff, hderiv_val, two_ne_zero, fun γ hγ0 hγd ↦ ?_⟩
  have hd : HasDerivAt (fun t ↦ fourWellHamiltonian 1 1 1 (γ t)) 2 0 := by
    have hH := (hasFDerivAt_fourWellHamiltonian 1 1 1 z₀).comp_hasDerivAt_of_eq 0 hγd hγ0.symm
    refine hH.congr_deriv ?_
    rw [hγ0, ← (hasFDerivAt_fourWellHamiltonian 1 1 1 z₀).fderiv]
    exact hderiv_val
  have hgt : ∀ᶠ t in 𝓝[>] 0, fourWellHamiltonian 1 1 1 z₀ < fourWellHamiltonian 1 1 1 (γ t) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (eventually_gt_nhds zero_lt_two)
    filter_upwards [nhdsGT_le_nhdsNE (0 : ℝ) hslope, self_mem_nhdsWithin] with t ht ht0
    have hpos : 0 < t := ht0
    rw [slope_def_field, sub_zero, hγ0, div_pos_iff] at ht
    rcases ht with ⟨hnum, _⟩ | ⟨_, hbad⟩ <;> linarith
  exact ⟨hd, hgt⟩

/-- Non-vacuity witness for `erratum_fourwell_ham_eqs_printed`: an actual integral curve of
`fourWellPrintedVectorField 1 1 1` through `z₀ = ((2, 1), (1, 1))` exists on an open interval
`J ∋ 0` and fails energy conservation. -/
theorem exists_integralCurve_fourWellPrintedVectorField_not_conserves_energy :
    let z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      (WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 1])
    ∃ (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      IsOpen J ∧ (0 : ℝ) ∈ J ∧ γ 0 = z₀ ∧
      (∀ t ∈ J, HasDerivAt γ (fourWellPrintedVectorField 1 1 1 (γ t)) t) ∧
      HasDerivAt (fun t ↦ fourWellHamiltonian 1 1 1 (γ t)) 2 0 ∧
      ∀ᶠ t in 𝓝[>] 0, fourWellHamiltonian 1 1 1 z₀ < fourWellHamiltonian 1 1 1 (γ t) := by
  intro z₀
  have hv : ContDiffOn ℝ 1 (fourWellPrintedVectorField 1 1 1) univ :=
    ((contDiff_fourWellPrintedVectorField 1 1 1).of_le (by simp)).contDiffOn
  obtain ⟨J, γ, hJ_open, -, h0J, hγ0, hγ_sol, -, -, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (mem_univ z₀)
  obtain ⟨-, -, -, herr⟩ := erratum_fourwell_ham_eqs_printed
  obtain ⟨hd, hgt⟩ := herr γ hγ0 (hγ_sol 0 h0J).2
  exact ⟨J, γ, hJ_open, h0J, hγ0, fun t ht ↦ (hγ_sol t ht).2, hd, hgt⟩

end Papers.arxiv_2407_18831
