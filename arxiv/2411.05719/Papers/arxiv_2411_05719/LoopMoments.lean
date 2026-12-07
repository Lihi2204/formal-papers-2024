module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 1: Legendre Transforms for Moments", arXiv:2411.05719v1,
   https://arxiv.org/abs/2411.05719. Original paper copyright (c) 2024 Allan McRobie, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea
public import Papers.arxiv_2411_05719.LegendreStress

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Corsican Sum, Discrete Loops, Internal Moments, and Single-Loop Frame Examples

Formalizes Sections 4, 5, and 6 of Allan McRobie, *"A Complete Graphic Statics for Rigid-Jointed
3D Frames. Part 1: Legendre Transforms for Moments"* (`arXiv:2411.05719v1`):

* **Section 4 (Relation to the Corsican Sum)**:
  - `corsicanLinearStress`, `corsicanBodyPoint`, `corsicanDualNode`, and
    `corsican_a0_eq_neg_legendreDualAt`: in 4D extended coordinates `(1, x, y, z)` for the body
    cell and `(a₀, ξ, η, ζ)` for the dual polytope node, the linear stress function
    `f(x) = a₀ + ⟪ξ, x⟫_ℝ` satisfies `a₀ = -φ(ξ)` for `φ = ⟪ξ, x⟫_ℝ - f(x)`.
* **Section 3 & 5 (Discrete Loops, Resultants, Internal Moments, and Hybrid Objects)**:
  - `loopShoelaceBivector`: canonical discrete loop oriented-area bivector
    `(1/2) • ∑ K, wedge4 (loop (K + 1)) (loop K) : Bivector4`, linked to
    `Polygon.shoelaceAt` / `Polygon.shoelace` (`PaperLib.Geometry.Polygon.SignedArea`)
    and proved independent of choice of origin (`loopShoelaceBivector_translate`).
  - `dualLoopBivector`, `dualLoopForceBivector`, `dualLoopForceVec` (`P = (p/2) ∑_K ξ_K × ξ_{K+1}`),
    `dualLoopTotalMomentBivector`, and `dualLoopTotalMomentVec`
    (`M_tot = (p/2) ∑_K (φ_{K+1} ξ_K - φ_K ξ_{K+1})`): trapezoid equivalence
    `dualLoopTotalMomentBivector_eq_trapezoid`.
  - `hybridLoopVertex` (`(f_K(x), ξ_K)`) and `hybridLoopMomentBivector`
    (`M_int(x) = (p/2) ∑_K (f_K(x) ξ_{K+1} - f_{K+1}(x) ξ_K) ∧ h`):
    - **Exact Total = Offset + Internal Moment Decomposition**:
      `dualLoopTotalMomentBivector_eq_offset_add_internal` and
      `dualLoopTotalMomentVec_eq_cross_add_internal`, proving
      `Total Moment = (x × P) + Internal Moment`.
    - Exact agreement between the Corsican sum Minkowski loop projection and the hybrid loop
      projection (`corsican_eq_hybrid_internalMoment`), plus repaired coordinate identities
      `cross3_dualLoopForceVec_coord` and `bracket_Phi_xi_eq` with compiling counterexamples to
      unrepaired intermediate formulas.
* **Section 6 (Rectangular Frame and Curved Semi-Circular Loop Examples)**:
  - `triPhi`, `triXi`, `triangularDualLoop_force`, `triangularDualLoop_totalMoment`:
    force `(0, (1/2) p t s, 0)` along `j` and total moment `((1/2) p B t^2, 0, 0)` along `i`.
  - `rectFrame_hybrid_internalMoment`, `singleLoop_force_totalMoment_invariant`, and
    `curvedArc_hybrid_internalMoment`: spatial variation of internal bending/torsional moments
    along the rectangular frame and out-of-plane semicircular arc `ab` at angle `ψ`.

## Main declarations

* `Papers.arxiv_2411_05719.corsicanLinearStress`,
  `Papers.arxiv_2411_05719.corsican_a0_eq_neg_legendreDualAt`
* `Papers.arxiv_2411_05719.loopShoelaceBivector`,
  `Papers.arxiv_2411_05719.loopShoelaceBivector_translate`
* `Papers.arxiv_2411_05719.dualLoopBivector`,
  `Papers.arxiv_2411_05719.dualLoopForceVec`,
  `Papers.arxiv_2411_05719.dualLoopTotalMomentBivector`,
  `Papers.arxiv_2411_05719.dualLoopTotalMomentBivector_eq_trapezoid`,
  `Papers.arxiv_2411_05719.hybridLoopMomentBivector`,
  `Papers.arxiv_2411_05719.dualLoopTotalMomentBivector_eq_offset_add_internal`,
  `Papers.arxiv_2411_05719.dualLoopTotalMomentVec_eq_cross_add_internal`,
  `Papers.arxiv_2411_05719.corsican_eq_hybrid_internalMoment`
* `Papers.arxiv_2411_05719.cross3_dualLoopForceVec_coord`,
  `Papers.arxiv_2411_05719.errata_bwedgeP_missing_p_counterexample`,
  `Papers.arxiv_2411_05719.bracket_Phi_xi_eq`,
  `Papers.arxiv_2411_05719.errata_line313_sign_counterexample`
* `Papers.arxiv_2411_05719.triangularDualLoop_force`,
  `Papers.arxiv_2411_05719.triangularDualLoop_totalMoment`,
  `Papers.arxiv_2411_05719.rectFrame_hybrid_internalMoment`,
  `Papers.arxiv_2411_05719.singleLoop_force_totalMoment_invariant`,
  `Papers.arxiv_2411_05719.curvedArc_hybrid_internalMoment`

## Source correspondence

* `main.tex` (`arXiv:2411.05719v1`):
  - Section 3 (lines 205–218): discrete 4D loops and shoelace formula.
  - Section 4 (lines 220–246): relation to Corsican sum (`a₀ = -φ`).
  - Section 5 (lines 248–345): internal moments.
  - Section 6 & 6.1 (lines 348–434): rectangular frame and curved semicircular-ends frame examples.

## Formalization Notes

See `README.md#formalization-notes` for the missing `p` factor in Eq. (15)
and the `+ z [ζξ]` sign in Eq. (22) (`main.tex` line 313) of Section 5 (both formalized with
counterexamples and repaired identities above).
-/

public section

noncomputable section

open InnerProductSpace Real
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_05719

/-! ### Section 4: Relation to the Corsican Sum -/

section CorsicanSum

/-- Linear stress function `f(x) = a₀ + ⟪ξ, x⟫_ℝ` associated with a Corsican dual node
`(a₀, ξ)` over a body cell. -/
def corsicanLinearStress (a0 : ℝ) (ξ x : Space3) : ℝ :=
  a0 + ⟪ξ, x⟫_ℝ

/-- Definitional unfolding of `corsicanLinearStress`. -/
theorem corsicanLinearStress_def (a0 : ℝ) (ξ x : Space3) :
    corsicanLinearStress a0 ξ x = a0 + ⟪ξ, x⟫_ℝ := by rfl

/-- The 4D projective body point `(1, x)` in `Space4` from the Corsican sum construction. -/
def corsicanBodyPoint (x : Space3) : Space4 :=
  liftH 1 + liftSpatial x

/-- The 4D dual node `(a₀, ξ)` in `Space4`. -/
def corsicanDualNode (a0 : ℝ) (ξ : Space3) : Space4 :=
  liftH a0 + liftSpatial ξ

/-- The Corsican inner product `A^K · X` reproduces the linear stress function
`a₀ + ⟪ξ, x⟫_ℝ`. -/
@[simp, grind =]
theorem inner_corsicanDualNode_corsicanBodyPoint (a0 : ℝ) (ξ x : Space3) :
    ⟪corsicanDualNode a0 ξ, corsicanBodyPoint x⟫_ℝ = corsicanLinearStress a0 ξ x := by
  rw [inner_space4_split, corsicanDualNode, corsicanBodyPoint]
  simp [corsicanLinearStress_def]

/-- **Legendre–Corsican correspondence**: for a linear stress function `f(x) = a₀ + ⟪ξ, x⟫_ℝ`, the
Legendre dual value `legendreDualAt f x ξ = ⟪ξ, x⟫_ℝ - f(x)` equals `-a₀` identically (equivalently
`a₀ = -φ`). -/
theorem corsican_a0_eq_neg_legendreDualAt (a0 : ℝ) (ξ x : Space3) :
    legendreDualAt (corsicanLinearStress a0 ξ) x ξ = -a0 := by
  rw [legendreDualAt_def, corsicanLinearStress_def]
  ring

/-- The gradient of `corsicanLinearStress a0 ξ` at every `x : Space3` is `ξ`. -/
theorem hasGradientAt_corsicanLinearStress (a0 : ℝ) (ξ x : Space3) :
    HasGradientAt (corsicanLinearStress a0 ξ) ξ x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hid : HasFDerivAt (fun y : Space3 ↦ ⟪ξ, y⟫_ℝ) (toDual ℝ Space3 ξ) x := by
    have heq : (fun y : Space3 ↦ ⟪ξ, y⟫_ℝ) = ⇑(toDual ℝ Space3 ξ) := rfl
    exact heq ▸ (toDual ℝ Space3 ξ).hasFDerivAt
  exact hid.const_add a0

end CorsicanSum

/-! ### Section 3 & 5: Discrete 4D Loops and Oriented Shoelace Areas -/

section DiscreteLoops

/-- Oriented area bivector of a discrete `N`-gon loop `poly : Polygon Space4 N`, defined via the
shoelace formula `(1/2) • ∑ K, poly (K + 1) ∧ poly K = -(1/2) • poly.shoelace wedge4`. -/
def loopShoelaceBivector {N : ℕ} (poly : Polygon Space4 N) : Bivector4 :=
  (1 / 2 : ℝ) • ∑ K : Fin N, wedge4 (poly (finRotate N K)) (poly K)

/-- Definitional unfolding of `loopShoelaceBivector`. -/
theorem loopShoelaceBivector_def {N : ℕ} (poly : Polygon Space4 N) :
    loopShoelaceBivector poly =
      (1 / 2 : ℝ) • ∑ K : Fin N, wedge4 (poly (finRotate N K)) (poly K) := by rfl

/-- Connection to `PaperLib.Geometry.Polygon.SignedArea`: `loopShoelaceBivector poly` equals
`(-1 / 2 : ℝ) • poly.shoelaceAt wedge4 0` and also `(-1 / 2 : ℝ) • poly.shoelace wedge4`. -/
theorem loopShoelaceBivector_eq_neg_half_shoelace {N : ℕ} (poly : Polygon Space4 N) :
    loopShoelaceBivector poly = (-1 / 2 : ℝ) • poly.shoelace wedge4 := by
  rw [poly.shoelace_eq_shoelaceAt wedge4_self (0 : Space4), Polygon.shoelaceAt_def,
    loopShoelaceBivector_def]
  have hswap : ∑ K : Fin N, wedge4 (poly (finRotate N K)) (poly K) =
      -∑ K : Fin N, wedge4 (poly K -ᵥ (0 : Space4)) (poly (finRotate N K) -ᵥ (0 : Space4)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [vsub_eq_sub, sub_zero, vsub_eq_sub, sub_zero, wedge4_swap]
  rw [hswap, smul_neg, ← neg_smul]
  congr 1
  ring

/-- **Origin independence of the 4D loop shoelace area**: translating every corner node by
`v : Space4` leaves `loopShoelaceBivector` invariant. -/
theorem loopShoelaceBivector_translate {N : ℕ} (v : Space4) (poly : Polygon Space4 N) :
    loopShoelaceBivector (poly.map (fun X ↦ v + X)) = loopShoelaceBivector poly := by
  rw [loopShoelaceBivector_eq_neg_half_shoelace, loopShoelaceBivector_eq_neg_half_shoelace]
  have hv : (fun X : Space4 ↦ v + X) = (fun X : Space4 ↦ v +ᵥ X) := rfl
  rw [hv, poly.shoelace_map_vadd wedge4_self v]

end DiscreteLoops

/-! ### Section 5: Dual Loop Resultants and Total = Offset + Internal Moment -/

section InternalMoments

/-- Hybrid (mixed) loop corner `(f_K, ξ_K) : Space4` plotting the original stress function value
`f_K` at the dual coordinates `ξ_K`. -/
def hybridLoopVertex (fK : ℝ) (ξK : Space3) : Space4 :=
  liftH fK + liftSpatial ξK

/-- Complete 4D dual loop bivector `((1/2) * p) • ∑_K (φ_K, ξ_K) ∧ (φ_{K+1}, ξ_{K+1})`
encoding both force and total moment about the origin. -/
def dualLoopBivector {N : ℕ} (p : ℝ) (φ : Fin N → ℝ) (ξ : Fin N → Space3) : Bivector4 :=
  ((1 / 2 : ℝ) * p) • ∑ K : Fin N,
    wedge4 (liftH (φ K) + liftSpatial (ξ K))
      (liftH (φ (finRotate N K)) + liftSpatial (ξ (finRotate N K)))

/-- Force bivector of a discrete dual loop `ξ : Fin N → Space3` under pressure `p`:
`Force = (p/2) • ∑_K liftSpatial (ξ K) ∧ liftSpatial (ξ (K+1))`. -/
def dualLoopForceBivector {N : ℕ} (p : ℝ) (ξ : Fin N → Space3) : Bivector4 :=
  ((1 / 2 : ℝ) * p) • ∑ K : Fin N, wedge4 (liftSpatial (ξ K)) (liftSpatial (ξ (finRotate N K)))

/-- Force 3-vector `P = (p/2) • ∑_K (ξ K × ξ (K+1))` acting on the cut section. -/
def dualLoopForceVec {N : ℕ} (p : ℝ) (ξ : Fin N → Space3) : Space3 :=
  ((1 / 2 : ℝ) * p) • ∑ K : Fin N, cross3 (ξ K) (ξ (finRotate N K))

/-- `forceVecOfBivector` maps `dualLoopForceBivector p ξ` to `dualLoopForceVec p ξ`. -/
@[simp, grind =]
theorem forceVecOfBivector_dualLoopForceBivector {N : ℕ} (p : ℝ) (ξ : Fin N → Space3) :
    forceVecOfBivector (dualLoopForceBivector p ξ) = dualLoopForceVec p ξ := by
  rw [dualLoopForceBivector, dualLoopForceVec, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [forceVecOfBivector_wedge4, projSpatial_liftSpatial, projSpatial_liftSpatial]

/-- Total Moment bivector of a discrete dual loop `(φ, ξ)` under pressure `p`:
`Total Moment = (p/2) • ∑_K (φ (K+1) • liftSpatial (ξ K) - φ K • liftSpatial (ξ (K+1))) ∧ h`
(matching `((1/2) * p) • ∑_K (φ_{K+1} + φ_K) • h ∧ (ξ_{K+1} - ξ_K)`). -/
def dualLoopTotalMomentBivector {N : ℕ} (p : ℝ) (φ : Fin N → ℝ) (ξ : Fin N → Space3) :
    Bivector4 :=
  ((1 / 2 : ℝ) * p) • ∑ K : Fin N,
    wedge4 (liftSpatial (φ (finRotate N K) • ξ K - φ K • ξ (finRotate N K))) hVec

/-- Total Moment 3-vector about the origin:
`M_tot = (p/2) • ∑_K (φ (K+1) • ξ K - φ K • ξ (K+1))`. -/
def dualLoopTotalMomentVec {N : ℕ} (p : ℝ) (φ : Fin N → ℝ) (ξ : Fin N → Space3) : Space3 :=
  ((1 / 2 : ℝ) * p) • ∑ K : Fin N, (φ (finRotate N K) • ξ K - φ K • ξ (finRotate N K))

/-- `dualLoopTotalMomentBivector` equals `momentBivectorOfVec (dualLoopTotalMomentVec p φ ξ)`. -/
theorem dualLoopTotalMomentBivector_eq_momentBivector {N : ℕ} (p : ℝ) (φ : Fin N → ℝ)
    (ξ : Fin N → Space3) :
    dualLoopTotalMomentBivector p φ ξ =
      momentBivectorOfVec (dualLoopTotalMomentVec p φ ξ) := by
  rw [dualLoopTotalMomentBivector, dualLoopTotalMomentVec, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  exact wedge4_liftSpatial_hVec _

/-- `totalMomentVecOfBivector` extracts `dualLoopTotalMomentVec p φ ξ` from
`dualLoopTotalMomentBivector p φ ξ`. -/
@[simp, grind =]
theorem totalMomentVecOfBivector_dualLoopTotalMomentBivector {N : ℕ} (p : ℝ) (φ : Fin N → ℝ)
    (ξ : Fin N → Space3) :
    totalMomentVecOfBivector (dualLoopTotalMomentBivector p φ ξ) =
      dualLoopTotalMomentVec p φ ξ := by
  rw [dualLoopTotalMomentBivector_eq_momentBivector, totalMomentVecOfBivector_momentBivectorOfVec]

/-- **Trapezoidal formula for Total Moment**:
`∑_K (φ_{K+1} + φ_K) • hVec ∧ liftSpatial (ξ_{K+1} - ξ_K)` equals
`∑_K liftSpatial (φ_{K+1} • ξ_K - φ_K • ξ_{K+1}) ∧ hVec` identically by cyclic telescoping. -/
theorem sum_trapezoid_wedge_eq_sum_bracket {N : ℕ} (φ : Fin N → ℝ) (ξ : Fin N → Space3) :
    ∑ K : Fin N, (φ (finRotate N K) + φ K) •
        wedge4 hVec (liftSpatial (ξ (finRotate N K) - ξ K)) =
      ∑ K : Fin N,
        wedge4 (liftSpatial (φ (finRotate N K) • ξ K - φ K • ξ (finRotate N K))) hVec := by
  have hterm : ∀ K : Fin N,
      (φ (finRotate N K) + φ K) • wedge4 hVec (liftSpatial (ξ (finRotate N K) - ξ K)) =
        wedge4 (liftSpatial (φ (finRotate N K) • ξ K - φ K • ξ (finRotate N K))) hVec +
          (wedge4 (liftSpatial (φ K • ξ K)) hVec -
            wedge4 (liftSpatial (φ (finRotate N K) • ξ (finRotate N K))) hVec) := by
    intro K
    rw [wedge4_hVec_liftSpatial, wedge4_liftSpatial_hVec, wedge4_liftSpatial_hVec,
      wedge4_liftSpatial_hVec]
    simp only [← map_smul, ← map_neg, ← map_sub, ← map_add]
    congr 1
    ext m
    simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate N) (fun K ↦ wedge4 (liftSpatial (φ K • ξ K)) hVec),
    sub_self, add_zero]

/-- `dualLoopTotalMomentBivector` agrees with the trapezoidal form using average dual stress
height `φ_{K+1} + φ_K` along each edge `ξ_{K+1} - ξ_K`. -/
theorem dualLoopTotalMomentBivector_eq_trapezoid {N : ℕ} (p : ℝ) (φ : Fin N → ℝ)
    (ξ : Fin N → Space3) :
    dualLoopTotalMomentBivector p φ ξ =
      ((1 / 2 : ℝ) * p) • ∑ K : Fin N,
        (φ (finRotate N K) + φ K) • wedge4 hVec (liftSpatial (ξ (finRotate N K) - ξ K)) := by
  rw [dualLoopTotalMomentBivector, sum_trapezoid_wedge_eq_sum_bracket]

/-- **4D dual loop decomposition**: `dualLoopBivector p φ ξ` splits into
`dualLoopForceBivector p ξ + dualLoopTotalMomentBivector p φ ξ`. -/
theorem dualLoopBivector_eq_add {N : ℕ} (p : ℝ) (φ : Fin N → ℝ) (ξ : Fin N → Space3) :
    dualLoopBivector p φ ξ =
      dualLoopForceBivector p ξ + dualLoopTotalMomentBivector p φ ξ := by
  rw [dualLoopBivector, dualLoopForceBivector, dualLoopTotalMomentBivector, ← smul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [wedge4_liftSpatial_hVec]
  apply eq_forceBivector_add_momentBivector _ |>.trans ?_
  rw [forceVecOfBivector_wedge4, totalMomentVecOfBivector_wedge4]
  simp only [map_add, projH_liftH, projH_liftSpatial, add_zero, projSpatial_liftH,
    projSpatial_liftSpatial, zero_add]
  congr 1
  have hspat : forceBivectorOfVec (cross3 (ξ K) (ξ (finRotate N K))) =
      wedge4 (liftSpatial (ξ K)) (liftSpatial (ξ (finRotate N K))) := by
    have heq := eq_forceBivector_add_momentBivector
      (wedge4 (liftSpatial (ξ K)) (liftSpatial (ξ (finRotate N K))))
    have hfv : forceVecOfBivector
        (wedge4 (liftSpatial (ξ K)) (liftSpatial (ξ (finRotate N K)))) =
        cross3 (ξ K) (ξ (finRotate N K)) := by
      rw [forceVecOfBivector_wedge4, projSpatial_liftSpatial, projSpatial_liftSpatial]
    have hmv : totalMomentVecOfBivector
        (wedge4 (liftSpatial (ξ K)) (liftSpatial (ξ (finRotate N K)))) = 0 := by
      rw [totalMomentVecOfBivector_wedge4, projH_liftSpatial, projH_liftSpatial]
      simp
    rw [hfv, hmv, map_zero, add_zero] at heq
    exact heq.symm
  exact hspat

/-- `forceVecOfBivector (dualLoopBivector p φ ξ) = dualLoopForceVec p ξ`. -/
@[simp, grind =]
theorem forceVecOfBivector_dualLoopBivector {N : ℕ} (p : ℝ) (φ : Fin N → ℝ)
    (ξ : Fin N → Space3) :
    forceVecOfBivector (dualLoopBivector p φ ξ) = dualLoopForceVec p ξ := by
  rw [dualLoopBivector_eq_add, map_add, forceVecOfBivector_dualLoopForceBivector,
    dualLoopTotalMomentBivector_eq_momentBivector, forceVecOfBivector_momentBivectorOfVec,
    add_zero]

/-- `totalMomentVecOfBivector (dualLoopBivector p φ ξ) = dualLoopTotalMomentVec p φ ξ`. -/
@[simp, grind =]
theorem totalMomentVecOfBivector_dualLoopBivector {N : ℕ} (p : ℝ) (φ : Fin N → ℝ)
    (ξ : Fin N → Space3) :
    totalMomentVecOfBivector (dualLoopBivector p φ ξ) = dualLoopTotalMomentVec p φ ξ := by
  rw [dualLoopBivector_eq_add, map_add, totalMomentVecOfBivector_dualLoopTotalMomentBivector]
  have hzero : totalMomentVecOfBivector (dualLoopForceBivector p ξ) = 0 := by
    rw [dualLoopForceBivector, map_smul, map_sum]
    simp only [totalMomentVecOfBivector_wedge4, projH_liftSpatial, zero_smul, sub_zero,
      Finset.sum_const_zero, smul_zero]
  rw [hzero, zero_add]

/-- **Internal Moment bivector**:
`Internal Moment = (p/2) • ∑_K (f_K • ξ_{K+1} - f_{K+1} • ξ_K) ∧ h`. -/
def hybridLoopMomentBivector {N : ℕ} (p : ℝ) (fVals : Fin N → ℝ) (ξ : Fin N → Space3) :
    Bivector4 :=
  ((1 / 2 : ℝ) * p) • ∑ K : Fin N,
    wedge4 (liftSpatial (fVals K • ξ (finRotate N K) - fVals (finRotate N K) • ξ K)) hVec

/-- **Internal Moment 3-vector**:
`M_int = (p/2) • ∑_K (f_K • ξ_{K+1} - f_{K+1} • ξ_K)`. -/
def hybridLoopMomentVec {N : ℕ} (p : ℝ) (fVals : Fin N → ℝ) (ξ : Fin N → Space3) : Space3 :=
  ((1 / 2 : ℝ) * p) • ∑ K : Fin N,
    (fVals K • ξ (finRotate N K) - fVals (finRotate N K) • ξ K)

/-- `hybridLoopMomentBivector` equals `momentBivectorOfVec (hybridLoopMomentVec p fVals ξ)`. -/
theorem hybridLoopMomentBivector_eq_momentBivector {N : ℕ} (p : ℝ) (fVals : Fin N → ℝ)
    (ξ : Fin N → Space3) :
    hybridLoopMomentBivector p fVals ξ =
      momentBivectorOfVec (hybridLoopMomentVec p fVals ξ) := by
  rw [hybridLoopMomentBivector, hybridLoopMomentVec, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  exact wedge4_liftSpatial_hVec _

/-- **Hybrid loop shoelace projection**: the `(i ∧ h, j ∧ h, k ∧ h)` projections of the oriented
polygon with corners `v^K = hybridLoopVertex (fVals K) (ξ K) = (f_K, ξ_K)` give
`hybridLoopMomentBivector p fVals ξ` (scaled by `p`). -/
theorem hybridLoop_shoelace_eq_internalMoment {N : ℕ} (p : ℝ) (fVals : Fin N → ℝ)
    (ξ : Fin N → Space3) :
    momentBivectorOfVec (totalMomentVecOfBivector (((1 / 2 : ℝ) * p) •
        ∑ K : Fin N, wedge4 (hybridLoopVertex (fVals (finRotate N K)) (ξ (finRotate N K)))
          (hybridLoopVertex (fVals K) (ξ K)))) =
      hybridLoopMomentBivector p fVals ξ := by
  rw [hybridLoopMomentBivector_eq_momentBivector]
  congr 1
  rw [map_smul, map_sum, hybridLoopMomentVec]
  congr 1
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [hybridLoopVertex, hybridLoopVertex, totalMomentVecOfBivector_wedge4]
  simp only [map_add, projH_liftH, projH_liftSpatial, add_zero,
    projSpatial_liftH, projSpatial_liftSpatial, zero_add]

/-- **`x`-axis projection of Internal Moment**:
equals `(p/2) ∑_K (f_K ξ_{K+1} - f_{K+1} ξ_K)`. -/
theorem hybridLoopMomentVec_coord_x {N : ℕ} (p : ℝ) (fVals : Fin N → ℝ) (ξ : Fin N → Space3) :
    (hybridLoopMomentVec p fVals ξ).ofLp 0 =
      ((1 / 2 : ℝ) * p) *
        ∑ K : Fin N, (fVals K * (ξ (finRotate N K)).ofLp 0 -
          fVals (finRotate N K) * (ξ K).ofLp 0) := by
  simp only [hybridLoopMomentVec, PiLp.smul_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * p *
      (∑ K : Fin N, (fVals K • ξ (finRotate N K) - fVals (finRotate N K) • ξ K)).ofLp 0 = _
  congr 1
  simp [PiLp.sub_apply]

/-- **Vector triple-product (BAC–CAB) identity**:
`cross3 x (cross3 u v) = ⟪v, x⟫_ℝ • u - ⟪u, x⟫_ℝ • v`. -/
theorem cross3_cross3_eq (x u v : Space3) :
    cross3 x (cross3 u v) = ⟪v, x⟫_ℝ • u - ⟪u, x⟫_ℝ • v := by
  ext m
  simp only [cross3_apply_coord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  fin_cases m <;> simp <;> ring

/-- **Coordinate expansion of `x × P` including the pressure factor `p`**:
expresses the three components of `cross3 x (dualLoopForceVec p ξ)` with overall factor
`(1 / 2 : ℝ) * p`. -/
theorem cross3_dualLoopForceVec_coord {N : ℕ} (p : ℝ) (x : Space3) (ξ : Fin N → Space3) :
    cross3 x (dualLoopForceVec p ξ) =
      ((1 / 2 : ℝ) * p) • ∑ K : Fin N,
        WithLp.toLp 2
          ![x.ofLp 1 * ((ξ K).ofLp 0 * (ξ (finRotate N K)).ofLp 1 -
              (ξ (finRotate N K)).ofLp 0 * (ξ K).ofLp 1) -
            x.ofLp 2 * ((ξ K).ofLp 2 * (ξ (finRotate N K)).ofLp 0 -
              (ξ (finRotate N K)).ofLp 2 * (ξ K).ofLp 0),
            x.ofLp 2 * ((ξ K).ofLp 1 * (ξ (finRotate N K)).ofLp 2 -
              (ξ (finRotate N K)).ofLp 1 * (ξ K).ofLp 2) -
            x.ofLp 0 * ((ξ K).ofLp 0 * (ξ (finRotate N K)).ofLp 1 -
              (ξ (finRotate N K)).ofLp 0 * (ξ K).ofLp 1),
            x.ofLp 0 * ((ξ K).ofLp 2 * (ξ (finRotate N K)).ofLp 0 -
              (ξ (finRotate N K)).ofLp 2 * (ξ K).ofLp 0) -
            x.ofLp 1 * ((ξ K).ofLp 1 * (ξ (finRotate N K)).ofLp 2 -
              (ξ (finRotate N K)).ofLp 1 * (ξ K).ofLp 2)] := by
  rw [dualLoopForceVec, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  ext m
  fin_cases m <;> simp [cross3_apply_coord] <;> ring

/-- **Counterexample showing necessity of the pressure factor `p` in `x × P`**: for `p = 2` on a
unit triangle at `x = (0, 1, 0)`, `P = (1, 0, 0)` scales by `p = 2`, so the `k`-component of
`x × P` equals `-1` while the `p`-free `1/2 ∑ ...` expression equals `-1/2`. -/
theorem errata_bwedgeP_missing_p_counterexample :
    let p : ℝ := 2
    let x : Space3 := WithLp.toLp 2 ![0, 1, 0]
    let ξ : Fin 3 → Space3 :=
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
    (cross3 x (dualLoopForceVec p ξ)).ofLp 2 ≠
      ((1 / 2 : ℝ) * ∑ K : Fin 3,
        (x.ofLp 0 * ((ξ K).ofLp 2 * (ξ (finRotate 3 K)).ofLp 0 -
            (ξ (finRotate 3 K)).ofLp 2 * (ξ K).ofLp 0) -
          x.ofLp 1 * ((ξ K).ofLp 1 * (ξ (finRotate 3 K)).ofLp 2 -
            (ξ (finRotate 3 K)).ofLp 1 * (ξ K).ofLp 2))) := by
  dsimp
  rw [dualLoopForceVec, Fin.sum_univ_three]
  have h0 : finRotate 3 0 = 1 := by decide
  have h1 : finRotate 3 1 = 2 := by decide
  have h2 : finRotate 3 2 = 0 := by decide
  simp only [Fin.sum_univ_three, h0, h1, h2, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    cross3_apply_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  norm_num

/-- **Exact coordinate expansion for `Φ_{K+1} ξ_K - Φ_K ξ_{K+1}`**:
gives `y [ξη] - z [ζξ] - f_{K+1} ξ_K + f_K ξ_{K+1}` (with `- z [ζξ]`). -/
theorem bracket_Phi_xi_eq (x : Space3) (f0 f1 : ℝ) (ξ0 ξ1 : Space3) :
    (⟪ξ1, x⟫_ℝ - f1) * ξ0.ofLp 0 - (⟪ξ0, x⟫_ℝ - f0) * ξ1.ofLp 0 =
      x.ofLp 1 * (ξ0.ofLp 0 * ξ1.ofLp 1 - ξ1.ofLp 0 * ξ0.ofLp 1) -
        x.ofLp 2 * (ξ0.ofLp 2 * ξ1.ofLp 0 - ξ1.ofLp 2 * ξ0.ofLp 0) -
        f1 * ξ0.ofLp 0 + f0 * ξ1.ofLp 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- **Counterexample to the `+ z [ζξ]` sign in the `Φ_{K+1} ξ_K - Φ_K ξ_{K+1}` expansion**: for
`x = (0, 0, 1)`, `ξ₀ = (1, 0, 0)`, `ξ₁ = (0, 0, 1)`, `f₀ = f₁ = 0`, the LHS equals `1` while the
`+ z [ζξ]` formula gives `-1`. -/
theorem errata_line313_sign_counterexample :
    let x : Space3 := WithLp.toLp 2 ![0, 0, 1]
    let ξ0 : Space3 := WithLp.toLp 2 ![1, 0, 0]
    let ξ1 : Space3 := WithLp.toLp 2 ![0, 0, 1]
    (⟪ξ1, x⟫_ℝ - 0) * ξ0.ofLp 0 - (⟪ξ0, x⟫_ℝ - 0) * ξ1.ofLp 0 ≠
      x.ofLp 1 * (ξ0.ofLp 0 * ξ1.ofLp 1 - ξ1.ofLp 0 * ξ0.ofLp 1) +
        x.ofLp 2 * (ξ0.ofLp 2 * ξ1.ofLp 0 - ξ1.ofLp 2 * ξ0.ofLp 0) -
        0 * ξ0.ofLp 0 + 0 * ξ1.ofLp 0 := by
  dsimp
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  norm_num

/-- **Pointwise Legendre identity for `φ_{K+1} ξ_K - φ_K ξ_{K+1}`**: when
`φ_K = ⟪ξ_K, x⟫_ℝ - f_K`,
`φ_{K+1} • ξ_K - φ_K • ξ_{K+1} = x × (ξ_K × ξ_{K+1}) + (f_K • ξ_{K+1} - f_{K+1} • ξ_K)`. -/
theorem legendre_bracket_decomp (x : Space3) (f0 f1 : ℝ) (ξ0 ξ1 : Space3) :
    (⟪ξ1, x⟫_ℝ - f1) • ξ0 - (⟪ξ0, x⟫_ℝ - f0) • ξ1 =
      cross3 x (cross3 ξ0 ξ1) + (f0 • ξ1 - f1 • ξ0) := by
  rw [cross3_cross3_eq, sub_smul, sub_smul]
  ext m
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Main Decomposition Theorem**: if `φ K = ⟪ξ K, x⟫_ℝ - fVals K` is the Legendre dual stress
function at structural point `x`, then `Total Moment = (x × P) + Internal Moment` in 3D vector
form. -/
theorem dualLoopTotalMomentVec_eq_cross_add_internal {N : ℕ} (p : ℝ) (x : Space3)
    (fVals : Fin N → ℝ) (ξ : Fin N → Space3) :
    let φ : Fin N → ℝ := fun K ↦ legendreDualAt (fun _ ↦ fVals K) x (ξ K)
    dualLoopTotalMomentVec p φ ξ =
      cross3 x (dualLoopForceVec p ξ) + hybridLoopMomentVec p fVals ξ := by
  intro φ
  rw [dualLoopTotalMomentVec, dualLoopForceVec, hybridLoopMomentVec, map_smul, map_sum,
    ← smul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  simp only [φ, legendreDualAt_def]
  exact legendre_bracket_decomp x (fVals K) (fVals (finRotate N K)) (ξ K) (ξ (finRotate N K))

/-- **Main Bivector Decomposition Theorem**: in `Bivector4`,
`dualLoopTotalMomentBivector p φ ξ = momentBivectorOfVec (cross3 x P) +
hybridLoopMomentBivector p fVals ξ`. -/
theorem dualLoopTotalMomentBivector_eq_offset_add_internal {N : ℕ} (p : ℝ) (x : Space3)
    (fVals : Fin N → ℝ) (ξ : Fin N → Space3) :
    let φ : Fin N → ℝ := fun K ↦ legendreDualAt (fun _ ↦ fVals K) x (ξ K)
    dualLoopTotalMomentBivector p φ ξ =
      momentBivectorOfVec (cross3 x (dualLoopForceVec p ξ)) +
        hybridLoopMomentBivector p fVals ξ := by
  intro φ
  rw [dualLoopTotalMomentBivector_eq_momentBivector,
    hybridLoopMomentBivector_eq_momentBivector, ← map_add]
  congr 1
  exact dualLoopTotalMomentVec_eq_cross_add_internal p x fVals ξ

/-- **Corsican sum equivalence with the hybrid loop**: if cell `K` carries the linear stress
function `corsicanLinearStress (-φ K) (ξ K)`, then its evaluation `f_K(x)` at `x` gives the exact
same internal moment `hybridLoopMomentVec p fVals ξ` as the Corsican sum difference
`dualLoopTotalMomentVec p φ ξ - cross3 x (dualLoopForceVec p ξ)`. -/
theorem corsican_eq_hybrid_internalMoment {N : ℕ} (p : ℝ) (x : Space3)
    (φ : Fin N → ℝ) (ξ : Fin N → Space3) :
    let fVals : Fin N → ℝ := fun K ↦ corsicanLinearStress (-φ K) (ξ K) x
    hybridLoopMomentVec p fVals ξ =
      dualLoopTotalMomentVec p φ ξ - cross3 x (dualLoopForceVec p ξ) := by
  intro fVals
  have hφ : ∀ K, φ K = legendreDualAt (fun _ ↦ fVals K) x (ξ K) := fun K ↦ by
    rw [legendreDualAt_def]
    change φ K = ⟪ξ K, x⟫_ℝ - (-φ K + ⟪ξ K, x⟫_ℝ)
    ring
  have hfun : φ = fun K ↦ legendreDualAt (fun _ ↦ fVals K) x (ξ K) := funext hφ
  have hmain := dualLoopTotalMomentVec_eq_cross_add_internal p x fVals ξ
  rw [← hfun] at hmain
  rw [hmain, add_sub_cancel_left]

end InternalMoments

/-! ### Section 6: Rectangular Frame and Curved Semicircular-Ends Frame Examples -/

section Examples

/-- Dual stress values `(0, 0, t * B)` for the three-node triangular dual loop. -/
def triPhi (t B : ℝ) : Fin 3 → ℝ := ![0, 0, t * B]

/-- Dual spatial coordinates `(0, 0, 0)`, `(t, 0, 0)`, `(0, 0, -s)` for the three-node triangular
dual loop. -/
def triXi (t s : ℝ) : Fin 3 → Space3 :=
  ![WithLp.toLp 2 ![0, 0, 0],
    WithLp.toLp 2 ![t, 0, 0],
    WithLp.toLp 2 ![0, 0, -s]]

/-- **Force of the rectangular frame triangular dual loop**:
the force vector is `P = (0, (1/2) p t s, 0)` along the `j` axis. -/
theorem triangularDualLoop_force (p t s : ℝ) :
    dualLoopForceVec p (triXi t s) = WithLp.toLp 2 ![0, 1 / 2 * p * t * s, 0] := by
  rw [dualLoopForceVec, Fin.sum_univ_three]
  ext m
  have h0 : finRotate 3 0 = 1 := by decide
  have h1 : finRotate 3 1 = 2 := by decide
  have h2 : finRotate 3 2 = 0 := by decide
  rw [h0, h1, h2]
  fin_cases m <;> simp [triXi]; ring

/-- **Total Moment of the rectangular frame triangular dual loop**:
the total moment vector about the origin is `((1/2) p B t^2, 0, 0)` along the `i` axis. -/
theorem triangularDualLoop_totalMoment (p t B s : ℝ) :
    dualLoopTotalMomentVec p (triPhi t B) (triXi t s) =
      WithLp.toLp 2 ![1 / 2 * p * B * t ^ 2, 0, 0] := by
  rw [dualLoopTotalMomentVec, Fin.sum_univ_three]
  ext m
  have h0 : finRotate 3 0 = 1 := by decide
  have h1 : finRotate 3 1 = 2 := by decide
  have h2 : finRotate 3 2 = 0 := by decide
  rw [h0, h1, h2]
  fin_cases m <;> simp [triPhi, triXi]; ring

/-- Stress function values `f_K(x, y, z) = ⟪ξ_K, x⟫_ℝ - φ_K` for the rectangular frame at an
arbitrary structural cut point `x = (x₀, y₀, z₀) : Space3`. -/
def triStressVals (t B s : ℝ) (x : Space3) : Fin 3 → ℝ :=
  fun K ↦ corsicanLinearStress (-(triPhi t B K)) (triXi t s K) x

/-- **Internal Moment at any point `(x₀, y₀, 0)` of the planar rectangular frame**:
at `(x₀, y₀, 0)` on the planar rectangle `[-B, B] × [-W, W] × {0}`, the internal moment has
`i`-component `(1/2) p B t^2`, `j`-component `0`, and `k`-component `-(1/2) p t s x₀`
(magnitude `P x₀`). -/
theorem rectFrame_hybrid_internalMoment (p t B s x0 y0 : ℝ) :
    let x : Space3 := WithLp.toLp 2 ![x0, y0, 0]
    hybridLoopMomentVec p (triStressVals t B s x) (triXi t s) =
      WithLp.toLp 2 ![1 / 2 * p * B * t ^ 2, 0, -(1 / 2 * p * t * s * x0)] := by
  intro x
  have h := corsican_eq_hybrid_internalMoment p x (triPhi t B) (triXi t s)
  change hybridLoopMomentVec p (triStressVals t B s x) (triXi t s) = _ at h
  rw [h, triangularDualLoop_totalMoment, triangularDualLoop_force]
  ext m
  fin_cases m <;> simp [x]; ring

/-- **Single-loop geometry independence**: for any two structural points `x₁, x₂ : Space3` on
single-loop frames sharing the same dual loop `(φ, ξ)`, the force and total moment
`x × P + Internal Moment` are invariant. -/
theorem singleLoop_force_totalMoment_invariant {N : ℕ} (p : ℝ) (φ : Fin N → ℝ)
    (ξ : Fin N → Space3) (x₁ x₂ : Space3) :
    let f₁ : Fin N → ℝ := fun K ↦ corsicanLinearStress (-φ K) (ξ K) x₁
    let f₂ : Fin N → ℝ := fun K ↦ corsicanLinearStress (-φ K) (ξ K) x₂
    cross3 x₁ (dualLoopForceVec p ξ) + hybridLoopMomentVec p f₁ ξ =
      cross3 x₂ (dualLoopForceVec p ξ) + hybridLoopMomentVec p f₂ ξ := by
  intro f₁ f₂
  rw [corsican_eq_hybrid_internalMoment, corsican_eq_hybrid_internalMoment]
  simp

/-- Point at angle `ψ` on the out-of-plane semicircular arc `ab`: `(B, y, W sin ψ)`. -/
def curvedArcPoint (B W y ψ : ℝ) : Space3 :=
  WithLp.toLp 2 ![B, y, W * Real.sin ψ]

/-- **Curved semicircular-arc internal moment**: on the out-of-plane semicircular arc `ab` at angle
`ψ` with `x = B` and `z = W sin ψ`, using the same triangular dual loop `(triPhi t B, triXi t s)`
gives internal bending/torsional moment `((1/2) p t (t B + s W sin ψ), 0, -(1/2) p s t B)` (so
magnitudes `(1/2) p t (t B + s W sin ψ)` about `i` and `(1/2) p s t B` about `k`). -/
theorem curvedArc_hybrid_internalMoment (p t B W y ψ s : ℝ) :
    let x := curvedArcPoint B W y ψ
    hybridLoopMomentVec p (triStressVals t B s x) (triXi t s) =
      WithLp.toLp 2
        ![1 / 2 * p * t * (t * B + s * W * Real.sin ψ), 0, -(1 / 2 * p * s * t * B)] := by
  intro x
  have h := corsican_eq_hybrid_internalMoment p x (triPhi t B) (triXi t s)
  change hybridLoopMomentVec p (triStressVals t B s x) (triXi t s) = _ at h
  rw [h, triangularDualLoop_totalMoment, triangularDualLoop_force]
  ext m
  fin_cases m <;> simp [x, curvedArcPoint] <;> ring

end Examples

end Papers.arxiv_2411_05719
