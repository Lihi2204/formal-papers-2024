module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v3), https://arxiv.org/abs/2410.04915v3, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04915.ShootingAndStiffness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Staggered Reissner Finite-Difference Shooting Scheme and Exact Algorithmic Jacobian

Staggered finite-difference discretization on `[0, L]`, precomputed distributed-load quadrature
exactness on affine loads, compliance-based explicit Reissner shooting algorithm (unifying
shear-flexible, Kirchhoff, Euler elastica, and rigid segments), rigid-body translation and load-free
`SO(2)` rotation covariance, exact algorithmic differentiation of the extended Jacobi-matrix loop,
rigid-offset segment reduction, and second-order local truncation error bounds under standard Lean
axioms for Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto,
*Shear-flexible geometrically exact beam element based on finite differences*
(`arXiv:2410.04915v3`).

## Main declarations

* **Grid & load quadratures**: `gridStep`, `gridPoint`, `gridMidpoint`, `gridSegMidpoint`,
  `loadQuadratureSeg`, `loadQuadratureMid`, `loadQuadratureEnd`,
  `loadQuadratureMid_affine_eq_loadResultant`, `loadQuadratureEnd_affine_eq_loadResultant`.
* **Compliance-based explicit Reissner loop**: `ReissnerFDStepState`, `reissnerFDInit`,
  `reissnerFDMidPhi`, `reissnerFDMidNormal`, `reissnerFDMidShear`, `reissnerFDMidAxialStrain`,
  `reissnerFDMidShearStrain`, `reissnerFDDeltaX`, `reissnerFDDeltaZ`, `reissnerFDStep`,
  `reissnerFDLoop`, `reissnerDiscreteShootingMap`, `reissnerDiscreteBeamShootingMap`,
  `reissnerFDStep_toCompliance_eq`, `reissnerFDMidShearStrain_kirchhoff`,
  `reissnerFDDelta_sq_euler`, `isTranslationCovariant_reissnerDiscreteShootingMap`,
  `isRotationCovariant_reissnerDiscreteShootingMap_zero_loads`.
* **Exact algorithmic differentiation**: `ReissnerFDTangentState`, `reissnerFDTangentInit`,
  `reissnerFDTangentStep`, `reissnerFDTangentLoop`, `hasDerivAt_reissnerFDLoop`,
  `hasDerivAt_reissnerDiscreteShootingMap_Xab`, `hasDerivAt_reissnerDiscreteShootingMap_Zab`,
  `hasDerivAt_reissnerDiscreteShootingMap_Mab`, `hasDerivAt_reissnerDiscreteShootingMap_φa`,
  `reissnerDiscreteForceJac`, `reissnerDiscreteCoordJac`, `hasFDerivAt_reissnerDiscreteShootingMap`.
* **Rigid offsets & second-order consistency**: `reissnerFDStep_rigidCompliance`,
  `reissnerFDLoop_rigidCompliance_subdiv`, `reissnerFDLoop_rigidCompliance_subdiv_coords`,
  `printedLine1732RigidMp`, `printedLine1732RigidMp_ne_rigidCompliance_horizontal`,
  `centralMidpointDiff_truncation_bound`, `midpointAverage_truncation_bound`.

## Source correspondence

* Section 3.2 (lines 719–789): staggered grid (`gridStep`, `gridPoint`, `gridMidpoint`) and
  second-order central/half-step consistency (`centralMidpointDiff_truncation_bound`,
  `midpointAverage_truncation_bound`).
* Section 3.3.1 (`\label{sec:3.2.1}`, `\label{ee162}`–`\label{ee167}`,
  `\label{e234mj3}`–`\label{e240mj3}`, lines 792–894): precomputed load quadratures and
  compliance-based explicit Reissner loop (`reissnerFDStep`, `reissnerFDLoop`).
* Section 3.3.2 (`\label{sec:3.2.3}`, lines 896–946): linearized
  Jacobi-matrix and `∂g / ∂φ_a` loop (`reissnerFDTangentStep`, `reissnerFDTangentLoop`).
* Section 4.4 (lines 1710–1735): rigid-offset single-step reduction (`rigidCompliance`).

## Formalization Notes

* **Section 4.4, line 1732 (`arXiv:2410.04915v3`)**: In the rigid-segment shortcut update for the
  distributed-load moment resultant `M_{pi}`, the trigonometric factors multiplying `P_{x, i-1/2}`
  and `P_{z, i-1/2}` are printed as `m(ξ_{i-1/2}) + P_{x, i-1/2} cos φ_{i-1} + P_{z, i-1/2}
  sin φ_{i-1}`. Substituting `Δx = Δξ_R cos φ_{i-1}` and `Δz = -Δξ_R sin φ_{i-1}` (lines 1722–1723)
  into `M_{pi} = M_{p, i-1} - m Δξ + P_x Δz - P_z Δx` (line 844) yields
  `M_{pi} = M_{p, i-1} - (m(ξ_{i-1/2}) + P_{x, i-1/2} sin φ_{i-1} + P_{z, i-1/2} cos φ_{i-1}) Δξ_R`
  (`reissnerFDStep_rigidCompliance`), formalized alongside `printedLine1732RigidMp` and
  `printedLine1732RigidMp_ne_rigidCompliance_horizontal`.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open MeasureTheory Set

/-! ### Staggered finite-difference grid and precomputed distributed-load quadratures -/

/-- Uniform segment length `Δξ = L / N` on `[0, L]` partitioned into `N` equal segments. -/
def gridStep (L : ℝ) (N : ℕ) : ℝ := L / N
theorem gridStep_def (L : ℝ) (N : ℕ) : gridStep L N = L / N := by rfl
@[simp, grind =] theorem gridStep_zero (L : ℝ) : gridStep L 0 = 0 := by simp [gridStep_def]
@[simp, grind =] theorem gridStep_one (L : ℝ) : gridStep L 1 = L := by simp [gridStep_def]

/-- `gridStep L N` is strictly positive when `0 < L` and `1 ≤ N`. -/
theorem gridStep_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 1 ≤ N) : 0 < gridStep L N :=
  div_pos hL (Nat.cast_pos.mpr (by omega))

/-- Identity `N * gridStep L N = L` when `1 ≤ N`. -/
theorem mul_gridStep_self (L : ℝ) {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) * gridStep L N = L :=
  mul_div_cancel₀ L (Nat.cast_ne_zero.mpr (by omega))

/-- Grid node coordinate `ξ_i = i Δξ` (`i = 0, 1, ..., N`). -/
def gridPoint (L : ℝ) (N i : ℕ) : ℝ := (i : ℝ) * gridStep L N
theorem gridPoint_def (L : ℝ) (N i : ℕ) : gridPoint L N i = (i : ℝ) * gridStep L N := by rfl
@[simp, grind =] theorem gridPoint_zero (L : ℝ) (N : ℕ) : gridPoint L N 0 = 0 := by
  simp [gridPoint_def]
/-- Adjacent-node recurrence `ξ_{i+1} = ξ_i + Δξ`. -/
theorem gridPoint_succ (L : ℝ) (N i : ℕ) :
    gridPoint L N (i + 1) = gridPoint L N i + gridStep L N := by
  rw [gridPoint_def, gridPoint_def, Nat.cast_add, Nat.cast_one]; ring
/-- Right-end node identity `ξ_N = L` for `1 ≤ N`. -/
theorem gridPoint_self (L : ℝ) {N : ℕ} (hN : 1 ≤ N) : gridPoint L N N = L :=
  mul_gridStep_self L hN

/-- One-indexed segment midpoint `ξ_{i-1/2} = (i - 1 / 2) Δξ` (`i = 1, ..., N`). -/
def gridMidpoint (L : ℝ) (N i : ℕ) : ℝ := ((i : ℝ) - 1 / 2) * gridStep L N
theorem gridMidpoint_def (L : ℝ) (N i : ℕ) :
    gridMidpoint L N i = ((i : ℝ) - 1 / 2) * gridStep L N := by rfl

/-- Zero-indexed segment midpoint `(k + 1 / 2) Δξ` (`k = 0, ..., N - 1`). -/
def gridSegMidpoint (L : ℝ) (N k : ℕ) : ℝ := ((k : ℝ) + 1 / 2) * gridStep L N
theorem gridSegMidpoint_def (L : ℝ) (N k : ℕ) :
    gridSegMidpoint L N k = ((k : ℝ) + 1 / 2) * gridStep L N := by rfl

/-- Index correspondence `ξ_{(k+1)-1/2} = (k + 1 / 2) Δξ` between `i = k + 1` and segment `k`. -/
@[simp, grind =] theorem gridMidpoint_succ (L : ℝ) (N k : ℕ) :
    gridMidpoint L N (k + 1) = gridSegMidpoint L N k := by
  rw [gridMidpoint_def, gridSegMidpoint_def, Nat.cast_add, Nat.cast_one]; ring

/-- Each midpoint `ξ_{(k+1)-1/2}` equals `(ξ_k + ξ_{k+1}) / 2`. -/
theorem gridMidpoint_succ_eq_avg (L : ℝ) (N k : ℕ) :
    gridMidpoint L N (k + 1) = (gridPoint L N k + gridPoint L N (k + 1)) / 2 := by
  rw [gridMidpoint_def, gridPoint_def, gridPoint_def, Nat.cast_add, Nat.cast_one]; ring

/-- Zero-indexed recursive partial distributed-load quadrature `P_{r, (k+1)-1/2}` at segment `k`. -/
def loadQuadratureSeg (p : ℝ → ℝ) (L : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => (p 0 + p (gridMidpoint L N 1)) / 4 * gridStep L N
  | k + 1 => loadQuadratureSeg p L N k +
      (p (gridMidpoint L N (k + 1)) + p (gridMidpoint L N (k + 2))) / 2 * gridStep L N

@[simp, grind =] theorem loadQuadratureSeg_zero (p : ℝ → ℝ) (L : ℝ) (N : ℕ) :
    loadQuadratureSeg p L N 0 = (p 0 + p (gridMidpoint L N 1)) / 4 * gridStep L N := by rfl
@[simp, grind =] theorem loadQuadratureSeg_succ (p : ℝ → ℝ) (L : ℝ) (N k : ℕ) :
    loadQuadratureSeg p L N (k + 1) = loadQuadratureSeg p L N k +
      (p (gridMidpoint L N (k + 1)) + p (gridMidpoint L N (k + 2))) / 2 * gridStep L N := by rfl
@[simp, grind =] theorem loadQuadratureSeg_zero_fn (L : ℝ) (N k : ℕ) :
    loadQuadratureSeg (fun _ ↦ 0) L N k = 0 := by
  induction k with | zero => simp | succ _ ih => simp [ih]

/-- One-indexed partial distributed-load quadrature `P_{r, i-1/2}` (`1 ≤ i ≤ N`). -/
def loadQuadratureMid (p : ℝ → ℝ) (L : ℝ) (N i : ℕ) : ℝ := loadQuadratureSeg p L N (i - 1)
theorem loadQuadratureMid_def (p : ℝ → ℝ) (L : ℝ) (N i : ℕ) :
    loadQuadratureMid p L N i = loadQuadratureSeg p L N (i - 1) := by rfl
@[grind =] theorem loadQuadratureMid_one (p : ℝ → ℝ) (L : ℝ) (N : ℕ) :
    loadQuadratureMid p L N 1 = (p 0 + p (gridMidpoint L N 1)) / 4 * gridStep L N := by rfl
@[simp, grind =] theorem loadQuadratureMid_succ_eq_seg (p : ℝ → ℝ) (L : ℝ) (N k : ℕ) :
    loadQuadratureMid p L N (k + 1) = loadQuadratureSeg p L N k := by rfl
@[simp, grind =] theorem loadQuadratureMid_zero_fn (L : ℝ) (N i : ℕ) :
    loadQuadratureMid (fun _ ↦ 0) L N i = 0 := by simp [loadQuadratureMid_def]

/-- Midpoint recurrence `P_{r, i+1/2} = P_{r, i-1/2} + (p(ξ_{i-1/2}) + p(ξ_{i+1/2})) / 2 * Δξ`. -/
theorem loadQuadratureMid_add_one (p : ℝ → ℝ) (L : ℝ) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    loadQuadratureMid p L N (i + 1) = loadQuadratureMid p L N i +
      (p (gridMidpoint L N i) + p (gridMidpoint L N (i + 1))) / 2 * gridStep L N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; simp

/-- Right-end total load quadrature `P_{r, N} = P_{r, N-1/2} + (p(L) + p(ξ_{N-1/2})) / 4 * Δξ`. -/
def loadQuadratureEnd (p : ℝ → ℝ) (L : ℝ) (N : ℕ) : ℝ :=
  loadQuadratureMid p L N N + (p L + p (gridMidpoint L N N)) / 4 * gridStep L N
theorem loadQuadratureEnd_def (p : ℝ → ℝ) (L : ℝ) (N : ℕ) : loadQuadratureEnd p L N =
    loadQuadratureMid p L N N + (p L + p (gridMidpoint L N N)) / 4 * gridStep L N := by rfl
@[simp, grind =] theorem loadQuadratureEnd_zero_fn (L : ℝ) (N : ℕ) :
    loadQuadratureEnd (fun _ ↦ 0) L N = 0 := by simp [loadQuadratureEnd_def]

/-- Exact evaluation `∫_0^ξ (a + b s) ds = a ξ + b ξ^2 / 2` of `loadResultant` on an affine load. -/
theorem loadResultant_affine (a b ξ : ℝ) :
    loadResultant (fun s ↦ a + b * s) ξ = a * ξ + b * ξ ^ 2 / 2 := by
  rw [loadResultant_def]
  have hd : ∀ s ∈ uIcc (0 : ℝ) ξ,
      HasDerivAt (fun y : ℝ ↦ a * y + b * y ^ 2 / 2) (a + b * s) s := fun s _ ↦
    (((hasDerivAt_id s).const_mul a).fun_add
      (((hasDerivAt_pow 2 s).const_mul b).div_const 2)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ ↦ a + b * s) volume 0 ξ :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 ξ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

/-- Midpoint quadrature exactness on any affine distributed load `p(ξ) = a + b ξ` (`1 ≤ i`). -/
theorem loadQuadratureMid_affine_eq_loadResultant (a b L : ℝ) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    loadQuadratureMid (fun ξ ↦ a + b * ξ) L N i =
      loadResultant (fun ξ ↦ a + b * ξ) (gridMidpoint L N i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; clear hi
  simp only [loadQuadratureMid_succ_eq_seg]
  induction k with
  | zero => rw [loadQuadratureSeg_zero, loadResultant_affine, gridMidpoint_def]; push_cast; ring
  | succ k ih =>
    rw [loadQuadratureSeg_succ, ih, loadResultant_affine, loadResultant_affine,
      gridMidpoint_def, gridMidpoint_def]; push_cast; ring

/-- Right-end quadrature exactness: for `1 ≤ N`, `loadQuadratureEnd` equals `loadResultant` at `L`
for every affine distributed load `p(ξ) = a + b ξ`. -/
theorem loadQuadratureEnd_affine_eq_loadResultant (a b L : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    loadQuadratureEnd (fun ξ ↦ a + b * ξ) L N = loadResultant (fun ξ ↦ a + b * ξ) L := by
  have hmid : gridMidpoint L N N = L - gridStep L N / 2 := by
    rw [gridMidpoint_def]; linarith [mul_gridStep_self L hN]
  rw [loadQuadratureEnd_def, loadQuadratureMid_affine_eq_loadResultant a b L N hN,
    loadResultant_affine, loadResultant_affine, hmid]; ring

/-! ### Compliance-based explicit Reissner finite-difference shooting algorithm -/

/-- State `(x_i, z_i, φ_i, M_{pi}, M_i)` propagated across segments in the Reissner loop. -/
@[ext]
structure ReissnerFDStepState where
  /-- Horizontal centerline coordinate `x_i`. -/
  x : ℝ
  /-- Vertical centerline coordinate `z_i`. -/
  z : ℝ
  /-- Cross-section inclination angle `φ_i`. -/
  φ : ℝ
  /-- Accumulated distributed-load moment contribution `M_{pi}`. -/
  Mp : ℝ
  /-- Internal bending moment `M_i`. -/
  M : ℝ

/-- Initial left-end state `(x_a, z_a, φ_a, 0, -M_ab)` of the Reissner shooting loop. -/
def reissnerFDInit (fa ra : Fin 3 → ℝ) : ReissnerFDStepState := ⟨ra 0, ra 1, ra 2, 0, -fa 2⟩
theorem reissnerFDInit_def (fa ra : Fin 3 → ℝ) :
    reissnerFDInit fa ra = ⟨ra 0, ra 1, ra 2, 0, -fa 2⟩ := by rfl
@[simp, grind =] theorem reissnerFDInit_x (fa ra : Fin 3 → ℝ) : (reissnerFDInit fa ra).x = ra 0 :=
  by rfl
@[simp, grind =] theorem reissnerFDInit_z (fa ra : Fin 3 → ℝ) : (reissnerFDInit fa ra).z = ra 1 :=
  by rfl
@[simp, grind =] theorem reissnerFDInit_φ (fa ra : Fin 3 → ℝ) : (reissnerFDInit fa ra).φ = ra 2 :=
  by rfl
@[simp, grind =] theorem reissnerFDInit_Mp (fa ra : Fin 3 → ℝ) : (reissnerFDInit fa ra).Mp = 0 :=
  by rfl
@[simp, grind =] theorem reissnerFDInit_M (fa ra : Fin 3 → ℝ) :
    (reissnerFDInit fa ra).M = -fa 2 := by rfl

/-- First half-step midpoint inclination `φ_{i-1/2} = φ_{i-1} + C_b M_{i-1} (Δξ / 2)`. -/
def reissnerFDMidPhi (C : SectionCompliance) (dξ : ℝ) (st : ReissnerFDStepState) : ℝ :=
  st.φ + C.bending * st.M * (dξ / 2)
theorem reissnerFDMidPhi_def (C : SectionCompliance) (dξ : ℝ) (st : ReissnerFDStepState) :
    reissnerFDMidPhi C dξ st = st.φ + C.bending * st.M * (dξ / 2) := by rfl

/-- Midpoint internal normal force `N_{i-1/2}`. -/
def reissnerFDMidNormal (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : ℝ :=
  reissnerIntNormal (fa 0) (fa 1) Pxh Pzh (reissnerFDMidPhi C dξ st)
theorem reissnerFDMidNormal_def (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : reissnerFDMidNormal C dξ Pxh Pzh fa st =
      reissnerIntNormal (fa 0) (fa 1) Pxh Pzh (reissnerFDMidPhi C dξ st) := by rfl

/-- Midpoint internal shear force `Q_{i-1/2}`. -/
def reissnerFDMidShear (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : ℝ :=
  reissnerIntShear (fa 0) (fa 1) Pxh Pzh (reissnerFDMidPhi C dξ st)
theorem reissnerFDMidShear_def (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : reissnerFDMidShear C dξ Pxh Pzh fa st =
      reissnerIntShear (fa 0) (fa 1) Pxh Pzh (reissnerFDMidPhi C dξ st) := by rfl

/-- Midpoint Reissner axial strain `ε_{i-1/2} = C_a N_{i-1/2}`. -/
def reissnerFDMidAxialStrain (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : ℝ := C.axial * reissnerFDMidNormal C dξ Pxh Pzh fa st
theorem reissnerFDMidAxialStrain_def (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : reissnerFDMidAxialStrain C dξ Pxh Pzh fa st =
      C.axial * reissnerFDMidNormal C dξ Pxh Pzh fa st := by rfl

/-- Midpoint Reissner shear strain `γ_{i-1/2} = C_s Q_{i-1/2}`. -/
def reissnerFDMidShearStrain (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : ℝ := C.shear * reissnerFDMidShear C dξ Pxh Pzh fa st
theorem reissnerFDMidShearStrain_def (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : reissnerFDMidShearStrain C dξ Pxh Pzh fa st =
      C.shear * reissnerFDMidShear C dξ Pxh Pzh fa st := by rfl

/-- Segment horizontal increment `Δx = (c (1 + ε_{i-1/2}) + s γ_{i-1/2}) Δξ`. -/
def reissnerFDDeltaX (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : ℝ :=
  reissnerVelX (reissnerFDMidAxialStrain C dξ Pxh Pzh fa st)
    (reissnerFDMidShearStrain C dξ Pxh Pzh fa st) (reissnerFDMidPhi C dξ st) * dξ
theorem reissnerFDDeltaX_def (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : reissnerFDDeltaX C dξ Pxh Pzh fa st =
      reissnerVelX (reissnerFDMidAxialStrain C dξ Pxh Pzh fa st)
        (reissnerFDMidShearStrain C dξ Pxh Pzh fa st) (reissnerFDMidPhi C dξ st) * dξ := by rfl

/-- Segment vertical increment `Δz = (c γ_{i-1/2} - s (1 + ε_{i-1/2})) Δξ`. -/
def reissnerFDDeltaZ (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : ℝ :=
  reissnerVelZ (reissnerFDMidAxialStrain C dξ Pxh Pzh fa st)
    (reissnerFDMidShearStrain C dξ Pxh Pzh fa st) (reissnerFDMidPhi C dξ st) * dξ
theorem reissnerFDDeltaZ_def (C : SectionCompliance) (dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : reissnerFDDeltaZ C dξ Pxh Pzh fa st =
      reissnerVelZ (reissnerFDMidAxialStrain C dξ Pxh Pzh fa st)
        (reissnerFDMidShearStrain C dξ Pxh Pzh fa st) (reissnerFDMidPhi C dξ st) * dξ := by rfl

/-- Single explicit segment step of the compliance-based Reissner finite-difference algorithm. -/
def reissnerFDStep (C : SectionCompliance) (dξ Pxh Pzh mh : ℝ) (fa ra : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : ReissnerFDStepState :=
  let dx := reissnerFDDeltaX C dξ Pxh Pzh fa st
  let dz := reissnerFDDeltaZ C dξ Pxh Pzh fa st
  let Mpi := st.Mp - mh * dξ + Pxh * dz - Pzh * dx
  let Mi := intBendingMoment (fa 0) (fa 1) (fa 2) (ra 0) (ra 1) (st.x + dx) (st.z + dz) Mpi
  ⟨st.x + dx, st.z + dz, reissnerFDMidPhi C dξ st + C.bending * Mi * (dξ / 2), Mpi, Mi⟩

theorem reissnerFDStep_def (C : SectionCompliance) (dξ Pxh Pzh mh : ℝ) (fa ra : Fin 3 → ℝ)
    (st : ReissnerFDStepState) : reissnerFDStep C dξ Pxh Pzh mh fa ra st =
      let dx := reissnerFDDeltaX C dξ Pxh Pzh fa st
      let dz := reissnerFDDeltaZ C dξ Pxh Pzh fa st
      let Mpi := st.Mp - mh * dξ + Pxh * dz - Pzh * dx
      let Mi := intBendingMoment (fa 0) (fa 1) (fa 2) (ra 0) (ra 1) (st.x + dx) (st.z + dz) Mpi
      ⟨st.x + dx, st.z + dz, reissnerFDMidPhi C dξ st + C.bending * Mi * (dξ / 2),
        Mpi, Mi⟩ := by rfl

/-- `N`-segment Reissner finite-difference shooting loop supporting per-segment compliances
`C_seg : Fin N → SectionCompliance` and precomputed midpoint loads `(Pxh, Pzh, mh)`. -/
def reissnerFDLoop : (N : ℕ) → (Fin N → SectionCompliance) → ℝ →
    (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) →
    ReissnerFDStepState
  | 0, _, _, _, _, _, fa, ra => reissnerFDInit fa ra
  | n + 1, C_seg, dξ, Pxh, Pzh, mh, fa, ra =>
      reissnerFDStep (C_seg (Fin.last n)) dξ (Pxh (Fin.last n)) (Pzh (Fin.last n))
        (mh (Fin.last n)) fa ra
        (reissnerFDLoop n (C_seg ∘ Fin.castSucc) dξ (Pxh ∘ Fin.castSucc)
          (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc) fa ra)

@[simp, grind =] theorem reissnerFDLoop_zero (C_seg : Fin 0 → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin 0 → ℝ) (fa ra : Fin 3 → ℝ) :
    reissnerFDLoop 0 C_seg dξ Pxh Pzh mh fa ra = reissnerFDInit fa ra := by rfl

@[simp, grind =] theorem reissnerFDLoop_succ (n : ℕ) (C_seg : Fin (n + 1) → SectionCompliance)
    (dξ : ℝ) (Pxh Pzh mh : Fin (n + 1) → ℝ) (fa ra : Fin 3 → ℝ) :
    reissnerFDLoop (n + 1) C_seg dξ Pxh Pzh mh fa ra =
      reissnerFDStep (C_seg (Fin.last n)) dξ (Pxh (Fin.last n)) (Pzh (Fin.last n))
        (mh (Fin.last n)) fa ra
        (reissnerFDLoop n (C_seg ∘ Fin.castSucc) dξ (Pxh ∘ Fin.castSucc)
          (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc) fa ra) := by rfl

/-- Right-end generalized coordinates `g(f_a, r_a) = (x_N, z_N, φ_N)^T` from `reissnerFDLoop`. -/
def reissnerDiscreteShootingMap (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let stN := reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra
  ![stN.x, stN.z, stN.φ]

theorem reissnerDiscreteShootingMap_def (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) :
    reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh fa ra =
      ![(reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra).x,
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra).z,
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra).φ] := by rfl

/-- Beam-level discrete Reissner shooting map on `[0, L]` assembling `gridStep L N` and
`loadQuadratureMid` for continuous distributed loads `(px, pz, m)`. -/
def reissnerDiscreteBeamShootingMap (L : ℝ) (N : ℕ) (C_seg : Fin N → SectionCompliance)
    (px pz m : ℝ → ℝ) (fa ra : Fin 3 → ℝ) : Fin 3 → ℝ :=
  reissnerDiscreteShootingMap N C_seg (gridStep L N)
    (fun k ↦ loadQuadratureMid px L N (k.val + 1))
    (fun k ↦ loadQuadratureMid pz L N (k.val + 1))
    (fun k ↦ m (gridMidpoint L N (k.val + 1))) fa ra

theorem reissnerDiscreteBeamShootingMap_def (L : ℝ) (N : ℕ) (C_seg : Fin N → SectionCompliance)
    (px pz m : ℝ → ℝ) (fa ra : Fin 3 → ℝ) :
    reissnerDiscreteBeamShootingMap L N C_seg px pz m fa ra =
      reissnerDiscreteShootingMap N C_seg (gridStep L N)
        (fun k ↦ loadQuadratureMid px L N (k.val + 1))
        (fun k ↦ loadQuadratureMid pz L N (k.val + 1))
        (fun k ↦ m (gridMidpoint L N (k.val + 1))) fa ra := by rfl

/-- Undeformed straight horizontal beam benchmark: for `fa = 0`, `ra = (xa, za, 0)^T`, and zero
distributed loads, `reissnerFDLoop` advances `(x_N, z_N, φ_N)` to `(xa + N dξ, za, 0)`. -/
theorem reissnerFDLoop_undeformed (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ xa za : ℝ) :
    reissnerFDLoop N C_seg dξ 0 0 0 0 ![xa, za, 0] = ⟨xa + (N : ℝ) * dξ, za, 0, 0, 0⟩ := by
  induction N with
  | zero => simp [reissnerFDInit_def]
  | succ n ih =>
    have hcomp : ((0 : Fin (n + 1) → ℝ) ∘ Fin.castSucc) = (0 : Fin n → ℝ) := rfl
    rw [reissnerFDLoop_succ, hcomp, ih (C_seg ∘ Fin.castSucc)]
    ext <;> simp [reissnerFDStep_def, reissnerFDMidPhi_def, reissnerFDDeltaX_def,
      reissnerFDDeltaZ_def, reissnerFDMidAxialStrain_def, reissnerFDMidShearStrain_def,
      reissnerFDMidNormal_def, reissnerFDMidShear_def, reissnerIntNormal_def,
      reissnerIntShear_def, reissnerVelX_def, reissnerVelZ_def, intBendingMoment_def]
    ring

/-- For `C = S.toCompliance`, `reissnerFDStep` reproduces division by
`(S.axial, S.shear, S.bending)` identically in every intermediate and output equation. -/
theorem reissnerFDStep_toCompliance_eq (S : SectionStiffness) (dξ Pxh Pzh mh : ℝ)
    (fa ra : Fin 3 → ℝ) (st : ReissnerFDStepState) :
    let φh := st.φ + st.M / S.bending * (dξ / 2)
    let c := Real.cos φh; let s := Real.sin φh
    let Nh := -c * (fa 0 + Pxh) + s * (fa 1 + Pzh)
    let Qh := -s * (fa 0 + Pxh) - c * (fa 1 + Pzh)
    let εh := Nh / S.axial; let γh := Qh / S.shear
    let dx := (c * (1 + εh) + s * γh) * dξ; let dz := (c * γh - s * (1 + εh)) * dξ
    let xi := st.x + dx; let zi := st.z + dz
    let Mpi := st.Mp - mh * dξ + Pxh * dz - Pzh * dx
    let Mi := -fa 2 + fa 0 * (zi - ra 1) - fa 1 * (xi - ra 0) + Mpi
    reissnerFDStep S.toCompliance dξ Pxh Pzh mh fa ra st =
      ⟨xi, zi, φh + Mi / S.bending * (dξ / 2), Mpi, Mi⟩ := by
  have hφh : reissnerFDMidPhi S.toCompliance dξ st = st.φ + st.M / S.bending * (dξ / 2) := by
    simp only [reissnerFDMidPhi_def, SectionStiffness.toCompliance_bending]; ring
  ext <;> simp only [reissnerFDStep_def, reissnerFDDeltaX_def, reissnerFDDeltaZ_def,
    reissnerFDMidAxialStrain_def, reissnerFDMidShearStrain_def, reissnerFDMidNormal_def,
    reissnerFDMidShear_def, hφh, SectionStiffness.toCompliance_axial,
    SectionStiffness.toCompliance_shear, SectionStiffness.toCompliance_bending,
    reissnerIntNormal_def, reissnerIntShear_def, reissnerVelX_def, reissnerVelZ_def,
    intBendingMoment_def] <;> ring

/-- Kirchhoff compliance `kirchhoffCompliance EA EI` sets `γ_{i-1/2} = 0` without branching. -/
@[simp, grind =] theorem reissnerFDMidShearStrain_kirchhoff (EA EI dξ Pxh Pzh : ℝ)
    (fa : Fin 3 → ℝ) (st : ReissnerFDStepState) :
    reissnerFDMidShearStrain (kirchhoffCompliance EA EI) dξ Pxh Pzh fa st = 0 := by
  simp [reissnerFDMidShearStrain_def]

/-- Euler elastica compliance `eulerCompliance EI` sets `ε_{i-1/2} = 0`. -/
@[simp, grind =] theorem reissnerFDMidAxialStrain_euler (EI dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) :
    reissnerFDMidAxialStrain (eulerCompliance EI) dξ Pxh Pzh fa st = 0 := by
  simp [reissnerFDMidAxialStrain_def]

/-- Euler elastica compliance `eulerCompliance EI` sets `γ_{i-1/2} = 0`. -/
@[simp, grind =] theorem reissnerFDMidShearStrain_euler (EI dξ Pxh Pzh : ℝ) (fa : Fin 3 → ℝ)
    (st : ReissnerFDStepState) :
    reissnerFDMidShearStrain (eulerCompliance EI) dξ Pxh Pzh fa st = 0 := by
  simp [reissnerFDMidShearStrain_def]

/-- Under `eulerCompliance EI` (inextensible, shear-rigid elastica), every discrete segment step
preserves exact squared chord length `(x_i - x_{i-1})^2 + (z_i - z_{i-1})^2 = Δξ^2`. -/
theorem reissnerFDDelta_sq_euler (EI dξ Pxh Pzh mh : ℝ) (fa ra : Fin 3 → ℝ)
    (st : ReissnerFDStepState) :
    ((reissnerFDStep (eulerCompliance EI) dξ Pxh Pzh mh fa ra st).x - st.x) ^ 2 +
      ((reissnerFDStep (eulerCompliance EI) dξ Pxh Pzh mh fa ra st).z - st.z) ^ 2 = dξ ^ 2 := by
  simp only [reissnerFDStep_def, add_sub_cancel_left, reissnerFDDeltaX_def, reissnerFDDeltaZ_def,
    reissnerFDMidAxialStrain_euler, reissnerFDMidShearStrain_euler]
  calc (reissnerVelX 0 0 (reissnerFDMidPhi (eulerCompliance EI) dξ st) * dξ) ^ 2 +
        (reissnerVelZ 0 0 (reissnerFDMidPhi (eulerCompliance EI) dξ st) * dξ) ^ 2
      = (reissnerVelX 0 0 (reissnerFDMidPhi (eulerCompliance EI) dξ st) ^ 2 +
          reissnerVelZ 0 0 (reissnerFDMidPhi (eulerCompliance EI) dξ st) ^ 2) * dξ ^ 2 := by ring
    _ = dξ ^ 2 := by rw [reissnerVelX_sq_add_velZ_sq]; ring

/-! ### Rigid-body translation covariance and load-free `SO(2)` rotation covariance -/

/-- Under a rigid shift `(dx, dz, 0)` of `r_a`, `reissnerFDLoop` translates `(x_N, z_N)` by
`(dx, dz)` while leaving `(φ_N, M_{pN}, M_N)` invariant for arbitrary loads and compliances. -/
theorem reissnerFDLoop_translate (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) (dx dz : ℝ) :
    reissnerFDLoop N C_seg dξ Pxh Pzh mh fa (ra + ![dx, dz, 0]) =
      ⟨(reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra).x + dx,
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra).z + dz,
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra).φ,
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra).Mp,
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra).M⟩ := by
  induction N with
  | zero =>
    ext <;> simp only [reissnerFDLoop_zero, reissnerFDInit_def, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, add_zero]
  | succ n ih =>
    rw [reissnerFDLoop_succ, reissnerFDLoop_succ,
      ih (C_seg ∘ Fin.castSucc) (Pxh ∘ Fin.castSucc) (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc)]
    set st₀ := reissnerFDLoop n (C_seg ∘ Fin.castSucc) dξ (Pxh ∘ Fin.castSucc)
      (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc) fa ra
    have hφh : reissnerFDMidPhi (C_seg (Fin.last n)) dξ
        ⟨st₀.x + dx, st₀.z + dz, st₀.φ, st₀.Mp, st₀.M⟩ =
        reissnerFDMidPhi (C_seg (Fin.last n)) dξ st₀ := rfl
    have hdx : reissnerFDDeltaX (C_seg (Fin.last n)) dξ (Pxh (Fin.last n)) (Pzh (Fin.last n)) fa
        ⟨st₀.x + dx, st₀.z + dz, st₀.φ, st₀.Mp, st₀.M⟩ =
        reissnerFDDeltaX (C_seg (Fin.last n)) dξ (Pxh (Fin.last n)) (Pzh (Fin.last n)) fa st₀ := rfl
    have hdz : reissnerFDDeltaZ (C_seg (Fin.last n)) dξ (Pxh (Fin.last n)) (Pzh (Fin.last n)) fa
        ⟨st₀.x + dx, st₀.z + dz, st₀.φ, st₀.Mp, st₀.M⟩ =
        reissnerFDDeltaZ (C_seg (Fin.last n)) dξ (Pxh (Fin.last n)) (Pzh (Fin.last n)) fa st₀ := rfl
    ext <;> simp only [reissnerFDStep_def, hφh, hdx, hdz, intBendingMoment_def, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Rigid-body translation covariance of `reissnerDiscreteShootingMap` for arbitrary distributed
loads and variable per-segment compliances. -/
theorem isTranslationCovariant_reissnerDiscreteShootingMap (N : ℕ)
    (C_seg : Fin N → SectionCompliance) (dξ : ℝ) (Pxh Pzh mh : Fin N → ℝ) :
    IsTranslationCovariant (reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh) := by
  rw [isTranslationCovariant_iff]; intro fa ra dx dz
  rw [reissnerDiscreteShootingMap_def, reissnerDiscreteShootingMap_def, reissnerFDLoop_translate]
  ext i; fin_cases i <;> simp

/-- Rigid-body translation covariance of `reissnerDiscreteBeamShootingMap` on `[0, L]`. -/
theorem isTranslationCovariant_reissnerDiscreteBeamShootingMap (L : ℝ) (N : ℕ)
    (C_seg : Fin N → SectionCompliance) (px pz m : ℝ → ℝ) :
    IsTranslationCovariant (reissnerDiscreteBeamShootingMap L N C_seg px pz m) :=
  isTranslationCovariant_reissnerDiscreteShootingMap N C_seg _ _ _ _

private lemma reissnerIntForces_rotate (fa : Fin 3 → ℝ) (θ φh : ℝ) :
    reissnerIntNormal (rotateEndForces θ fa 0) (rotateEndForces θ fa 1) 0 0 (φh + θ) =
        reissnerIntNormal (fa 0) (fa 1) 0 0 φh ∧
      reissnerIntShear (rotateEndForces θ fa 0) (rotateEndForces θ fa 1) 0 0 (φh + θ) =
        reissnerIntShear (fa 0) (fa 1) 0 0 φh := by
  have hs2c2 := Real.sin_sq_add_cos_sq θ
  constructor
  · rw [reissnerIntNormal_def, reissnerIntNormal_def, Real.cos_add, Real.sin_add]
    simp only [rotateEndForces_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    linear_combination (-fa 0 * Real.cos φh + fa 1 * Real.sin φh) * hs2c2
  · rw [reissnerIntShear_def, reissnerIntShear_def, Real.cos_add, Real.sin_add]
    simp only [rotateEndForces_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    linear_combination (-fa 0 * Real.sin φh - fa 1 * Real.cos φh) * hs2c2

private lemma reissnerFDLoop_rotate_zero_loads (N : ℕ) (C_seg : Fin N → SectionCompliance)
    (dξ : ℝ) (fa ra : Fin 3 → ℝ) (θ : ℝ) :
    (reissnerFDLoop N C_seg dξ 0 0 0 fa ra).Mp = 0 ∧
      reissnerFDLoop N C_seg dξ 0 0 0 (rotateEndForces θ fa)
        (rotateCoordsAbout (ra 0) (ra 1) θ ra) =
        ⟨ra 0 + ((reissnerFDLoop N C_seg dξ 0 0 0 fa ra).x - ra 0) * Real.cos θ +
            ((reissnerFDLoop N C_seg dξ 0 0 0 fa ra).z - ra 1) * Real.sin θ,
          ra 1 - ((reissnerFDLoop N C_seg dξ 0 0 0 fa ra).x - ra 0) * Real.sin θ +
            ((reissnerFDLoop N C_seg dξ 0 0 0 fa ra).z - ra 1) * Real.cos θ,
          (reissnerFDLoop N C_seg dξ 0 0 0 fa ra).φ + θ, 0,
          (reissnerFDLoop N C_seg dξ 0 0 0 fa ra).M⟩ := by
  induction N with
  | zero => refine ⟨rfl, ?_⟩; ext <;> simp [reissnerFDInit_def, rotateEndForces_def]
  | succ n ih =>
    have hcomp : ((0 : Fin (n + 1) → ℝ) ∘ Fin.castSucc) = (0 : Fin n → ℝ) := rfl
    obtain ⟨hMp₀, ih_rot⟩ := ih (C_seg ∘ Fin.castSucc)
    simp only [reissnerFDLoop_succ, hcomp, Pi.zero_apply]
    set st := reissnerFDLoop n (C_seg ∘ Fin.castSucc) dξ 0 0 0 fa ra
    set C := C_seg (Fin.last n)
    refine ⟨by simp [reissnerFDStep_def, hMp₀], ?_⟩
    rw [ih_rot]
    set stRot : ReissnerFDStepState :=
      ⟨ra 0 + (st.x - ra 0) * Real.cos θ + (st.z - ra 1) * Real.sin θ,
        ra 1 - (st.x - ra 0) * Real.sin θ + (st.z - ra 1) * Real.cos θ, st.φ + θ, 0, st.M⟩
    have hφh : reissnerFDMidPhi C dξ stRot = reissnerFDMidPhi C dξ st + θ := by
      simp [stRot, reissnerFDMidPhi_def]; ring
    obtain ⟨hN, hQ⟩ := reissnerIntForces_rotate fa θ (reissnerFDMidPhi C dξ st)
    have hε : reissnerFDMidAxialStrain C dξ 0 0 (rotateEndForces θ fa) stRot =
        reissnerFDMidAxialStrain C dξ 0 0 fa st := by
      rw [reissnerFDMidAxialStrain_def, reissnerFDMidAxialStrain_def,
        reissnerFDMidNormal_def, reissnerFDMidNormal_def, hφh, hN]
    have hγ : reissnerFDMidShearStrain C dξ 0 0 (rotateEndForces θ fa) stRot =
        reissnerFDMidShearStrain C dξ 0 0 fa st := by
      rw [reissnerFDMidShearStrain_def, reissnerFDMidShearStrain_def,
        reissnerFDMidShear_def, reissnerFDMidShear_def, hφh, hQ]
    have hdx : reissnerFDDeltaX C dξ 0 0 (rotateEndForces θ fa) stRot =
        reissnerFDDeltaX C dξ 0 0 fa st * Real.cos θ +
           reissnerFDDeltaZ C dξ 0 0 fa st * Real.sin θ := by
      rw [reissnerFDDeltaX_def, reissnerFDDeltaX_def, reissnerFDDeltaZ_def, hε, hγ, hφh,
        reissnerVelX_def, reissnerVelX_def, reissnerVelZ_def, Real.cos_add, Real.sin_add]; ring
    have hdz : reissnerFDDeltaZ C dξ 0 0 (rotateEndForces θ fa) stRot =
        -reissnerFDDeltaX C dξ 0 0 fa st * Real.sin θ +
          reissnerFDDeltaZ C dξ 0 0 fa st * Real.cos θ := by
      rw [reissnerFDDeltaZ_def, reissnerFDDeltaX_def, reissnerFDDeltaZ_def, hε, hγ, hφh,
        reissnerVelX_def, reissnerVelZ_def, reissnerVelZ_def, Real.cos_add, Real.sin_add]; ring
    have hra0 : rotateCoordsAbout (ra 0) (ra 1) θ ra 0 = ra 0 := by simp [rotateCoordsAbout_self]
    have hra1 : rotateCoordsAbout (ra 0) (ra 1) θ ra 1 = ra 1 := by simp [rotateCoordsAbout_self]
    have hfa2 : rotateEndForces θ fa 2 = fa 2 := by simp [rotateEndForces_def]
    have hM : intBendingMoment (rotateEndForces θ fa 0) (rotateEndForces θ fa 1)
        (rotateEndForces θ fa 2) (rotateCoordsAbout (ra 0) (ra 1) θ ra 0)
        (rotateCoordsAbout (ra 0) (ra 1) θ ra 1)
        (stRot.x + reissnerFDDeltaX C dξ 0 0 (rotateEndForces θ fa) stRot)
        (stRot.z + reissnerFDDeltaZ C dξ 0 0 (rotateEndForces θ fa) stRot) 0 =
        intBendingMoment (fa 0) (fa 1) (fa 2) (ra 0) (ra 1)
          (st.x + reissnerFDDeltaX C dξ 0 0 fa st)
          (st.z + reissnerFDDeltaZ C dξ 0 0 fa st) 0 := by
      rw [hra0, hra1, hfa2, hdx, hdz, intBendingMoment_def, intBendingMoment_def]
      simp only [stRot, rotateEndForces_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (fa 0 * (st.z + reissnerFDDeltaZ C dξ 0 0 fa st - ra 1) -
        fa 1 * (st.x + reissnerFDDeltaX C dξ 0 0 fa st - ra 0)) * Real.sin_sq_add_cos_sq θ
    ext
    · simp only [reissnerFDStep_def, hdx, stRot]; ring
    · simp only [reissnerFDStep_def, hdz, stRot]; ring
    · simp only [reissnerFDStep_def, stRot, hMp₀, zero_mul, sub_zero, add_zero, hφh, hM]; ring
    · simp [reissnerFDStep_def, stRot]
    · simp only [reissnerFDStep_def, stRot, hMp₀, zero_mul, sub_zero, add_zero, hM]

/-- Load-free `SO(2)` rigid-body rotation covariance of `reissnerDiscreteShootingMap` for arbitrary
per-segment compliances. -/
theorem isRotationCovariant_reissnerDiscreteShootingMap_zero_loads (N : ℕ)
    (C_seg : Fin N → SectionCompliance) (dξ : ℝ) :
    IsRotationCovariant (reissnerDiscreteShootingMap N C_seg dξ 0 0 0) := by
  rw [isRotationCovariant_iff]; intro fa ra θ
  obtain ⟨_, hrot⟩ := reissnerFDLoop_rotate_zero_loads N C_seg dξ fa ra θ
  rw [reissnerDiscreteShootingMap_def, reissnerDiscreteShootingMap_def, hrot]
  ext i; fin_cases i <;> simp [rotateCoordsAbout_def]

/-- Load-free `SO(2)` rigid-body rotation covariance of `reissnerDiscreteBeamShootingMap` when
`px = 0`, `pz = 0`, and `m = 0`. -/
theorem isRotationCovariant_reissnerDiscreteBeamShootingMap_zero_loads (L : ℝ) (N : ℕ)
    (C_seg : Fin N → SectionCompliance) :
    IsRotationCovariant
      (reissnerDiscreteBeamShootingMap L N C_seg (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) := by
  have h0 : (fun _ : Fin N ↦ (0 : ℝ)) = 0 := rfl
  have hEq : reissnerDiscreteBeamShootingMap L N C_seg (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) =
      reissnerDiscreteShootingMap N C_seg (gridStep L N) 0 0 0 := by
    ext fa ra i; simp [reissnerDiscreteBeamShootingMap_def, h0]
  rw [hEq]
  exact isRotationCovariant_reissnerDiscreteShootingMap_zero_loads N C_seg (gridStep L N)

/-! ### Exact algorithmic differentiation of the extended Jacobi-matrix loop -/

/-- Tangent state `(dx_i, dz_i, dφ_i, dM_{pi}, dM_i)` propagated by the linearized Reissner loop. -/
@[ext]
structure ReissnerFDTangentState where
  /-- Linearized horizontal coordinate sensitivity `dx_i`. -/
  dx : ℝ
  /-- Linearized vertical coordinate sensitivity `dz_i`. -/
  dz : ℝ
  /-- Linearized section inclination sensitivity `dφ_i`. -/
  dφ : ℝ
  /-- Linearized distributed-load moment sensitivity `dM_{pi}`. -/
  dMp : ℝ
  /-- Linearized internal bending moment sensitivity `dM_i`. -/
  dM : ℝ

/-- Initial tangent state `(0, 0, dφ_a, 0, -dM_ab)` at the left beam end. -/
def reissnerFDTangentInit (dfa : Fin 3 → ℝ) (dφa : ℝ) : ReissnerFDTangentState :=
  ⟨0, 0, dφa, 0, -dfa 2⟩
theorem reissnerFDTangentInit_def (dfa : Fin 3 → ℝ) (dφa : ℝ) :
    reissnerFDTangentInit dfa dφa = ⟨0, 0, dφa, 0, -dfa 2⟩ := by rfl
@[simp, grind =] theorem reissnerFDTangentInit_dx (dfa : Fin 3 → ℝ) (dφa : ℝ) :
    (reissnerFDTangentInit dfa dφa).dx = 0 := by rfl
@[simp, grind =] theorem reissnerFDTangentInit_dz (dfa : Fin 3 → ℝ) (dφa : ℝ) :
    (reissnerFDTangentInit dfa dφa).dz = 0 := by rfl
@[simp, grind =] theorem reissnerFDTangentInit_dφ (dfa : Fin 3 → ℝ) (dφa : ℝ) :
    (reissnerFDTangentInit dfa dφa).dφ = dφa := by rfl
@[simp, grind =] theorem reissnerFDTangentInit_dMp (dfa : Fin 3 → ℝ) (dφa : ℝ) :
    (reissnerFDTangentInit dfa dφa).dMp = 0 := by rfl
@[simp, grind =] theorem reissnerFDTangentInit_dM (dfa : Fin 3 → ℝ) (dφa : ℝ) :
    (reissnerFDTangentInit dfa dφa).dM = -dfa 2 := by rfl

/-- Single linearized segment step of the Reissner Jacobi-matrix evaluation algorithm. -/
def reissnerFDTangentStep (C : SectionCompliance) (dξ Pxh Pzh : ℝ)
    (fa ra dfa : Fin 3 → ℝ) (st : ReissnerFDStepState)
    (dst : ReissnerFDTangentState) : ReissnerFDTangentState :=
  let φh := reissnerFDMidPhi C dξ st
  let c := Real.cos φh; let s := Real.sin φh
  let Nh := reissnerFDMidNormal C dξ Pxh Pzh fa st
  let Qh := reissnerFDMidShear C dξ Pxh Pzh fa st
  let εh := reissnerFDMidAxialStrain C dξ Pxh Pzh fa st
  let γh := reissnerFDMidShearStrain C dξ Pxh Pzh fa st
  let xi := st.x + reissnerFDDeltaX C dξ Pxh Pzh fa st
  let zi := st.z + reissnerFDDeltaZ C dξ Pxh Pzh fa st
  let dφh := dst.dφ + C.bending * dst.dM * (dξ / 2)
  let dNh := -c * dfa 0 + s * dfa 1 - Qh * dφh
  let dQh := -s * dfa 0 - c * dfa 1 + Nh * dφh
  let dεh := C.axial * dNh; let dγh := C.shear * dQh
  let dΔx := (c * dεh + s * dγh - (s * (1 + εh) - c * γh) * dφh) * dξ
  let dΔz := (c * dγh - s * dεh - (s * γh + c * (1 + εh)) * dφh) * dξ
  let dxi := dst.dx + dΔx; let dzi := dst.dz + dΔz
  let dMpi := dst.dMp + Pxh * dΔz - Pzh * dΔx
  let dMi := -dfa 2 + dfa 0 * (zi - ra 1) + fa 0 * dzi - dfa 1 * (xi - ra 0) - fa 1 * dxi + dMpi
  ⟨dxi, dzi, dφh + C.bending * dMi * (dξ / 2), dMpi, dMi⟩

/-- `N`-segment linearized Reissner Jacobi-matrix loop seeded by `(dfa, dφa)`. -/
def reissnerFDTangentLoop : (N : ℕ) → (Fin N → SectionCompliance) → ℝ →
    (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) →
    (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ReissnerFDTangentState
  | 0, _, _, _, _, _, _, _, dfa, dφa => reissnerFDTangentInit dfa dφa
  | n + 1, C_seg, dξ, Pxh, Pzh, mh, fa, ra, dfa, dφa =>
      reissnerFDTangentStep (C_seg (Fin.last n)) dξ (Pxh (Fin.last n)) (Pzh (Fin.last n))
        fa ra dfa
        (reissnerFDLoop n (C_seg ∘ Fin.castSucc) dξ (Pxh ∘ Fin.castSucc)
          (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc) fa ra)
        (reissnerFDTangentLoop n (C_seg ∘ Fin.castSucc) dξ (Pxh ∘ Fin.castSucc)
          (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc) fa ra dfa dφa)

@[simp, grind =] theorem reissnerFDTangentLoop_zero (C_seg : Fin 0 → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin 0 → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) :
    reissnerFDTangentLoop 0 C_seg dξ Pxh Pzh mh fa ra dfa dφa =
      reissnerFDTangentInit dfa dφa := by rfl

@[simp, grind =] theorem reissnerFDTangentLoop_succ (n : ℕ)
    (C_seg : Fin (n + 1) → SectionCompliance) (dξ : ℝ) (Pxh Pzh mh : Fin (n + 1) → ℝ)
    (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) :
    reissnerFDTangentLoop (n + 1) C_seg dξ Pxh Pzh mh fa ra dfa dφa =
      reissnerFDTangentStep (C_seg (Fin.last n)) dξ (Pxh (Fin.last n)) (Pzh (Fin.last n))
        fa ra dfa
        (reissnerFDLoop n (C_seg ∘ Fin.castSucc) dξ (Pxh ∘ Fin.castSucc)
          (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc) fa ra)
        (reissnerFDTangentLoop n (C_seg ∘ Fin.castSucc) dξ (Pxh ∘ Fin.castSucc)
          (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc) fa ra dfa dφa) := by rfl

/-- Componentwise `HasDerivAt` predicate for a curve `t ↦ st t` in `ReissnerFDStepState` at `0`. -/
def HasReissnerFDStateDerivAt (st : ℝ → ReissnerFDStepState)
    (dst : ReissnerFDTangentState) : Prop :=
  HasDerivAt (fun t ↦ (st t).x) dst.dx 0 ∧ HasDerivAt (fun t ↦ (st t).z) dst.dz 0 ∧
    HasDerivAt (fun t ↦ (st t).φ) dst.dφ 0 ∧ HasDerivAt (fun t ↦ (st t).Mp) dst.dMp 0 ∧
    HasDerivAt (fun t ↦ (st t).M) dst.dM 0

theorem hasReissnerFDStateDerivAt_def (st : ℝ → ReissnerFDStepState)
    (dst : ReissnerFDTangentState) : HasReissnerFDStateDerivAt st dst =
      (HasDerivAt (fun t ↦ (st t).x) dst.dx 0 ∧ HasDerivAt (fun t ↦ (st t).z) dst.dz 0 ∧
        HasDerivAt (fun t ↦ (st t).φ) dst.dφ 0 ∧ HasDerivAt (fun t ↦ (st t).Mp) dst.dMp 0 ∧
        HasDerivAt (fun t ↦ (st t).M) dst.dM 0) := by rfl

private lemma hasDerivAt_reissnerFDStep (C : SectionCompliance) (dξ Pxh Pzh mh : ℝ)
    {fa ra : ℝ → Fin 3 → ℝ} {dfa : Fin 3 → ℝ} {dφa : ℝ}
    {st : ℝ → ReissnerFDStepState} {dst : ReissnerFDTangentState}
    (hfa : HasDerivAt fa dfa 0) (hra : HasDerivAt ra ![0, 0, dφa] 0)
    (hst : HasReissnerFDStateDerivAt st dst) :
    HasReissnerFDStateDerivAt (fun t ↦ reissnerFDStep C dξ Pxh Pzh mh (fa t) (ra t) (st t))
      (reissnerFDTangentStep C dξ Pxh Pzh (fa 0) (ra 0) dfa (st 0) dst) := by
  rw [hasDerivAt_pi] at hfa hra; obtain ⟨hdx, hdz, hdφ, hdMp, hdM⟩ := hst
  set φh0 := reissnerFDMidPhi C dξ (st 0)
  set dφh := dst.dφ + C.bending * dst.dM * (dξ / 2)
  have hφh : HasDerivAt (fun t ↦ reissnerFDMidPhi C dξ (st t)) dφh 0 :=
    (hdφ.fun_add ((hdM.const_mul C.bending).mul_const (dξ / 2))).congr_deriv (by ring)
  have hcos := hφh.cos; have hsin := hφh.sin
  set Nh0 := reissnerFDMidNormal C dξ Pxh Pzh (fa 0) (st 0)
  set Qh0 := reissnerFDMidShear C dξ Pxh Pzh (fa 0) (st 0)
  set dNh := -Real.cos φh0 * dfa 0 + Real.sin φh0 * dfa 1 - Qh0 * dφh
  set dQh := -Real.sin φh0 * dfa 0 - Real.cos φh0 * dfa 1 + Nh0 * dφh
  have hNh : HasDerivAt (fun t ↦ reissnerFDMidNormal C dξ Pxh Pzh (fa t) (st t)) dNh 0 :=
    ((((((hfa 0).add_const Pxh).fun_neg).fun_mul hcos).fun_add
      (((hfa 1).add_const Pzh).fun_mul hsin)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by rw [reissnerFDMidNormal_def, reissnerIntNormal_def])
      ).congr_deriv (by simp only [dNh, Qh0, reissnerFDMidShear_def, reissnerIntShear_def, φh0]
                        ring)
  have hQh : HasDerivAt (fun t ↦ reissnerFDMidShear C dξ Pxh Pzh (fa t) (st t)) dQh 0 :=
    ((((((hfa 0).add_const Pxh).fun_neg).fun_mul hsin).fun_sub
      (((hfa 1).add_const Pzh).fun_mul hcos)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by rw [reissnerFDMidShear_def, reissnerIntShear_def])
      ).congr_deriv (by simp only [dQh, Nh0, reissnerFDMidNormal_def, reissnerIntNormal_def, φh0]
                        ring)
  have hεh : HasDerivAt (fun t ↦ reissnerFDMidAxialStrain C dξ Pxh Pzh (fa t) (st t))
      (C.axial * dNh) 0 := hNh.const_mul C.axial
  have hγh : HasDerivAt (fun t ↦ reissnerFDMidShearStrain C dξ Pxh Pzh (fa t) (st t))
      (C.shear * dQh) 0 := hQh.const_mul C.shear
  set εh0 := reissnerFDMidAxialStrain C dξ Pxh Pzh (fa 0) (st 0)
  set γh0 := reissnerFDMidShearStrain C dξ Pxh Pzh (fa 0) (st 0)
  set dΔx := (Real.cos φh0 * (C.axial * dNh) + Real.sin φh0 * (C.shear * dQh) -
    (Real.sin φh0 * (1 + εh0) - Real.cos φh0 * γh0) * dφh) * dξ
  set dΔz := (Real.cos φh0 * (C.shear * dQh) - Real.sin φh0 * (C.axial * dNh) -
    (Real.sin φh0 * γh0 + Real.cos φh0 * (1 + εh0)) * dφh) * dξ
  have hΔx : HasDerivAt (fun t ↦ reissnerFDDeltaX C dξ Pxh Pzh (fa t) (st t)) dΔx 0 :=
    ((((((hεh.const_add 1).fun_mul hcos).fun_add (hγh.fun_mul hsin))).mul_const dξ
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        rw [reissnerFDDeltaX_def, reissnerVelX_def])).congr_deriv
      (by simp only [dΔx, εh0, γh0, φh0]; ring)
  have hΔz : HasDerivAt (fun t ↦ reissnerFDDeltaZ C dξ Pxh Pzh (fa t) (st t)) dΔz 0 :=
    (((((hγh.fun_mul hcos).fun_sub ((hεh.const_add 1).fun_mul hsin))).mul_const dξ
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        rw [reissnerFDDeltaZ_def, reissnerVelZ_def])).congr_deriv
      (by simp only [dΔz, εh0, γh0, φh0]; ring)
  have hxi := hdx.fun_add hΔx; have hzi := hdz.fun_add hΔz
  have hMpi : HasDerivAt (fun t ↦ (reissnerFDStep C dξ Pxh Pzh mh (fa t) (ra t) (st t)).Mp)
      ((reissnerFDTangentStep C dξ Pxh Pzh (fa 0) (ra 0) dfa (st 0) dst).dMp) 0 :=
    (((hdMp.sub_const (mh * dξ)).fun_add (hΔz.const_mul Pxh)).fun_sub
      (hΔx.const_mul Pzh)).congr_deriv (by simp only [reissnerFDTangentStep, dΔx, dΔz]; ring)
  have hMi : HasDerivAt (fun t ↦ (reissnerFDStep C dξ Pxh Pzh mh (fa t) (ra t) (st t)).M)
      ((reissnerFDTangentStep C dξ Pxh Pzh (fa 0) (ra 0) dfa (st 0) dst).dM) 0 :=
    ((((((hfa 2).fun_neg).fun_add ((hfa 0).fun_mul (hzi.fun_sub (hra 1)))).fun_sub
      ((hfa 1).fun_mul (hxi.fun_sub (hra 0)))).fun_add hMpi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [reissnerFDStep_def, intBendingMoment_def])
      ).congr_deriv (by simp only [reissnerFDTangentStep, Matrix.cons_val_zero,
                          Matrix.cons_val_one, dΔx, dΔz, dNh, dQh, dφh, Nh0, Qh0, εh0, γh0, φh0]
                        ring)
  have hφi : HasDerivAt (fun t ↦ (reissnerFDStep C dξ Pxh Pzh mh (fa t) (ra t) (st t)).φ)
      ((reissnerFDTangentStep C dξ Pxh Pzh (fa 0) (ra 0) dfa (st 0) dst).dφ) 0 :=
    (hφh.fun_add ((hMi.const_mul C.bending).mul_const (dξ / 2))).congr_deriv
      (by simp only [reissnerFDTangentStep, dφh])
  exact ⟨hxi, hzi, hφi, hMpi, hMi⟩

/-- **Exact Algorithmic Differentiation of the Reissner Finite-Difference Loop**: along the smooth
input ray `t ↦ (fa + t • dfa, ra + t • (0, 0, dφa)^T)`, `reissnerFDTangentLoop` computes the exact
directional derivative of all five components `(x_N, z_N, φ_N, M_{pN}, M_N)` of `reissnerFDLoop`. -/
theorem hasDerivAt_reissnerFDLoop (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin N → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) :
    HasReissnerFDStateDerivAt
      (fun t ↦ reissnerFDLoop N C_seg dξ Pxh Pzh mh (fa + t • dfa) (ra + t • ![0, 0, dφa]))
      (reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra dfa dφa) := by
  have hfa : HasDerivAt (fun t : ℝ ↦ fa + t • dfa) dfa 0 := by
    rw [hasDerivAt_pi]; intro i
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (dfa i)).const_add (fa i)).congr_deriv (by ring)
  have hra : HasDerivAt (fun t : ℝ ↦ ra + t • ![0, 0, dφa]) ![0, 0, dφa] 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;>
      exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by simp)
  have hfa0 : fa + (0 : ℝ) • dfa = fa := by simp
  have hra0 : ra + (0 : ℝ) • ![(0 : ℝ), 0, dφa] = ra := by simp
  induction N with
  | zero =>
    rw [hasDerivAt_pi] at hfa hra
    exact ⟨hra 0, hra 1, hra 2, hasDerivAt_const (0 : ℝ) (0 : ℝ), (hfa 2).fun_neg⟩
  | succ n ih =>
    have hstep := hasDerivAt_reissnerFDStep (C_seg (Fin.last n)) dξ (Pxh (Fin.last n))
      (Pzh (Fin.last n)) (mh (Fin.last n)) hfa hra
      (ih (C_seg ∘ Fin.castSucc) (Pxh ∘ Fin.castSucc) (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc))
    simpa only [reissnerFDLoop_succ, reissnerFDTangentLoop_succ, hfa0, hra0] using hstep

/-- Directional derivative of `reissnerDiscreteShootingMap` along `(dfa, dφa)` equals
`(dx_N, dz_N, dφ_N)^T` from `reissnerFDTangentLoop`. -/
theorem hasDerivAt_reissnerDiscreteShootingMap_dir (N : ℕ) (C_seg : Fin N → SectionCompliance)
    (dξ : ℝ) (Pxh Pzh mh : Fin N → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) :
    let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra dfa dφa
    HasDerivAt (fun t : ℝ ↦ reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh
      (fa + t • dfa) (ra + t • ![0, 0, dφa])) ![dst.dx, dst.dz, dst.dφ] 0 := by
  intro dst
  obtain ⟨hdx, hdz, hdφ, _, _⟩ := hasDerivAt_reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra dfa dφa
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hdx
  · exact hdz
  · exact hdφ

private lemma add_smul_e0 (v : Fin 3 → ℝ) (t : ℝ) : v + t • ![1, 0, 0] = v + ![t, 0, 0] := by
  ext i; fin_cases i <;> simp
private lemma add_smul_e1 (v : Fin 3 → ℝ) (t : ℝ) : v + t • ![0, 1, 0] = v + ![0, t, 0] := by
  ext i; fin_cases i <;> simp
private lemma add_smul_e2 (v : Fin 3 → ℝ) (t : ℝ) : v + t • ![0, 0, 1] = v + ![0, 0, t] := by
  ext i; fin_cases i <;> simp

/-- Seeding `(dfa, dφa) = ((1, 0, 0)^T, 0)` yields the exact partial derivatives `∂g / ∂X_ab`
(first column of `G`) and `∂M_{pN} / ∂X_ab`. -/
theorem hasDerivAt_reissnerDiscreteShootingMap_Xab (N : ℕ) (C_seg : Fin N → SectionCompliance)
    (dξ : ℝ) (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) :
    let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra ![1, 0, 0] 0
    HasDerivAt (fun t ↦ reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh (fa + ![t, 0, 0]) ra)
        ![dst.dx, dst.dz, dst.dφ] 0 ∧
      HasDerivAt (fun t ↦ (reissnerFDLoop N C_seg dξ Pxh Pzh mh (fa + ![t, 0, 0]) ra).Mp)
        dst.dMp 0 := by
  intro dst
  have hra0 : ∀ t : ℝ, ra + t • ![(0 : ℝ), 0, 0] = ra := fun t ↦ by ext i; fin_cases i <;> simp
  have hdir := hasDerivAt_reissnerDiscreteShootingMap_dir N C_seg dξ Pxh Pzh mh fa ra ![1, 0, 0] 0
  obtain ⟨_, _, _, hdMp, _⟩ := hasDerivAt_reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra ![1, 0, 0] 0
  simp only [add_smul_e0, hra0] at hdir hdMp; exact ⟨hdir, hdMp⟩

/-- Seeding `(dfa, dφa) = ((0, 1, 0)^T, 0)` yields the exact partial derivatives `∂g / ∂Z_ab`
(second column of `G`) and `∂M_{pN} / ∂Z_ab`. -/
theorem hasDerivAt_reissnerDiscreteShootingMap_Zab (N : ℕ) (C_seg : Fin N → SectionCompliance)
    (dξ : ℝ) (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) :
    let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra ![0, 1, 0] 0
    HasDerivAt (fun t ↦ reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh (fa + ![0, t, 0]) ra)
        ![dst.dx, dst.dz, dst.dφ] 0 ∧
      HasDerivAt (fun t ↦ (reissnerFDLoop N C_seg dξ Pxh Pzh mh (fa + ![0, t, 0]) ra).Mp)
        dst.dMp 0 := by
  intro dst
  have hra0 : ∀ t : ℝ, ra + t • ![(0 : ℝ), 0, 0] = ra := fun t ↦ by ext i; fin_cases i <;> simp
  have hdir := hasDerivAt_reissnerDiscreteShootingMap_dir N C_seg dξ Pxh Pzh mh fa ra ![0, 1, 0] 0
  obtain ⟨_, _, _, hdMp, _⟩ := hasDerivAt_reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra ![0, 1, 0] 0
  simp only [add_smul_e1, hra0] at hdir hdMp; exact ⟨hdir, hdMp⟩

/-- Seeding `(dfa, dφa) = ((0, 0, 1)^T, 0)` yields the exact partial derivatives `∂g / ∂M_ab`
(third column of `G`) and `∂M_{pN} / ∂M_ab`. -/
theorem hasDerivAt_reissnerDiscreteShootingMap_Mab (N : ℕ) (C_seg : Fin N → SectionCompliance)
    (dξ : ℝ) (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) :
    let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra ![0, 0, 1] 0
    HasDerivAt (fun t ↦ reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh (fa + ![0, 0, t]) ra)
        ![dst.dx, dst.dz, dst.dφ] 0 ∧
      HasDerivAt (fun t ↦ (reissnerFDLoop N C_seg dξ Pxh Pzh mh (fa + ![0, 0, t]) ra).Mp)
        dst.dMp 0 := by
  intro dst
  have hra0 : ∀ t : ℝ, ra + t • ![(0 : ℝ), 0, 0] = ra := fun t ↦ by ext i; fin_cases i <;> simp
  have hdir := hasDerivAt_reissnerDiscreteShootingMap_dir N C_seg dξ Pxh Pzh mh fa ra ![0, 0, 1] 0
  obtain ⟨_, _, _, hdMp, _⟩ := hasDerivAt_reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra ![0, 0, 1] 0
  simp only [add_smul_e2, hra0] at hdir hdMp; exact ⟨hdir, hdMp⟩

/-- Seeding `(dfa, dφa) = (0, 1)` yields the exact partial derivatives `∂g / ∂φ_a`
(third column of `G_r`) and `∂M_{pN} / ∂φ_a`. -/
theorem hasDerivAt_reissnerDiscreteShootingMap_φa (N : ℕ) (C_seg : Fin N → SectionCompliance)
    (dξ : ℝ) (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) :
    let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra 0 1
    HasDerivAt (fun t ↦ reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh fa (ra + ![0, 0, t]))
        ![dst.dx, dst.dz, dst.dφ] 0 ∧
      HasDerivAt (fun t ↦ (reissnerFDLoop N C_seg dξ Pxh Pzh mh fa (ra + ![0, 0, t])).Mp)
        dst.dMp 0 := by
  intro dst
  have hfa0 : ∀ t : ℝ, fa + t • (0 : Fin 3 → ℝ) = fa := fun t ↦ by simp
  have hdir := hasDerivAt_reissnerDiscreteShootingMap_dir N C_seg dξ Pxh Pzh mh fa ra 0 1
  obtain ⟨_, _, _, hdMp, _⟩ := hasDerivAt_reissnerFDLoop N C_seg dξ Pxh Pzh mh fa ra 0 1
  simp only [hfa0, add_smul_e2] at hdir hdMp; exact ⟨hdir, hdMp⟩

/-- Discrete `3 × 3` force Jacobi matrix `G(f_a, r_a) = ∂g / ∂f_a` assembled from the three unit
force seeds of `reissnerFDTangentLoop`. -/
def reissnerDiscreteForceJac (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    let seed : Fin 3 → ℝ := match j with
      | ⟨0, _⟩ => ![1, 0, 0] | ⟨1, _⟩ => ![0, 1, 0] | ⟨2, _⟩ => ![0, 0, 1]
    let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra seed 0
    ![dst.dx, dst.dz, dst.dφ] i

theorem reissnerDiscreteForceJac_def (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) :
    reissnerDiscreteForceJac N C_seg dξ Pxh Pzh mh fa ra = Matrix.of fun i j ↦
      let seed : Fin 3 → ℝ := match j with
        | ⟨0, _⟩ => ![1, 0, 0] | ⟨1, _⟩ => ![0, 1, 0] | ⟨2, _⟩ => ![0, 0, 1]
      let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra seed 0
      ![dst.dx, dst.dz, dst.dφ] i := by rfl

/-- Discrete `3 × 3` coordinate Jacobi matrix `G_r(f_a, r_a) = ∂g / ∂r_a` combining the two
translation unit columns with the `(0, 1)` seed of `reissnerFDTangentLoop`. -/
def reissnerDiscreteCoordJac (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra 0 1
  Matrix.of fun i j ↦ match j with
    | ⟨0, _⟩ => (![1, 0, 0] : Fin 3 → ℝ) i | ⟨1, _⟩ => (![0, 1, 0] : Fin 3 → ℝ) i
    | ⟨2, _⟩ => (![dst.dx, dst.dz, dst.dφ] : Fin 3 → ℝ) i

theorem reissnerDiscreteCoordJac_def (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) :
    reissnerDiscreteCoordJac N C_seg dξ Pxh Pzh mh fa ra =
      let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra 0 1
      Matrix.of fun i j ↦ match j with
        | ⟨0, _⟩ => (![1, 0, 0] : Fin 3 → ℝ) i | ⟨1, _⟩ => (![0, 1, 0] : Fin 3 → ℝ) i
        | ⟨2, _⟩ => (![dst.dx, dst.dz, dst.dφ] : Fin 3 → ℝ) i := by rfl

private lemma hasFDerivAt_reissnerFDLoop_aux (N : ℕ) (C_seg : Fin N → SectionCompliance) (dξ : ℝ)
    (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) :
    ∃ Fx Fz Fφ FMp FM : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ,
      HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh p.1 p.2).x) Fx (fa, ra) ∧
      HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh p.1 p.2).z) Fz (fa, ra) ∧
      HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh p.1 p.2).φ) Fφ (fa, ra) ∧
      HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh p.1 p.2).Mp) FMp (fa, ra) ∧
      HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (reissnerFDLoop N C_seg dξ Pxh Pzh mh p.1 p.2).M) FM (fa, ra) := by
  let f : Fin 3 → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  let r : Fin 3 → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
  induction N with
  | zero =>
    exact ⟨r 0, r 1, r 2, 0, -f 2, (r 0).hasFDerivAt, (r 1).hasFDerivAt, (r 2).hasFDerivAt,
      hasFDerivAt_const (0 : ℝ) (fa, ra), (-f 2).hasFDerivAt⟩
  | succ n ih =>
    obtain ⟨_, _, _, _, _, hx, hz, hφ, hMp, hM⟩ :=
      ih (C_seg ∘ Fin.castSucc) (Pxh ∘ Fin.castSucc) (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc)
    let st : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ReissnerFDStepState := fun p ↦
      reissnerFDLoop n (C_seg ∘ Fin.castSucc) dξ (Pxh ∘ Fin.castSucc)
        (Pzh ∘ Fin.castSucc) (mh ∘ Fin.castSucc) p.1 p.2
    let C := C_seg (Fin.last n); let px := Pxh (Fin.last n)
    let pz := Pzh (Fin.last n); let m0 := mh (Fin.last n)
    have hφh : HasFDerivAt (fun p ↦ reissnerFDMidPhi C dξ (st p)) _ (fa, ra) :=
      hφ.fun_add ((hM.const_mul C.bending).mul_const (dξ / 2))
    have hcos := hφh.cos; have hsin := hφh.sin
    have hNh : HasFDerivAt (fun p ↦ reissnerFDMidNormal C dξ px pz p.1 (st p)) _ (fa, ra) :=
      ((((((f 0).hasFDerivAt.add_const px).fun_neg).fun_mul hcos).fun_add
        (((f 1).hasFDerivAt.add_const pz).fun_mul hsin))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          dsimp [f]; rw [reissnerFDMidNormal_def, reissnerIntNormal_def])
    have hQh : HasFDerivAt (fun p ↦ reissnerFDMidShear C dξ px pz p.1 (st p)) _ (fa, ra) :=
      ((((((f 0).hasFDerivAt.add_const px).fun_neg).fun_mul hsin).fun_sub
        (((f 1).hasFDerivAt.add_const pz).fun_mul hcos))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          dsimp [f]; rw [reissnerFDMidShear_def, reissnerIntShear_def])
    have hεh : HasFDerivAt (fun p ↦ reissnerFDMidAxialStrain C dξ px pz p.1 (st p)) _ (fa, ra) :=
      hNh.const_mul C.axial
    have hγh : HasFDerivAt (fun p ↦ reissnerFDMidShearStrain C dξ px pz p.1 (st p)) _ (fa, ra) :=
      hQh.const_mul C.shear
    have hΔx : HasFDerivAt (fun p ↦ reissnerFDDeltaX C dξ px pz p.1 (st p)) _ (fa, ra) :=
      (((((hεh.const_add 1).fun_mul hcos).fun_add (hγh.fun_mul hsin))).mul_const dξ
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [reissnerFDDeltaX_def, reissnerVelX_def])
    have hΔz : HasFDerivAt (fun p ↦ reissnerFDDeltaZ C dξ px pz p.1 (st p)) _ (fa, ra) :=
      ((((hγh.fun_mul hcos).fun_sub ((hεh.const_add 1).fun_mul hsin))).mul_const dξ
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [reissnerFDDeltaZ_def, reissnerVelZ_def])
    have hxi := hx.fun_add hΔx; have hzi := hz.fun_add hΔz
    have hMpi := ((hMp.sub_const (m0 * dξ)).fun_add (hΔz.const_mul px)).fun_sub (hΔx.const_mul pz)
    have hMi : HasFDerivAt
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          (reissnerFDLoop (n + 1) C_seg dξ Pxh Pzh mh p.1 p.2).M) _ (fa, ra) :=
      ((((((f 2).hasFDerivAt.fun_neg).fun_add
        ((f 0).hasFDerivAt.fun_mul (hzi.fun_sub (r 1).hasFDerivAt))).fun_sub
        ((f 1).hasFDerivAt.fun_mul (hxi.fun_sub (r 0).hasFDerivAt))).fun_add hMpi)
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          dsimp [st, C, px, pz, m0, f, r]
          rw [reissnerFDLoop_succ, reissnerFDStep_def]; dsimp only
          rw [intBendingMoment_def])
    have hφi := hφh.fun_add ((hMi.const_mul C.bending).mul_const (dξ / 2))
    exact ⟨_, _, _, _, _, hxi, hzi, hφi, hMpi, hMi⟩

/-- Joint Fréchet differentiability of `reissnerDiscreteShootingMap` at any `(fa, ra)`, with
exact force Jacobian `reissnerDiscreteForceJac` and coordinate Jacobian
`reissnerDiscreteCoordJac`. -/
theorem hasFDerivAt_reissnerDiscreteShootingMap (N : ℕ) (C_seg : Fin N → SectionCompliance)
    (dξ : ℝ) (Pxh Pzh mh : Fin N → ℝ) (fa ra : Fin 3 → ℝ) :
    HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh p.1 p.2)
      ((LinearMap.toContinuousLinearMap
          (Matrix.mulVecLin (reissnerDiscreteForceJac N C_seg dξ Pxh Pzh mh fa ra))).coprod
        (LinearMap.toContinuousLinearMap
          (Matrix.mulVecLin (reissnerDiscreteCoordJac N C_seg dξ Pxh Pzh mh fa ra))))
      (fa, ra) := by
  obtain ⟨Fx, Fz, Fφ, _, _, hx, hz, hφ, _, _⟩ :=
    hasFDerivAt_reissnerFDLoop_aux N C_seg dξ Pxh Pzh mh fa ra
  let F : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![Fx, Fz, Fφ]
  have hF : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh p.1 p.2) F (fa, ra) := by
    rw [hasFDerivAt_pi']; intro i; fin_cases i
    · exact hx
    · exact hz
    · exact hφ
  have hray : ∀ v d : Fin 3 → ℝ, HasDerivAt (fun t : ℝ ↦ v + t • d) d 0 := fun v d ↦ by
    rw [hasDerivAt_pi]; intro i
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (d i)).const_add (v i)).congr_deriv (by ring)
  have heval : ∀ dfa dra, HasDerivAt (fun t : ℝ ↦
      reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh (fa + t • dfa) (ra + t • dra))
      (F (dfa, dra)) 0 := fun dfa dra ↦
    HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hF ((hray fa dfa).prodMk (hray ra dra))
      (by simp)
  have htrans := (isTranslationCovariant_iff _).mp
    (isTranslationCovariant_reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh)
  have hr0 : F (0, ![1, 0, 0]) = ![1, 0, 0] := by
    have h1 := heval 0 ![1, 0, 0]
    simp only [smul_zero, add_zero, add_smul_e0, htrans] at h1
    simp only [← add_smul_e0] at h1; exact h1.unique (hray _ ![1, 0, 0])
  have hr1 : F (0, ![0, 1, 0]) = ![0, 1, 0] := by
    have h1 := heval 0 ![0, 1, 0]
    simp only [smul_zero, add_zero, add_smul_e1, htrans] at h1
    simp only [← add_smul_e1] at h1; exact h1.unique (hray _ ![0, 1, 0])
  have hzero3 : ![(0 : ℝ), 0, 0] = (0 : Fin 3 → ℝ) := by ext i; fin_cases i <;> rfl
  have hf : ∀ dfa : Fin 3 → ℝ, F (dfa, 0) =
      let dst := reissnerFDTangentLoop N C_seg dξ Pxh Pzh mh fa ra dfa 0
      ![dst.dx, dst.dz, dst.dφ] := fun dfa ↦ by
    have hdir : HasDerivAt (fun t : ℝ ↦ reissnerDiscreteShootingMap N C_seg dξ Pxh Pzh mh
        (fa + t • dfa) (ra + t • ![(0 : ℝ), 0, 0])) _ 0 :=
      hasDerivAt_reissnerDiscreteShootingMap_dir N C_seg dξ Pxh Pzh mh fa ra dfa 0
    rw [hzero3] at hdir; exact (heval dfa 0).unique hdir
  have hr2 := (heval 0 ![0, 0, 1]).unique
    (hasDerivAt_reissnerDiscreteShootingMap_dir N C_seg dξ Pxh Pzh mh fa ra 0 1)
  refine hF.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  have hpair : (u, v) =
      u 0 • ((![1, 0, 0], 0) : (Fin 3 → ℝ) × (Fin 3 → ℝ)) +
      u 1 • ((![0, 1, 0], 0) : (Fin 3 → ℝ) × (Fin 3 → ℝ)) +
      u 2 • ((![0, 0, 1], 0) : (Fin 3 → ℝ) × (Fin 3 → ℝ)) +
      v 0 • ((0, ![1, 0, 0]) : (Fin 3 → ℝ) × (Fin 3 → ℝ)) +
      v 1 • ((0, ![0, 1, 0]) : (Fin 3 → ℝ) × (Fin 3 → ℝ)) +
      v 2 • ((0, ![0, 0, 1]) : (Fin 3 → ℝ) × (Fin 3 → ℝ)) := by
    ext i <;> fin_cases i <;> simp
  nth_rw 1 [hpair]; simp only [map_add, map_smul, hf, hr0, hr1, hr2]
  ext i; fin_cases i <;>
    simp [reissnerDiscreteForceJac_def, reissnerDiscreteCoordJac_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-! ### Rigid-offset shortcut, `K`-subsegment invariance, and Erratum 1B -/

/-- Closed-form single-step evaluation of `reissnerFDStep` with `rigidCompliance = (0, 0, 0)`:
`(x_i, z_i, φ_i) = (x_{i-1} + Δξ_R cos φ_{i-1}, z_{i-1} - Δξ_R sin φ_{i-1}, φ_{i-1})` and
`M_{pi} = M_{p, i-1} - (m + P_x sin φ_{i-1} + P_z cos φ_{i-1}) Δξ_R`. -/
theorem reissnerFDStep_rigidCompliance (dξR Pxh Pzh mh : ℝ) (fa ra : Fin 3 → ℝ)
    (st : ReissnerFDStepState) :
    reissnerFDStep rigidCompliance dξR Pxh Pzh mh fa ra st =
      ⟨st.x + dξR * Real.cos st.φ, st.z - dξR * Real.sin st.φ, st.φ,
        st.Mp - (mh + Pxh * Real.sin st.φ + Pzh * Real.cos st.φ) * dξR,
        intBendingMoment (fa 0) (fa 1) (fa 2) (ra 0) (ra 1) (st.x + dξR * Real.cos st.φ)
          (st.z - dξR * Real.sin st.φ)
          (st.Mp - (mh + Pxh * Real.sin st.φ + Pzh * Real.cos st.φ) * dξR)⟩ := by
  ext <;> simp only [reissnerFDStep_def, reissnerFDMidPhi_def, reissnerFDDeltaX_def,
    reissnerFDDeltaZ_def, reissnerFDMidAxialStrain_def, reissnerFDMidShearStrain_def,
    rigidCompliance_axial, rigidCompliance_shear, rigidCompliance_bending, reissnerVelX_def,
    reissnerVelZ_def, intBendingMoment_def, zero_mul, add_zero] <;> ring

/-- Subdividing a rigid segment of length `Δξ_R` into `K` subsegments (`1 ≤ K`) of length
`Δξ_R / K` with `rigidCompliance` produces the exact same `(x, z, φ)` as a single rigid step of
length `Δξ_R` for arbitrary varying subsegment loads. -/
theorem reissnerFDLoop_rigidCompliance_subdiv_coords {K : ℕ} (hK : 1 ≤ K) (dξR : ℝ)
    (Pxh Pzh mh : Fin K → ℝ) (fa ra : Fin 3 → ℝ) :
    let sub := reissnerFDLoop K (fun _ ↦ rigidCompliance) (dξR / K) Pxh Pzh mh fa ra
    let one := reissnerFDStep rigidCompliance dξR 0 0 0 fa ra (reissnerFDInit fa ra)
    sub.x = one.x ∧ sub.z = one.z ∧ sub.φ = one.φ := by
  intro sub one
  have haux : ∀ (n : ℕ) (h : ℝ) (px pz m : Fin n → ℝ),
      (reissnerFDLoop n (fun _ ↦ rigidCompliance) h px pz m fa ra).x =
          ra 0 + (n : ℝ) * h * Real.cos (ra 2) ∧
        (reissnerFDLoop n (fun _ ↦ rigidCompliance) h px pz m fa ra).z =
          ra 1 - (n : ℝ) * h * Real.sin (ra 2) ∧
        (reissnerFDLoop n (fun _ ↦ rigidCompliance) h px pz m fa ra).φ = ra 2 := by
    intro n; induction n with
    | zero => intro h px pz m; simp [reissnerFDInit_def]
    | succ k ih =>
      intro h px pz m
      obtain ⟨hx, hz, hφ⟩ := ih h (px ∘ Fin.castSucc) (pz ∘ Fin.castSucc) (m ∘ Fin.castSucc)
      have hc : ((fun _ : Fin (k + 1) ↦ rigidCompliance) ∘ Fin.castSucc) =
          fun _ : Fin k ↦ rigidCompliance := rfl
      simp only [reissnerFDLoop_succ, hc, reissnerFDStep_rigidCompliance, hx, hz, hφ,
        Nat.cast_add, Nat.cast_one]
      exact ⟨by ring, by ring, trivial⟩
  obtain ⟨hx, hz, hφ⟩ := haux K (dξR / K) Pxh Pzh mh
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [sub, one, hx, hz, hφ, mul_div_cancel₀ dξR hK0, reissnerFDStep_rigidCompliance,
    reissnerFDInit_def, and_self]

/-- Iterating `K` subsegments (`1 ≤ K`) of length `Δξ_R / K` with `rigidCompliance` and uniform
segment loads reproduces the full state of a single rigid step of length `Δξ_R`. -/
theorem reissnerFDLoop_rigidCompliance_subdiv {K : ℕ} (hK : 1 ≤ K) (dξR Pxh Pzh mh : ℝ)
    (fa ra : Fin 3 → ℝ) (st : ReissnerFDStepState) :
    Nat.iterate (reissnerFDStep rigidCompliance (dξR / K) Pxh Pzh mh fa ra) K st =
      reissnerFDStep rigidCompliance dξR Pxh Pzh mh fa ra st := by
  have hiter : ∀ (j : ℕ) (h : ℝ),
      Nat.iterate (reissnerFDStep rigidCompliance h Pxh Pzh mh fa ra) j st =
        if j = 0 then st
        else reissnerFDStep rigidCompliance ((j : ℝ) * h) Pxh Pzh mh fa ra st := by
    intro j h; induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · simp only [hj0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        ext <;> simp only [reissnerFDStep_rigidCompliance, intBendingMoment_def,
          Nat.cast_add, Nat.cast_one] <;> ring
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKne : K ≠ 0 := by omega
  simp only [hiter K (dξR / K), hKne, ↓reduceIte, mul_div_cancel₀ dξR hK0]

/-- Formula `M_{p, i-1} - (m + P_x cos φ_{i-1} + P_z sin φ_{i-1}) Δξ_R` printed on line 1732 with
swapped cosine and sine factors. -/
def printedLine1732RigidMp (MpPrev mh Pxh Pzh φPrev dξR : ℝ) : ℝ :=
  MpPrev - (mh + Pxh * Real.cos φPrev + Pzh * Real.sin φPrev) * dξR
theorem printedLine1732RigidMp_def (MpPrev mh Pxh Pzh φPrev dξR : ℝ) :
    printedLine1732RigidMp MpPrev mh Pxh Pzh φPrev dξR =
      MpPrev - (mh + Pxh * Real.cos φPrev + Pzh * Real.sin φPrev) * dξR := by rfl

/-- Counterexample on a horizontal rigid segment (`φ_{i-1} = 0`, `Δξ_R = 1`) under `P_x = 0`,
`P_z = 1`, and `m = 0`: `reissnerFDStep rigidCompliance` gives `M_{p1} = -1`, whereas
`printedLine1732RigidMp` gives `0 ≠ -1`. -/
theorem printedLine1732RigidMp_ne_rigidCompliance_horizontal (fa ra : Fin 3 → ℝ)
    (xa za M0 : ℝ) :
    let st : ReissnerFDStepState := ⟨xa, za, 0, 0, M0⟩
    let st₁ := reissnerFDStep rigidCompliance 1 0 1 0 fa ra st
    st₁.Mp = -1 ∧ printedLine1732RigidMp 0 0 0 1 0 1 = 0 ∧
      printedLine1732RigidMp 0 0 0 1 0 1 ≠ st₁.Mp := by
  intro st st₁
  have hMp : st₁.Mp = -1 := by simp [st₁, st, reissnerFDStep_rigidCompliance]
  have hpr : printedLine1732RigidMp 0 0 0 1 0 1 = 0 := by simp [printedLine1732RigidMp_def]
  exact ⟨hMp, hpr, by rw [hpr, hMp]; norm_num⟩

/-! ### Second-order local truncation error bounds for staggered differences -/

private lemma taylor_lagrange_interior {f : ℝ → ℝ} {lo hi : ℝ} (n : ℕ) (x₀ x : ℝ)
    (hf : ContDiffOn ℝ ((n : ℕ) + 1) f (Icc lo hi))
    (hlo : lo < x₀) (hhi : x₀ < hi) (hx : x₀ ≠ x) (hsub : uIcc x₀ x ⊆ Icc lo hi) :
    (∀ k : ℕ, k ≤ n → iteratedDerivWithin k f (uIcc x₀ x) x₀ = iteratedDeriv k f x₀) ∧
      ∃ ξ ∈ Icc lo hi, f x - taylorWithinEval f n (uIcc x₀ x) x₀ x =
        iteratedDeriv (n + 1) f ξ * (x - x₀) ^ (n + 1) / (n + 1).factorial := by
  have hca : ContDiffAt ℝ ((n : ℕ) + 1) f x₀ := hf.contDiffAt (Icc_mem_nhds hlo hhi)
  have hud : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hx
  have hx₀ : x₀ ∈ uIcc x₀ x := left_mem_uIcc
  refine ⟨fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv hud
    (hca.of_le (by exact_mod_cast Nat.le_succ_of_le hk)) hx₀, ?_⟩
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx (hf.mono hsub)
  refine ⟨ξ, hsub ?_, hrem⟩
  rcases hx.lt_or_gt with hlt | hgt
  · rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self (by rwa [uIoo_of_lt hlt] at hξ)
  · rw [uIcc_comm, uIcc_of_le hgt.le]
    exact Ioo_subset_Icc_self (by rwa [uIoo_comm, uIoo_of_lt hgt] at hξ)

/-- **Second-Order Central Midpoint Difference Truncation Bound**: for `0 < h` and any
`u ∈ C^3([a - h, a + h])` with `‖u'''(ξ)‖ ≤ M₃` on `[a - h, a + h]`, the staggered central
difference `(u(a + h / 2) - u(a - h / 2)) / h` approximates `u'(a)` within `M₃ h^2 / 24`. -/
theorem centralMidpointDiff_truncation_bound {u : ℝ → ℝ} {a h M₃ : ℝ} (hh : 0 < h)
    (hu : ContDiffOn ℝ 3 u (Icc (a - h) (a + h)))
    (hM₃ : ∀ ξ ∈ Icc (a - h) (a + h), ‖iteratedDeriv 3 u ξ‖ ≤ M₃) :
    ‖(u (a + h / 2) - u (a - h / 2)) / h - deriv u a‖ ≤ M₃ * h ^ 2 / 24 := by
  have hu' : ContDiffOn ℝ ((2 : ℕ) + 1) u (Icc (a - h) (a + h)) := mod_cast hu
  have hd1 : iteratedDeriv 1 u a = deriv u a := by rw [iteratedDeriv_eq_iterate]; rfl
  obtain ⟨hdPos, ξ₁, hξ₁, hrem₁⟩ := taylor_lagrange_interior 2 a (a + h / 2) hu' (by linarith)
    (by linarith) (by linarith)
    (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨hdNeg, ξ₂, hξ₂, hrem₂⟩ := taylor_lagrange_interior 2 a (a - h / 2) hu' (by linarith)
    (by linarith) (by linarith)
    (by rw [uIcc_comm, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (by linarith) (by linarith))
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, hdPos 1 (by decide),
    hdPos 2 (by decide), hdNeg 1 (by decide), hdNeg 2 (by decide), hd1, Nat.factorial,
    smul_eq_mul] at hrem₁ hrem₂
  have hdiff : (u (a + h / 2) - u (a - h / 2)) / h - deriv u a =
      (iteratedDeriv 3 u ξ₁ + iteratedDeriv 3 u ξ₂) * (h ^ 2 / 48) := by
    rw [sub_eq_iff_eq_add, div_eq_iff hh.ne']; push_cast at hrem₁ hrem₂
    norm_num at hrem₁ hrem₂; linear_combination hrem₁ - hrem₂
  have hnn : ‖h ^ 2 / 48‖ = h ^ 2 / 48 := Real.norm_of_nonneg (by positivity)
  rw [hdiff, norm_mul, hnn]
  calc ‖iteratedDeriv 3 u ξ₁ + iteratedDeriv 3 u ξ₂‖ * (h ^ 2 / 48)
      ≤ (‖iteratedDeriv 3 u ξ₁‖ + ‖iteratedDeriv 3 u ξ₂‖) * (h ^ 2 / 48) := by
        gcongr; exact norm_add_le _ _
    _ ≤ (M₃ + M₃) * (h ^ 2 / 48) := by gcongr; exacts [hM₃ ξ₁ hξ₁, hM₃ ξ₂ hξ₂]
    _ = M₃ * h ^ 2 / 24 := by ring

/-- **Second-Order Midpoint Average Truncation Bound**: for `0 < h` and any `v ∈ C^2([a, a + h])`
with `‖v''(ξ)‖ ≤ M₂` on `[a, a + h]`, the half-step midpoint average `(v(a) + v(a + h)) / 2`
approximates `v(a + h / 2)` within `M₂ h^2 / 8`. -/
theorem midpointAverage_truncation_bound {v : ℝ → ℝ} {a h M₂ : ℝ} (hh : 0 < h)
    (hv : ContDiffOn ℝ 2 v (Icc a (a + h)))
    (hM₂ : ∀ ξ ∈ Icc a (a + h), ‖iteratedDeriv 2 v ξ‖ ≤ M₂) :
    ‖(v a + v (a + h)) / 2 - v (a + h / 2)‖ ≤ M₂ * h ^ 2 / 8 := by
  have hv' : ContDiffOn ℝ ((1 : ℕ) + 1) v (Icc a (a + h)) := mod_cast hv
  have hd1 : iteratedDeriv 1 v (a + h / 2) = deriv v (a + h / 2) := by
    rw [iteratedDeriv_eq_iterate]; rfl
  obtain ⟨hdPos, ξ₁, hξ₁, hrem₁⟩ := taylor_lagrange_interior 1 (a + h / 2) (a + h) hv'
    (by linarith) (by linarith) (by linarith)
    (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)
  obtain ⟨hdNeg, ξ₂, hξ₂, hrem₂⟩ := taylor_lagrange_interior 1 (a + h / 2) a hv'
    (by linarith) (by linarith) (by linarith)
    (by rw [uIcc_comm, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith))
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, hdPos 1 le_rfl, hdNeg 1 le_rfl, hd1,
    Nat.factorial, smul_eq_mul] at hrem₁ hrem₂
  have havg : (v a + v (a + h)) / 2 - v (a + h / 2) =
      (iteratedDeriv 2 v ξ₁ + iteratedDeriv 2 v ξ₂) * (h ^ 2 / 16) := by
    push_cast at hrem₁ hrem₂; norm_num at hrem₁ hrem₂; linear_combination (hrem₁ + hrem₂) / 2
  have hnn : ‖h ^ 2 / 16‖ = h ^ 2 / 16 := Real.norm_of_nonneg (by positivity)
  rw [havg, norm_mul, hnn]
  calc ‖iteratedDeriv 2 v ξ₁ + iteratedDeriv 2 v ξ₂‖ * (h ^ 2 / 16)
      ≤ (‖iteratedDeriv 2 v ξ₁‖ + ‖iteratedDeriv 2 v ξ₂‖) * (h ^ 2 / 16) := by
        gcongr; exact norm_add_le _ _
    _ ≤ (M₂ + M₂) * (h ^ 2 / 16) := by gcongr; exacts [hM₂ ξ₁ hξ₁, hM₂ ξ₂ hξ₂]
    _ = M₂ * h ^ 2 / 8 := by ring

end Papers.arxiv_2410_04915
