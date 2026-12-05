module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v2), https://arxiv.org/abs/2410.04915v2, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04915.Constitutive
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shooting Method, Global End Equilibrium, and Analytical Element Stiffness Matrix

Shooting-method formulation of generalized end-force evaluation, Newton–Raphson linearization,
global right-end force and moment equilibrium, rigid-body translation and `SO(2)` rotation
covariance of the shooting map, and assembly of the `6 × 6` analytical element tangent stiffness
matrix under standard Lean axioms for Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and
Chiara Bonvissuto, *Shear-flexible geometrically exact beam element based on finite differences*
(`arXiv:2410.04915v2`).

## Main declarations

* **End vectors & inclination**: `vec3`, `vec6`, `sectionInclinationFromJoint`,
  `hasDerivAt_sectionInclinationFromJoint`.
* **Shooting & Newton–Raphson**: `shootingResidual`, `newtonShootingCorrection`,
  `newtonShootingStep`, `linearizedShooting_eq_iff`, `existsUnique_linearizedShooting`,
  `newtonShootingStep_eq_self_iff`, `newtonShootingStep_affine_exact`.
* **Right-end equilibrium**: `rightEndForces`, `rightEndForces_of_reissner_equilibrium`,
  `rightEndForces_of_ziegler_equilibrium`, `printedLine546Xba`,
  `printedLine546Xba_ne_equilibrium_horizontal_beam`.
* **Covariance & `6 × 6` stiffness matrix**: `stiffnessUpperLeft`, `stiffnessUpperRight`,
  `IsTranslationCovariant`, `rotateEndForces`, `rotateCoordsAbout`, `IsRotationCovariant`,
  `rotation_covariance_tangent_identity`, `stiffnessUpperLeft_col_two_of_rotationCovariant`,
  `elementStiffnessMatrix`, `elementStiffnessMatrixLoadFree`, `elementStiffnessMatrix_mulVec_eq`,
  `shearBeamModelShootingMap`, `hasFDerivAt_shearBeamModelShootingMap_zero`,
  `isSymm_shearBeam_undeformed_stiffness`.

## Source correspondence

* Section 3.1.1 (`\label{f:defbeam}`, `\label{ee140}`–`\label{ee144}`, lines
  440–555): generalized end vectors, inclination offset, shooting iteration, and global balance.
* Section 3.1.2 (`\label{sec:3.1.2}`, `\label{ee140x}`–`\label{ee151}`, lines 557–717): tangent
  shooting blocks, rigid-body translation and `SO(2)` rotation covariance, and `6 × 6` stiffness.

## Formalization Notes

* **Section 3.1.1, line 546 (`arXiv:2410.04915v2`)**: In the display above `\label{e109}`, the
  first global equilibrium equation is printed as `X_ba = -X_ab - P_z(L)` with vertical load
  subscript `P_z(L)`, whereas horizontal global equilibrium from `\label{ee26}`,
  `\label{ee36}`–`\label{ee37}` (Reissner) and line 2731, `\label{ee36z}`–`\label{ee37z}`
  (Ziegler) gives `X_ba = -X_ab - P_x(L)` (consistent with lines 678–679). Both `rightEndForces`
  and a compiling counterexample (`printedLine546Xba_ne_equilibrium_horizontal_beam`) on a
  unit-length horizontal beam under `p_x = 1`, `p_z = 0` are formalized below.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open Set

/-! ### Generalized end vectors and joint-inclination offset -/

/-- Three-component real vector `(a, b, c)^T` representing generalized end coordinates or forces. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]
theorem vec3_def (a b c : ℝ) : vec3 a b c = ![a, b, c] := by rfl
@[simp, grind =] theorem vec3_zero_idx (a b c : ℝ) : vec3 a b c 0 = a := by rfl
@[simp, grind =] theorem vec3_one_idx (a b c : ℝ) : vec3 a b c 1 = b := by rfl
@[simp, grind =] theorem vec3_two_idx (a b c : ℝ) : vec3 a b c 2 = c := by rfl
theorem vec3_eta (v : Fin 3 → ℝ) : vec3 (v 0) (v 1) (v 2) = v := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec3_zero : vec3 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Six-component real vector `(u^T, v^T)^T` combining left-end and right-end three-vectors. -/
def vec6 (u v : Fin 3 → ℝ) : Fin 6 → ℝ := fun k ↦ match k with
  | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => u 2
  | ⟨3, _⟩ => v 0 | ⟨4, _⟩ => v 1 | ⟨5, _⟩ => v 2
theorem vec6_def (u v : Fin 3 → ℝ) : vec6 u v = fun k ↦ match k with
  | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => u 2
  | ⟨3, _⟩ => v 0 | ⟨4, _⟩ => v 1 | ⟨5, _⟩ => v 2 := by rfl
@[simp, grind =] theorem vec6_idx_zero (u v : Fin 3 → ℝ) : vec6 u v 0 = u 0 := by rfl
@[simp, grind =] theorem vec6_idx_one (u v : Fin 3 → ℝ) : vec6 u v 1 = u 1 := by rfl
@[simp, grind =] theorem vec6_idx_two (u v : Fin 3 → ℝ) : vec6 u v 2 = u 2 := by rfl
@[simp, grind =] theorem vec6_idx_three (u v : Fin 3 → ℝ) : vec6 u v 3 = v 0 := by rfl
@[simp, grind =] theorem vec6_idx_four (u v : Fin 3 → ℝ) : vec6 u v 4 = v 1 := by rfl
@[simp, grind =] theorem vec6_idx_five (u v : Fin 3 → ℝ) : vec6 u v 5 = v 2 := by rfl
@[simp, grind =] theorem vec6_castAdd (u v : Fin 3 → ℝ) (i : Fin 3) :
    vec6 u v (Fin.castAdd 3 i) = u i := by fin_cases i <;> rfl
@[simp, grind =] theorem vec6_addNat (u v : Fin 3 → ℝ) (i : Fin 3) :
    vec6 u v (i.addNat 3) = v i := by fin_cases i <;> rfl
theorem vec6_natAdd (u v : Fin 3 → ℝ) (i : Fin 3) :
    vec6 u v (Fin.natAdd 3 i) = v i := by fin_cases i <;> rfl
@[simp, grind =] theorem vec6_zero : vec6 0 0 = 0 := by ext k; fin_cases k <;> rfl

/-- End-section inclination `φ = Φ - α_ab` from joint rotation `Φ` and initial beam angle `α_ab`. -/
def sectionInclinationFromJoint (Φ αab : ℝ) : ℝ := Φ - αab
theorem sectionInclinationFromJoint_def (Φ αab : ℝ) :
    sectionInclinationFromJoint Φ αab = Φ - αab := by rfl
@[simp, grind =] theorem sectionInclinationFromJoint_zero_offset (Φ : ℝ) :
    sectionInclinationFromJoint Φ 0 = Φ := by simp [sectionInclinationFromJoint_def]
/-- Unit derivative `∂φ / ∂Φ = 1` of section inclination with respect to joint rotation `Φ`. -/
theorem hasDerivAt_sectionInclinationFromJoint (Φ αab : ℝ) :
    HasDerivAt (fun ψ ↦ sectionInclinationFromJoint ψ αab) 1 Φ := (hasDerivAt_id Φ).sub_const αab
/-- Difference invariance `φ(Φ₂) - φ(Φ₁) = Φ₂ - Φ₁` at fixed initial inclination `α_ab`. -/
@[simp, grind =] theorem sectionInclinationFromJoint_sub_sectionInclinationFromJoint
    (Φ₂ Φ₁ αab : ℝ) :
    sectionInclinationFromJoint Φ₂ αab - sectionInclinationFromJoint Φ₁ αab = Φ₂ - Φ₁ := by
  rw [sectionInclinationFromJoint_def, sectionInclinationFromJoint_def]; ring

/-! ### Shooting equation and Newton–Raphson iteration -/

/-- Shooting residual `r_b - g(f_a, r_a)` at prescribed end coordinates `(ra, rb)`. -/
def shootingResidual (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ra rb fa : Fin 3 → ℝ) : Fin 3 → ℝ := rb - g fa ra
theorem shootingResidual_def (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ra rb fa : Fin 3 → ℝ) : shootingResidual g ra rb fa = rb - g fa ra := by rfl
@[simp, grind =] theorem shootingResidual_apply (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ra rb fa : Fin 3 → ℝ) (i : Fin 3) :
    shootingResidual g ra rb fa i = rb i - g fa ra i := by rfl
@[simp, grind =] theorem shootingResidual_eq_zero_iff
    (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ra rb fa : Fin 3 → ℝ) :
    shootingResidual g ra rb fa = 0 ↔ g fa ra = rb := by
  rw [shootingResidual_def, sub_eq_zero, eq_comm]

/-- Newton–Raphson iterative force correction `Δf_a = G⁻¹ res`. -/
def newtonShootingCorrection (G : Matrix (Fin 3) (Fin 3) ℝ) (res : Fin 3 → ℝ) : Fin 3 → ℝ :=
  G⁻¹.mulVec res
theorem newtonShootingCorrection_def (G : Matrix (Fin 3) (Fin 3) ℝ) (res : Fin 3 → ℝ) :
    newtonShootingCorrection G res = G⁻¹.mulVec res := by rfl
@[simp, grind =] theorem newtonShootingCorrection_zero (G : Matrix (Fin 3) (Fin 3) ℝ) :
    newtonShootingCorrection G 0 = 0 := by simp [newtonShootingCorrection_def]

/-- Single Newton–Raphson shooting update `f_a + G⁻¹ (r_b - g(f_a, r_a))`. -/
def newtonShootingStep (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (G : Matrix (Fin 3) (Fin 3) ℝ) (ra rb fa : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fa + newtonShootingCorrection G (shootingResidual g ra rb fa)
theorem newtonShootingStep_def (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (G : Matrix (Fin 3) (Fin 3) ℝ) (ra rb fa : Fin 3 → ℝ) :
    newtonShootingStep g G ra rb fa =
      fa + newtonShootingCorrection G (shootingResidual g ra rb fa) := by rfl

private lemma mulVec_inv_mulVec {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsUnit G.det)
    (v : Fin 3 → ℝ) : G.mulVec (G⁻¹.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG, Matrix.one_mulVec]
private lemma inv_mulVec_mulVec {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsUnit G.det)
    (v : Fin 3 → ℝ) : G⁻¹.mulVec (G.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]

/-- Equivalence `g(f_a, r_a) + G Δf_a = r_b ↔ Δf_a = G⁻¹ (r_b - g(f_a, r_a))` when
`IsUnit G.det`. -/
theorem linearizedShooting_eq_iff {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsUnit G.det)
    (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ra rb fa Δfa : Fin 3 → ℝ) :
    g fa ra + G.mulVec Δfa = rb ↔
      Δfa = newtonShootingCorrection G (shootingResidual g ra rb fa) := by
  rw [newtonShootingCorrection_def, shootingResidual_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← eq_sub_of_add_eq' h, inv_mulVec_mulVec hG]
  · rw [h, mulVec_inv_mulVec hG, add_sub_cancel]

/-- Unique solvability of the linearized shooting equation when `IsUnit G.det`. -/
theorem existsUnique_linearizedShooting {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsUnit G.det)
    (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ra rb fa : Fin 3 → ℝ) :
    ∃! Δfa : Fin 3 → ℝ, g fa ra + G.mulVec Δfa = rb :=
  ⟨newtonShootingCorrection G (shootingResidual g ra rb fa),
    (linearizedShooting_eq_iff hG g ra rb fa _).mpr rfl,
    fun y hy ↦ (linearizedShooting_eq_iff hG g ra rb fa y).mp hy⟩

/-- Fixed-point characterization `newtonShootingStep g G ra rb fa = fa ↔ g fa ra = rb` when
`IsUnit G.det`. -/
theorem newtonShootingStep_eq_self_iff {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsUnit G.det)
    (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ra rb fa : Fin 3 → ℝ) :
    newtonShootingStep g G ra rb fa = fa ↔ g fa ra = rb := by
  rw [newtonShootingStep_def, add_eq_left, newtonShootingCorrection_def]
  refine ⟨fun h ↦ (shootingResidual_eq_zero_iff g ra rb fa).mp ?_, fun h ↦ ?_⟩
  · rw [← mulVec_inv_mulVec hG (shootingResidual g ra rb fa), h, Matrix.mulVec_zero]
  · rw [(shootingResidual_eq_zero_iff g ra rb fa).mpr h, Matrix.mulVec_zero]

/-- For an affine shooting map `g(f_a, r_a) = g_0(r_a) + G f_a` with `IsUnit G.det`, one
Newton–Raphson step from any initial guess `fa0` reaches the exact root `g fa1 ra = rb`. -/
theorem newtonShootingStep_affine_exact {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsUnit G.det)
    {g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {g0 : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hg : ∀ fa ra, g fa ra = g0 ra + G.mulVec fa) (ra rb fa0 : Fin 3 → ℝ) :
    g (newtonShootingStep g G ra rb fa0) ra = rb := by
  rw [hg, newtonShootingStep_def, Matrix.mulVec_add, newtonShootingCorrection_def,
    mulVec_inv_mulVec hG, shootingResidual_def, hg, ← add_assoc, add_sub_cancel]

/-! ### Global right-end force/moment balance and Erratum 1A -/

/-- Generalized right-end force vector `(X_ba, Z_ba, M_ba)^T` from whole-beam static equilibrium. -/
def rightEndForces (PxL PzL MpL : ℝ) (fa ra rb : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-fa 0 - PxL, -fa 1 - PzL, -fa 2 + fa 0 * (rb 1 - ra 1) - fa 1 * (rb 0 - ra 0) + MpL]
theorem rightEndForces_def (PxL PzL MpL : ℝ) (fa ra rb : Fin 3 → ℝ) :
    rightEndForces PxL PzL MpL fa ra rb =
      ![-fa 0 - PxL, -fa 1 - PzL,
        -fa 2 + fa 0 * (rb 1 - ra 1) - fa 1 * (rb 0 - ra 0) + MpL] := by rfl
@[simp, grind =] theorem rightEndForces_zero_idx (PxL PzL MpL : ℝ) (fa ra rb : Fin 3 → ℝ) :
    rightEndForces PxL PzL MpL fa ra rb 0 = -fa 0 - PxL := by rfl
@[simp, grind =] theorem rightEndForces_one_idx (PxL PzL MpL : ℝ) (fa ra rb : Fin 3 → ℝ) :
    rightEndForces PxL PzL MpL fa ra rb 1 = -fa 1 - PzL := by rfl
@[simp, grind =] theorem rightEndForces_two_idx (PxL PzL MpL : ℝ) (fa ra rb : Fin 3 → ℝ) :
    rightEndForces PxL PzL MpL fa ra rb 2 =
      -fa 2 + fa 0 * (rb 1 - ra 1) - fa 1 * (rb 0 - ra 0) + MpL := by rfl

/-- Load-free specialization of `rightEndForces` when `p_x = 0`, `p_z = 0`, and `m = 0`. -/
theorem rightEndForces_zero_loads (L : ℝ) (xs zs : ℝ → ℝ) (fa ra rb : Fin 3 → ℝ) :
    rightEndForces (loadResultant (fun _ ↦ 0) L) (loadResultant (fun _ ↦ 0) L)
      (distMomentResultant L (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) xs zs L) fa ra rb =
      ![-fa 0, -fa 1, -fa 2 + fa 0 * (rb 1 - ra 1) - fa 1 * (rb 0 - ra 0)] := by
  rw [distMomentResultant_zero_loads]; ext i; fin_cases i <;> simp

/-- Global right-end force balance in the Reissner model from the right-end static boundary
conditions and integrated internal forces at `ξ = L`. -/
theorem rightEndForces_of_reissner_equilibrium {L NL QL ML : ℝ}
    {px pz m xs zs φ : ℝ → ℝ} {fa fb ra rb : Fin 3 → ℝ}
    (hXba : NL * Real.cos (φ L) + QL * Real.sin (φ L) = fb 0)
    (hZba : -NL * Real.sin (φ L) + QL * Real.cos (φ L) = fb 1) (hMba : ML = fb 2)
    (hNL : NL = reissnerIntNormal (fa 0) (fa 1) (loadResultant px L) (loadResultant pz L) (φ L))
    (hQL : QL = reissnerIntShear (fa 0) (fa 1) (loadResultant px L) (loadResultant pz L) (φ L))
    (hML : ML = intBendingMoment (fa 0) (fa 1) (fa 2) (xs 0) (zs 0) (xs L) (zs L)
      (distMomentResultant L px pz m xs zs L))
    (hxa : xs 0 = ra 0) (hza : zs 0 = ra 1) (hxb : xs L = rb 0) (hzb : zs L = rb 1) :
    fb = rightEndForces (loadResultant px L) (loadResultant pz L)
      (distMomentResultant L px pz m xs zs L) fa ra rb := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, rightEndForces_zero_idx]
    rw [← hXba, hNL, hQL, reissnerIntNormal_cos_add_shear_sin]; ring
  · simp only [Fin.mk_one, rightEndForces_one_idx]
    have hZ := neg_reissnerIntNormal_sin_add_shear_cos
      (fa 0) (fa 1) (loadResultant px L) (loadResultant pz L) (φ L)
    rw [← hZba, hNL, hQL]; linarith
  · simp only [Fin.reduceFinMk, rightEndForces_two_idx]
    rw [← hMba, hML, hxa, hza, hxb, hzb, intBendingMoment_def]

/-- Global right-end force balance in the Ziegler model from the right-end static boundary
conditions and integrated internal forces at `ξ = L`. -/
theorem rightEndForces_of_ziegler_equilibrium {L NtL QsL ML : ℝ}
    {px pz m xs zs φ χ : ℝ → ℝ} {fa fb ra rb : Fin 3 → ℝ}
    (hXba : NtL * Real.cos (φ L - χ L) + QsL * Real.sin (φ L - χ L) = fb 0)
    (hZba : -NtL * Real.sin (φ L - χ L) + QsL * Real.cos (φ L - χ L) = fb 1) (hMba : ML = fb 2)
    (hNtL : NtL = zieglerIntNormal (fa 0) (fa 1)
      (loadResultant px L) (loadResultant pz L) (φ L) (χ L))
    (hQsL : QsL = zieglerIntTrueShear (fa 0) (fa 1)
      (loadResultant px L) (loadResultant pz L) (φ L) (χ L))
    (hML : ML = intBendingMoment (fa 0) (fa 1) (fa 2) (xs 0) (zs 0) (xs L) (zs L)
      (distMomentResultant L px pz m xs zs L))
    (hxa : xs 0 = ra 0) (hza : zs 0 = ra 1) (hxb : xs L = rb 0) (hzb : zs L = rb 1) :
    fb = rightEndForces (loadResultant px L) (loadResultant pz L)
      (distMomentResultant L px pz m xs zs L) fa ra rb := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, rightEndForces_zero_idx]
    rw [← hXba, hNtL, hQsL, zieglerIntNormal_cos_add_trueShear_sin]; ring
  · simp only [Fin.mk_one, rightEndForces_one_idx]
    have hZ := neg_zieglerIntNormal_sin_add_trueShear_cos
      (fa 0) (fa 1) (loadResultant px L) (loadResultant pz L) (φ L) (χ L)
    rw [← hZba, hNtL, hQsL]; linarith
  · simp only [Fin.reduceFinMk, rightEndForces_two_idx]
    rw [← hMba, hML, hxa, hza, hxb, hzb, intBendingMoment_def]

/-- Expression `-X_ab - P_z(L)` printed with vertical load subscript `P_z(L)`. -/
def printedLine546Xba (Xab PzL : ℝ) : ℝ := -Xab - PzL
theorem printedLine546Xba_def (Xab PzL : ℝ) : printedLine546Xba Xab PzL = -Xab - PzL := by rfl

/-- Counterexample on a stretched horizontal Reissner and Ziegler beam of length `L = 1` on
`SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1` under `px = 1`, `pz = 0`: for `Xab < 0`,
`xs(ξ) = (1 - Xab) ξ - ξ^2 / 2`, `zs = 0`, `φ = 0` satisfies all Reissner and Ziegler
constitutive and equilibrium laws on `[0, 1]` with `X_ba = -Xab - 1`, whereas
`printedLine546Xba Xab (loadResultant pz 1) = -Xab ≠ X_ba`. -/
theorem printedLine546Xba_ne_equilibrium_horizontal_beam {Xab : ℝ} (hXab : Xab < 0) :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1
    let px : ℝ → ℝ := fun _ ↦ 1; let pz : ℝ → ℝ := fun _ ↦ 0
    let xs : ℝ → ℝ := fun ξ ↦ (1 - Xab) * ξ - ξ ^ 2 / 2
    let zs : ℝ → ℝ := fun _ ↦ 0; let φ : ℝ → ℝ := fun _ ↦ 0
    let N := fun ξ ↦ reissnerSecNormal S (reissnerAxialStrainOn 1 xs zs φ ξ)
    let Q := fun ξ ↦ reissnerSecShear S (reissnerShearStrainOn 1 xs zs φ ξ)
    let Nt := fun ξ ↦ zieglerSecNormal S (biotStrainOn 1 xs zs ξ)
    let Qs := fun ξ ↦ zieglerTrueShearForce S (shearAngleOn 1 xs zs φ ξ)
      (centerlineStretchOn 1 xs zs ξ)
    let Xba := N 1 * Real.cos (φ 1) + Q 1 * Real.sin (φ 1)
    S.IsPositive ∧
      (∀ ξ ∈ Icc (0 : ℝ) 1,
        N ξ = reissnerIntNormal Xab 0 (loadResultant px ξ) (loadResultant pz ξ) (φ ξ) ∧
          Q ξ = reissnerIntShear Xab 0 (loadResultant px ξ) (loadResultant pz ξ) (φ ξ) ∧
          Nt ξ = zieglerIntNormal Xab 0 (loadResultant px ξ) (loadResultant pz ξ)
            (φ ξ) (shearAngleOn 1 xs zs φ ξ) ∧
          Qs ξ = zieglerIntTrueShear Xab 0 (loadResultant px ξ) (loadResultant pz ξ)
            (φ ξ) (shearAngleOn 1 xs zs φ ξ)) ∧
      Nt 1 * Real.cos (φ 1 - shearAngleOn 1 xs zs φ 1) +
        Qs 1 * Real.sin (φ 1 - shearAngleOn 1 xs zs φ 1) = Xba ∧
      Xba = -Xab - 1 ∧ printedLine546Xba Xab (loadResultant pz 1) = -Xab ∧
      printedLine546Xba Xab (loadResultant pz 1) ≠ Xba := by
  intro S px pz xs zs φ N Q Nt Qs Xba
  have hS : S.IsPositive := SectionStiffness.isPositive_isotropicRectangular
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxs_d : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt xs (1 - Xab - ξ) (Icc 0 1) ξ := fun ξ _ ↦
    (((hasDerivAt_id ξ).const_mul (1 - Xab) |>.congr_deriv (by ring)).fun_sub
      (((hasDerivAt_pow 2 ξ).div_const 2).congr_deriv (by ring))).hasDerivWithinAt
  have hzs_d : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt zs 0 (Icc 0 1) ξ :=
    fun ξ _ ↦ hasDerivWithinAt_const ξ (Icc 0 1) 0
  have hL : (0 : ℝ) < 1 := by norm_num
  have hpt : ∀ ξ ∈ Icc (0 : ℝ) 1, N ξ = -(Xab + ξ) ∧ Q ξ = 0 ∧ Nt ξ = -(Xab + ξ) ∧
      Qs ξ = 0 ∧ shearAngleOn 1 xs zs φ ξ = 0 := fun ξ hξ ↦ by
    have hvx : 0 < 1 - Xab - ξ := by linarith [hξ.2]
    have hε : reissnerAxialStrainOn 1 xs zs φ ξ = -(Xab + ξ) := by
      rw [reissnerAxialStrainOn_of_hasDerivWithinAt hL hξ (hxs_d ξ hξ) (hzs_d ξ hξ)]
      simp [φ, reissnerAxialStrain_def]; ring
    have hγ : reissnerShearStrainOn 1 xs zs φ ξ = 0 := by
      rw [reissnerShearStrainOn_of_hasDerivWithinAt hL hξ (hxs_d ξ hξ) (hzs_d ξ hξ)]
      simp [φ, reissnerShearStrain_def]
    have hχ : shearAngleOn 1 xs zs φ ξ = 0 := by
      rw [shearAngleOn_of_hasDerivWithinAt hL hξ (hxs_d ξ hξ) (hzs_d ξ hξ)]; simp [φ]
    have hbiot : biotStrainOn 1 xs zs ξ = -(Xab + ξ) := by
      rw [biotStrainOn_of_hasDerivWithinAt hL hξ (hxs_d ξ hξ) (hzs_d ξ hξ),
        biotStrain_def, centerlineStretch_def]; simp [Real.sqrt_sq hvx.le]; ring
    exact ⟨by simp [N, S, reissnerSecNormal_def, hε], by simp [Q, hγ],
      by simp [Nt, S, zieglerSecNormal_def, hbiot], by simp [Qs, hχ], hχ⟩
  obtain ⟨hN1, hQ1, hNt1, hQs1, hχ1⟩ := hpt 1 ⟨by norm_num, le_rfl⟩
  have hXba_val : Xba = -Xab - 1 := by simp [Xba, φ, hN1, hQ1]; ring
  have hpr : printedLine546Xba Xab (loadResultant pz 1) = -Xab := by
    simp [printedLine546Xba_def, pz]
  refine ⟨hS, fun ξ hξ ↦ ?_, by simp [φ, hNt1, hQs1, hχ1, hXba_val]; ring, hXba_val, hpr, ?_⟩
  · obtain ⟨hNξ, hQξ, hNtξ, hQsξ, hχξ⟩ := hpt ξ hξ
    simp [px, pz, φ, hNξ, hQξ, hNtξ, hQsξ, hχξ, reissnerIntNormal_def, reissnerIntShear_def,
      zieglerIntNormal_def, zieglerIntTrueShear_def]
  · rw [hpr, hXba_val]; linarith

/-! ### Upper stiffness blocks, translation covariance, and `SO(2)` rotation covariance -/

/-- Upper-left `3 × 3` block `-G⁻¹ G_r` of the element tangent stiffness matrix. -/
def stiffnessUpperLeft (G Gr : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := -G⁻¹ * Gr
theorem stiffnessUpperLeft_def (G Gr : Matrix (Fin 3) (Fin 3) ℝ) :
    stiffnessUpperLeft G Gr = -G⁻¹ * Gr := by rfl
/-- Upper-right `3 × 3` block `G⁻¹` of the element tangent stiffness matrix. -/
def stiffnessUpperRight (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := G⁻¹
theorem stiffnessUpperRight_def (G : Matrix (Fin 3) (Fin 3) ℝ) :
    stiffnessUpperRight G = G⁻¹ := by rfl

/-- Solving `dr_b = G df_a + G_r dr_a` for `df_a` when `IsUnit G.det` yields
`df_a = (-G⁻¹ G_r) dr_a + G⁻¹ dr_b`. -/
theorem dfa_eq_stiffnessUpper_of_linearizedShooting {G Gr : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : IsUnit G.det) {dfa dra drb : Fin 3 → ℝ}
    (hdrb : drb = G.mulVec dfa + Gr.mulVec dra) :
    dfa = (stiffnessUpperLeft G Gr).mulVec dra + (stiffnessUpperRight G).mulVec drb := by
  calc dfa = G⁻¹.mulVec (G.mulVec dfa) := (inv_mulVec_mulVec hG dfa).symm
    _ = G⁻¹.mulVec (drb - Gr.mulVec dra) := by rw [eq_sub_of_add_eq hdrb.symm]
    _ = (stiffnessUpperLeft G Gr).mulVec dra + (stiffnessUpperRight G).mulVec drb := by
        rw [Matrix.mulVec_sub, sub_eq_neg_add, stiffnessUpperLeft_def, stiffnessUpperRight_def,
          Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.neg_mulVec]

/-- Rigid-body translation covariance of a shooting map `g`. -/
def IsTranslationCovariant (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∀ fa ra dx dz, g fa (ra + ![dx, dz, 0]) = g fa ra + ![dx, dz, 0]
theorem isTranslationCovariant_def (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsTranslationCovariant g =
      ∀ fa ra dx dz, g fa (ra + ![dx, dz, 0]) = g fa ra + ![dx, dz, 0] := by rfl
@[simp, grind =] theorem isTranslationCovariant_iff
    (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsTranslationCovariant g ↔
      ∀ fa ra dx dz, g fa (ra + ![dx, dz, 0]) = g fa ra + ![dx, dz, 0] := by rfl

private lemma hasDerivAt_add_vec3_dx (v : Fin 3 → ℝ) :
    HasDerivAt (fun dx : ℝ ↦ v + ![dx, 0, 0]) ![1, 0, 0] 0 := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;>
    first | simpa using (hasDerivAt_id (0 : ℝ)).const_add _ | simpa using hasDerivAt_const (0 : ℝ) _
private lemma hasDerivAt_add_vec3_dz (v : Fin 3 → ℝ) :
    HasDerivAt (fun dz : ℝ ↦ v + ![0, dz, 0]) ![0, 1, 0] 0 := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;>
    first | simpa using (hasDerivAt_id (0 : ℝ)).const_add _ | simpa using hasDerivAt_const (0 : ℝ) _

/-- If `g` is translation-covariant and has coordinate Jacobian `Gr` at `(fa, ra)`, then the
first two columns of `Gr` are `(1, 0, 0)^T` and `(0, 1, 0)^T`. -/
theorem coordJacobian_cols_of_translationCovariant
    {g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (htrans : IsTranslationCovariant g)
    {fa ra : Fin 3 → ℝ} {Gr : Matrix (Fin 3) (Fin 3) ℝ}
    (hg_ra : HasFDerivAt (fun ra' ↦ g fa ra')
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Gr)) ra) :
    Gr.mulVec ![1, 0, 0] = ![1, 0, 0] ∧ Gr.mulVec ![0, 1, 0] = ![0, 1, 0] := by
  have hra0 : ra = ra + ![(0 : ℝ), 0, 0] := by ext i; fin_cases i <;> simp
  have h1 : HasDerivAt (fun dx : ℝ ↦ g fa (ra + ![dx, 0, 0])) (Gr.mulVec ![1, 0, 0]) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hg_ra (hasDerivAt_add_vec3_dx ra) hra0
  have h1' : HasDerivAt (fun dx : ℝ ↦ g fa (ra + ![dx, 0, 0])) ![1, 0, 0] 0 := by
    rw [funext fun dx ↦ htrans fa ra dx 0]; exact hasDerivAt_add_vec3_dx (g fa ra)
  have h2 : HasDerivAt (fun dz : ℝ ↦ g fa (ra + ![0, dz, 0])) (Gr.mulVec ![0, 1, 0]) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hg_ra (hasDerivAt_add_vec3_dz ra) hra0
  have h2' : HasDerivAt (fun dz : ℝ ↦ g fa (ra + ![0, dz, 0])) ![0, 1, 0] 0 := by
    rw [funext fun dz ↦ htrans fa ra 0 dz]; exact hasDerivAt_add_vec3_dz (g fa ra)
  exact ⟨h1.unique h1', h2.unique h2'⟩

/-- Under translation covariance, columns `0` and `1` of `Gr` are `![1, 0, 0]` and `![0, 1, 0]`,
and columns `0` and `1` of `-G⁻¹ G_r` equal minus columns `0` and `1` of `G⁻¹`. -/
theorem stiffnessUpperLeft_cols_zero_one_of_translationCovariant
    {g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (htrans : IsTranslationCovariant g)
    {fa ra : Fin 3 → ℝ} (G : Matrix (Fin 3) (Fin 3) ℝ) {Gr : Matrix (Fin 3) (Fin 3) ℝ}
    (hg_ra : HasFDerivAt (fun ra' ↦ g fa ra')
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Gr)) ra) :
    (fun i ↦ Gr i 0) = ![1, 0, 0] ∧ (fun i ↦ Gr i 1) = ![0, 1, 0] ∧
      (fun i ↦ stiffnessUpperLeft G Gr i 0) = (fun i ↦ -(G⁻¹ i 0)) ∧
      (fun i ↦ stiffnessUpperLeft G Gr i 1) = (fun i ↦ -(G⁻¹ i 1)) := by
  obtain ⟨hc0, hc1⟩ := coordJacobian_cols_of_translationCovariant htrans hg_ra
  have hcol0 : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (fun i ↦ M i 0) = M.mulVec ![1, 0, 0] :=
    fun M ↦ funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcol1 : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (fun i ↦ M i 1) = M.mulVec ![0, 1, 0] :=
    fun M ↦ funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨by rw [hcol0, hc0], by rw [hcol1, hc1], ?_, ?_⟩
  · rw [hcol0, stiffnessUpperLeft_def, Matrix.neg_mul, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, hc0, ← hcol0]; rfl
  · rw [hcol1, stiffnessUpperLeft_def, Matrix.neg_mul, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, hc1, ← hcol1]; rfl

/-- Counterclockwise `SO(2)` rotation by `θ` of end forces `(X, Z, M)^T`. -/
def rotateEndForces (θ : ℝ) (f : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![f 0 * Real.cos θ + f 1 * Real.sin θ, -f 0 * Real.sin θ + f 1 * Real.cos θ, f 2]
theorem rotateEndForces_def (θ : ℝ) (f : Fin 3 → ℝ) : rotateEndForces θ f =
    ![f 0 * Real.cos θ + f 1 * Real.sin θ, -f 0 * Real.sin θ + f 1 * Real.cos θ, f 2] := by rfl
@[simp, grind =] theorem rotateEndForces_zero (f : Fin 3 → ℝ) : rotateEndForces 0 f = f := by
  ext i; fin_cases i <;> simp [rotateEndForces_def]

/-- Counterclockwise `SO(2)` rigid-body rotation by `θ` of `(x, z, φ)^T` about `(xa, za)`. -/
def rotateCoordsAbout (xa za θ : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![xa + (r 0 - xa) * Real.cos θ + (r 1 - za) * Real.sin θ,
    za - (r 0 - xa) * Real.sin θ + (r 1 - za) * Real.cos θ, r 2 + θ]
theorem rotateCoordsAbout_def (xa za θ : ℝ) (r : Fin 3 → ℝ) : rotateCoordsAbout xa za θ r =
    ![xa + (r 0 - xa) * Real.cos θ + (r 1 - za) * Real.sin θ,
      za - (r 0 - xa) * Real.sin θ + (r 1 - za) * Real.cos θ, r 2 + θ] := by rfl
@[simp, grind =] theorem rotateCoordsAbout_zero (xa za : ℝ) (r : Fin 3 → ℝ) :
    rotateCoordsAbout xa za 0 r = r := by ext i; fin_cases i <;> simp [rotateCoordsAbout_def]
@[simp, grind =] theorem rotateCoordsAbout_self (θ : ℝ) (ra : Fin 3 → ℝ) :
    rotateCoordsAbout (ra 0) (ra 1) θ ra = ![ra 0, ra 1, ra 2 + θ] := by
  ext i; fin_cases i <;> simp [rotateCoordsAbout_def]

/-- Infinitesimal generator `(Z_ab, -X_ab, 0)^T` of `rotateEndForces θ fa` at `θ = 0`. -/
theorem hasDerivAt_rotateEndForces_zero (fa : Fin 3 → ℝ) :
    HasDerivAt (fun θ ↦ rotateEndForces θ fa) ![fa 1, -fa 0, 0] 0 := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact (((Real.hasDerivAt_cos 0).const_mul (fa 0)).fun_add
      ((Real.hasDerivAt_sin 0).const_mul (fa 1))).congr_deriv (by simp)
  · exact (((Real.hasDerivAt_sin 0).const_mul (-fa 0)).fun_add
      ((Real.hasDerivAt_cos 0).const_mul (fa 1))).congr_deriv (by simp)
  · exact hasDerivAt_const (0 : ℝ) (fa 2)

/-- Infinitesimal generator `(z_b - z_a, x_a - x_b, 1)^T` of `rotateCoordsAbout xa za θ rb` at
`θ = 0`. -/
theorem hasDerivAt_rotateCoordsAbout_zero (xa za : ℝ) (rb : Fin 3 → ℝ) :
    HasDerivAt (fun θ ↦ rotateCoordsAbout xa za θ rb) ![rb 1 - za, xa - rb 0, 1] 0 := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact ((((Real.hasDerivAt_cos 0).const_mul (rb 0 - xa)).const_add xa).fun_add
      ((Real.hasDerivAt_sin 0).const_mul (rb 1 - za))).congr_deriv (by simp)
  · exact ((((Real.hasDerivAt_sin 0).const_mul (rb 0 - xa)).const_sub za).fun_add
      ((Real.hasDerivAt_cos 0).const_mul (rb 1 - za))).congr_deriv (by simp)
  · exact (hasDerivAt_id (0 : ℝ)).const_add (rb 2)

/-- Load-free `SO(2)` rigid-body rotation covariance of a shooting map `g`. -/
def IsRotationCovariant (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∀ fa ra θ, g (rotateEndForces θ fa) (rotateCoordsAbout (ra 0) (ra 1) θ ra) =
    rotateCoordsAbout (ra 0) (ra 1) θ (g fa ra)
theorem isRotationCovariant_def (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsRotationCovariant g = ∀ fa ra θ,
      g (rotateEndForces θ fa) (rotateCoordsAbout (ra 0) (ra 1) θ ra) =
        rotateCoordsAbout (ra 0) (ra 1) θ (g fa ra) := by rfl
@[simp, grind =] theorem isRotationCovariant_iff
    (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsRotationCovariant g ↔ ∀ fa ra θ,
      g (rotateEndForces θ fa) (rotateCoordsAbout (ra 0) (ra 1) θ ra) =
        rotateCoordsAbout (ra 0) (ra 1) θ (g fa ra) := by rfl

/-- Infinitesimal rigid-rotation identity `(z_b - z_a, x_a - x_b, 1)^T = G (Z_ab, -X_ab, 0)^T +
G_r (0, 0, 1)^T` proved via the multivariable chain rule from `IsRotationCovariant g`. -/
theorem rotation_covariance_tangent_identity
    {g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hrot : IsRotationCovariant g)
    {fa ra rb : Fin 3 → ℝ} (hrb : rb = g fa ra) {G Gr : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ g p.1 p.2)
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin G)).coprod
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Gr))) (fa, ra)) :
    ![rb 1 - ra 1, ra 0 - rb 0, 1] =
      G.mulVec ![fa 1, -fa 0, 0] + Gr.mulVec ![0, 0, 1] := by
  have hra_rot : HasDerivAt (fun θ ↦ rotateCoordsAbout (ra 0) (ra 1) θ ra) ![0, 0, 1] 0 := by
    simpa using hasDerivAt_rotateCoordsAbout_zero (ra 0) (ra 1) ra
  have hpt : (fa, ra) = (rotateEndForces 0 fa, rotateCoordsAbout (ra 0) (ra 1) 0 ra) := by
    simp only [rotateEndForces_zero, rotateCoordsAbout_zero]
  have hlhs : HasDerivAt
      (fun θ ↦ g (rotateEndForces θ fa) (rotateCoordsAbout (ra 0) (ra 1) θ ra))
      (G.mulVec ![fa 1, -fa 0, 0] + Gr.mulVec ![0, 0, 1]) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hg
      ((hasDerivAt_rotateEndForces_zero fa).prodMk hra_rot) hpt
  have hrhs : HasDerivAt
      (fun θ ↦ g (rotateEndForces θ fa) (rotateCoordsAbout (ra 0) (ra 1) θ ra))
      ![rb 1 - ra 1, ra 0 - rb 0, 1] 0 := by
    rw [funext fun θ ↦ hrot fa ra θ, ← hrb]
    exact hasDerivAt_rotateCoordsAbout_zero (ra 0) (ra 1) rb
  exact hrhs.unique hlhs

/-- Load-free analytical rule for the third column of `-G⁻¹ G_r`:
`(-G⁻¹ G_r) (0, 0, 1)^T = G⁻¹ (z_a - z_b, x_b - x_a, -1)^T + (Z_ab, -X_ab, 0)^T`. -/
theorem stiffnessUpperLeft_col_two_of_rotationCovariant
    {g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hrot : IsRotationCovariant g)
    {fa ra rb : Fin 3 → ℝ} (hrb : rb = g fa ra)
    {G Gr : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsUnit G.det)
    (hg : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ g p.1 p.2)
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin G)).coprod
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Gr))) (fa, ra)) :
    (-G⁻¹ * Gr).mulVec ![0, 0, 1] =
      G⁻¹.mulVec ![ra 1 - rb 1, rb 0 - ra 0, -1] + ![fa 1, -fa 0, 0] := by
  have hGr : Gr.mulVec ![0, 0, 1] = ![rb 1 - ra 1, ra 0 - rb 0, 1] - G.mulVec ![fa 1, -fa 0, 0] :=
    eq_sub_of_add_eq' (rotation_covariance_tangent_identity hrot hrb hg).symm
  have hneg : -![rb 1 - ra 1, ra 0 - rb 0, (1 : ℝ)] = ![ra 1 - rb 1, rb 0 - ra 0, -1] := by
    ext i; fin_cases i <;> simp [sub_eq_add_neg]
  rw [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hGr, Matrix.mulVec_sub,
    inv_mulVec_mulVec hG, neg_sub, sub_eq_add_neg, add_comm, ← Matrix.mulVec_neg, hneg]

/-! ### Full `6 × 6` element tangent stiffness matrix assembly -/

/-- Translation invariance of `distMomentResultant` under rigid shifts `(dx, dz)` of `(xs, zs)`. -/
theorem distMomentResultant_add_const (L : ℝ) (px pz m xs zs : ℝ → ℝ) (dx dz ξ : ℝ) :
    distMomentResultant L px pz m (fun s ↦ xs s + dx) (fun s ↦ zs s + dz) ξ =
      distMomentResultant L px pz m xs zs ξ := by
  simp only [distMomentResultant_def, derivWithin_add_const]

/-- Row `i` (`i ∈ {0, 1, 2}`) of the upper `3 × 6` half `[-G⁻¹ G_r | G⁻¹]`. -/
def stiffnessUpperRow (G Gr : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : Fin 6 → ℝ :=
  vec6 (stiffnessUpperLeft G Gr i) (stiffnessUpperRight G i)
theorem stiffnessUpperRow_def (G Gr : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    stiffnessUpperRow G Gr i = vec6 (stiffnessUpperLeft G Gr i) (stiffnessUpperRight G i) := by rfl

/-- Sixth row (`M_ba` row) of the `6 × 6` element tangent stiffness matrix. -/
def stiffnessMomentRow (G Gr : Matrix (Fin 3) (Fin 3) ℝ)
    (fa ra rb dMp_dfa : Fin 3 → ℝ) (dMp_dφa : ℝ) : Fin 6 → ℝ :=
  vec6 ![fa 1, -fa 0, 0] ![-fa 1, fa 0, 0] +
    (rb 1 - ra 1) • stiffnessUpperRow G Gr 0 + (ra 0 - rb 0) • stiffnessUpperRow G Gr 1 -
    stiffnessUpperRow G Gr 2 +
    dMp_dfa 0 • stiffnessUpperRow G Gr 0 + dMp_dfa 1 • stiffnessUpperRow G Gr 1 +
    dMp_dfa 2 • stiffnessUpperRow G Gr 2 + vec6 ![0, 0, dMp_dφa] 0

/-- Analytical `6 × 6` beam element tangent stiffness matrix mapping `vec6 dra drb` to
`vec6 dfa dfb`. -/
def elementStiffnessMatrix (G Gr : Matrix (Fin 3) (Fin 3) ℝ)
    (fa ra rb dMp_dfa : Fin 3 → ℝ) (dMp_dφa : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun k ↦ match k with
    | ⟨0, _⟩ => stiffnessUpperRow G Gr 0 | ⟨1, _⟩ => stiffnessUpperRow G Gr 1
    | ⟨2, _⟩ => stiffnessUpperRow G Gr 2 | ⟨3, _⟩ => -stiffnessUpperRow G Gr 0
    | ⟨4, _⟩ => -stiffnessUpperRow G Gr 1
    | ⟨5, _⟩ => stiffnessMomentRow G Gr fa ra rb dMp_dfa dMp_dφa
theorem elementStiffnessMatrix_def (G Gr : Matrix (Fin 3) (Fin 3) ℝ)
    (fa ra rb dMp_dfa : Fin 3 → ℝ) (dMp_dφa : ℝ) :
    elementStiffnessMatrix G Gr fa ra rb dMp_dfa dMp_dφa = Matrix.of fun k ↦ match k with
      | ⟨0, _⟩ => stiffnessUpperRow G Gr 0 | ⟨1, _⟩ => stiffnessUpperRow G Gr 1
      | ⟨2, _⟩ => stiffnessUpperRow G Gr 2 | ⟨3, _⟩ => -stiffnessUpperRow G Gr 0
      | ⟨4, _⟩ => -stiffnessUpperRow G Gr 1
      | ⟨5, _⟩ => stiffnessMomentRow G Gr fa ra rb dMp_dfa dMp_dφa := by rfl

/-- Load-free `6 × 6` beam element tangent stiffness matrix (`dMp_dfa = 0`, `dMp_dφa = 0`). -/
def elementStiffnessMatrixLoadFree (G Gr : Matrix (Fin 3) (Fin 3) ℝ)
    (fa ra rb : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ := elementStiffnessMatrix G Gr fa ra rb 0 0
theorem elementStiffnessMatrixLoadFree_def (G Gr : Matrix (Fin 3) (Fin 3) ℝ)
    (fa ra rb : Fin 3 → ℝ) :
    elementStiffnessMatrixLoadFree G Gr fa ra rb =
      elementStiffnessMatrix G Gr fa ra rb 0 0 := by rfl

/-- Linearized increment `df_b` of `rightEndForces PxL PzL MpL fa ra rb` at fixed `(PxL, PzL)`. -/
def linearizedRightEndForces (fa ra rb dfa dra drb : Fin 3 → ℝ) (dMpL : ℝ) : Fin 3 → ℝ :=
  ![-dfa 0, -dfa 1, -dfa 2 + dfa 0 * (rb 1 - ra 1) + fa 0 * (drb 1 - dra 1) -
    dfa 1 * (rb 0 - ra 0) - fa 1 * (drb 0 - dra 0) + dMpL]
theorem linearizedRightEndForces_def (fa ra rb dfa dra drb : Fin 3 → ℝ) (dMpL : ℝ) :
    linearizedRightEndForces fa ra rb dfa dra drb dMpL =
      ![-dfa 0, -dfa 1, -dfa 2 + dfa 0 * (rb 1 - ra 1) + fa 0 * (drb 1 - dra 1) -
        dfa 1 * (rb 0 - ra 0) - fa 1 * (drb 0 - dra 0) + dMpL] := by rfl

/-- Directional-derivative consistency of `linearizedRightEndForces` along differentiable paths. -/
theorem hasDerivAt_rightEndForces (PxL PzL : ℝ)
    {MpL : ℝ → ℝ} {fa ra rb : ℝ → Fin 3 → ℝ} {dMpL : ℝ} {dfa dra drb : Fin 3 → ℝ}
    (hMp : HasDerivAt MpL dMpL 0)
    (hfa : HasDerivAt fa dfa 0) (hra : HasDerivAt ra dra 0) (hrb : HasDerivAt rb drb 0) :
    HasDerivAt (fun t ↦ rightEndForces PxL PzL (MpL t) (fa t) (ra t) (rb t))
      (linearizedRightEndForces (fa 0) (ra 0) (rb 0) dfa dra drb dMpL) 0 := by
  rw [hasDerivAt_pi] at hfa hra hrb ⊢; intro i; fin_cases i
  · exact (hfa 0).fun_neg.sub_const PxL
  · exact (hfa 1).fun_neg.sub_const PzL
  · exact ((((hfa 2).fun_neg.fun_add ((hfa 0).fun_mul ((hrb 1).fun_sub (hra 1)))).fun_sub
      ((hfa 1).fun_mul ((hrb 0).fun_sub (hra 0)))).fun_add hMp).congr_deriv
      (by simp [linearizedRightEndForces_def]; ring)

private lemma dotProduct_vec6 (u₁ v₁ u₂ v₂ : Fin 3 → ℝ) :
    vec6 u₁ v₁ ⬝ᵥ vec6 u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fin.sum_univ_six, Fin.sum_univ_three]; ring

/-- Exact `6 × 6` tangent-stiffness relation: whenever `IsUnit G.det`, `drb = G dfa + Gr dra`,
`dMpL = ∑ j, dMp_dfa j * dfa j + dMp_dφa * dra 2`, and `dfb` is the linearized increment of
`rightEndForces`, `(elementStiffnessMatrix ...).mulVec (vec6 dra drb) = vec6 dfa dfb`. -/
theorem elementStiffnessMatrix_mulVec_eq {G Gr : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsUnit G.det)
    {fa ra rb dfa dfb dra drb dMp_dfa : Fin 3 → ℝ} {dMp_dφa dMpL : ℝ}
    (hdrb : drb = G.mulVec dfa + Gr.mulVec dra)
    (hdMp : dMpL = ∑ j : Fin 3, dMp_dfa j * dfa j + dMp_dφa * dra 2)
    (hdfb : dfb = linearizedRightEndForces fa ra rb dfa dra drb dMpL) :
    (elementStiffnessMatrix G Gr fa ra rb dMp_dfa dMp_dφa).mulVec (vec6 dra drb) =
      vec6 dfa dfb := by
  have hdfa := dfa_eq_stiffnessUpper_of_linearizedShooting hG hdrb
  have hrow : ∀ i : Fin 3, stiffnessUpperRow G Gr i ⬝ᵥ vec6 dra drb = dfa i := fun i ↦ by
    rw [hdfa, stiffnessUpperRow_def, dotProduct_vec6]; rfl
  ext k; fin_cases k
  · exact hrow 0
  · exact hrow 1
  · exact hrow 2
  · change (-stiffnessUpperRow G Gr 0) ⬝ᵥ vec6 dra drb = dfb 0
    rw [neg_dotProduct, hrow 0, hdfb]; rfl
  · change (-stiffnessUpperRow G Gr 1) ⬝ᵥ vec6 dra drb = dfb 1
    rw [neg_dotProduct, hrow 1, hdfb]; rfl
  · change stiffnessMomentRow G Gr fa ra rb dMp_dfa dMp_dφa ⬝ᵥ vec6 dra drb = dfb 2
    rw [stiffnessMomentRow]
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, hrow 0, hrow 1,
      hrow 2, dotProduct_vec6, zero_dotProduct, add_zero, hdfb, linearizedRightEndForces_def,
      hdMp, Fin.sum_univ_three]
    simp [dotProduct, Fin.sum_univ_three]; ring

/-! ### Non-degenerate intended-domain model and symmetry at the undeformed state -/

/-- Geometrically rotated shear-flexible cantilever shooting map `g(f_a, r_a)` for section `S`
and beam length `L`. -/
def shearBeamModelShootingMap (S : SectionStiffness) (L : ℝ) (fa ra : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let Na := reissnerIntNormal (fa 0) (fa 1) 0 0 (ra 2)
  let Qa := reissnerIntShear (fa 0) (fa 1) 0 0 (ra 2)
  let xloc := L + (L / S.axial) * Na
  let zloc := (L / S.shear - L ^ 3 / (6 * S.bending)) * Qa + (L ^ 2 / (2 * S.bending)) * fa 2
  let φloc := (L ^ 2 / (2 * S.bending)) * Qa - (L / S.bending) * fa 2
  ![ra 0 + xloc * Real.cos (ra 2) + zloc * Real.sin (ra 2),
    ra 1 - xloc * Real.sin (ra 2) + zloc * Real.cos (ra 2), ra 2 + φloc]

@[simp] theorem shearBeamModelShootingMap_undeformed (S : SectionStiffness) (L : ℝ) :
    shearBeamModelShootingMap S L 0 0 = ![L, 0, 0] := by
  ext i; fin_cases i <;>
    simp [shearBeamModelShootingMap, reissnerIntNormal_def, reissnerIntShear_def]

/-- `shearBeamModelShootingMap S L` satisfies rigid-body translation covariance globally. -/
theorem isTranslationCovariant_shearBeamModelShootingMap (S : SectionStiffness) (L : ℝ) :
    IsTranslationCovariant (shearBeamModelShootingMap S L) := by
  intro fa ra dx dz; ext i; fin_cases i <;>
    simp only [shearBeamModelShootingMap, Pi.add_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, add_zero] <;> ring

/-- `shearBeamModelShootingMap S L` satisfies load-free `SO(2)` rotation covariance globally. -/
theorem isRotationCovariant_shearBeamModelShootingMap (S : SectionStiffness) (L : ℝ) :
    IsRotationCovariant (shearBeamModelShootingMap S L) := by
  intro fa ra θ
  have hN : reissnerIntNormal ((rotateEndForces θ fa) 0) ((rotateEndForces θ fa) 1)
      0 0 (ra 2 + θ) = reissnerIntNormal (fa 0) (fa 1) 0 0 (ra 2) := by
    rw [reissnerIntNormal_def, reissnerIntNormal_def]
    simp only [rotateEndForces_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    calc -(fa 0 * Real.cos θ + fa 1 * Real.sin θ) * Real.cos (ra 2 + θ) +
          (-fa 0 * Real.sin θ + fa 1 * Real.cos θ) * Real.sin (ra 2 + θ)
        = (-fa 0 * Real.cos (ra 2) + fa 1 * Real.sin (ra 2)) *
            (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [Real.cos_add, Real.sin_add]; ring
      _ = -fa 0 * Real.cos (ra 2) + fa 1 * Real.sin (ra 2) := by rw [Real.sin_sq_add_cos_sq]; ring
  have hQ : reissnerIntShear ((rotateEndForces θ fa) 0) ((rotateEndForces θ fa) 1)
      0 0 (ra 2 + θ) = reissnerIntShear (fa 0) (fa 1) 0 0 (ra 2) := by
    rw [reissnerIntShear_def, reissnerIntShear_def]
    simp only [rotateEndForces_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    calc -(fa 0 * Real.cos θ + fa 1 * Real.sin θ) * Real.sin (ra 2 + θ) -
          (-fa 0 * Real.sin θ + fa 1 * Real.cos θ) * Real.cos (ra 2 + θ)
        = (-fa 0 * Real.sin (ra 2) - fa 1 * Real.cos (ra 2)) *
            (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [Real.cos_add, Real.sin_add]; ring
      _ = -fa 0 * Real.sin (ra 2) - fa 1 * Real.cos (ra 2) := by rw [Real.sin_sq_add_cos_sq]; ring
  have hM : rotateEndForces θ fa 2 = fa 2 := by simp [rotateEndForces_def]
  ext i; fin_cases i <;>
    simp only [shearBeamModelShootingMap, rotateCoordsAbout_self, rotateCoordsAbout_def,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hN, hQ, hM,
      Real.cos_add, Real.sin_add] <;> ring

/-- Force Jacobian `G = ∂g / ∂f_a` of `shearBeamModelShootingMap S L` at `(fa = 0, ra = 0)`. -/
def shearBeamUndeformedForceJac (S : SectionStiffness) (L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-L / S.axial, 0, 0],
    ![0, -(L / S.shear) + L ^ 3 / (6 * S.bending), L ^ 2 / (2 * S.bending)],
    ![0, -(L ^ 2 / (2 * S.bending)), -L / S.bending]]
theorem shearBeamUndeformedForceJac_def (S : SectionStiffness) (L : ℝ) :
    shearBeamUndeformedForceJac S L = Matrix.of ![![-L / S.axial, 0, 0],
      ![0, -(L / S.shear) + L ^ 3 / (6 * S.bending), L ^ 2 / (2 * S.bending)],
      ![0, -(L ^ 2 / (2 * S.bending)), -L / S.bending]] := by rfl

/-- Coordinate Jacobian `G_r = ∂g / ∂r_a` of `shearBeamModelShootingMap S L` at `(0, 0)`. -/
def shearBeamUndeformedCoordJac (L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, -L], ![0, 0, 1]]
theorem shearBeamUndeformedCoordJac_def (L : ℝ) :
    shearBeamUndeformedCoordJac L = Matrix.of ![![1, 0, 0], ![0, 1, -L], ![0, 0, 1]] := by rfl

/-- Joint Fréchet derivative of `shearBeamModelShootingMap S L` at `(0, 0)`. -/
theorem hasFDerivAt_shearBeamModelShootingMap_zero (S : SectionStiffness) (L : ℝ) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ shearBeamModelShootingMap S L p.1 p.2)
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin (shearBeamUndeformedForceJac S L))).coprod
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (shearBeamUndeformedCoordJac L))))
      (0, 0) := by
  let f : Fin 3 → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  let r : Fin 3 → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
  have hr2 : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 2) (r 2) (0, 0) :=
    (r 2).hasFDerivAt
  have hcos := hr2.cos; have hsin := hr2.sin
  have hN : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ reissnerIntNormal (p.1 0) (p.1 1) 0 0 (p.2 2))
      (-(f 0)) (0, 0) :=
    ((((-f 0).hasFDerivAt.fun_mul hcos).fun_add
      ((f 1).hasFDerivAt.fun_mul hsin)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp [reissnerIntNormal_def, f])).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [f])
  have hQ : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ reissnerIntShear (p.1 0) (p.1 1) 0 0 (p.2 2))
      (-(f 1)) (0, 0) :=
    ((((-f 0).hasFDerivAt.fun_mul hsin).fun_sub
      ((f 1).hasFDerivAt.fun_mul hcos)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp [reissnerIntShear_def, f])).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [f])
  have hxloc := (hN.const_mul (L / S.axial)).const_add L
  have hzloc := (hQ.const_mul (L / S.shear - L ^ 3 / (6 * S.bending))).fun_add
    ((f 2).hasFDerivAt.const_mul (L ^ 2 / (2 * S.bending)))
  have hφloc := (hQ.const_mul (L ^ 2 / (2 * S.bending))).fun_sub
    ((f 2).hasFDerivAt.const_mul (L / S.bending))
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · exact (((r 0).hasFDerivAt.fun_add (hxloc.fun_mul hcos)).fun_add
      (hzloc.fun_mul hsin)).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by
        simp [f, r, shearBeamUndeformedForceJac_def, shearBeamUndeformedCoordJac_def,
          reissnerIntNormal_def, reissnerIntShear_def, dotProduct, Fin.sum_univ_three]; ring)
  · exact (((r 1).hasFDerivAt.fun_sub (hxloc.fun_mul hsin)).fun_add
      (hzloc.fun_mul hcos)).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by
        simp [f, r, shearBeamUndeformedForceJac_def, shearBeamUndeformedCoordJac_def,
          reissnerIntNormal_def, reissnerIntShear_def, dotProduct, Fin.sum_univ_three]; ring)
  · exact ((r 2).hasFDerivAt.fun_add hφloc).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by
        simp [f, r, shearBeamUndeformedForceJac_def, shearBeamUndeformedCoordJac_def,
          dotProduct, Fin.sum_univ_three]; ring)

private def shearBeamUndeformedForceJacInv (S : SectionStiffness) (L : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let Δ := L ^ 2 / (S.shear * S.bending) + L ^ 4 / (12 * S.bending ^ 2)
  Matrix.of ![![-S.axial / L, 0, 0],
    ![0, (-L / S.bending) / Δ, -(L ^ 2 / (2 * S.bending)) / Δ],
    ![0, (L ^ 2 / (2 * S.bending)) / Δ, (-(L / S.shear) + L ^ 3 / (6 * S.bending)) / Δ]]

private lemma shearBeamUndeformedForceJac_mul_inv {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) :
    shearBeamUndeformedForceJac S L * shearBeamUndeformedForceJacInv S L = 1 := by
  have ha := S.axial_pos hS; have hs := S.shear_pos hS; have hb := S.bending_pos hS
  have hΔ : 0 < L ^ 2 / (S.shear * S.bending) + L ^ 4 / (12 * S.bending ^ 2) := by positivity
  have hΔ0 := hΔ.ne'; have ha0 := ha.ne'; have hs0 := hs.ne'; have hb0 := hb.ne'
  have hL0 := hL.ne'
  ext i j
  fin_cases i <;>
    fin_cases j <;>
    simp [shearBeamUndeformedForceJac_def, shearBeamUndeformedForceJacInv, Matrix.mul_apply,
      Fin.sum_univ_three] <;>
    field_simp <;>
    ring

/-- For any positive section `S` and beam length `0 < L`, `shearBeamUndeformedForceJac S L` has
invertible determinant. -/
theorem isUnit_det_shearBeamUndeformedForceJac {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) : IsUnit (shearBeamUndeformedForceJac S L).det := by
  have hdet : (shearBeamUndeformedForceJac S L).det *
      (shearBeamUndeformedForceJacInv S L).det = 1 := by
    rw [← Matrix.det_mul, shearBeamUndeformedForceJac_mul_inv hS hL, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at hdet; norm_num at hdet

/-- For any positive section `S` and beam length `0 < L`, the load-free `6 × 6` element tangent
stiffness matrix at the undeformed straight horizontal state is symmetric. -/
theorem isSymm_shearBeam_undeformed_stiffness {S : SectionStiffness} (hS : S.IsPositive)
    {L : ℝ} (hL : 0 < L) :
    (elementStiffnessMatrixLoadFree (shearBeamUndeformedForceJac S L)
      (shearBeamUndeformedCoordJac L) 0 0 ![L, 0, 0]).IsSymm := by
  have hunit := isUnit_det_shearBeamUndeformedForceJac hS hL
  have hinv : (shearBeamUndeformedForceJac S L)⁻¹ = shearBeamUndeformedForceJacInv S L := by
    rw [← Matrix.one_mul (shearBeamUndeformedForceJacInv S L),
      ← Matrix.nonsing_inv_mul _ hunit, Matrix.mul_assoc,
      shearBeamUndeformedForceJac_mul_inv hS hL, Matrix.mul_one]
  rw [Matrix.IsSymm, elementStiffnessMatrixLoadFree_def, elementStiffnessMatrix_def]
  ext i j
  fin_cases i <;>
    fin_cases j <;>
    simp [stiffnessUpperRow_def, stiffnessMomentRow, stiffnessUpperLeft_def,
      stiffnessUpperRight_def, hinv, shearBeamUndeformedForceJacInv,
      shearBeamUndeformedCoordJac_def] <;>
    ring

/-- Concrete joint-hypothesis non-vacuity witness for `isUnit_det_shearBeamUndeformedForceJac` and
`isSymm_shearBeam_undeformed_stiffness` on `SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1`
with unit length `L = 1`. -/
theorem nonvacuity_undeformed_elementStiffnessMatrix :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1
    S.IsPositive ∧
      IsUnit (shearBeamUndeformedForceJac S 1).det ∧
      (elementStiffnessMatrixLoadFree (shearBeamUndeformedForceJac S 1)
        (shearBeamUndeformedCoordJac 1) 0 0 ![1, 0, 0]).IsSymm := by
  intro S
  have hS : S.IsPositive :=
    SectionStiffness.isPositive_isotropicRectangular one_pos (by norm_num) one_pos one_pos
  exact ⟨hS, isUnit_det_shearBeamUndeformedForceJac hS one_pos,
    isSymm_shearBeam_undeformed_stiffness hS one_pos⟩

end Papers.arxiv_2410_04915
