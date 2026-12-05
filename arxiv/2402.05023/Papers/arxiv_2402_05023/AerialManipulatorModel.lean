module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2402_05023.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Planar Aerial Manipulator Model in Classical and Generalized State Representations

This module formalizes Section 5.1 and Figure 1 of
`arXiv:2402.05023`: the kinematics of the gripper and quadrotor carrier centers of mass, the
configuration flat output, the 4-DOF classical mechanical
Lagrangian model (`MechanicalLagrangian 4 3`) with positive definite kinetic metric and rank-3
input matrix, the 3-DOF generalized state dynamics, and the explicit
flat parameterization with right-inverse reconstruction and
equilibrium evaluation, proved under standard Lean axioms.

## Main declarations

* **Figure 1 kinematics and flat output**: `Papers.arxiv_2402_05023.gripperCom`,
  `Papers.arxiv_2402_05023.carrierCom`,
  `Papers.arxiv_2402_05023.aerialManipulatorFlatOutput`,
  `Papers.arxiv_2402_05023.totalCom_eq_flatOutput_sub_cgOffset`,
  `Papers.arxiv_2402_05023.smooth_aerialManipulatorFlatOutput`.
* **Classical 4-DOF Lagrangian system**:
  `Papers.arxiv_2402_05023.aerialManipulatorMetric`,
  `Papers.arxiv_2402_05023.aerialManipulatorMetric_dotProduct_mulVec`,
  `Papers.arxiv_2402_05023.aerialManipulatorMetric_posDef`,
  `Papers.arxiv_2402_05023.aerialManipulatorPotential`,
  `Papers.arxiv_2402_05023.coordGrad_aerialManipulatorPotential`,
  `Papers.arxiv_2402_05023.aerialManipulatorInputMatrix`,
  `Papers.arxiv_2402_05023.aerialManipulatorInputMatrix_rank`,
  `Papers.arxiv_2402_05023.aerialManipulatorClassicalMech`.
* **Generalized 3-DOF dynamics**:
  `Papers.arxiv_2402_05023.aerialManipulatorGenMass`,
  `Papers.arxiv_2402_05023.aerialManipulatorGenMass_posDef`,
  `Papers.arxiv_2402_05023.aerialManipulatorGenForce`,
  `Papers.arxiv_2402_05023.aerialManipulatorGenRhs`,
  `Papers.arxiv_2402_05023.aerialManipulatorGenRhs_eq_classical`,
  `Papers.arxiv_2402_05023.aerialManipulatorGenDynamics`.
* **Explicit flat parameterization and equilibrium properties**:
  `Papers.arxiv_2402_05023.aerialManipulatorPhiNum`,
  `Papers.arxiv_2402_05023.aerialManipulatorPhiDen`,
  `Papers.arxiv_2402_05023.aerialManipulatorFlatDom2`,
  `Papers.arxiv_2402_05023.aerialManipulatorPhi`,
  `Papers.arxiv_2402_05023.aerialManipulatorFqTilde`,
  `Papers.arxiv_2402_05023.aerialManipulatorFvTilde`,
  `Papers.arxiv_2402_05023.aerialManipulatorFuTilde`,
  `Papers.arxiv_2402_05023.aerialManipulatorFlatOutput_reconstruct`,
  `Papers.arxiv_2402_05023.aerialManipulatorPhi_trig_eq`,
  `Papers.arxiv_2402_05023.aerialManipulatorFqTilde_eqJet`,
  `Papers.arxiv_2402_05023.aerialManipulatorFvTilde_eqJet`,
  `Papers.arxiv_2402_05023.aerialManipulatorFuTilde_eqJet`,
  `Papers.arxiv_2402_05023.aerialManipulator_classical_isEquilibrium`,
  `Papers.arxiv_2402_05023.smooth_aerialManipulatorFqTilde`.

## Source correspondence

Corresponds to `main.tex` Section 5.1 and
Figure 1 (`\label{fig1}`, `Planar_Aerial_Manipulator_SVG.pdf_tex`):
* Figure 1: `gripperCom`, `carrierCom`, `totalCom_eq_flatOutput_sub_cgOffset`.
* Equation: `aerialManipulatorFlatOutput`.
* Classical 4-DOF LC representation: `aerialManipulatorMetric`,
  `aerialManipulatorPotential`, `aerialManipulatorInputMatrix`, `aerialManipulatorClassicalMech`.
* Generalized 3-DOF LC representation: `aerialManipulatorGenMass`,
  `aerialManipulatorGenForce`, `aerialManipulatorGenRhs`, `aerialManipulatorGenDynamics`.
* Explicit flat parameterization:
  `aerialManipulatorFqTilde`, `aerialManipulatorFvTilde`, `aerialManipulatorFuTilde`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Figure 1 Kinematics and Configuration Flat Output -/

section PlanarKinematics

/-- Planar position `(x_g, z_g)` of the manipulator link center of mass `c_g` in Figure 1 for
configuration `q = (x_e, z_e, θ, φ)`. -/
@[expose] noncomputable def gripperCom (P : AerialManipulatorParams) (q : Fin 4 → ℝ) : ℝ × ℝ :=
  (q 0 - (P.lg / 2) * Real.cos (q 2), q 1 - (P.lg / 2) * Real.sin (q 2))

lemma gripperCom_def (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    gripperCom P q = (q 0 - (P.lg / 2) * Real.cos (q 2), q 1 - (P.lg / 2) * Real.sin (q 2)) := rfl

@[simp] lemma gripperCom_fst (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    (gripperCom P q).1 = q 0 - (P.lg / 2) * Real.cos (q 2) := rfl

@[simp] lemma gripperCom_snd (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    (gripperCom P q).2 = q 1 - (P.lg / 2) * Real.sin (q 2) := rfl

/-- Planar position `(x_c, z_c)` of the quadrotor carrier center of mass `c_c` in Figure 1 for
configuration `q = (x_e, z_e, θ, φ)`. -/
@[expose] noncomputable def carrierCom (P : AerialManipulatorParams) (q : Fin 4 → ℝ) : ℝ × ℝ :=
  (q 0 - P.lg * Real.cos (q 2) - P.lc * Real.cos (q 3 + q 2),
    q 1 - P.lg * Real.sin (q 2) - P.lc * Real.sin (q 3 + q 2))

lemma carrierCom_def (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    carrierCom P q =
      (q 0 - P.lg * Real.cos (q 2) - P.lc * Real.cos (q 3 + q 2),
        q 1 - P.lg * Real.sin (q 2) - P.lc * Real.sin (q 3 + q 2)) := rfl

@[simp] lemma carrierCom_fst (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    (carrierCom P q).1 = q 0 - P.lg * Real.cos (q 2) - P.lc * Real.cos (q 3 + q 2) := rfl

@[simp] lemma carrierCom_snd (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    (carrierCom P q).2 = q 1 - P.lg * Real.sin (q 2) - P.lc * Real.sin (q 3 + q 2) := rfl

/-- Configuration flat output `(y^1, y^2, y^3) = (x_e - r_e cos(φ + θ), z_e - r_e sin(φ + θ), θ)`
of the planar aerial manipulator. -/
@[expose] noncomputable def aerialManipulatorFlatOutput (P : AerialManipulatorParams)
    (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![q 0 - P.re * Real.cos (q 3 + q 2), q 1 - P.re * Real.sin (q 3 + q 2), q 2]

lemma aerialManipulatorFlatOutput_def (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    aerialManipulatorFlatOutput P q =
      ![q 0 - P.re * Real.cos (q 3 + q 2), q 1 - P.re * Real.sin (q 3 + q 2), q 2] := rfl

@[simp] lemma aerialManipulatorFlatOutput_zero (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    aerialManipulatorFlatOutput P q 0 = q 0 - P.re * Real.cos (q 3 + q 2) := rfl

@[simp] lemma aerialManipulatorFlatOutput_one (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    aerialManipulatorFlatOutput P q 1 = q 1 - P.re * Real.sin (q 3 + q 2) := rfl

@[simp] lemma aerialManipulatorFlatOutput_two (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    aerialManipulatorFlatOutput P q 2 = q 2 := rfl

/-- The total center of mass of the planar aerial manipulator equals the flat output position
`(y^1, y^2)` shifted along the gripper link by `P.cgOffset`. -/
theorem totalCom_eq_flatOutput_sub_cgOffset (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    (P.mg * (gripperCom P q).1 + P.mc * (carrierCom P q).1) / P.totalMass =
      aerialManipulatorFlatOutput P q 0 - P.cgOffset * Real.cos (q 2) ∧
    (P.mg * (gripperCom P q).2 + P.mc * (carrierCom P q).2) / P.totalMass =
      aerialManipulatorFlatOutput P q 1 - P.cgOffset * Real.sin (q 2) := by
  have hm : P.mg + P.mc ≠ 0 := P.totalMass_pos.ne'
  simp only [gripperCom_fst, gripperCom_snd, carrierCom_fst, carrierCom_snd,
    aerialManipulatorFlatOutput_zero, aerialManipulatorFlatOutput_one,
    AerialManipulatorParams.totalMass_def, AerialManipulatorParams.re_def,
    AerialManipulatorParams.cgOffset_def]
  constructor <;> · field_simp; ring

/-- The configuration flat output map is `C^∞` on all of `ℝ^4`. -/
theorem smooth_aerialManipulatorFlatOutput (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorFlatOutput P) Set.univ := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).sub
      (contDiff_const.mul (Real.contDiff_cos.comp
        ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).add
          (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2))))).contDiffOn
  · exact ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).sub
      (contDiff_const.mul (Real.contDiff_sin.comp
        ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).add
          (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2))))).contDiffOn
  · exact (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2).contDiffOn

end PlanarKinematics

/-! ### 2. Classical 4-DOF Lagrangian System -/

section ClassicalLagrangianModel

/-- Symmetric `4 × 4` Riemannian kinetic energy metric `g(q)` of the planar aerial manipulator for
`q = (x_e, z_e, θ, φ)`. -/
@[expose] noncomputable def aerialManipulatorMetric (P : AerialManipulatorParams)
    (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
  let a2 := P.mc * P.lc
  let ith := P.Jg + P.Jc + P.mg * (P.lg / 2) ^ 2 +
    P.mc * (P.lg ^ 2 + P.lc ^ 2 + 2 * P.lg * P.lc * Real.cos (q 3))
  let ithp := P.Jc + P.mc * (P.lc ^ 2 + P.lg * P.lc * Real.cos (q 3))
  let iph := P.Jc + P.mc * P.lc ^ 2
  ![![P.totalMass, 0, a1 * Real.sin (q 2) + a2 * Real.sin (q 3 + q 2), a2 * Real.sin (q 3 + q 2)],
    ![0, P.totalMass, -a1 * Real.cos (q 2) - a2 * Real.cos (q 3 + q 2), -a2 * Real.cos (q 3 + q 2)],
    ![a1 * Real.sin (q 2) + a2 * Real.sin (q 3 + q 2),
      -a1 * Real.cos (q 2) - a2 * Real.cos (q 3 + q 2), ith, ithp],
    ![a2 * Real.sin (q 3 + q 2), -a2 * Real.cos (q 3 + q 2), ithp, iph]]

lemma aerialManipulatorMetric_def (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    aerialManipulatorMetric P q =
      let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
      let a2 := P.mc * P.lc
      let ith := P.Jg + P.Jc + P.mg * (P.lg / 2) ^ 2 +
        P.mc * (P.lg ^ 2 + P.lc ^ 2 + 2 * P.lg * P.lc * Real.cos (q 3))
      let ithp := P.Jc + P.mc * (P.lc ^ 2 + P.lg * P.lc * Real.cos (q 3))
      let iph := P.Jc + P.mc * P.lc ^ 2
      ![![P.totalMass, 0, a1 * Real.sin (q 2) + a2 * Real.sin (q 3 + q 2),
          a2 * Real.sin (q 3 + q 2)],
        ![0, P.totalMass, -a1 * Real.cos (q 2) - a2 * Real.cos (q 3 + q 2),
          -a2 * Real.cos (q 3 + q 2)],
        ![a1 * Real.sin (q 2) + a2 * Real.sin (q 3 + q 2),
          -a1 * Real.cos (q 2) - a2 * Real.cos (q 3 + q 2), ith, ithp],
        ![a2 * Real.sin (q 3 + q 2), -a2 * Real.cos (q 3 + q 2), ithp, iph]] := rfl

@[simp] lemma aerialManipulatorMetric_transpose (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    (aerialManipulatorMetric P q)ᵀ = aerialManipulatorMetric P q := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Sum-of-squares expansion of the kinetic quadratic form `vᵀ g(q) v`. -/
theorem aerialManipulatorMetric_dotProduct_mulVec (P : AerialManipulatorParams)
    (q v : Fin 4 → ℝ) :
    v ⬝ᵥ (aerialManipulatorMetric P q *ᵥ v) =
      P.mg * ((v 0 + (P.lg / 2) * Real.sin (q 2) * v 2) ^ 2 +
        (v 1 - (P.lg / 2) * Real.cos (q 2) * v 2) ^ 2) +
      P.mc * ((v 0 + P.lg * Real.sin (q 2) * v 2 +
          P.lc * Real.sin (q 3 + q 2) * (v 2 + v 3)) ^ 2 +
        (v 1 - P.lg * Real.cos (q 2) * v 2 -
          P.lc * Real.cos (q 3 + q 2) * (v 2 + v 3)) ^ 2) +
      P.Jg * v 2 ^ 2 + P.Jc * (v 2 + v 3) ^ 2 := by
  have hcos : Real.cos (q 3) =
      Real.cos (q 3 + q 2) * Real.cos (q 2) + Real.sin (q 3 + q 2) * Real.sin (q 2) := by
    rw [← Real.cos_sub]; congr 1; ring
  have hsc2 : Real.sin (q 2) ^ 2 + Real.cos (q 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (q 2)
  have hsc32 : Real.sin (q 3 + q 2) ^ 2 + Real.cos (q 3 + q 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (q 3 + q 2)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, aerialManipulatorMetric_def,
    AerialManipulatorParams.totalMass_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply]
  rw [hcos]
  linear_combination
    -((P.mg * ((1 : ℝ) / 4) * P.lg ^ 2 * v 2 ^ 2 + P.mc * P.lg ^ 2 * v 2 ^ 2) * hsc2 +
      (P.mc * P.lc ^ 2 * (v 2 + v 3) ^ 2) * hsc32)

/-- The `4 × 4` kinetic energy metric `aerialManipulatorMetric P q` is positive definite for
every configuration `q`. -/
theorem aerialManipulatorMetric_posDef (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    (aerialManipulatorMetric P q).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian], fun v hv ↦ ?_⟩
  simp only [star_trivial, aerialManipulatorMetric_dotProduct_mulVec]
  have hmg := P.mg_pos; have hmc := P.mc_pos; have hJg := P.Jg_pos; have hJc := P.Jc_pos
  set s1 := (v 0 + (P.lg / 2) * Real.sin (q 2) * v 2) ^ 2 +
    (v 1 - (P.lg / 2) * Real.cos (q 2) * v 2) ^ 2
  set s2 := (v 0 + P.lg * Real.sin (q 2) * v 2 + P.lc * Real.sin (q 3 + q 2) * (v 2 + v 3)) ^ 2 +
    (v 1 - P.lg * Real.cos (q 2) * v 2 - P.lc * Real.cos (q 3 + q 2) * (v 2 + v 3)) ^ 2
  have hs1 : 0 ≤ s1 := by positivity
  have hs2 : 0 ≤ s2 := by positivity
  have hnonneg : 0 ≤ P.mg * s1 + P.mc * s2 + P.Jg * v 2 ^ 2 + P.Jc * (v 2 + v 3) ^ 2 := by
    positivity
  refine lt_of_le_of_ne hnonneg fun heq ↦ hv ?_
  symm at heq
  have hv2 : v 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (by nlinarith [sq_nonneg (v 2 + v 3)])).resolve_left hJg.ne')
  have hv23 : v 2 + v 3 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by nlinarith)).resolve_left hJc.ne')
  have hv3 : v 3 = 0 := by linarith
  have hs10 : s1 = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_left hmg.ne'
  simp only [s1, hv2, mul_zero, add_zero, sub_zero] at hs10
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
  ext i; fin_cases i <;> assumption

/-- Every entry `(i, j)` of `aerialManipulatorMetric P` is `C^∞` on `ℝ^4`. -/
lemma smooth_aerialManipulatorMetric (P : AerialManipulatorParams) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun q ↦ aerialManipulatorMetric P q i j) Set.univ := by
  fin_cases i <;> fin_cases j
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ P.totalMass) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin (q 2) +
        P.mc * P.lc * Real.sin (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      P.mc * P.lc * Real.sin (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ P.totalMass) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      -(P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos (q 2) -
        P.mc * P.lc * Real.cos (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      -(P.mc * P.lc) * Real.cos (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin (q 2) +
        P.mc * P.lc * Real.sin (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      -(P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos (q 2) -
        P.mc * P.lc * Real.cos (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      P.Jg + P.Jc + P.mg * (P.lg / 2) ^ 2 +
        P.mc * (P.lg ^ 2 + P.lc ^ 2 + 2 * P.lg * P.lc * Real.cos (q 3))) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      P.Jc + P.mc * (P.lc ^ 2 + P.lg * P.lc * Real.cos (q 3))) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      P.mc * P.lc * Real.sin (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      -(P.mc * P.lc) * Real.cos (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      P.Jc + P.mc * (P.lc ^ 2 + P.lg * P.lc * Real.cos (q 3))) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦
      P.Jc + P.mc * P.lc ^ 2) Set.univ)

/-- Gravitational potential energy `V(q) = m_g g z_g + m_c g z_c` of the planar aerial
manipulator. -/
@[expose] noncomputable def aerialManipulatorPotential (P : AerialManipulatorParams)
    (q : Fin 4 → ℝ) : ℝ :=
  P.mg * P.grav * (gripperCom P q).2 + P.mc * P.grav * (carrierCom P q).2

lemma aerialManipulatorPotential_def (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    aerialManipulatorPotential P q =
      P.mg * P.grav * (gripperCom P q).2 + P.mc * P.grav * (carrierCom P q).2 := rfl

/-- The gravitational potential `aerialManipulatorPotential P` is `C^∞` on `ℝ^4`. -/
theorem smooth_aerialManipulatorPotential (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorPotential P) Set.univ := by
  have heq : aerialManipulatorPotential P = fun q ↦
      P.mg * P.grav * (q 1 - (P.lg / 2) * Real.sin (q 2)) +
        P.mc * P.grav * (q 1 - P.lg * Real.sin (q 2) - P.lc * Real.sin (q 3 + q 2)) := by
    ext q; simp [aerialManipulatorPotential_def]
  rw [heq]; fun_prop

/-- Exact coordinate gradient `∇V(q)` of the gravitational potential. -/
theorem coordGrad_aerialManipulatorPotential (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q =
      ![0, P.totalMass * P.grav,
        -(P.mg * (P.lg / 2) + P.mc * P.lg) * P.grav * Real.cos (q 2) -
          P.mc * P.lc * P.grav * Real.cos (q 3 + q 2),
        -P.mc * P.lc * P.grav * Real.cos (q 3 + q 2)] := by
  set a1 := P.mg * (P.lg / 2) + P.mc * P.lg
  set a2 := P.mc * P.lc
  have hV : aerialManipulatorPotential P = fun x : Fin 4 → ℝ ↦
      P.totalMass * P.grav * x 1 - a1 * P.grav * Real.sin (x 2) -
        a2 * P.grav * Real.sin (x 3 + x 2) := by
    ext x
    simp [aerialManipulatorPotential_def, AerialManipulatorParams.totalMass_def, a1, a2]
    ring
  ext i; rw [AdjointSensitivity.coordGrad_apply, hV]
  let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ P.totalMass * P.grav * x 1)
      ((P.totalMass * P.grav) • π 1) q :=
    ((π 1).hasFDerivAt (x := q)).const_mul (P.totalMass * P.grav)
  have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ a1 * P.grav * Real.sin (x 2))
      ((a1 * P.grav) • (Real.cos (q 2) • π 2)) q :=
    (((Real.hasDerivAt_sin (q 2)).comp_hasFDerivAt q ((π 2).hasFDerivAt (x := q))).const_mul
      (a1 * P.grav))
  have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ a2 * P.grav * Real.sin (x 3 + x 2))
      ((a2 * P.grav) • (Real.cos (q 3 + q 2) • (π 3 + π 2))) q :=
    (((Real.hasDerivAt_sin (q 3 + q 2)).comp_hasFDerivAt q
      ((π 3 + π 2).hasFDerivAt (x := q))).const_mul (a2 * P.grav))
  have hd : HasFDerivAt (fun x : Fin 4 → ℝ ↦
      P.totalMass * P.grav * x 1 - a1 * P.grav * Real.sin (x 2) -
        a2 * P.grav * Real.sin (x 3 + x 2))
      ((P.totalMass * P.grav) • π 1 - (a1 * P.grav) • (Real.cos (q 2) • π 2) -
        (a2 * P.grav) • (Real.cos (q 3 + q 2) • (π 3 + π 2))) q :=
    (h1.sub h2).sub h3
  rw [hd.fderiv]
  fin_cases i
  · simp [π]
  · simp [π]
  · simp [π, a1, a2]; ring
  · simp [π, a2]

/-- Input wrench matrix `G(q) : Matrix (Fin 4) (Fin 3) ℝ` mapping `(F_1, F_2, τ)` to generalized
forces along `q = (x_e, z_e, θ, φ)`. -/
@[expose] noncomputable def aerialManipulatorInputMatrix (P : AerialManipulatorParams)
    (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  ![![Real.cos (q 3 + q 2), Real.cos (q 3 + q 2), 0],
    ![Real.sin (q 3 + q 2), Real.sin (q 3 + q 2), 0],
    ![-P.lg * Real.sin (q 3) - P.lr, -P.lg * Real.sin (q 3) + P.lr, 0],
    ![-P.lr, P.lr, 1]]

lemma aerialManipulatorInputMatrix_def (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    aerialManipulatorInputMatrix P q =
      ![![Real.cos (q 3 + q 2), Real.cos (q 3 + q 2), 0],
        ![Real.sin (q 3 + q 2), Real.sin (q 3 + q 2), 0],
        ![-P.lg * Real.sin (q 3) - P.lr, -P.lg * Real.sin (q 3) + P.lr, 0],
        ![-P.lr, P.lr, 1]] := rfl

/-- Every entry `(i, j)` of `aerialManipulatorInputMatrix P` is `C^∞` on `ℝ^4`. -/
lemma smooth_aerialManipulatorInputMatrix (P : AerialManipulatorParams)
    (i : Fin 4) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun q ↦ aerialManipulatorInputMatrix P q i j) Set.univ := by
  fin_cases i <;> fin_cases j
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦ Real.cos (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦ Real.cos (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦ Real.sin (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦ Real.sin (q 3 + q 2)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      -P.lg * Real.sin (q 3) - P.lr) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦
      -P.lg * Real.sin (q 3) + P.lr) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ -P.lr) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ P.lr) Set.univ)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun _ : Fin 4 → ℝ ↦ (1 : ℝ)) Set.univ)

/-- The `4 × 3` input wrench matrix `aerialManipulatorInputMatrix P q` has full column rank `3`
at every configuration `q`. -/
theorem aerialManipulatorInputMatrix_rank (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    (aerialManipulatorInputMatrix P q).rank = 3 := by
  let G := aerialManipulatorInputMatrix P q
  have hinj : Function.Injective (Matrix.mulVecLin G) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have h0 : Real.cos (q 3 + q 2) * (w 0 + w 1) = 0 := by
      have := congr_fun hw 0
      simp [G, aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        at this
      linarith
    have h1 : Real.sin (q 3 + q 2) * (w 0 + w 1) = 0 := by
      have := congr_fun hw 1
      simp [G, aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        at this
      linarith
    have h2 : -P.lg * Real.sin (q 3) * (w 0 + w 1) + P.lr * (w 1 - w 0) = 0 := by
      have := congr_fun hw 2
      simp [G, aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        at this
      linarith
    have h3 : -P.lr * w 0 + P.lr * w 1 + w 2 = 0 := by
      have := congr_fun hw 3
      simp [G, aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        at this
      linarith
    have hsum : w 0 + w 1 = 0 := by
      calc w 0 + w 1 = (Real.cos (q 3 + q 2) ^ 2 + Real.sin (q 3 + q 2) ^ 2) * (w 0 + w 1) := by
            rw [Real.cos_sq_add_sin_sq, one_mul]
        _ = Real.cos (q 3 + q 2) * (Real.cos (q 3 + q 2) * (w 0 + w 1)) +
            Real.sin (q 3 + q 2) * (Real.sin (q 3 + q 2) * (w 0 + w 1)) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hdiff : w 1 - w 0 = 0 := by
      rw [hsum, mul_zero, zero_add] at h2
      exact (mul_eq_zero.mp h2).resolve_left P.lr_pos.ne'
    have hw0 : w 0 = 0 := by linarith
    have hw1 : w 1 = 0 := by linarith
    have hw2 : w 2 = 0 := by rw [hw0, hw1] at h3; linarith
    ext i; fin_cases i <;> simp [hw0, hw1, hw2]
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin G)
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi,
    Fintype.card_fin] at hrk
  exact hrk

/-- Classical 4-DOF mechanical Lagrangian control system (`p = 4`, `m = 3`) for the planar
aerial manipulator. -/
@[expose] noncomputable def aerialManipulatorClassicalMech (P : AerialManipulatorParams) :
    MechanicalLagrangian 4 3 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  metric := aerialManipulatorMetric P
  smooth_metric := fun i j ↦ smooth_aerialManipulatorMetric P i j
  posDef_metric q _ := aerialManipulatorMetric_posDef P q
  potential := aerialManipulatorPotential P
  smooth_potential := smooth_aerialManipulatorPotential P
  inputMatrix := aerialManipulatorInputMatrix P
  smooth_inputMatrix := fun i j ↦ smooth_aerialManipulatorInputMatrix P i j

@[simp] theorem aerialManipulatorClassicalMech_domain (P : AerialManipulatorParams) :
    (aerialManipulatorClassicalMech P).domain = Set.univ := rfl

@[simp] theorem aerialManipulatorClassicalMech_metric (P : AerialManipulatorParams) :
    (aerialManipulatorClassicalMech P).metric = aerialManipulatorMetric P := rfl

@[simp] theorem aerialManipulatorClassicalMech_potential (P : AerialManipulatorParams) :
    (aerialManipulatorClassicalMech P).potential = aerialManipulatorPotential P := rfl

@[simp] theorem aerialManipulatorClassicalMech_inputMatrix (P : AerialManipulatorParams) :
    (aerialManipulatorClassicalMech P).inputMatrix = aerialManipulatorInputMatrix P := rfl

end ClassicalLagrangianModel

/-! ### 3. Generalized 3-DOF Dynamics -/

section GeneralizedDynamicsModel

/-- Reduced `3 × 3` kinetic energy mass matrix `M̃(θ, φ)` obtained as the leading principal
submatrix of `aerialManipulatorMetric P (x_e, z_e, θ, φ)` in `(x_e, z_e, θ)`. -/
@[expose] noncomputable def aerialManipulatorGenMass (P : AerialManipulatorParams) (θ φ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
  let a2 := P.mc * P.lc
  let ith := P.Jg + P.Jc + P.mg * (P.lg / 2) ^ 2 +
    P.mc * (P.lg ^ 2 + P.lc ^ 2 + 2 * P.lg * P.lc * Real.cos φ)
  ![![P.totalMass, 0, a1 * Real.sin θ + a2 * Real.sin (φ + θ)],
    ![0, P.totalMass, -a1 * Real.cos θ - a2 * Real.cos (φ + θ)],
    ![a1 * Real.sin θ + a2 * Real.sin (φ + θ), -a1 * Real.cos θ - a2 * Real.cos (φ + θ), ith]]

lemma aerialManipulatorGenMass_def (P : AerialManipulatorParams) (θ φ : ℝ) :
    aerialManipulatorGenMass P θ φ =
      let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
      let a2 := P.mc * P.lc
      let ith := P.Jg + P.Jc + P.mg * (P.lg / 2) ^ 2 +
        P.mc * (P.lg ^ 2 + P.lc ^ 2 + 2 * P.lg * P.lc * Real.cos φ)
      ![![P.totalMass, 0, a1 * Real.sin θ + a2 * Real.sin (φ + θ)],
        ![0, P.totalMass, -a1 * Real.cos θ - a2 * Real.cos (φ + θ)],
        ![a1 * Real.sin θ + a2 * Real.sin (φ + θ),
          -a1 * Real.cos θ - a2 * Real.cos (φ + θ), ith]] := rfl

/-- `aerialManipulatorGenMass P (q 2) (q 3)` is the `3 × 3` top-left principal submatrix of
`aerialManipulatorMetric P q`. -/
theorem aerialManipulatorGenMass_eq_submatrix (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    aerialManipulatorGenMass P (q 2) (q 3) =
      (aerialManipulatorMetric P q).submatrix Fin.castSucc Fin.castSucc := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The reduced `3 × 3` mass matrix `aerialManipulatorGenMass P θ φ` is positive definite for all
`(θ, φ)`. -/
theorem aerialManipulatorGenMass_posDef (P : AerialManipulatorParams) (θ φ : ℝ) :
    (aerialManipulatorGenMass P θ φ).PosDef := by
  have hsub := aerialManipulatorGenMass_eq_submatrix P ![0, 0, θ, φ]
  dsimp at hsub
  rw [hsub]
  exact (aerialManipulatorMetric_posDef P ![0, 0, θ, φ]).submatrix (Fin.castSucc_injective 3)

/-- Effective generalized force vector in `(x_e, z_e, θ)` after moving the `φ̈` inertial coupling
to the right-hand side. -/
@[expose] noncomputable def aerialManipulatorGenForce (P : AerialManipulatorParams)
    (x : Fin 6 → ℝ) (U : JetSpace 0 ![2, 0, 0]) : Fin 3 → ℝ :=
  fun j ↦
    let θ := x 2; let ωθ := x 5
    let φ := U ⟨0, ⟨0, by decide, by decide⟩⟩
    let dφ := U ⟨0, ⟨1, by decide, by decide⟩⟩
    let ddφ := U ⟨0, ⟨2, by decide, by decide⟩⟩
    let f1 := U ⟨1, ⟨0, by decide, by decide⟩⟩
    let f2 := U ⟨2, ⟨0, by decide, by decide⟩⟩
    let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
    let a2 := P.mc * P.lc
    let ithp := P.Jc + P.mc * (P.lc ^ 2 + P.lg * P.lc * Real.cos φ)
    match j with
    | 0 => (f1 + f2) * Real.cos (φ + θ) - a1 * Real.cos θ * ωθ ^ 2 -
        a2 * Real.cos (φ + θ) * (ωθ + dφ) ^ 2 - a2 * Real.sin (φ + θ) * ddφ
    | 1 => (f1 + f2) * Real.sin (φ + θ) - a1 * Real.sin θ * ωθ ^ 2 -
        a2 * Real.sin (φ + θ) * (ωθ + dφ) ^ 2 - P.totalMass * P.grav +
        a2 * Real.cos (φ + θ) * ddφ
    | 2 => (-P.lg * Real.sin φ - P.lr) * f1 + (-P.lg * Real.sin φ + P.lr) * f2 +
        P.mc * P.lg * P.lc * Real.sin φ * (2 * ωθ + dφ) * dφ +
        a1 * P.grav * Real.cos θ + a2 * P.grav * Real.cos (φ + θ) - ithp * ddφ

lemma aerialManipulatorGenForce_def (P : AerialManipulatorParams)
    (x : Fin 6 → ℝ) (U : JetSpace 0 ![2, 0, 0]) :
    aerialManipulatorGenForce P x U =
      fun j ↦
        let θ := x 2; let ωθ := x 5
        let φ := U ⟨0, ⟨0, by decide, by decide⟩⟩
        let dφ := U ⟨0, ⟨1, by decide, by decide⟩⟩
        let ddφ := U ⟨0, ⟨2, by decide, by decide⟩⟩
        let f1 := U ⟨1, ⟨0, by decide, by decide⟩⟩
        let f2 := U ⟨2, ⟨0, by decide, by decide⟩⟩
        let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
        let a2 := P.mc * P.lc
        let ithp := P.Jc + P.mc * (P.lc ^ 2 + P.lg * P.lc * Real.cos φ)
        match j with
        | 0 => (f1 + f2) * Real.cos (φ + θ) - a1 * Real.cos θ * ωθ ^ 2 -
            a2 * Real.cos (φ + θ) * (ωθ + dφ) ^ 2 - a2 * Real.sin (φ + θ) * ddφ
        | 1 => (f1 + f2) * Real.sin (φ + θ) - a1 * Real.sin θ * ωθ ^ 2 -
            a2 * Real.sin (φ + θ) * (ωθ + dφ) ^ 2 - P.totalMass * P.grav +
            a2 * Real.cos (φ + θ) * ddφ
        | 2 => (-P.lg * Real.sin φ - P.lr) * f1 + (-P.lg * Real.sin φ + P.lr) * f2 +
            P.mc * P.lg * P.lc * Real.sin φ * (2 * ωθ + dφ) * dφ +
            a1 * P.grav * Real.cos θ + a2 * P.grav * Real.cos (φ + θ) - ithp * ddφ := rfl

/-- Right-hand side vector field of the generalized 3-DOF planar aerial manipulator dynamics
with state `(x_e, z_e, θ, v_{x_e}, v_{z_e}, ω_θ)` and input
`(φ, F_1, F_2)`. -/
@[expose] noncomputable def aerialManipulatorGenRhs (P : AerialManipulatorParams)
    (x : Fin 6 → ℝ) (U : JetSpace 0 ![2, 0, 0]) : Fin 6 → ℝ :=
  fun i ↦ match i with
    | 0 => x 3
    | 1 => x 4
    | 2 => x 5
    | 3 => ((aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩))⁻¹ *ᵥ
        aerialManipulatorGenForce P x U) 0
    | 4 => ((aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩))⁻¹ *ᵥ
        aerialManipulatorGenForce P x U) 1
    | 5 => ((aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩))⁻¹ *ᵥ
        aerialManipulatorGenForce P x U) 2

lemma aerialManipulatorGenRhs_def (P : AerialManipulatorParams)
    (x : Fin 6 → ℝ) (U : JetSpace 0 ![2, 0, 0]) :
    aerialManipulatorGenRhs P x U =
      fun i ↦ match i with
        | 0 => x 3
        | 1 => x 4
        | 2 => x 5
        | 3 => ((aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩))⁻¹ *ᵥ
            aerialManipulatorGenForce P x U) 0
        | 4 => ((aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩))⁻¹ *ᵥ
            aerialManipulatorGenForce P x U) 1
        | 5 => ((aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩))⁻¹ *ᵥ
            aerialManipulatorGenForce P x U) 2 := rfl

private lemma coordGrad_const_zero (q : Fin 4 → ℝ) (l : Fin 4) (c : ℝ) :
    AdjointSensitivity.coordGrad (fun _ : Fin 4 → ℝ ↦ c) q l = 0 := by
  rw [AdjointSensitivity.coordGrad_const]; rfl

private lemma coordGrad_sin2 (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ Real.sin (y 2)) q l =
      if l = 2 then Real.cos (q 2) else 0 := by
  let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.sin (y 2))
      ((Real.cos (q 2)) • π 2) q := by
    change HasFDerivAt (Real.sin ∘ ⇑(π 2)) ((Real.cos (q 2)) • π 2) q
    exact (Real.hasDerivAt_sin (q 2)).comp_hasFDerivAt q ((π 2).hasFDerivAt (x := q))
  rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]
  fin_cases l <;> simp [π]

private lemma coordGrad_cos2 (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ Real.cos (y 2)) q l =
      if l = 2 then -Real.sin (q 2) else 0 := by
  let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.cos (y 2))
      ((-Real.sin (q 2)) • π 2) q := by
    change HasFDerivAt (Real.cos ∘ ⇑(π 2)) ((-Real.sin (q 2)) • π 2) q
    exact (Real.hasDerivAt_cos (q 2)).comp_hasFDerivAt q ((π 2).hasFDerivAt (x := q))
  rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]
  fin_cases l <;> simp [π]

private lemma coordGrad_sin32 (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ Real.sin (y 3 + y 2)) q l =
      if l = 2 ∨ l = 3 then Real.cos (q 3 + q 2) else 0 := by
  let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.sin (y 3 + y 2))
      ((Real.cos (q 3 + q 2)) • (π 3 + π 2)) q := by
    change HasFDerivAt (Real.sin ∘ ⇑(π 3 + π 2)) ((Real.cos (q 3 + q 2)) • (π 3 + π 2)) q
    exact (Real.hasDerivAt_sin (q 3 + q 2)).comp_hasFDerivAt q ((π 3 + π 2).hasFDerivAt (x := q))
  rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]
  fin_cases l <;> simp [π]

private lemma coordGrad_cos32 (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ Real.cos (y 3 + y 2)) q l =
      if l = 2 ∨ l = 3 then -Real.sin (q 3 + q 2) else 0 := by
  let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.cos (y 3 + y 2))
      ((-Real.sin (q 3 + q 2)) • (π 3 + π 2)) q := by
    change HasFDerivAt (Real.cos ∘ ⇑(π 3 + π 2)) ((-Real.sin (q 3 + q 2)) • (π 3 + π 2)) q
    exact (Real.hasDerivAt_cos (q 3 + q 2)).comp_hasFDerivAt q ((π 3 + π 2).hasFDerivAt (x := q))
  rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]
  fin_cases l <;> simp [π]

private lemma coordGrad_cos3 (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ Real.cos (y 3)) q l =
      if l = 3 then -Real.sin (q 3) else 0 := by
  let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.cos (y 3))
      ((-Real.sin (q 3)) • π 3) q := by
    change HasFDerivAt (Real.cos ∘ ⇑(π 3)) ((-Real.sin (q 3)) • π 3) q
    exact (Real.hasDerivAt_cos (q 3)).comp_hasFDerivAt q ((π 3).hasFDerivAt (x := q))
  rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]
  fin_cases l <;> simp [π]

private lemma coordGrad_metric_02 (P : AerialManipulatorParams) (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y 0 2) q l =
      if l = 2 then (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos (q 2) +
          P.mc * P.lc * Real.cos (q 3 + q 2)
      else if l = 3 then P.mc * P.lc * Real.cos (q 3 + q 2) else 0 := by
  have heq : (fun y ↦ aerialManipulatorMetric P y 0 2) = fun y ↦
      (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin (y 2) +
        (P.mc * P.lc) * Real.sin (y 3 + y 2) := rfl
  rw [heq, AdjointSensitivity.coordGrad_add (by fun_prop) (by fun_prop),
    AdjointSensitivity.coordGrad_const_mul _ (by fun_prop),
    AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordGrad_sin2, coordGrad_sin32]
  fin_cases l <;> simp

private lemma coordGrad_metric_03 (P : AerialManipulatorParams) (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y 0 3) q l =
      if l = 2 ∨ l = 3 then P.mc * P.lc * Real.cos (q 3 + q 2) else 0 := by
  have heq : (fun y ↦ aerialManipulatorMetric P y 0 3) = fun y ↦
      (P.mc * P.lc) * Real.sin (y 3 + y 2) := rfl
  rw [heq, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
  simp only [Pi.smul_apply, smul_eq_mul, coordGrad_sin32]
  fin_cases l <;> simp

private lemma coordGrad_metric_12 (P : AerialManipulatorParams) (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y 1 2) q l =
      if l = 2 then (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin (q 2) +
          P.mc * P.lc * Real.sin (q 3 + q 2)
      else if l = 3 then P.mc * P.lc * Real.sin (q 3 + q 2) else 0 := by
  have heq : (fun y ↦ aerialManipulatorMetric P y 1 2) = fun y ↦
      -(P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos (y 2) -
        (P.mc * P.lc) * Real.cos (y 3 + y 2) := rfl
  rw [heq, AdjointSensitivity.coordGrad_sub (by fun_prop) (by fun_prop),
    AdjointSensitivity.coordGrad_const_mul _ (by fun_prop),
    AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordGrad_cos2, coordGrad_cos32]
  fin_cases l <;> simp ; ring

private lemma coordGrad_metric_13 (P : AerialManipulatorParams) (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y 1 3) q l =
      if l = 2 ∨ l = 3 then P.mc * P.lc * Real.sin (q 3 + q 2) else 0 := by
  have heq : (fun y ↦ aerialManipulatorMetric P y 1 3) = fun y ↦
      -(P.mc * P.lc) * Real.cos (y 3 + y 2) := rfl
  rw [heq, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
  simp only [Pi.smul_apply, smul_eq_mul, coordGrad_cos32]
  fin_cases l <;> simp

private lemma coordGrad_metric_22 (P : AerialManipulatorParams) (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y 2 2) q l =
      if l = 3 then -2 * P.mc * P.lg * P.lc * Real.sin (q 3) else 0 := by
  have heq : (fun y ↦ aerialManipulatorMetric P y 2 2) = fun y ↦
      (P.Jg + P.Jc + P.mg * (P.lg / 2) ^ 2 + P.mc * (P.lg ^ 2 + P.lc ^ 2)) +
        (P.mc * (2 * P.lg * P.lc)) * Real.cos (y 3) := by
    ext y; simp [aerialManipulatorMetric_def]; ring
  rw [heq, AdjointSensitivity.coordGrad_add (by fun_prop) (by fun_prop),
    AdjointSensitivity.coordGrad_const, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, coordGrad_cos3]
  fin_cases l
  · simp
  · simp
  · simp
  · split_ifs
    · ring
    · simp

private lemma coordGrad_metric_23 (P : AerialManipulatorParams) (q : Fin 4 → ℝ) (l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y 2 3) q l =
      if l = 3 then -P.mc * P.lg * P.lc * Real.sin (q 3) else 0 := by
  have heq : (fun y ↦ aerialManipulatorMetric P y 2 3) = fun y ↦
      (P.Jc + P.mc * P.lc ^ 2) + (P.mc * (P.lg * P.lc)) * Real.cos (y 3) := by
    ext y; simp [aerialManipulatorMetric_def]; ring
  rw [heq, AdjointSensitivity.coordGrad_add (by fun_prop) (by fun_prop),
    AdjointSensitivity.coordGrad_const, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, coordGrad_cos3]
  fin_cases l
  · simp
  · simp
  · simp
  · split_ifs
    · ring
    · simp

private lemma coordGrad_metric_symm (P : AerialManipulatorParams) (q : Fin 4 → ℝ)
    (i k l : Fin 4) :
    AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y i k) q l =
      AdjointSensitivity.coordGrad (fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y k i) q l := by
  have heq : (fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y i k) =
      fun y : Fin 4 → ℝ ↦ aerialManipulatorMetric P y k i := by
    ext y; exact congr_fun (congr_fun (aerialManipulatorMetric_transpose P y) k) i
  rw [heq]

private lemma coriolisVec_aerialManipulator_rows (P : AerialManipulatorParams)
    (q v : Fin 4 → ℝ) :
    (aerialManipulatorClassicalMech P).coriolisVec q v 0 =
      (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos (q 2) * v 2 ^ 2 +
        P.mc * P.lc * Real.cos (q 3 + q 2) * (v 2 + v 3) ^ 2 ∧
    (aerialManipulatorClassicalMech P).coriolisVec q v 1 =
      (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin (q 2) * v 2 ^ 2 +
        P.mc * P.lc * Real.sin (q 3 + q 2) * (v 2 + v 3) ^ 2 ∧
    (aerialManipulatorClassicalMech P).coriolisVec q v 2 =
      -P.mc * P.lg * P.lc * Real.sin (q 3) * (2 * v 2 + v 3) * v 3 := by
  have h00 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 0) q l = 0 :=
    fun l ↦ coordGrad_const_zero q l P.totalMass
  have h01 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 1) q l = 0 :=
    fun l ↦ coordGrad_const_zero q l 0
  have h11 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 1 1) q l = 0 :=
    fun l ↦ coordGrad_const_zero q l P.totalMass
  have h33 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 3 3) q l = 0 :=
    fun l ↦ coordGrad_const_zero q l (P.Jc + P.mc * P.lc ^ 2)
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [aerialManipulatorClassicalMech_metric, MechanicalLagrangian.coriolisVec_apply,
       Fin.sum_univ_four, coordGrad_metric_symm P q 1 0, coordGrad_metric_symm P q 2 0,
       coordGrad_metric_symm P q 2 1, coordGrad_metric_symm P q 3 0,
       coordGrad_metric_symm P q 3 1, coordGrad_metric_symm P q 3 2,
       h00, h01, h11, h33, coordGrad_metric_02, coordGrad_metric_03,
       coordGrad_metric_12, coordGrad_metric_13, coordGrad_metric_22, coordGrad_metric_23]
     norm_num; ring)

/-- The generalized 3-DOF acceleration vector field solves the first three rows of the classical
4-DOF Euler-Lagrange equations with `φ` treated as an input. -/
theorem aerialManipulatorGenRhs_eq_classical (P : AerialManipulatorParams)
    (x : Fin 6 → ℝ) (U : JetSpace 0 ![2, 0, 0]) :
    let φ := U ⟨0, ⟨0, by decide, by decide⟩⟩
    let dφ := U ⟨0, ⟨1, by decide, by decide⟩⟩
    let ddφ := U ⟨0, ⟨2, by decide, by decide⟩⟩
    let q : Fin 4 → ℝ := ![x 0, x 1, x 2, φ]
    let v : Fin 4 → ℝ := ![x 3, x 4, x 5, dφ]
    let u : Fin 3 → ℝ :=
      ![U ⟨1, ⟨0, by decide, by decide⟩⟩, U ⟨2, ⟨0, by decide, by decide⟩⟩, 0]
    aerialManipulatorGenMass P (x 2) φ *ᵥ
        ![aerialManipulatorGenRhs P x U 3, aerialManipulatorGenRhs P x U 4,
          aerialManipulatorGenRhs P x U 5] =
      fun i : Fin 3 ↦
        ((aerialManipulatorClassicalMech P).inputMatrix q *ᵥ u -
          (aerialManipulatorClassicalMech P).coriolisVec q v -
          AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q -
          aerialManipulatorMetric P q *ᵥ ![0, 0, 0, ddφ]) i.castSucc := by
  dsimp only
  have hunit : IsUnit (aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩)) :=
    (aerialManipulatorGenMass_posDef P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩)).isUnit
  have hdet :
      IsUnit (aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hvec : ![aerialManipulatorGenRhs P x U 3, aerialManipulatorGenRhs P x U 4,
      aerialManipulatorGenRhs P x U 5] =
      (aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩))⁻¹ *ᵥ
        aerialManipulatorGenForce P x U := by
    ext i; fin_cases i <;> rfl
  rw [hvec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  obtain ⟨hc0, hc1, hc2⟩ := coriolisVec_aerialManipulator_rows P
    ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩]
    ![x 3, x 4, x 5, U ⟨0, ⟨1, by decide, by decide⟩⟩]
  have hgrad := coordGrad_aerialManipulatorPotential P
    ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩]
  ext i
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  fin_cases i
  · change aerialManipulatorGenForce P x U 0 =
        ((aerialManipulatorClassicalMech P).inputMatrix
          ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] *ᵥ
            ![U ⟨1, ⟨0, by decide, by decide⟩⟩, U ⟨2, ⟨0, by decide, by decide⟩⟩, 0]) 0 -
        (aerialManipulatorClassicalMech P).coriolisVec
          ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩]
          ![x 3, x 4, x 5, U ⟨0, ⟨1, by decide, by decide⟩⟩] 0 -
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P)
          ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] 0 -
        (aerialManipulatorMetric P ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] *ᵥ
          ![0, 0, 0, U ⟨0, ⟨2, by decide, by decide⟩⟩]) 0
    rw [hc0, hgrad]
    simp only [aerialManipulatorGenForce_def, aerialManipulatorClassicalMech_inputMatrix,
      aerialManipulatorInputMatrix_def, aerialManipulatorMetric_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    ring
  · change aerialManipulatorGenForce P x U 1 =
        ((aerialManipulatorClassicalMech P).inputMatrix
          ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] *ᵥ
            ![U ⟨1, ⟨0, by decide, by decide⟩⟩, U ⟨2, ⟨0, by decide, by decide⟩⟩, 0]) 1 -
        (aerialManipulatorClassicalMech P).coriolisVec
          ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩]
          ![x 3, x 4, x 5, U ⟨0, ⟨1, by decide, by decide⟩⟩] 1 -
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P)
          ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] 1 -
        (aerialManipulatorMetric P ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] *ᵥ
          ![0, 0, 0, U ⟨0, ⟨2, by decide, by decide⟩⟩]) 1
    rw [hc1, hgrad]
    simp only [aerialManipulatorGenForce_def, aerialManipulatorClassicalMech_inputMatrix,
      aerialManipulatorInputMatrix_def, aerialManipulatorMetric_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    ring
  · change aerialManipulatorGenForce P x U 2 =
        ((aerialManipulatorClassicalMech P).inputMatrix
          ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] *ᵥ
            ![U ⟨1, ⟨0, by decide, by decide⟩⟩, U ⟨2, ⟨0, by decide, by decide⟩⟩, 0]) 2 -
        (aerialManipulatorClassicalMech P).coriolisVec
          ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩]
          ![x 3, x 4, x 5, U ⟨0, ⟨1, by decide, by decide⟩⟩] 2 -
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P)
          ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] 2 -
        (aerialManipulatorMetric P ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] *ᵥ
          ![0, 0, 0, U ⟨0, ⟨2, by decide, by decide⟩⟩]) 2
    rw [hc2, hgrad]
    simp only [aerialManipulatorGenForce_def, aerialManipulatorClassicalMech_inputMatrix,
      aerialManipulatorInputMatrix_def, aerialManipulatorMetric_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    ring

/-- Smoothness of the generalized 3-DOF acceleration vector field `aerialManipulatorGenRhs P`
on all of `(Fin 6 → ℝ) × JetSpace 0 ![2, 0, 0]`. -/
theorem smooth_aerialManipulatorGenRhs (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (Function.uncurry (aerialManipulatorGenRhs P)) Set.univ := by
  let M : (Fin 6 → ℝ) × JetSpace 0 ![2, 0, 0] → Matrix (Fin 3) (Fin 3) ℝ :=
    fun p ↦ aerialManipulatorGenMass P (p.1 2) (p.2 ⟨0, ⟨0, by decide, by decide⟩⟩)
  have hM_entry : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun p ↦ M p i j) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      (simp only [M, aerialManipulatorGenMass_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
       fun_prop)
  have hdet : ContDiff ℝ ∞ (fun p ↦ (M p).det) := by
    simp only [Matrix.det_fin_three]; fun_prop
  have hadj : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun p ↦ (M p).adjugate i j) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
        Pi.single_apply, Fin.isValue] <;>
      norm_num <;> fun_prop
  have hinv_entry : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun p ↦ (M p)⁻¹ i j) := fun i j ↦ by
    have heq : (fun p ↦ (M p)⁻¹ i j) = fun p ↦ (M p).adjugate i j / (M p).det := by
      ext p
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]
    rw [heq]
    exact (hadj i j).div hdet fun p ↦
      (aerialManipulatorGenMass_posDef P (p.1 2)
        (p.2 ⟨0, ⟨0, by decide, by decide⟩⟩)).det_pos.ne'
  have hforce : ∀ j : Fin 3,
      ContDiff ℝ ∞ (fun p : (Fin 6 → ℝ) × JetSpace 0 ![2, 0, 0] ↦
        aerialManipulatorGenForce P p.1 p.2 j) := fun j ↦ by
    fin_cases j <;> simp only [aerialManipulatorGenForce_def] <;> fun_prop
  have hinv_mul : ∀ r : Fin 3,
      ContDiff ℝ ∞ (fun p : (Fin 6 → ℝ) × JetSpace 0 ![2, 0, 0] ↦
        ((M p)⁻¹ *ᵥ aerialManipulatorGenForce P p.1 p.2) r) := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (((hinv_entry r 0).mul (hforce 0)).add ((hinv_entry r 1).mul (hforce 1))).add
      ((hinv_entry r 2).mul (hforce 2))
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact ((contDiff_apply ℝ (fun _ ↦ ℝ) 3).comp contDiff_fst).contDiffOn
  · exact ((contDiff_apply ℝ (fun _ ↦ ℝ) 4).comp contDiff_fst).contDiffOn
  · exact ((contDiff_apply ℝ (fun _ ↦ ℝ) 5).comp contDiff_fst).contDiffOn
  · exact (hinv_mul 0).contDiffOn
  · exact (hinv_mul 1).contDiffOn
  · exact (hinv_mul 2).contDiffOn

/-- Generalized 3-DOF state control system (`n = 6`, `m = 3`, `B = (2, 0, 0)`) for the planar
aerial manipulator. -/
@[expose] noncomputable def aerialManipulatorGenDynamics (P : AerialManipulatorParams) :
    GeneralizedDynamics 6 3 where
  B := ![2, 0, 0]
  nonneg_B := by intro j; fin_cases j <;> decide
  rhs := aerialManipulatorGenRhs P
  domain := Set.univ
  isOpen_domain := isOpen_univ
  smooth_rhs := smooth_aerialManipulatorGenRhs P

@[simp] theorem aerialManipulatorGenDynamics_B (P : AerialManipulatorParams) :
    (aerialManipulatorGenDynamics P).B = ![2, 0, 0] := rfl

@[simp] theorem aerialManipulatorGenDynamics_rhs (P : AerialManipulatorParams) :
    (aerialManipulatorGenDynamics P).rhs = aerialManipulatorGenRhs P := rfl

@[simp] theorem aerialManipulatorGenDynamics_domain (P : AerialManipulatorParams) :
    (aerialManipulatorGenDynamics P).domain = Set.univ := rfl

end GeneralizedDynamicsModel

/-! ### 4. Explicit Flat Parameterization -/

section FlatParameterization

/-- Horizontal center-of-mass acceleration numerator `ẍ_com(y_{[0,2]})` in the joint angle formula
`φ = π / 2 - θ - arctan(a / b)`. -/
@[expose] noncomputable def aerialManipulatorPhiNum (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![2, 2, 2]) : ℝ :=
  Y ⟨0, ⟨2, by decide, by decide⟩⟩ +
    P.cgOffset * Real.sin (Y ⟨2, ⟨0, by decide, by decide⟩⟩) * Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
    P.cgOffset * Real.cos (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
      (Y ⟨2, ⟨1, by decide, by decide⟩⟩) ^ 2

lemma aerialManipulatorPhiNum_def (P : AerialManipulatorParams) (Y : JetSpace 0 ![2, 2, 2]) :
    aerialManipulatorPhiNum P Y =
      Y ⟨0, ⟨2, by decide, by decide⟩⟩ +
        P.cgOffset * Real.sin (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
          Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
        P.cgOffset * Real.cos (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
          (Y ⟨2, ⟨1, by decide, by decide⟩⟩) ^ 2 := rfl

/-- Vertical center-of-mass acceleration denominator `z̈_com(y_{[0,2]}) + g` in the joint angle
formula `φ = π / 2 - θ - arctan(a / b)`. -/
@[expose] noncomputable def aerialManipulatorPhiDen (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![2, 2, 2]) : ℝ :=
  Y ⟨1, ⟨2, by decide, by decide⟩⟩ -
    P.cgOffset * Real.cos (Y ⟨2, ⟨0, by decide, by decide⟩⟩) * Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
    P.cgOffset * Real.sin (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
      (Y ⟨2, ⟨1, by decide, by decide⟩⟩) ^ 2 + P.grav

lemma aerialManipulatorPhiDen_def (P : AerialManipulatorParams) (Y : JetSpace 0 ![2, 2, 2]) :
    aerialManipulatorPhiDen P Y =
      Y ⟨1, ⟨2, by decide, by decide⟩⟩ -
        P.cgOffset * Real.cos (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
          Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
        P.cgOffset * Real.sin (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
          (Y ⟨2, ⟨1, by decide, by decide⟩⟩) ^ 2 + P.grav := rfl

/-- Open order-2 jet domain `{Y | 0 < z̈_com(Y) + g}` on which the flat parameterization
`aerialManipulatorFqTilde` is defined and smooth. -/
@[expose] def aerialManipulatorFlatDom2 (P : AerialManipulatorParams) :
    Set (JetSpace 0 ![2, 2, 2]) :=
  {Y | 0 < aerialManipulatorPhiDen P Y}

private lemma smooth_aerialManipulatorPhiNum (P : AerialManipulatorParams) :
    ContDiff ℝ ∞ (aerialManipulatorPhiNum P) := by unfold aerialManipulatorPhiNum; fun_prop

private lemma smooth_aerialManipulatorPhiDen (P : AerialManipulatorParams) :
    ContDiff ℝ ∞ (aerialManipulatorPhiDen P) := by unfold aerialManipulatorPhiDen; fun_prop

private lemma eqJet_apply_idx {m : ℕ} {A B : MultiIndex m} (ys : Fin m → ℝ)
    (idx : JetIdx A B) :
    eqJet A B ys idx = if idx.2.1 = 0 then ys idx.1 else 0 := rfl

/-- `aerialManipulatorFlatDom2 P` is open in `JetSpace 0 ![2, 2, 2]`. -/
theorem isOpen_aerialManipulatorFlatDom2 (P : AerialManipulatorParams) :
    IsOpen (aerialManipulatorFlatDom2 P) :=
  isOpen_lt continuous_const (smooth_aerialManipulatorPhiDen P).continuous

/-- Every constant equilibrium jet `eqJet 0 ![2, 2, 2] ys` lies in
`aerialManipulatorFlatDom2 P`. -/
theorem eqJet_mem_aerialManipulatorFlatDom2 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    eqJet 0 ![2, 2, 2] ys ∈ aerialManipulatorFlatDom2 P := by
  change 0 < aerialManipulatorPhiDen P (eqJet 0 ![2, 2, 2] ys)
  simp only [aerialManipulatorPhiDen_def, eqJet_apply_idx]
  norm_num
  exact P.grav_pos

/-- Explicit flat parameterization of the joint angle `φ` in terms of `(y^1_{[2]}, y^2_{[2]},
y^3_{[0,2]})`. -/
@[expose] noncomputable def aerialManipulatorPhi (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![2, 2, 2]) : ℝ :=
  Real.pi / 2 - Y ⟨2, ⟨0, by decide, by decide⟩⟩ -
    Real.arctan (aerialManipulatorPhiNum P Y / aerialManipulatorPhiDen P Y)

lemma aerialManipulatorPhi_def (P : AerialManipulatorParams) (Y : JetSpace 0 ![2, 2, 2]) :
    aerialManipulatorPhi P Y =
      Real.pi / 2 - Y ⟨2, ⟨0, by decide, by decide⟩⟩ -
        Real.arctan (aerialManipulatorPhiNum P Y / aerialManipulatorPhiDen P Y) := rfl

/-- `aerialManipulatorPhi P` is `C^∞` on `aerialManipulatorFlatDom2 P`. -/
theorem smooth_aerialManipulatorPhi (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorPhi P) (aerialManipulatorFlatDom2 P) := by
  have hy20 : ContDiffOn ℝ ∞
      (fun Y : JetSpace 0 ![2, 2, 2] ↦ Y ⟨2, ⟨0, by decide, by decide⟩⟩)
      (aerialManipulatorFlatDom2 P) := by fun_prop
  have hdiv : ContDiffOn ℝ ∞
      (fun Y ↦ aerialManipulatorPhiNum P Y / aerialManipulatorPhiDen P Y)
      (aerialManipulatorFlatDom2 P) :=
    (smooth_aerialManipulatorPhiNum P).contDiffOn.div
      (smooth_aerialManipulatorPhiDen P).contDiffOn fun _ hY ↦ hY.ne'
  exact (contDiffOn_const.sub hy20).sub (Real.contDiff_arctan.comp_contDiffOn hdiv)

/-- At any equilibrium jet `eqJet 0 ![2, 2, 2] ys`, the joint angle evaluates to `π / 2 - ys 2`. -/
theorem aerialManipulatorPhi_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorPhi P (eqJet 0 ![2, 2, 2] ys) = Real.pi / 2 - ys 2 := by
  simp only [aerialManipulatorPhi_def, aerialManipulatorPhiNum_def, aerialManipulatorPhiDen_def,
    eqJet_apply_idx]
  norm_num [Real.arctan_zero]

/-- Explicit flat parameterization `F_{q̃}(y^1, y^1_{[2]}, y^2, y^2_{[2]}, y^3_{[0,2]})` of the
generalized configuration `q̃ = (x_e, z_e, θ)`. -/
@[expose] noncomputable def aerialManipulatorFqTilde (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![2, 2, 2]) : Fin 3 → ℝ :=
  ![Y ⟨0, ⟨0, by decide, by decide⟩⟩ +
      P.re * Real.cos (aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩),
    Y ⟨1, ⟨0, by decide, by decide⟩⟩ +
      P.re * Real.sin (aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩),
    Y ⟨2, ⟨0, by decide, by decide⟩⟩]

lemma aerialManipulatorFqTilde_def (P : AerialManipulatorParams) (Y : JetSpace 0 ![2, 2, 2]) :
    aerialManipulatorFqTilde P Y =
      ![Y ⟨0, ⟨0, by decide, by decide⟩⟩ +
          P.re * Real.cos (aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩),
        Y ⟨1, ⟨0, by decide, by decide⟩⟩ +
          P.re * Real.sin (aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩),
        Y ⟨2, ⟨0, by decide, by decide⟩⟩] := rfl

@[simp] lemma aerialManipulatorFqTilde_zero (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![2, 2, 2]) :
    aerialManipulatorFqTilde P Y 0 =
      Y ⟨0, ⟨0, by decide, by decide⟩⟩ +
        P.re * Real.cos (aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩) := rfl

@[simp] lemma aerialManipulatorFqTilde_one (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![2, 2, 2]) :
    aerialManipulatorFqTilde P Y 1 =
      Y ⟨1, ⟨0, by decide, by decide⟩⟩ +
        P.re * Real.sin (aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩) := rfl

@[simp] lemma aerialManipulatorFqTilde_two (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![2, 2, 2]) :
    aerialManipulatorFqTilde P Y 2 = Y ⟨2, ⟨0, by decide, by decide⟩⟩ := rfl

/-- `aerialManipulatorFqTilde P` is `C^∞` on `aerialManipulatorFlatDom2 P`. -/
theorem smooth_aerialManipulatorFqTilde (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorFqTilde P) (aerialManipulatorFlatDom2 P) := by
  have hy00 : ContDiffOn ℝ ∞
      (fun Y : JetSpace 0 ![2, 2, 2] ↦ Y ⟨0, ⟨0, by decide, by decide⟩⟩)
      (aerialManipulatorFlatDom2 P) := by fun_prop
  have hy10 : ContDiffOn ℝ ∞
      (fun Y : JetSpace 0 ![2, 2, 2] ↦ Y ⟨1, ⟨0, by decide, by decide⟩⟩)
      (aerialManipulatorFlatDom2 P) := by fun_prop
  have hy20 : ContDiffOn ℝ ∞
      (fun Y : JetSpace 0 ![2, 2, 2] ↦ Y ⟨2, ⟨0, by decide, by decide⟩⟩)
      (aerialManipulatorFlatDom2 P) := by fun_prop
  have hang : ContDiffOn ℝ ∞
      (fun Y ↦ aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩)
      (aerialManipulatorFlatDom2 P) :=
    (smooth_aerialManipulatorPhi P).add hy20
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact hy00.add (contDiffOn_const.mul (Real.contDiff_cos.comp_contDiffOn hang))
  · exact hy10.add (contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn hang))
  · exact hy20

/-- Right-inverse reconstruction: evaluating the configuration flat output on the assembled
4-vector `(F_{q̃}(Y), φ(Y))` recovers `(y^1, y^2, y^3)` identically. -/
theorem aerialManipulatorFlatOutput_reconstruct (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![2, 2, 2]) :
    aerialManipulatorFlatOutput P
        ![aerialManipulatorFqTilde P Y 0, aerialManipulatorFqTilde P Y 1,
          aerialManipulatorFqTilde P Y 2, aerialManipulatorPhi P Y] =
      ![Y ⟨0, ⟨0, by decide, by decide⟩⟩, Y ⟨1, ⟨0, by decide, by decide⟩⟩,
        Y ⟨2, ⟨0, by decide, by decide⟩⟩] := by
  ext i
  fin_cases i <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]

/-- On `aerialManipulatorFlatDom2 P`, the unit thrust vector `(cos(φ + θ), sin(φ + θ))` aligns
with the shifted center-of-mass acceleration `(ẍ_com, z̈_com + g)`. -/
theorem aerialManipulatorPhi_trig_eq (P : AerialManipulatorParams)
    {Y : JetSpace 0 ![2, 2, 2]} (hY : Y ∈ aerialManipulatorFlatDom2 P) :
    let a := aerialManipulatorPhiNum P Y
    let b := aerialManipulatorPhiDen P Y
    let θ := Y ⟨2, ⟨0, by decide, by decide⟩⟩
    Real.cos (aerialManipulatorPhi P Y + θ) = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
    Real.sin (aerialManipulatorPhi P Y + θ) = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  intro a b θ
  have hb : 0 < b := hY
  have hang : aerialManipulatorPhi P Y + θ = Real.pi / 2 - Real.arctan (a / b) := by
    simp only [aerialManipulatorPhi_def, a, b, θ]; ring
  have hsqrt : b * Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) := by
    calc b * Real.sqrt (1 + (a / b) ^ 2)
        = Real.sqrt (b ^ 2) * Real.sqrt (1 + (a / b) ^ 2) := by rw [Real.sqrt_sq hb.le]
      _ = Real.sqrt (b ^ 2 * (1 + (a / b) ^ 2)) := by rw [← Real.sqrt_mul (sq_nonneg b)]
      _ = Real.sqrt (a ^ 2 + b ^ 2) := by congr 1; field_simp [hb.ne']; ring
  have hsqpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hang, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
  constructor
  · rw [div_div, hsqrt]
  · rw [one_div, eq_div_iff hsqpos.ne', ← hsqrt, mul_comm b, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul]

/-- At any equilibrium jet `eqJet 0 ![2, 2, 2] ys`, `aerialManipulatorFqTilde P` evaluates to
`![ys 0, ys 1 + P.re, ys 2]` (since `φ = π / 2 - θ` puts the carrier vertical offset `P.re`
purely in the vertical `z_e` coordinate). -/
theorem aerialManipulatorFqTilde_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) = ![ys 0, ys 1 + P.re, ys 2] := by
  ext i
  fin_cases i
  · change aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 0 = ys 0
    rw [aerialManipulatorFqTilde_zero, aerialManipulatorPhi_eqJet]
    have h0 : eqJet 0 ![2, 2, 2] ys ⟨0, ⟨0, by decide, by decide⟩⟩ = ys 0 := rfl
    have h2 : eqJet 0 ![2, 2, 2] ys ⟨2, ⟨0, by decide, by decide⟩⟩ = ys 2 := rfl
    rw [h0, h2, show Real.pi / 2 - ys 2 + ys 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  · change aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 1 = ys 1 + P.re
    rw [aerialManipulatorFqTilde_one, aerialManipulatorPhi_eqJet]
    have h1 : eqJet 0 ![2, 2, 2] ys ⟨1, ⟨0, by decide, by decide⟩⟩ = ys 1 := rfl
    have h2 : eqJet 0 ![2, 2, 2] ys ⟨2, ⟨0, by decide, by decide⟩⟩ = ys 2 := rfl
    rw [h1, h2, show Real.pi / 2 - ys 2 + ys 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  · change aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 2 = ys 2
    rw [aerialManipulatorFqTilde_two]
    rfl

/-- Explicit flat parameterization `F_{ṽ}(y^1_{[1,3]}, y^2_{[1,3]}, y^3_{[0,3]})` of the
generalized velocity `ṽ = (v_{x_e}, v_{z_e}, ω_θ)`. -/
@[expose] noncomputable def aerialManipulatorFvTilde (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![3, 3, 3]) : Fin 3 → ℝ :=
  jetTotalDeriv (aerialManipulatorFqTilde P)
    (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y :
      JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1))

lemma aerialManipulatorFvTilde_def (P : AerialManipulatorParams) (Y : JetSpace 0 ![3, 3, 3]) :
    aerialManipulatorFvTilde P Y =
      jetTotalDeriv (aerialManipulatorFqTilde P)
        (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y :
          JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1)) := rfl

/-- At any equilibrium jet `eqJet 0 ![3, 3, 3] ys`, the generalized velocity vanishes. -/
theorem aerialManipulatorFvTilde_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorFvTilde P (eqJet 0 ![3, 3, 3] ys) = 0 := by
  rw [aerialManipulatorFvTilde_def, jetRestrict_eqJet]
  exact jetTotalDeriv_eqJet (aerialManipulatorFqTilde P) ys

/-- Explicit flat parameterization `F_{ũ}(y^1_{[2,4]}, y^2_{[2,4]}, y^3_{[0,4]})` of the
generalized input `ũ = (φ, F_1, F_2)`. -/
@[expose] noncomputable def aerialManipulatorFuTilde (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![4, 4, 4]) : Fin 3 → ℝ :=
  let Y₂ : JetSpace 0 ![2, 2, 2] := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
  let Y₃ : JetSpace 0 ![3, 3, 3] := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
  let Y₃₂ : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) :=
    jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
  let Y₄₂ : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ)) :=
    jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
  let Y₄₃ : JetSpace 0 (![3, 3, 3] + MultiIndex.const 3 1) :=
    jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun Y' ↦ ![aerialManipulatorPhi P Y']
  let φ := aerialManipulatorPhi P Y₂
  let dφ := jetTotalDeriv phiVec Y₃₂ 0
  let ddφ := jetIterTotalDeriv 2 phiVec Y₄₂ 0
  let fq := aerialManipulatorFqTilde P Y₂
  let fv := aerialManipulatorFvTilde P Y₃
  let aVec := jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃
  let q : Fin 4 → ℝ := ![fq 0, fq 1, Y ⟨2, ⟨0, by decide, by decide⟩⟩, φ]
  let v : Fin 4 → ℝ := ![fv 0, fv 1, Y ⟨2, ⟨1, by decide, by decide⟩⟩, dφ]
  let fSum := P.totalMass *
    Real.sqrt ((aerialManipulatorPhiNum P Y₂) ^ 2 + (aerialManipulatorPhiDen P Y₂) ^ 2)
  let fDiff := (aerialManipulatorMetric P q 2 0 * aVec 0 +
      aerialManipulatorMetric P q 2 1 * aVec 1 +
      aerialManipulatorMetric P q 2 2 * Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
      aerialManipulatorMetric P q 2 3 * ddφ +
      (aerialManipulatorClassicalMech P).coriolisVec q v 2 +
      AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q 2 +
      P.lg * Real.sin φ * fSum) / P.lr
  ![φ, (fSum - fDiff) / 2, (fSum + fDiff) / 2]

lemma aerialManipulatorFuTilde_def (P : AerialManipulatorParams) (Y : JetSpace 0 ![4, 4, 4]) :
    aerialManipulatorFuTilde P Y =
      let Y₂ : JetSpace 0 ![2, 2, 2] := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let Y₃ : JetSpace 0 ![3, 3, 3] := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let Y₃₂ : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) :=
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let Y₄₂ : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ)) :=
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let Y₄₃ : JetSpace 0 (![3, 3, 3] + MultiIndex.const 3 1) :=
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun Y' ↦ ![aerialManipulatorPhi P Y']
      let φ := aerialManipulatorPhi P Y₂
      let dφ := jetTotalDeriv phiVec Y₃₂ 0
      let ddφ := jetIterTotalDeriv 2 phiVec Y₄₂ 0
      let fq := aerialManipulatorFqTilde P Y₂
      let fv := aerialManipulatorFvTilde P Y₃
      let aVec := jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃
      let q : Fin 4 → ℝ := ![fq 0, fq 1, Y ⟨2, ⟨0, by decide, by decide⟩⟩, φ]
      let v : Fin 4 → ℝ := ![fv 0, fv 1, Y ⟨2, ⟨1, by decide, by decide⟩⟩, dφ]
      let fSum := P.totalMass *
        Real.sqrt ((aerialManipulatorPhiNum P Y₂) ^ 2 + (aerialManipulatorPhiDen P Y₂) ^ 2)
      let fDiff := (aerialManipulatorMetric P q 2 0 * aVec 0 +
          aerialManipulatorMetric P q 2 1 * aVec 1 +
          aerialManipulatorMetric P q 2 2 * Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
          aerialManipulatorMetric P q 2 3 * ddφ +
          (aerialManipulatorClassicalMech P).coriolisVec q v 2 +
          AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q 2 +
          P.lg * Real.sin φ * fSum) / P.lr
      ![φ, (fSum - fDiff) / 2, (fSum + fDiff) / 2] := rfl

/-- Evaluation of the generalized input parameterization `aerialManipulatorFuTilde P` at a
constant equilibrium jet `eqJet 0 ![4, 4, 4] ys`. -/
theorem aerialManipulatorFuTilde_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys) =
      ![Real.pi / 2 - ys 2,
        P.totalMass * P.grav / 2 - P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr),
        P.totalMass * P.grav / 2 + P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr)] := by
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun Y' ↦ ![aerialManipulatorPhi P Y']
  have hdφ := jetTotalDeriv_eqJet phiVec ys
  have hddφ : jetIterTotalDeriv 2 phiVec
      (eqJet 0 (![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ)) ys) = 0 :=
    jetIterTotalDeriv_eqJet_succ 1 phiVec ys
  have haVec := jetTotalDeriv_eqJet (aerialManipulatorFvTilde P) ys
  have hv0 : (![aerialManipulatorFvTilde P (eqJet 0 ![3, 3, 3] ys) 0,
      aerialManipulatorFvTilde P (eqJet 0 ![3, 3, 3] ys) 1,
      eqJet 0 ![4, 4, 4] ys ⟨2, ⟨1, by decide, by decide⟩⟩,
      jetTotalDeriv phiVec (eqJet 0 (![2, 2, 2] + MultiIndex.const 3 1) ys) 0] :
      Fin 4 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp [aerialManipulatorFvTilde_eqJet, hdφ, eqJet_apply_idx]
  have hsum_eq : P.totalMass *
      Real.sqrt ((aerialManipulatorPhiNum P (eqJet 0 ![2, 2, 2] ys)) ^ 2 +
        (aerialManipulatorPhiDen P (eqJet 0 ![2, 2, 2] ys)) ^ 2) =
      P.totalMass * P.grav := by
    simp only [aerialManipulatorPhiNum_def, aerialManipulatorPhiDen_def, eqJet_apply_idx]
    norm_num [Real.sqrt_sq P.grav_pos.le]
  have hgrad := coordGrad_aerialManipulatorPotential P
    ![aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 0,
      aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 1,
      eqJet 0 ![4, 4, 4] ys ⟨2, ⟨0, by decide, by decide⟩⟩,
      aerialManipulatorPhi P (eqJet 0 ![2, 2, 2] ys)]
  have hcos_half : Real.cos (Real.pi / 2 - ys 2 + ys 2) = 0 := by
    rw [show Real.pi / 2 - ys 2 + ys 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hfq0 : aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 0 = ys 0 := by
    rw [aerialManipulatorFqTilde_eqJet]; rfl
  have hfq1 : aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 1 = ys 1 + P.re := by
    rw [aerialManipulatorFqTilde_eqJet]; rfl
  have hphi := aerialManipulatorPhi_eqJet P ys
  rw [aerialManipulatorFuTilde_def]
  dsimp only
  simp only [jetRestrict_eqJet]
  rw [hddφ, haVec, hv0, hsum_eq, hgrad, hfq0, hfq1, hphi]
  have hy20 : eqJet 0 ![4, 4, 4] ys ⟨2, ⟨0, by decide, by decide⟩⟩ = ys 2 := rfl
  have hy22 : eqJet 0 ![4, 4, 4] ys ⟨2, ⟨2, by decide, by decide⟩⟩ = 0 := rfl
  have hvec2 : (![ys 0, ys 1 + P.re, ys 2, Real.pi / 2 - ys 2] : Fin 4 → ℝ) 2 = ys 2 := rfl
  have hvec3 : (![ys 0, ys 1 + P.re, ys 2, Real.pi / 2 - ys 2] : Fin 4 → ℝ) 3 =
      Real.pi / 2 - ys 2 := rfl
  have hgrad2 : (![0, P.totalMass * P.grav,
      -(P.mg * (P.lg / 2) + P.mc * P.lg) * P.grav * Real.cos (ys 2) -
        P.mc * P.lc * P.grav * Real.cos (Real.pi / 2 - ys 2 + ys 2),
      -P.mc * P.lc * P.grav * Real.cos (Real.pi / 2 - ys 2 + ys 2)] : Fin 4 → ℝ) 2 =
      -(P.mg * (P.lg / 2) + P.mc * P.lg) * P.grav * Real.cos (ys 2) -
        P.mc * P.lc * P.grav * Real.cos (Real.pi / 2 - ys 2 + ys 2) := rfl
  rw [hy20, hy22, hvec2, hvec3, hgrad2, hcos_half]
  simp only [Pi.zero_apply, MechanicalLagrangian.coriolisVec_zero, Real.sin_pi_div_two_sub,
    mul_zero, add_zero, zero_add, sub_zero, AerialManipulatorParams.totalMass_def]
  ext i
  fin_cases i
  · rfl
  · change ((P.mg + P.mc) * P.grav -
        (-(P.mg * (P.lg / 2) + P.mc * P.lg) * P.grav * Real.cos (ys 2) +
          P.lg * Real.cos (ys 2) * ((P.mg + P.mc) * P.grav)) / P.lr) / 2 =
      (P.mg + P.mc) * P.grav / 2 - P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr)
    field_simp [P.lr_pos.ne']
    ring
  · change ((P.mg + P.mc) * P.grav +
        (-(P.mg * (P.lg / 2) + P.mc * P.lg) * P.grav * Real.cos (ys 2) +
          P.lg * Real.cos (ys 2) * ((P.mg + P.mc) * P.grav)) / P.lr) / 2 =
      (P.mg + P.mc) * P.grav / 2 + P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr)
    field_simp [P.lr_pos.ne']
    ring

/-- The equilibrium configuration and forces induced by `aerialManipulatorFuTilde P` at `ys`
form a classical mechanical equilibrium of `aerialManipulatorClassicalMech P`. -/
theorem aerialManipulator_classical_isEquilibrium (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    let fq := aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys)
    let fu := aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys)
    let qs : Fin 4 → ℝ := ![fq 0, fq 1, fq 2, fu 0]
    let us : Fin 3 → ℝ := ![fu 1, fu 2, -P.lr * (fu 2 - fu 1)]
    (aerialManipulatorClassicalMech P).IsEquilibrium qs us := by
  dsimp only
  rw [MechanicalLagrangian.isEquilibrium_iff]
  refine ⟨trivial, ?_⟩
  rw [MechanicalLagrangian.accelField_def, MechanicalLagrangian.coriolisVec_zero, sub_zero,
    aerialManipulatorClassicalMech_potential, aerialManipulatorClassicalMech_inputMatrix]
  have hfq0 : (aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys)) 0 = ys 0 := by
    rw [aerialManipulatorFqTilde_eqJet]; rfl
  have hfq1 : (aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys)) 1 = ys 1 + P.re := by
    rw [aerialManipulatorFqTilde_eqJet]; rfl
  have hfq2 : (aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys)) 2 = ys 2 := by
    rw [aerialManipulatorFqTilde_eqJet]; rfl
  have hfu0 : (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys)) 0 = Real.pi / 2 - ys 2 := by
    rw [aerialManipulatorFuTilde_eqJet]; rfl
  have hfu1 : (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys)) 1 =
      P.totalMass * P.grav / 2 - P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr) := by
    rw [aerialManipulatorFuTilde_eqJet]; rfl
  have hfu2 : (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys)) 2 =
      P.totalMass * P.grav / 2 + P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr) := by
    rw [aerialManipulatorFuTilde_eqJet]; rfl
  rw [hfq0, hfq1, hfq2, hfu0, hfu1, hfu2]
  suffices hforce : aerialManipulatorInputMatrix P
      ![ys 0, ys 1 + P.re, ys 2, Real.pi / 2 - ys 2] *ᵥ
      ![P.totalMass * P.grav / 2 - P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr),
        P.totalMass * P.grav / 2 + P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr),
        -P.lr *
          ((P.totalMass * P.grav / 2 + P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr)) -
            (P.totalMass * P.grav / 2 - P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr)))] -
      AdjointSensitivity.coordGrad (aerialManipulatorPotential P)
        ![ys 0, ys 1 + P.re, ys 2, Real.pi / 2 - ys 2] = 0 by
    rw [hforce, Matrix.mulVec_zero]
  have hgrad := coordGrad_aerialManipulatorPotential P
    ![ys 0, ys 1 + P.re, ys 2, Real.pi / 2 - ys 2]
  have hcos_half : Real.cos (Real.pi / 2 - ys 2 + ys 2) = 0 := by
    rw [show Real.pi / 2 - ys 2 + ys 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsin_half : Real.sin (Real.pi / 2 - ys 2 + ys 2) = 1 := by
    rw [show Real.pi / 2 - ys 2 + ys 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  set qs : Fin 4 → ℝ := ![ys 0, ys 1 + P.re, ys 2, Real.pi / 2 - ys 2]
  set f1 := P.totalMass * P.grav / 2 - P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr)
  set f2 := P.totalMass * P.grav / 2 + P.mg * P.lg * P.grav * Real.cos (ys 2) / (4 * P.lr)
  set us : Fin 3 → ℝ := ![f1, f2, -P.lr * (f2 - f1)]
  have hqs2 : qs 2 = ys 2 := rfl
  have hqs3 : qs 3 = Real.pi / 2 - ys 2 := rfl
  have hus0 : us 0 = f1 := rfl
  have hus1 : us 1 = f2 := rfl
  have hus2 : us 2 = -P.lr * (f2 - f1) := rfl
  ext i
  rw [Pi.sub_apply, Pi.zero_apply, hgrad]
  fin_cases i
  · change (aerialManipulatorInputMatrix P qs *ᵥ us) 0 - 0 = 0
    simp only [aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, hus0, hus1, hus2, hqs2, hqs3,
      hcos_half]
    ring
  · change (aerialManipulatorInputMatrix P qs *ᵥ us) 1 - P.totalMass * P.grav = 0
    simp only [aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, hus0, hus1, hus2, hqs2, hqs3,
      hsin_half]
    dsimp only [f1, f2]
    ring
  · change (aerialManipulatorInputMatrix P qs *ᵥ us) 2 -
        (-(P.mg * (P.lg / 2) + P.mc * P.lg) * P.grav * Real.cos (qs 2) -
          P.mc * P.lc * P.grav * Real.cos (qs 3 + qs 2)) = 0
    simp only [aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, hus0, hus1, hus2, hqs2, hqs3,
      Real.sin_pi_div_two_sub, hcos_half]
    dsimp only [f1, f2, AerialManipulatorParams.totalMass_def]
    field_simp [P.lr_pos.ne']
    ring
  · change (aerialManipulatorInputMatrix P qs *ᵥ us) 3 -
        (-P.mc * P.lc * P.grav * Real.cos (qs 3 + qs 2)) = 0
    simp only [aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, hus0, hus1, hus2,
      hqs2, hqs3, hcos_half]
    dsimp only [f1, f2]
    field_simp [P.lr_pos.ne']
    ring

end FlatParameterization

end Papers.arxiv_2402_05023
