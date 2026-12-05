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

public import Papers.arxiv_2402_05023.AerialManipulatorJacobian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Classical Flat Parameterization for the Planar Aerial Manipulator

This module constructs the classical 4-DOF flat parameterization `(F_q, F_v, F_u)` with
`R = (4, 4, 4)` for the planar aerial manipulator of Section 5.1 of `arXiv:2402.05023`, establishes
`C^∞` smoothness on open flat jet domains around equilibrium, proves kinematic compatibility
`F_v = d/dt F_q`, and derives closed-form expansions of `F_{ṽ}` and `d/dt F_{ṽ}`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.aerialManipulatorClassicalFq`
* `Papers.arxiv_2402_05023.aerialManipulatorClassicalFv`
* `Papers.arxiv_2402_05023.aerialManipulatorClassicalTau`
* `Papers.arxiv_2402_05023.aerialManipulatorClassicalTau_eq`
* `Papers.arxiv_2402_05023.aerialManipulatorClassicalFu`
* `Papers.arxiv_2402_05023.smooth_aerialManipulatorClassicalFq`
* `Papers.arxiv_2402_05023.smooth_aerialManipulatorClassicalFv`
* `Papers.arxiv_2402_05023.smooth_aerialManipulatorClassicalFu`
* `Papers.arxiv_2402_05023.aerialManipulator_Fv_eq_deriv_sub1`
* `Papers.arxiv_2402_05023.aerialManipulator_fvTilde_formula`
* `Papers.arxiv_2402_05023.aerialManipulator_aVec_formula`

## Source correspondence

Corresponds to `main.tex`, Section 5.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section JetHelpers

private lemma two_le_r4_sub2 :
    ![2, 2, 2] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2 :=
  fun j ↦ by fin_cases j <;> decide

private lemma three_le_r4_sub1 :
    ![3, 3, 3] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_add1_le_r4_sub1 :
    ![2, 2, 2] + MultiIndex.const 3 1 ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide

private lemma r4_sub2_le_r4_sub1 :
    (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2 ≤
      (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide

private lemma r4_sub2_add1_le_r4_sub1 :
    ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) + MultiIndex.const 3 1 ≤
      (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide

private lemma three_add1_le_r4 :
    ![3, 3, 3] + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_add1_le_three :
    ![2, 2, 2] + MultiIndex.const 3 1 ≤ ![3, 3, 3] :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_add2_le_r4 :
    ![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_add1_le_r4 :
    ![2, 2, 2] + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_le_r4 : (![2, 2, 2] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma three_le_r4 : (![3, 3, 3] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private def jetStepVec {m : ℕ} (B : MultiIndex m)
    (Y : JetSpace 0 (B + MultiIndex.const m 1)) : JetSpace 0 B :=
  fun idx ↦ Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
    by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩

private lemma jetTotalDeriv_apply_of_hasFDerivAt {m : ℕ} {ι : Type*} {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + MultiIndex.const m 1)} {i : ι}
    {D : JetSpace 0 B →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun Z ↦ F Z i) D
      (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y)) :
    jetTotalDeriv F Y i = D (jetStepVec B Y) := by
  rw [jetTotalDeriv_def, Matrix.mulVec, dotProduct]
  change ∑ idx : JetIdx 0 B,
      AdjointSensitivity.coordJacobian F
        (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y) i idx *
        jetStepVec B Y idx = D (jetStepVec B Y)
  simp_rw [AdjointSensitivity.coordJacobian_apply, hD.fderiv, mul_comm _ (jetStepVec B Y _),
    ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1; exact (pi_eq_sum_univ' (jetStepVec B Y)).symm

private lemma jetTotalDeriv_apply_eq_fderiv {m : ℕ} {ι : Type*} {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + MultiIndex.const m 1)} {i : ι} :
    jetTotalDeriv F Y i =
      fderiv ℝ (fun Z ↦ F Z i)
        (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y) (jetStepVec B Y) := by
  by_cases hD : DifferentiableAt ℝ (fun Z ↦ F Z i)
      (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y)
  · exact jetTotalDeriv_apply_of_hasFDerivAt hD.hasFDerivAt
  · rw [jetTotalDeriv_def, Matrix.mulVec, dotProduct]
    simp_rw [AdjointSensitivity.coordJacobian_apply, fderiv_zero_of_not_differentiableAt hD,
      zero_apply, zero_mul, Finset.sum_const_zero]

private lemma jetTotalDeriv_congr_open {m : ℕ} {ι : Type*} {B : MultiIndex m}
    {F G : JetSpace 0 B → (ι → ℝ)} {U : Set (JetSpace 0 B)} (hU : IsOpen U)
    (hFG : ∀ Z ∈ U, F Z = G Z) {Y : JetSpace 0 (B + MultiIndex.const m 1)}
    (hY : jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y ∈ U) :
    jetTotalDeriv F Y = jetTotalDeriv G Y :=
  jetTotalDeriv_congr (Filter.eventually_of_mem (hU.mem_nhds hY) hFG)

private noncomputable def jetRestrictCLM {m : ℕ} {B B' : MultiIndex m} (h : B ≤ B') :
    JetSpace 0 B' →L[ℝ] JetSpace 0 B where
  toFun := jetRestrict le_rfl h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (contDiff_jetRestrict le_rfl h).continuous

private lemma jetTotalDeriv_comp_restrict {m : ℕ} {ι : Type*} {B₁ B₂ : MultiIndex m}
    (h₁₂ : B₂ ≤ B₁) (h₂₁ : B₁ ≤ B₂) (hstep : B₁ + MultiIndex.const m 1 ≤ B₂ + MultiIndex.const m 1)
    (F : JetSpace 0 B₂ → (ι → ℝ)) (Y : JetSpace 0 (B₂ + MultiIndex.const m 1)) :
    jetTotalDeriv (fun Z : JetSpace 0 B₁ ↦ F (jetRestrict le_rfl h₁₂ Z))
        (jetRestrict le_rfl hstep Y) =
      jetTotalDeriv F Y := by
  let π := jetRestrictCLM h₁₂
  let π_inv := jetRestrictCLM h₂₁
  have hcomp_id : ∀ Z : JetSpace 0 B₂, π (π_inv Z) = Z := fun _ ↦ rfl
  have hstep_pt : π (jetStepVec B₁ (jetRestrict le_rfl hstep Y)) = jetStepVec B₂ Y := by
    ext ⟨j, ⟨α, h0, h2⟩⟩; rfl
  have harg_pt : π (jetRestrict le_rfl (MultiIndex.le_add_const B₁ one_pos.le)
      (jetRestrict le_rfl hstep Y)) =
      jetRestrict le_rfl (MultiIndex.le_add_const B₂ one_pos.le) Y := rfl
  ext i
  rw [jetTotalDeriv_apply_eq_fderiv, jetTotalDeriv_apply_eq_fderiv]
  by_cases hdiff : DifferentiableAt ℝ (fun Z ↦ F Z i)
      (jetRestrict le_rfl (MultiIndex.le_add_const B₂ one_pos.le) Y)
  · have hfn : (fun Z : JetSpace 0 B₁ ↦ F (jetRestrict le_rfl h₁₂ Z) i) =
        (fun W ↦ F W i) ∘ π := rfl
    have hdiff' : DifferentiableAt ℝ (fun W ↦ F W i)
        (π (jetRestrict le_rfl (MultiIndex.le_add_const B₁ one_pos.le)
          (jetRestrict le_rfl hstep Y))) := by
      rw [harg_pt]; exact hdiff
    rw [hfn, fderiv_comp _ hdiff' π.differentiableAt, ContinuousLinearMap.comp_apply, π.fderiv,
      hstep_pt, harg_pt]
  · have hdiff2 : ¬ DifferentiableAt ℝ (fun Z : JetSpace 0 B₁ ↦ F (jetRestrict le_rfl h₁₂ Z) i)
        (jetRestrict le_rfl (MultiIndex.le_add_const B₁ one_pos.le)
          (jetRestrict le_rfl hstep Y)) := by
      intro hd; apply hdiff
      have hfn : (fun W : JetSpace 0 B₂ ↦ F W i) =
          (fun Z : JetSpace 0 B₁ ↦ F (jetRestrict le_rfl h₁₂ Z) i) ∘ π_inv :=
        funext fun W ↦ congrArg (fun x ↦ F x i) (hcomp_id W).symm
      have harg_inv : π_inv (jetRestrict le_rfl (MultiIndex.le_add_const B₂ one_pos.le) Y) =
          jetRestrict le_rfl (MultiIndex.le_add_const B₁ one_pos.le)
            (jetRestrict le_rfl hstep Y) := rfl
      rw [hfn]
      exact DifferentiableAt.comp (jetRestrict le_rfl (MultiIndex.le_add_const B₂ one_pos.le) Y)
        (by rw [harg_inv]; exact hd) π_inv.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hdiff2, fderiv_zero_of_not_differentiableAt hdiff,
      zero_apply, zero_apply]

private lemma jetTotalDeriv_phiVec_restrict_step {P : AerialManipulatorParams}
    (Y : JetSpace 0 ![4, 4, 4]) :
    let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
    let dphiFn : JetSpace 0 ![3, 3, 3] → ℝ :=
      fun W₃ ↦ jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_three W₃) 0
    fderiv ℝ dphiFn (jetRestrict le_rfl three_le_r4 Y)
        (jetStepVec ![3, 3, 3] (jetRestrict le_rfl three_add1_le_r4 Y)) =
      jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl two_add2_le_r4 Y) 0 := by
  intro phiVec dphiFn
  have h1_le_3 : ![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ) ≤ ![3, 3, 3] :=
    fun j ↦ by fin_cases j <;> decide
  have h3_le_1 : ![3, 3, 3] ≤ ![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ) :=
    fun j ↦ by fin_cases j <;> decide
  have h4_le_11 : (![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ)) + MultiIndex.const 3 1 ≤
      ![3, 3, 3] + MultiIndex.const 3 1 :=
    fun j ↦ by fin_cases j <;> decide
  have h31_le_4 : ![3, 3, 3] + MultiIndex.const 3 1 ≤ ![4, 4, 4] := three_add1_le_r4
  have h01_eq : ∀ Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ)),
      jetIterTotalDeriv 1 phiVec Z =
        jetTotalDeriv phiVec (jetRestrict le_rfl (fun j ↦ by
          fin_cases j <;> decide) Z) := by
    intro Z
    rw [jetIterTotalDeriv_succ]
    change jetTotalDeriv (fun W ↦ phiVec (jetRestrict le_rfl (MultiIndex.le_add_const _ le_rfl) W))
        (jetRestrict le_rfl (MultiIndex.add_const_add_one_le ![2, 2, 2] 0) Z) = _
    have h0_le : ![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ) ≤ ![2, 2, 2] :=
      fun j ↦ by fin_cases j <;> decide
    have hstep0 : (![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ)) + MultiIndex.const 3 1 ≤
        ![2, 2, 2] + MultiIndex.const 3 1 :=
      fun j ↦ by fin_cases j <;> decide
    rw [← jetTotalDeriv_comp_restrict (B₁ := ![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ))
      (B₂ := ![2, 2, 2]) (MultiIndex.le_add_const _ le_rfl) h0_le hstep0 phiVec
      (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Z)]
    rfl
  have hdd_eq : jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl two_add2_le_r4 Y) 0 =
      jetTotalDeriv (fun W₃ : JetSpace 0 ![3, 3, 3] ↦ ![dphiFn W₃])
        (jetRestrict le_rfl h31_le_4 Y) 0 := by
    rw [jetIterTotalDeriv_succ]
    have hfn : jetIterTotalDeriv 1 phiVec =
        fun Z ↦ ![dphiFn (jetRestrict le_rfl h3_le_1 Z)] := by
      ext Z j; fin_cases j; rw [h01_eq]; rfl
    have hstep1 : (![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ)) + MultiIndex.const 3 1 ≤
        ![3, 3, 3] + MultiIndex.const 3 1 := h4_le_11
    have hc := congr_fun (jetTotalDeriv_comp_restrict h3_le_1 h1_le_3 hstep1
      (fun W₃ : JetSpace 0 ![3, 3, 3] ↦ ![dphiFn W₃])
      (jetRestrict le_rfl h31_le_4 Y)) 0
    rw [← hc]
    refine congr_fun (congr_arg₂ jetTotalDeriv hfn rfl) 0
  rw [hdd_eq, jetTotalDeriv_apply_eq_fderiv]; rfl

end JetHelpers

section ClassicalModelConstruction

/-- Classical configuration flat parameterization `F_q` of shape
`JetSpace 0 (R - 2) → Fin 4 → ℝ` (`R = (4, 4, 4)`), lifting `(F_{q̃}, φ)`. -/
noncomputable def aerialManipulatorClassicalFq (P : AerialManipulatorParams)
    (Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2)) : Fin 4 → ℝ :=
  let Y₂ := jetRestrict le_rfl two_le_r4_sub2 Y
  let fq := aerialManipulatorFqTilde P Y₂
  ![fq 0, fq 1, fq 2, aerialManipulatorPhi P Y₂]

/-- Coordinate evaluation of `aerialManipulatorClassicalFq`. -/
theorem aerialManipulatorClassicalFq_eq (P : AerialManipulatorParams)
    (Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2)) :
    aerialManipulatorClassicalFq P Y =
      let Y₂ := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let fq := aerialManipulatorFqTilde P Y₂
      ![fq 0, fq 1, fq 2, aerialManipulatorPhi P Y₂] := by
  rw [aerialManipulatorClassicalFq]

/-- Classical velocity flat parameterization `F_v` of shape
`JetSpace 0 (R - 1) → Fin 4 → ℝ` (`R = (4, 4, 4)`), lifting `(F_{ṽ}, φ̇)`. -/
noncomputable def aerialManipulatorClassicalFv (P : AerialManipulatorParams)
    (Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1)) : Fin 4 → ℝ :=
  let Y₃ := jetRestrict le_rfl three_le_r4_sub1 Y
  let Y₃₂ := jetRestrict le_rfl two_add1_le_r4_sub1 Y
  let fv := aerialManipulatorFvTilde P Y₃
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
  ![fv 0, fv 1, fv 2, jetTotalDeriv phiVec Y₃₂ 0]

/-- Coordinate evaluation of `aerialManipulatorClassicalFv`. -/
theorem aerialManipulatorClassicalFv_eq (P : AerialManipulatorParams)
    (Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1)) :
    aerialManipulatorClassicalFv P Y =
      let Y₃ := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let Y₃₂ := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let fv := aerialManipulatorFvTilde P Y₃
      let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
      ![fv 0, fv 1, fv 2, jetTotalDeriv phiVec Y₃₂ 0] := by
  rw [aerialManipulatorClassicalFv]

/-- Dynamic joint torque `τ = F^3_u(y_{[0,4]})` solving the 4th Euler-Lagrange equation
`(g(q) a + C(q, v) v + ∇V(q))_3 = -l_r F_1 + l_r F_2 + τ`. -/
noncomputable def aerialManipulatorClassicalTau (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![4, 4, 4]) : ℝ :=
  let Y₂ := jetRestrict le_rfl two_le_r4 Y
  let Y₃ := jetRestrict le_rfl three_le_r4 Y
  let Y₃₂ := jetRestrict le_rfl two_add1_le_r4 Y
  let Y₄₂ := jetRestrict le_rfl two_add2_le_r4 Y
  let Y₄₃ := jetRestrict le_rfl three_add1_le_r4 Y
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
  let fq := aerialManipulatorFqTilde P Y₂
  let fv := aerialManipulatorFvTilde P Y₃
  let φ := aerialManipulatorPhi P Y₂
  let dφ := jetTotalDeriv phiVec Y₃₂ 0
  let ddφ := jetIterTotalDeriv 2 phiVec Y₄₂ 0
  let aVec := jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃
  let fu := aerialManipulatorFuTilde P Y
  let q : Fin 4 → ℝ := ![fq 0, fq 1, Y ⟨2, ⟨0, by decide, by decide⟩⟩, φ]
  let v : Fin 4 → ℝ := ![fv 0, fv 1, Y ⟨2, ⟨1, by decide, by decide⟩⟩, dφ]
  let a : Fin 4 → ℝ := ![aVec 0, aVec 1, Y ⟨2, ⟨2, by decide, by decide⟩⟩, ddφ]
  (aerialManipulatorMetric P q *ᵥ a +
      (aerialManipulatorClassicalMech P).coriolisVec q v +
      AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q) 3 +
    P.lr * (fu 1 - fu 2)

/-- Coordinate evaluation of `aerialManipulatorClassicalTau`. -/
theorem aerialManipulatorClassicalTau_eq (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![4, 4, 4]) :
    aerialManipulatorClassicalTau P Y =
      let Y₂ := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let Y₃ := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let Y₃₂ := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let Y₄₂ := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let Y₄₃ := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y
      let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
      let fq := aerialManipulatorFqTilde P Y₂
      let fv := aerialManipulatorFvTilde P Y₃
      let φ := aerialManipulatorPhi P Y₂
      let dφ := jetTotalDeriv phiVec Y₃₂ 0
      let ddφ := jetIterTotalDeriv 2 phiVec Y₄₂ 0
      let aVec := jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃
      let fu := aerialManipulatorFuTilde P Y
      let q : Fin 4 → ℝ := ![fq 0, fq 1, Y ⟨2, ⟨0, by decide, by decide⟩⟩, φ]
      let v : Fin 4 → ℝ := ![fv 0, fv 1, Y ⟨2, ⟨1, by decide, by decide⟩⟩, dφ]
      let a : Fin 4 → ℝ := ![aVec 0, aVec 1, Y ⟨2, ⟨2, by decide, by decide⟩⟩, ddφ]
      (aerialManipulatorMetric P q *ᵥ a +
          (aerialManipulatorClassicalMech P).coriolisVec q v +
          AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q) 3 +
        P.lr * (fu 1 - fu 2) := by
  rw [aerialManipulatorClassicalTau]

/-- Classical control input parameterization `u = (F_1, F_2, τ) = F_u(y_{[0,4]})`. -/
noncomputable def aerialManipulatorClassicalFu (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![4, 4, 4]) : Fin 3 → ℝ :=
  let fu := aerialManipulatorFuTilde P Y
  ![fu 1, fu 2, aerialManipulatorClassicalTau P Y]

/-- Coordinate evaluation of `aerialManipulatorClassicalFu`. -/
theorem aerialManipulatorClassicalFu_eq (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![4, 4, 4]) :
    aerialManipulatorClassicalFu P Y =
      let fu := aerialManipulatorFuTilde P Y
      ![fu 1, fu 2, aerialManipulatorClassicalTau P Y] := by
  rw [aerialManipulatorClassicalFu]

private lemma contDiffOn_fderiv_eval_cfg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (v : E) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ g x v) U := by
  have hun : ContDiffOn ℝ (∞ + 1) (Function.uncurry fun (_ : Unit) z ↦ g z) (Set.univ ×ˢ U) :=
    hg.comp contDiffOn_snd fun _ h ↦ h.2
  have hfd : ContDiffOn ℝ ∞ (fun p : Unit × E ↦ fderiv ℝ g p.2) (Set.univ ×ˢ U) :=
    hun.fderiv_right hU
  have hpair : ContDiffOn ℝ ∞ (fun x : E ↦ ((), x)) U := contDiffOn_const.prodMk contDiffOn_id
  exact (hfd.clm_apply contDiffOn_const).comp hpair fun x hx ↦ ⟨Set.mem_univ (), hx⟩

private lemma contDiffOn_jetTotalDeriv_cfg {m : ℕ} {ι : Type*} [Fintype ι]
    {B B' : MultiIndex m} (hBB' : B + MultiIndex.const m 1 ≤ B')
    {F : JetSpace 0 B → ι → ℝ} {U : Set (JetSpace 0 B)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun Y : JetSpace 0 B' ↦ jetTotalDeriv F (jetRestrict le_rfl hBB' Y))
      {Y : JetSpace 0 B' |
        jetRestrict le_rfl
          (fun j ↦ le_trans (le_add_of_nonneg_right zero_le_one) (hBB' j)) Y ∈ U} := by
  let hB : B ≤ B' := fun j ↦ le_trans (le_add_of_nonneg_right zero_le_one) (hBB' j)
  let π : JetSpace 0 B' →L[ℝ] JetSpace 0 B :=
    { toFun := jetRestrict le_rfl hB
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl hB).continuous }
  let D : Set (JetSpace 0 B') := {Y : JetSpace 0 B' | π Y ∈ U}
  rw [contDiffOn_pi]; intro i
  have hFi : ContDiffOn ℝ ∞ (fun Z ↦ F Z i) U := contDiffOn_pi.mp hF i
  have hsum : ContDiffOn ℝ ∞ (fun Y : JetSpace 0 B' ↦
      ∑ idx : JetIdx 0 B, fderiv ℝ (fun Z ↦ F Z i) (π Y) (Pi.single idx 1) *
        Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
          have := idx.2.2.2; have h := hBB' idx.1; change B idx.1 + 1 ≤ B' idx.1 at h
          omega⟩⟩) D := by
    refine ContDiffOn.sum fun idx _ ↦ ?_
    have hjac : ContDiffOn ℝ ∞
        (fun Y : JetSpace 0 B' ↦ fderiv ℝ (fun Z ↦ F Z i) (π Y) (Pi.single idx 1)) D :=
      (contDiffOn_fderiv_eval_cfg hU hFi (Pi.single idx 1)).comp
        π.contDiff.contDiffOn fun _ hY ↦ hY
    have hcoord : ContDiffOn ℝ ∞ (fun Y : JetSpace 0 B' ↦
        Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
          have := idx.2.2.2; have h := hBB' idx.1; change B idx.1 + 1 ≤ B' idx.1 at h
          omega⟩⟩) D := by fun_prop
    exact hjac.mul hcoord
  refine hsum.congr fun Y _ ↦ ?_
  rw [jetTotalDeriv_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [AdjointSensitivity.coordJacobian_apply]; rfl

/-- Smoothness (`C^∞`) of `aerialManipulatorClassicalFq` on the lifted order-2 flat domain. -/
theorem smooth_aerialManipulatorClassicalFq (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorClassicalFq P)
      {Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y ∈
          aerialManipulatorFlatDom2 P} := by
  let D := {Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) |
    jetRestrict le_rfl two_le_r4_sub2 Y ∈ aerialManipulatorFlatDom2 P}
  have hfq : ContDiffOn ℝ ∞
      (fun Y ↦ aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_r4_sub2 Y)) D :=
    (smooth_aerialManipulatorFqTilde P).comp
      (contDiff_jetRestrict le_rfl two_le_r4_sub2).contDiffOn fun _ h ↦ h
  have hphi : ContDiffOn ℝ ∞ (fun Y ↦ aerialManipulatorPhi P (jetRestrict le_rfl two_le_r4_sub2 Y))
      D :=
    (smooth_aerialManipulatorPhi P).comp
      (contDiff_jetRestrict le_rfl two_le_r4_sub2).contDiffOn fun _ h ↦ h
  have hfn : aerialManipulatorClassicalFq P = fun Y ↦
      ![aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_r4_sub2 Y) 0,
        aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_r4_sub2 Y) 1,
        aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_r4_sub2 Y) 2,
        aerialManipulatorPhi P (jetRestrict le_rfl two_le_r4_sub2 Y)] := by
    ext Y i; rw [aerialManipulatorClassicalFq_eq]
  rw [hfn, contDiffOn_pi]; intro i; fin_cases i
  · exact contDiffOn_pi.mp hfq 0
  · exact contDiffOn_pi.mp hfq 1
  · exact contDiffOn_pi.mp hfq 2
  · exact hphi

/-- Smoothness (`C^∞`) of `aerialManipulatorClassicalFv` on the lifted order-3 flat domain. -/
theorem smooth_aerialManipulatorClassicalFv (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorClassicalFv P)
      {Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y ∈
          aerialManipulatorFlatDom3 P} := by
  let D := {Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) |
    jetRestrict le_rfl three_le_r4_sub1 Y ∈ aerialManipulatorFlatDom3 P}
  have hfv : ContDiffOn ℝ ∞
      (fun Y ↦ aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_r4_sub1 Y)) D :=
    (smooth_aerialManipulatorFvTilde P).comp
      (contDiff_jetRestrict le_rfl three_le_r4_sub1).contDiffOn fun _ h ↦ h
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
  have hphiVec : ContDiffOn ℝ ∞ phiVec (aerialManipulatorFlatDom2 P) :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i; exact smooth_aerialManipulatorPhi P
  have hdphi_direct : ContDiffOn ℝ ∞ (jetTotalDeriv phiVec)
      {Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) |
        jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le) Z ∈
          aerialManipulatorFlatDom2 P} :=
    contDiffOn_jetTotalDeriv_cfg le_rfl (isOpen_aerialManipulatorFlatDom2 P) hphiVec
  have hdphi : ContDiffOn ℝ ∞ (fun Y ↦
      jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_r4_sub1 Y) 0) D :=
    (contDiffOn_pi.mp hdphi_direct 0).comp
      (contDiff_jetRestrict le_rfl two_add1_le_r4_sub1).contDiffOn fun _ hY ↦ hY
  have hfn : aerialManipulatorClassicalFv P = fun Y ↦
      ![aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_r4_sub1 Y) 0,
        aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_r4_sub1 Y) 1,
        aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_r4_sub1 Y) 2,
        jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_r4_sub1 Y) 0] := by
    ext Y i; rw [aerialManipulatorClassicalFv_eq]
  rw [hfn, contDiffOn_pi]; intro i; fin_cases i
  · exact contDiffOn_pi.mp hfv 0
  · exact contDiffOn_pi.mp hfv 1
  · exact contDiffOn_pi.mp hfv 2
  · exact hdphi

/-- Smoothness (`C^∞`) of `aerialManipulatorClassicalFu` on `aerialManipulatorFlatDom4 P`. -/
theorem smooth_aerialManipulatorClassicalFu (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorClassicalFu P) (aerialManipulatorFlatDom4 P) := by
  let D4 := aerialManipulatorFlatDom4 P
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
  have hphiVec : ContDiffOn ℝ ∞ phiVec (aerialManipulatorFlatDom2 P) :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i; exact smooth_aerialManipulatorPhi P
  have hphi : ContDiffOn ℝ ∞ (fun Y ↦ aerialManipulatorPhi P (jetRestrict le_rfl two_le_r4 Y))
      D4 :=
    (smooth_aerialManipulatorPhi P).comp
      (contDiff_jetRestrict le_rfl two_le_r4).contDiffOn fun _ hY ↦ hY
  have hdphi0 : ContDiffOn ℝ ∞ (jetIterTotalDeriv 0 phiVec)
      {W : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ)) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) W ∈
          aerialManipulatorFlatDom2 P} :=
    hphiVec.comp (contDiff_jetRestrict le_rfl (by intro j; fin_cases j <;> decide)).contDiffOn
      fun _ hW ↦ hW
  have hdphi_base : ContDiffOn ℝ ∞ (jetIterTotalDeriv 1 phiVec)
      {Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Z ∈
          aerialManipulatorFlatDom2 P} :=
    contDiffOn_jetTotalDeriv_cfg (B := ![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ))
      (by intro j; fin_cases j <;> decide)
      ((isOpen_aerialManipulatorFlatDom2 P).preimage
        (contDiff_jetRestrict le_rfl (by intro j; fin_cases j <;> decide)).continuous) hdphi0
  have hdphi_direct : ContDiffOn ℝ ∞ (jetTotalDeriv phiVec)
      {Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Z ∈
          aerialManipulatorFlatDom2 P} :=
    contDiffOn_jetTotalDeriv_cfg le_rfl (isOpen_aerialManipulatorFlatDom2 P) hphiVec
  have hdphi : ContDiffOn ℝ ∞ (fun Y ↦
      jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_r4 Y) 0) D4 :=
    (contDiffOn_pi.mp hdphi_direct 0).comp
      (contDiff_jetRestrict le_rfl two_add1_le_r4).contDiffOn fun _ hY ↦ hY
  have hddphi_base : ContDiffOn ℝ ∞ (jetIterTotalDeriv 2 phiVec)
      {Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ)) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Z ∈
          aerialManipulatorFlatDom2 P} :=
    contDiffOn_jetTotalDeriv_cfg (B := ![2, 2, 2] + MultiIndex.const 3 1)
      (by intro j; fin_cases j <;> decide)
      ((isOpen_aerialManipulatorFlatDom2 P).preimage
        (contDiff_jetRestrict le_rfl (by intro j; fin_cases j <;> decide)).continuous) hdphi_base
  have hddphi : ContDiffOn ℝ ∞ (fun Y ↦
      jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl two_add2_le_r4 Y) 0) D4 :=
    (contDiffOn_pi.mp hddphi_base 0).comp
      (contDiff_jetRestrict le_rfl two_add2_le_r4).contDiffOn fun _ hY ↦ hY
  have hfq : ContDiffOn ℝ ∞
      (fun Y ↦ aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_r4 Y)) D4 :=
    (smooth_aerialManipulatorFqTilde P).comp
      (contDiff_jetRestrict le_rfl two_le_r4).contDiffOn fun _ hY ↦ hY
  have hfv : ContDiffOn ℝ ∞
      (fun Y ↦ aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_r4 Y)) D4 :=
    (smooth_aerialManipulatorFvTilde P).comp
      (contDiff_jetRestrict le_rfl three_le_r4).contDiffOn fun _ hY ↦ hY
  have haVec : ContDiffOn ℝ ∞ (fun Y ↦
      jetTotalDeriv (aerialManipulatorFvTilde P) (jetRestrict le_rfl three_add1_le_r4 Y)) D4 :=
    contDiffOn_jetTotalDeriv_cfg three_add1_le_r4 (isOpen_aerialManipulatorFlatDom3 P)
      (smooth_aerialManipulatorFvTilde P)
  have hfu := smooth_aerialManipulatorFuTilde P
  let qFn : JetSpace 0 ![4, 4, 4] → Fin 4 → ℝ := fun Y ↦
    ![aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_r4 Y) 0,
      aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_r4 Y) 1,
      Y ⟨2, ⟨0, by decide, by decide⟩⟩,
      aerialManipulatorPhi P (jetRestrict le_rfl two_le_r4 Y)]
  let vFn : JetSpace 0 ![4, 4, 4] → Fin 4 → ℝ := fun Y ↦
    ![aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_r4 Y) 0,
      aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_r4 Y) 1,
      Y ⟨2, ⟨1, by decide, by decide⟩⟩,
      jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_r4 Y) 0]
  let aFn : JetSpace 0 ![4, 4, 4] → Fin 4 → ℝ := fun Y ↦
    ![jetTotalDeriv (aerialManipulatorFvTilde P) (jetRestrict le_rfl three_add1_le_r4 Y) 0,
      jetTotalDeriv (aerialManipulatorFvTilde P) (jetRestrict le_rfl three_add1_le_r4 Y) 1,
      Y ⟨2, ⟨2, by decide, by decide⟩⟩,
      jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl two_add2_le_r4 Y) 0]
  have hq : ContDiffOn ℝ ∞ qFn D4 := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact contDiffOn_pi.mp hfq 0
    · exact contDiffOn_pi.mp hfq 1
    · change ContDiffOn ℝ ∞ (fun Y : JetSpace 0 ![4, 4, 4] ↦ Y ⟨2, ⟨0, by decide, by decide⟩⟩) D4
      fun_prop
    · exact hphi
  have hv : ContDiffOn ℝ ∞ vFn D4 := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact contDiffOn_pi.mp hfv 0
    · exact contDiffOn_pi.mp hfv 1
    · change ContDiffOn ℝ ∞ (fun Y : JetSpace 0 ![4, 4, 4] ↦ Y ⟨2, ⟨1, by decide, by decide⟩⟩) D4
      fun_prop
    · exact hdphi
  have ha : ContDiffOn ℝ ∞ aFn D4 := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact contDiffOn_pi.mp haVec 0
    · exact contDiffOn_pi.mp haVec 1
    · change ContDiffOn ℝ ∞ (fun Y : JetSpace 0 ![4, 4, 4] ↦ Y ⟨2, ⟨2, by decide, by decide⟩⟩) D4
      fun_prop
    · exact hddphi
  have hma : ContDiffOn ℝ ∞ (fun Y ↦ (aerialManipulatorMetric P (qFn Y) *ᵥ aFn Y) 3) D4 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact (((((smooth_aerialManipulatorMetric P 3 0).comp hq fun _ _ ↦ Set.mem_univ _).mul
      (contDiffOn_pi.mp ha 0)).add
      (((smooth_aerialManipulatorMetric P 3 1).comp hq fun _ _ ↦ Set.mem_univ _).mul
      (contDiffOn_pi.mp ha 1))).add
      (((smooth_aerialManipulatorMetric P 3 2).comp hq fun _ _ ↦ Set.mem_univ _).mul
      (contDiffOn_pi.mp ha 2))).add
      (((smooth_aerialManipulatorMetric P 3 3).comp hq fun _ _ ↦ Set.mem_univ _).mul
      (contDiffOn_pi.mp ha 3))
  have hcor : ContDiffOn ℝ ∞
      (fun Y ↦ (aerialManipulatorClassicalMech P).coriolisVec (qFn Y) (vFn Y) 3) D4 := by
    have hcor_eq : (fun Y : JetSpace 0 ![4, 4, 4] ↦
        (aerialManipulatorClassicalMech P).coriolisVec (qFn Y) (vFn Y) 3) =
        fun Y ↦ ∑ k : Fin 4, ∑ l : Fin 4,
          (fderiv ℝ (fun q' ↦ aerialManipulatorMetric P q' 3 k) (qFn Y) (Pi.single l 1) -
            1 / 2 * fderiv ℝ (fun q' ↦ aerialManipulatorMetric P q' k l) (qFn Y)
              (Pi.single 3 1)) * vFn Y k * vFn Y l := by
      ext Y; rw [MechanicalLagrangian.coriolisVec_def, aerialManipulatorClassicalMech_metric]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [AdjointSensitivity.coordGrad_apply, AdjointSensitivity.coordGrad_apply]
    rw [hcor_eq]
    refine ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦ ?_
    have hd1 := (contDiffOn_fderiv_eval_cfg isOpen_univ (smooth_aerialManipulatorMetric P 3 k)
      (Pi.single l 1)).comp hq fun _ _ ↦ Set.mem_univ _
    have hd2 := (contDiffOn_fderiv_eval_cfg isOpen_univ (smooth_aerialManipulatorMetric P k l)
      (Pi.single 3 1)).comp hq fun _ _ ↦ Set.mem_univ _
    exact ((hd1.sub (contDiffOn_const.mul hd2)).mul (contDiffOn_pi.mp hv k)).mul
      (contDiffOn_pi.mp hv l)
  have hpot : ContDiffOn ℝ ∞
      (fun Y ↦ AdjointSensitivity.coordGrad (aerialManipulatorPotential P) (qFn Y) 3) D4 := by
    refine ((contDiffOn_fderiv_eval_cfg isOpen_univ (smooth_aerialManipulatorPotential P)
      (Pi.single 3 1)).comp hq fun _ _ ↦ Set.mem_univ _).congr fun Y _ ↦ ?_
    rw [AdjointSensitivity.coordGrad_apply]; rfl
  have htau : ContDiffOn ℝ ∞ (aerialManipulatorClassicalTau P) D4 := by
    have htau_eq : aerialManipulatorClassicalTau P = fun Y ↦
        ((aerialManipulatorMetric P (qFn Y) *ᵥ aFn Y) 3 +
          (aerialManipulatorClassicalMech P).coriolisVec (qFn Y) (vFn Y) 3 +
          AdjointSensitivity.coordGrad (aerialManipulatorPotential P) (qFn Y) 3) +
        P.lr * (aerialManipulatorFuTilde P Y 1 - aerialManipulatorFuTilde P Y 2) := by
      ext Y; rw [aerialManipulatorClassicalTau]; simp only [Pi.add_apply]; rfl
    rw [htau_eq]
    exact ((hma.add hcor).add hpot).add
      (contDiffOn_const.mul ((contDiffOn_pi.mp hfu 1).sub (contDiffOn_pi.mp hfu 2)))
  have hfn : aerialManipulatorClassicalFu P = fun Y ↦
      ![aerialManipulatorFuTilde P Y 1, aerialManipulatorFuTilde P Y 2,
        aerialManipulatorClassicalTau P Y] := by
    ext Y i; rw [aerialManipulatorClassicalFu_eq]
  rw [hfn, contDiffOn_pi]; intro i; fin_cases i
  · exact contDiffOn_pi.mp hfu 1
  · exact contDiffOn_pi.mp hfu 2
  · exact htau

/-- Kinematic compatibility `F_v = d/dt F_q` for the classical aerial manipulator flat
parameterization on the open order-3 flat domain. -/
theorem aerialManipulator_Fv_eq_deriv_sub1 (P : AerialManipulatorParams)
    {Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1)}
    (hY : jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y ∈
      aerialManipulatorFlatDom3 P) :
    aerialManipulatorClassicalFv P Y =
      jetTotalDeriv (aerialManipulatorClassicalFq P)
        (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y) := by
  let Y₃ := jetRestrict le_rfl three_le_r4_sub1 Y
  let Y₂ := jetRestrict le_rfl two_le_three_idx Y₃
  have hY₂ : Y₂ ∈ aerialManipulatorFlatDom2 P := hY
  let π : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) →L[ℝ]
      JetSpace 0 ![2, 2, 2] :=
    { toFun := jetRestrict le_rfl two_le_r4_sub2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl two_le_r4_sub2).continuous }
  have hfq_diff : DifferentiableAt ℝ (aerialManipulatorFqTilde P) Y₂ :=
    ((smooth_aerialManipulatorFqTilde P).differentiableOn (by decide) Y₂ hY₂).differentiableAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hY₂)
  have hphi_diff : DifferentiableAt ℝ (aerialManipulatorPhi P) Y₂ :=
    ((smooth_aerialManipulatorPhi P).differentiableOn (by decide) Y₂ hY₂).differentiableAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hY₂)
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
  ext i
  rw [aerialManipulatorClassicalFv_eq, jetTotalDeriv_apply_eq_fderiv]
  have harg : jetRestrict le_rfl
      (MultiIndex.le_add_const ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) one_pos.le)
      (jetRestrict le_rfl r4_sub2_add1_le_r4_sub1 Y) =
      jetRestrict le_rfl r4_sub2_le_r4_sub1 Y := rfl
  change _ = fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFq P Z i)
      (jetRestrict le_rfl
        (MultiIndex.le_add_const ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) one_pos.le)
        (jetRestrict le_rfl r4_sub2_add1_le_r4_sub1 Y))
      (jetStepVec ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2)
        (jetRestrict le_rfl r4_sub2_add1_le_r4_sub1 Y))
  rw [harg]
  have hstep : π (jetStepVec ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2)
      (jetRestrict le_rfl r4_sub2_add1_le_r4_sub1 Y)) =
      jetStepVec ![2, 2, 2] (jetRestrict le_rfl two_add1_le_r4_sub1 Y) := by
    ext ⟨j, ⟨α, h0, h2⟩⟩; rfl
  have hπarg : π (jetRestrict le_rfl r4_sub2_le_r4_sub1 Y) = Y₂ := rfl
  fin_cases i
  · change aerialManipulatorFvTilde P Y₃ 0 =
        fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFq P Z 0)
          (jetRestrict le_rfl r4_sub2_le_r4_sub1 Y)
          (jetStepVec ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2)
            (jetRestrict le_rfl r4_sub2_add1_le_r4_sub1 Y))
    rw [aerialManipulatorFvTilde_def, jetTotalDeriv_apply_eq_fderiv]
    have hcomp : (fun Z ↦ aerialManipulatorClassicalFq P Z 0) =
        (fun W ↦ aerialManipulatorFqTilde P W 0) ∘ π := by
      ext Z; rw [aerialManipulatorClassicalFq_eq]; rfl
    have hd : DifferentiableAt ℝ (fun W ↦ aerialManipulatorFqTilde P W 0)
        (π (jetRestrict le_rfl r4_sub2_le_r4_sub1 Y)) := by
      rw [hπarg]; exact differentiableAt_pi.mp hfq_diff 0
    rw [hcomp, fderiv_comp _ hd π.differentiableAt, ContinuousLinearMap.comp_apply, π.fderiv,
      hstep, hπarg]; rfl
  · change aerialManipulatorFvTilde P Y₃ 1 =
        fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFq P Z 1)
          (jetRestrict le_rfl r4_sub2_le_r4_sub1 Y)
          (jetStepVec ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2)
            (jetRestrict le_rfl r4_sub2_add1_le_r4_sub1 Y))
    rw [aerialManipulatorFvTilde_def, jetTotalDeriv_apply_eq_fderiv]
    have hcomp : (fun Z ↦ aerialManipulatorClassicalFq P Z 1) =
        (fun W ↦ aerialManipulatorFqTilde P W 1) ∘ π := by
      ext Z; rw [aerialManipulatorClassicalFq_eq]; rfl
    have hd : DifferentiableAt ℝ (fun W ↦ aerialManipulatorFqTilde P W 1)
        (π (jetRestrict le_rfl r4_sub2_le_r4_sub1 Y)) := by
      rw [hπarg]; exact differentiableAt_pi.mp hfq_diff 1
    rw [hcomp, fderiv_comp _ hd π.differentiableAt, ContinuousLinearMap.comp_apply, π.fderiv,
      hstep, hπarg]; rfl
  · change aerialManipulatorFvTilde P Y₃ 2 =
        fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFq P Z 2)
          (jetRestrict le_rfl r4_sub2_le_r4_sub1 Y)
          (jetStepVec ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2)
            (jetRestrict le_rfl r4_sub2_add1_le_r4_sub1 Y))
    rw [aerialManipulatorFvTilde_def, jetTotalDeriv_apply_eq_fderiv]
    have hcomp : (fun Z ↦ aerialManipulatorClassicalFq P Z 2) =
        (fun W ↦ aerialManipulatorFqTilde P W 2) ∘ π := by
      ext Z; rw [aerialManipulatorClassicalFq_eq]; rfl
    have hd : DifferentiableAt ℝ (fun W ↦ aerialManipulatorFqTilde P W 2)
        (π (jetRestrict le_rfl r4_sub2_le_r4_sub1 Y)) := by
      rw [hπarg]; exact differentiableAt_pi.mp hfq_diff 2
    rw [hcomp, fderiv_comp _ hd π.differentiableAt, ContinuousLinearMap.comp_apply, π.fderiv,
      hstep, hπarg]; rfl
  · change jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_r4_sub1 Y) 0 =
        fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFq P Z 3)
          (jetRestrict le_rfl r4_sub2_le_r4_sub1 Y)
          (jetStepVec ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2)
            (jetRestrict le_rfl r4_sub2_add1_le_r4_sub1 Y))
    rw [jetTotalDeriv_apply_eq_fderiv]
    have hcomp : (fun Z ↦ aerialManipulatorClassicalFq P Z 3) = aerialManipulatorPhi P ∘ π := by
      ext Z; rw [aerialManipulatorClassicalFq_eq]; rfl
    have hd : DifferentiableAt ℝ (aerialManipulatorPhi P)
        (π (jetRestrict le_rfl r4_sub2_le_r4_sub1 Y)) := by
      rw [hπarg]; exact hphi_diff
    rw [hcomp, fderiv_comp _ hd π.differentiableAt, ContinuousLinearMap.comp_apply, π.fderiv,
      hstep, hπarg]; rfl

/-- Closed-form chain-rule expansion of `F_{ṽ}` on `aerialManipulatorFlatDom3 P`. -/
theorem aerialManipulator_fvTilde_formula (P : AerialManipulatorParams)
    {W₃ : JetSpace 0 ![3, 3, 3]} (hW₃ : W₃ ∈ aerialManipulatorFlatDom3 P) :
    let W₂ := jetRestrict le_rfl two_le_three_idx W₃
    let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
    let u := aerialManipulatorPhi P W₂ + W₂ ⟨2, ⟨0, by decide, by decide⟩⟩
    let du := jetTotalDeriv phiVec
      (jetRestrict (B := ![2, 2, 2] + MultiIndex.const 3 1) le_rfl
        (by intro j; fin_cases j <;> decide) W₃) 0 +
      W₃ ⟨2, ⟨1, by decide, by decide⟩⟩
    aerialManipulatorFvTilde P W₃ =
      ![W₃ ⟨0, ⟨1, by decide, by decide⟩⟩ - P.re * Real.sin u * du,
        W₃ ⟨1, ⟨1, by decide, by decide⟩⟩ + P.re * Real.cos u * du,
        W₃ ⟨2, ⟨1, by decide, by decide⟩⟩] := by
  intro W₂ phiVec u du
  have hW₂ : W₂ ∈ aerialManipulatorFlatDom2 P := hW₃
  have hphi_diff : DifferentiableAt ℝ (aerialManipulatorPhi P) W₂ :=
    ((smooth_aerialManipulatorPhi P).differentiableOn (by decide) W₂ hW₂).differentiableAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hW₂)
  let p2 : JetIdx 0 ![2, 2, 2] → (JetSpace 0 ![2, 2, 2] →L[ℝ] ℝ) :=
    fun idx ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![2, 2, 2] ↦ ℝ) idx
  have hp00 : HasFDerivAt (fun Z : JetSpace 0 ![2, 2, 2] ↦ Z ⟨0, ⟨0, by decide, by decide⟩⟩)
      (p2 ⟨0, ⟨0, by decide, by decide⟩⟩) W₂ := (p2 ⟨0, ⟨0, by decide, by decide⟩⟩).hasFDerivAt
  have hp10 : HasFDerivAt (fun Z : JetSpace 0 ![2, 2, 2] ↦ Z ⟨1, ⟨0, by decide, by decide⟩⟩)
      (p2 ⟨1, ⟨0, by decide, by decide⟩⟩) W₂ := (p2 ⟨1, ⟨0, by decide, by decide⟩⟩).hasFDerivAt
  have hp20 : HasFDerivAt (fun Z : JetSpace 0 ![2, 2, 2] ↦ Z ⟨2, ⟨0, by decide, by decide⟩⟩)
      (p2 ⟨2, ⟨0, by decide, by decide⟩⟩) W₂ := (p2 ⟨2, ⟨0, by decide, by decide⟩⟩).hasFDerivAt
  have hu_diff : HasFDerivAt (fun Z ↦ aerialManipulatorPhi P Z + Z ⟨2, ⟨0, by decide, by decide⟩⟩)
      (fderiv ℝ (aerialManipulatorPhi P) W₂ + p2 ⟨2, ⟨0, by decide, by decide⟩⟩) W₂ :=
    hphi_diff.hasFDerivAt.add hp20
  have hdphi_val : fderiv ℝ (aerialManipulatorPhi P) W₂
      (jetStepVec ![2, 2, 2] (jetRestrict le_rfl two_add1_le_three W₃)) =
      jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_three W₃) 0 := by
    symm; exact jetTotalDeriv_apply_of_hasFDerivAt hphi_diff.hasFDerivAt
  ext i
  rw [aerialManipulatorFvTilde_def]
  fin_cases i
  · have hcos : HasFDerivAt (fun Z ↦ aerialManipulatorFqTilde P Z 0)
        (p2 ⟨0, ⟨0, by decide, by decide⟩⟩ +
          (-P.re * Real.sin u) • (fderiv ℝ (aerialManipulatorPhi P) W₂ +
            p2 ⟨2, ⟨0, by decide, by decide⟩⟩)) W₂ := by
      have hd := hp00.add
        (((Real.hasDerivAt_cos u).comp_hasFDerivAt W₂ hu_diff).const_mul P.re)
      refine hd.congr_fderiv ?_
      ext V; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    rw [jetTotalDeriv_apply_of_hasFDerivAt hcos]
    simp only [p2, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hdphi_val]
    change W₃ ⟨0, ⟨1, by decide, by decide⟩⟩ + (-P.re * Real.sin u) *
        (jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_three W₃) 0 +
          W₃ ⟨2, ⟨1, by decide, by decide⟩⟩) =
      W₃ ⟨0, ⟨1, by decide, by decide⟩⟩ - P.re * Real.sin u * du
    dsimp only [du]; ring
  · have hsin : HasFDerivAt (fun Z ↦ aerialManipulatorFqTilde P Z 1)
        (p2 ⟨1, ⟨0, by decide, by decide⟩⟩ +
          (P.re * Real.cos u) • (fderiv ℝ (aerialManipulatorPhi P) W₂ +
            p2 ⟨2, ⟨0, by decide, by decide⟩⟩)) W₂ := by
      have hd := hp10.add
        (((Real.hasDerivAt_sin u).comp_hasFDerivAt W₂ hu_diff).const_mul P.re)
      refine hd.congr_fderiv ?_
      ext V; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    rw [jetTotalDeriv_apply_of_hasFDerivAt hsin]
    simp only [p2, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hdphi_val]
    change W₃ ⟨1, ⟨1, by decide, by decide⟩⟩ + (P.re * Real.cos u) *
        (jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_three W₃) 0 +
          W₃ ⟨2, ⟨1, by decide, by decide⟩⟩) =
      W₃ ⟨1, ⟨1, by decide, by decide⟩⟩ + P.re * Real.cos u * du
    dsimp only [du]
  · have h2 : HasFDerivAt (fun Z ↦ aerialManipulatorFqTilde P Z 2)
        (p2 ⟨2, ⟨0, by decide, by decide⟩⟩) W₂ := hp20
    rw [jetTotalDeriv_apply_of_hasFDerivAt h2]; rfl

/-- Closed-form second-derivative expansion of `d/dt F_{ṽ}` on `aerialManipulatorFlatDom4 P`. -/
theorem aerialManipulator_aVec_formula (P : AerialManipulatorParams)
    {Y : JetSpace 0 ![4, 4, 4]} (hY : Y ∈ aerialManipulatorFlatDom4 P) :
    let Y₂ := jetRestrict (B := ![2, 2, 2]) le_rfl (by intro j; fin_cases j <;> decide) Y
    let Y₃₂ := jetRestrict (B := ![2, 2, 2] + MultiIndex.const 3 1) le_rfl
      (by intro j; fin_cases j <;> decide) Y
    let Y₄₂ := jetRestrict (B := ![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ)) le_rfl
      (by intro j; fin_cases j <;> decide) Y
    let Y₄₃ := jetRestrict (B := ![3, 3, 3] + MultiIndex.const 3 1) le_rfl
      (by intro j; fin_cases j <;> decide) Y
    let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
    let u := aerialManipulatorPhi P Y₂ + Y ⟨2, ⟨0, by decide, by decide⟩⟩
    let du := jetTotalDeriv phiVec Y₃₂ 0 + Y ⟨2, ⟨1, by decide, by decide⟩⟩
    let ddu := jetIterTotalDeriv 2 phiVec Y₄₂ 0 + Y ⟨2, ⟨2, by decide, by decide⟩⟩
    let aVec := jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃
    aVec 0 = Y ⟨0, ⟨2, by decide, by decide⟩⟩ -
        P.re * Real.cos u * du ^ 2 - P.re * Real.sin u * ddu ∧
    aVec 1 = Y ⟨1, ⟨2, by decide, by decide⟩⟩ -
        P.re * Real.sin u * du ^ 2 + P.re * Real.cos u * ddu := by
  intro Y₂ Y₃₂ Y₄₂ Y₄₃ phiVec u du ddu aVec
  let Y₃ := jetRestrict le_rfl three_le_r4 Y
  have hY₃ : Y₃ ∈ aerialManipulatorFlatDom3 P := hY
  have hY₂ : Y₂ ∈ aerialManipulatorFlatDom2 P := hY
  let uFn : JetSpace 0 ![3, 3, 3] → ℝ := fun W₃ ↦
    aerialManipulatorPhi P (jetRestrict le_rfl two_le_three_idx W₃) +
      W₃ ⟨2, ⟨0, by decide, by decide⟩⟩
  let dphiFn : JetSpace 0 ![3, 3, 3] → ℝ :=
    fun W₃ ↦ jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_three W₃) 0
  let duFn : JetSpace 0 ![3, 3, 3] → ℝ :=
    fun W₃ ↦ dphiFn W₃ + W₃ ⟨2, ⟨1, by decide, by decide⟩⟩
  let G : JetSpace 0 ![3, 3, 3] → Fin 3 → ℝ := fun W₃ ↦
    ![W₃ ⟨0, ⟨1, by decide, by decide⟩⟩ - P.re * Real.sin (uFn W₃) * duFn W₃,
      W₃ ⟨1, ⟨1, by decide, by decide⟩⟩ + P.re * Real.cos (uFn W₃) * duFn W₃,
      W₃ ⟨2, ⟨1, by decide, by decide⟩⟩]
  have hcongr : jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ = jetTotalDeriv G Y₄₃ :=
    jetTotalDeriv_congr_open (isOpen_aerialManipulatorFlatDom3 P)
      (fun _ hW ↦ aerialManipulator_fvTilde_formula P hW) hY₃
  have hphiVec : ContDiffOn ℝ ∞ phiVec (aerialManipulatorFlatDom2 P) :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i; exact smooth_aerialManipulatorPhi P
  have hdphi_direct : ContDiffOn ℝ ∞ (jetTotalDeriv phiVec)
      {Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) |
        jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le) Z ∈
          aerialManipulatorFlatDom2 P} :=
    contDiffOn_jetTotalDeriv_cfg le_rfl (isOpen_aerialManipulatorFlatDom2 P) hphiVec
  have hdphi_cd : ContDiffOn ℝ ∞ dphiFn (aerialManipulatorFlatDom3 P) :=
    (contDiffOn_pi.mp hdphi_direct 0).comp
      (contDiff_jetRestrict le_rfl two_add1_le_three).contDiffOn fun _ hW ↦ hW
  have hdphi_diff : DifferentiableAt ℝ dphiFn Y₃ :=
    (hdphi_cd.differentiableOn (by decide) Y₃ hY₃).differentiableAt
      ((isOpen_aerialManipulatorFlatDom3 P).mem_nhds hY₃)
  have hphi_cd : ContDiffOn ℝ ∞ (fun W₃ ↦ aerialManipulatorPhi P
      (jetRestrict le_rfl two_le_three_idx W₃)) (aerialManipulatorFlatDom3 P) :=
    (smooth_aerialManipulatorPhi P).comp
      (contDiff_jetRestrict le_rfl two_le_three_idx).contDiffOn fun _ hW ↦ hW
  have hphi_diff : DifferentiableAt ℝ (fun W₃ ↦ aerialManipulatorPhi P
      (jetRestrict le_rfl two_le_three_idx W₃)) Y₃ :=
    (hphi_cd.differentiableOn (by decide) Y₃ hY₃).differentiableAt
      ((isOpen_aerialManipulatorFlatDom3 P).mem_nhds hY₃)
  have hu_diff : DifferentiableAt ℝ uFn Y₃ := hphi_diff.add (by fun_prop)
  have hdu_diff : DifferentiableAt ℝ duFn Y₃ := hdphi_diff.add (by fun_prop)
  let p3 : JetIdx 0 ![3, 3, 3] → (JetSpace 0 ![3, 3, 3] →L[ℝ] ℝ) :=
    fun idx ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![3, 3, 3] ↦ ℝ) idx
  have hp01 : HasFDerivAt (fun W₃ : JetSpace 0 ![3, 3, 3] ↦ W₃ ⟨0, ⟨1, by decide, by decide⟩⟩)
      (p3 ⟨0, ⟨1, by decide, by decide⟩⟩) Y₃ := (p3 ⟨0, ⟨1, by decide, by decide⟩⟩).hasFDerivAt
  have hp11 : HasFDerivAt (fun W₃ : JetSpace 0 ![3, 3, 3] ↦ W₃ ⟨1, ⟨1, by decide, by decide⟩⟩)
      (p3 ⟨1, ⟨1, by decide, by decide⟩⟩) Y₃ := (p3 ⟨1, ⟨1, by decide, by decide⟩⟩).hasFDerivAt
  have hp21 : HasFDerivAt (fun W₃ : JetSpace 0 ![3, 3, 3] ↦ W₃ ⟨2, ⟨1, by decide, by decide⟩⟩)
      (p3 ⟨2, ⟨1, by decide, by decide⟩⟩) Y₃ := (p3 ⟨2, ⟨1, by decide, by decide⟩⟩).hasFDerivAt
  have hp20 : HasFDerivAt (fun W₃ : JetSpace 0 ![3, 3, 3] ↦ W₃ ⟨2, ⟨0, by decide, by decide⟩⟩)
      (p3 ⟨2, ⟨0, by decide, by decide⟩⟩) Y₃ := (p3 ⟨2, ⟨0, by decide, by decide⟩⟩).hasFDerivAt
  have hu_step : fderiv ℝ uFn Y₃ (jetStepVec ![3, 3, 3] Y₄₃) = du := by
    have hu_fd : HasFDerivAt uFn (fderiv ℝ (fun W₃ ↦
        aerialManipulatorPhi P (jetRestrict le_rfl two_le_three_idx W₃)) Y₃ +
        p3 ⟨2, ⟨0, by decide, by decide⟩⟩) Y₃ := hphi_diff.hasFDerivAt.add hp20
    let π₃₂ : JetSpace 0 ![3, 3, 3] →L[ℝ] JetSpace 0 ![2, 2, 2] :=
      { toFun := jetRestrict le_rfl two_le_three_idx
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (contDiff_jetRestrict le_rfl two_le_three_idx).continuous }
    have hphi2_diff : DifferentiableAt ℝ (aerialManipulatorPhi P) Y₂ :=
      ((smooth_aerialManipulatorPhi P).differentiableOn (by decide) Y₂ hY₂).differentiableAt
        ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hY₂)
    have hfd_phi : fderiv ℝ (aerialManipulatorPhi P ∘ π₃₂) Y₃
        (jetStepVec ![3, 3, 3] Y₄₃) = jetTotalDeriv phiVec Y₃₂ 0 := by
      rw [fderiv_comp Y₃ hphi2_diff π₃₂.differentiableAt, ContinuousLinearMap.comp_apply,
        π₃₂.fderiv]
      symm
      exact jetTotalDeriv_apply_of_hasFDerivAt hphi2_diff.hasFDerivAt
    rw [hu_fd.fderiv, add_apply, ContinuousLinearMap.proj_apply]
    change fderiv ℝ (aerialManipulatorPhi P ∘ π₃₂) Y₃ (jetStepVec ![3, 3, 3] Y₄₃) +
        Y ⟨2, ⟨1, by decide, by decide⟩⟩ = du
    rw [hfd_phi]
  have hdu_step : fderiv ℝ duFn Y₃ (jetStepVec ![3, 3, 3] Y₄₃) = ddu := by
    have hdu_fd : HasFDerivAt duFn (fderiv ℝ dphiFn Y₃ +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
          ⟨2, ⟨1, by decide, by decide⟩⟩) Y₃ := hdphi_diff.hasFDerivAt.add hp21
    rw [hdu_fd.fderiv, add_apply, ContinuousLinearMap.proj_apply]
    have h := jetTotalDeriv_phiVec_restrict_step (P := P) Y
    dsimp only at h
    rw [h]; rfl
  have hsin_fd : HasFDerivAt (fun W₃ ↦ P.re * Real.sin (uFn W₃) * duFn W₃)
      ((P.re * (Real.cos u * du)) • fderiv ℝ uFn Y₃ +
        (P.re * Real.sin u) • fderiv ℝ duFn Y₃) Y₃ := by
    have hs := ((Real.hasDerivAt_sin (uFn Y₃)).comp_hasFDerivAt Y₃ hu_diff.hasFDerivAt).const_mul
      P.re
    have hp := hs.mul hdu_diff.hasFDerivAt
    refine hp.congr_fderiv ?_
    ext V
    have hu_eq : uFn Y₃ = u := rfl
    have hdu_eq : duFn Y₃ = du := rfl
    simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
    rw [hu_eq, hdu_eq]; ring
  have hcos_fd : HasFDerivAt (fun W₃ ↦ P.re * Real.cos (uFn W₃) * duFn W₃)
      ((-P.re * (Real.sin u * du)) • fderiv ℝ uFn Y₃ +
        (P.re * Real.cos u) • fderiv ℝ duFn Y₃) Y₃ := by
    have hc := ((Real.hasDerivAt_cos (uFn Y₃)).comp_hasFDerivAt Y₃ hu_diff.hasFDerivAt).const_mul
      P.re
    have hp := hc.mul hdu_diff.hasFDerivAt
    refine hp.congr_fderiv ?_
    ext V
    have hu_eq : uFn Y₃ = u := rfl
    have hdu_eq : duFn Y₃ = du := rfl
    simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
    rw [hu_eq, hdu_eq]; ring
  constructor
  · change jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 0 = _
    rw [hcongr, jetTotalDeriv_apply_of_hasFDerivAt (hp01.sub hsin_fd)]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hu_step, hdu_step]
    change Y ⟨0, ⟨2, by decide, by decide⟩⟩ - _ = _
    ring
  · change jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 1 = _
    rw [hcongr, jetTotalDeriv_apply_of_hasFDerivAt (hp11.add hcos_fd)]
    simp only [add_apply, smul_apply, smul_eq_mul, hu_step, hdu_step]
    change Y ⟨1, ⟨2, by decide, by decide⟩⟩ + _ = _
    ring

end ClassicalModelConstruction

end Papers.arxiv_2402_05023
