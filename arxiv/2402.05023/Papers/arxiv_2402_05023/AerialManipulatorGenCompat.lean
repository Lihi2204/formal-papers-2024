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

public import Papers.arxiv_2402_05023.AerialManipulatorConfigFlat
public import Papers.arxiv_2402_05023.GeneralizedLagrangian
public import Papers.arxiv_2402_05023.JetChainRules

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generalized Flat Output, Parameterization, and ODE Compatibility for the Planar Aerial Manipulator

This module defines the generalized configuration flat output `aerialManipulatorGenFlatOutput`
and bundled generalized state
parameterization `aerialManipulatorGenParamState` for the 3-DOF
generalized planar aerial manipulator `aerialManipulatorGenDynamics P`,
and proves explicit ODE compatibility (`aerialManipulatorGenFlat_ode_compat_on_dom4`) throughout the
flat jet domain `{Y | Y|_{[0,4]} ∈ aerialManipulatorFlatDom4 P}`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.aerialManipulatorGenDynamics_B_le_two`
* `Papers.arxiv_2402_05023.aerialManipulatorGenFlatOutput`
* `Papers.arxiv_2402_05023.aerialManipulatorGenParamState`
* `Papers.arxiv_2402_05023.aerialManipulatorGenFlat_ode_compat_on_dom4`

## Source correspondence

Corresponds to `main.tex`, Section 5 and Section 5.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section FlatOutputAndCompatibility

private lemma h42 : (![2, 2, 2] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h43 : (![3, 3, 3] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h432 : ![2, 2, 2] + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h442 : ![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h443 : ![3, 3, 3] + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma hR1_2 : ![2, 2, 2] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide
private lemma hR1_3 : ![3, 3, 3] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide
private lemma h3_R2 :
    (![2, 2, 2] + MultiIndex.const 3 1) ≤
      ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) + MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide
private lemma h3_R' :
    (![3, 3, 3] + MultiIndex.const 3 1) ≤
      ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) + MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide
private lemma h6_4 : (![4, 4, 4] : MultiIndex 3) ≤ ![6, 6, 6] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h6_R1 :
    ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) + MultiIndex.const 3 1 ≤ ![6, 6, 6] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h6_41_nat :
    (![4, 4, 4] : MultiIndex 3) + MultiIndex.const 3 ((1 : ℕ) : ℤ) ≤ ![6, 6, 6] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h6_42 : (![4, 4, 4] : MultiIndex 3) + MultiIndex.const 3 (2 : ℤ) ≤ ![6, 6, 6] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h6_42_nat :
    (![4, 4, 4] : MultiIndex 3) + MultiIndex.const 3 ((2 : ℕ) : ℤ) ≤ ![6, 6, 6] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h6_R : (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 ≤ ![6, 6, 6] :=
  fun j ↦ by fin_cases j <;> decide

/-- Input derivative order bound `(aerialManipulatorGenDynamics P).B ≤ (2, 2, 2)`. -/
theorem aerialManipulatorGenDynamics_B_le_two (P : AerialManipulatorParams) :
    (aerialManipulatorGenDynamics P).B ≤ MultiIndex.const 3 (2 : ℤ) := by
  rw [aerialManipulatorGenDynamics_B]
  intro j; fin_cases j <;> decide

/-- Generalized configuration flat output map
`φ(x̃, ũ_{[0,2]}) = (x_e - r_e cos(φ + θ), z_e - r_e sin(φ + θ), θ)`. -/
@[expose] noncomputable def aerialManipulatorGenFlatOutput (P : AerialManipulatorParams)
    (x : Fin 6 → ℝ) (U : JetSpace 0 (MultiIndex.const 3 (2 : ℤ))) : Fin 3 → ℝ :=
  aerialManipulatorFlatOutput P ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩]

lemma aerialManipulatorGenFlatOutput_def (P : AerialManipulatorParams) (x : Fin 6 → ℝ)
    (U : JetSpace 0 (MultiIndex.const 3 (2 : ℤ))) :
    aerialManipulatorGenFlatOutput P x U =
      aerialManipulatorFlatOutput P ![x 0, x 1, x 2, U ⟨0, ⟨0, by decide, by decide⟩⟩] := rfl

/-- Smoothness (`C^∞`) of the generalized configuration flat output map. -/
theorem smooth_aerialManipulatorGenFlatOutput (P : AerialManipulatorParams) :
    ContDiff ℝ ∞ (Function.uncurry (aerialManipulatorGenFlatOutput P)) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · change ContDiff ℝ ∞ (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 2) ↦
      p.1 0 - P.re * Real.cos (p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2))
    fun_prop
  · change ContDiff ℝ ∞ (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 2) ↦
      p.1 1 - P.re * Real.sin (p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2))
    fun_prop
  · change ContDiff ℝ ∞ (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 2) ↦ p.1 2)
    fun_prop

/-- Bundled generalized state parameterization `F_{x̃} = (F_{q̃}, F_{ṽ})` of shape
`JetSpace 0 (![4, 4, 4] - 1) → Fin 6 → ℝ`. -/
@[expose] noncomputable def aerialManipulatorGenParamState (P : AerialManipulatorParams)
    (Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1)) : Fin 6 → ℝ :=
  let fq := aerialManipulatorFqTilde P
    (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Y)
  let fv := aerialManipulatorFvTilde P
    (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Y)
  ![fq 0, fq 1, fq 2, fv 0, fv 1, fv 2]

lemma aerialManipulatorGenParamState_def (P : AerialManipulatorParams)
    (Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1)) :
    aerialManipulatorGenParamState P Y =
      let fq := aerialManipulatorFqTilde P
        (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Y)
      let fv := aerialManipulatorFvTilde P
        (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Y)
      ![fq 0, fq 1, fq 2, fv 0, fv 1, fv 2] := rfl

/-- Smoothness (`C^∞`) of `aerialManipulatorGenParamState P` on the order-3 flat domain. -/
theorem smooth_aerialManipulatorGenParamState (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorGenParamState P)
      {Y | jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Y ∈
        aerialManipulatorFlatDom3 P} := by
  let D := {Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) |
    jetRestrict le_rfl hR1_3 Y ∈ aerialManipulatorFlatDom3 P}
  have hfq : ContDiffOn ℝ ∞
      (fun Y ↦ aerialManipulatorFqTilde P (jetRestrict le_rfl hR1_2 Y)) D :=
    (smooth_aerialManipulatorFqTilde P).comp
      (contDiff_jetRestrict le_rfl hR1_2).contDiffOn fun _ h ↦ h
  have hfv : ContDiffOn ℝ ∞
      (fun Y ↦ aerialManipulatorFvTilde P (jetRestrict le_rfl hR1_3 Y)) D :=
    (smooth_aerialManipulatorFvTilde P).comp
      (contDiff_jetRestrict le_rfl hR1_3).contDiffOn fun _ h ↦ h
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact contDiffOn_pi.mp hfq 0
  · exact contDiffOn_pi.mp hfq 1
  · exact contDiffOn_pi.mp hfq 2
  · exact contDiffOn_pi.mp hfv 0
  · exact contDiffOn_pi.mp hfv 1
  · exact contDiffOn_pi.mp hfv 2

/-- At any equilibrium jet `eqJet 0 (![4, 4, 4] - 1) ys`, `aerialManipulatorGenParamState P`
evaluates to `(ys 0, ys 1 + r_e, ys 2, 0, 0, 0)`. -/
theorem aerialManipulatorGenParamState_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorGenParamState P
        (eqJet 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) ys) =
      ![ys 0, ys 1 + P.re, ys 2, 0, 0, 0] := by
  rw [aerialManipulatorGenParamState_def]
  simp only [jetRestrict_eqJet, aerialManipulatorFqTilde_eqJet, aerialManipulatorFvTilde_eqJet]
  ext i; fin_cases i <;> rfl

private lemma jetIterTotalDeriv_coord0 {m : ℕ} {ι : Type*} {B : MultiIndex m}
    (G : JetSpace 0 B → (ι → ℝ)) (i : ι) (k : ℕ)
    (Y : JetSpace 0 (B + MultiIndex.const m (k : ℤ))) :
    jetIterTotalDeriv k G Y i = jetIterTotalDeriv k (fun Z ↦ ![G Z i]) Y 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [jetIterTotalDeriv_succ, jetIterTotalDeriv_succ,
      jetTotalDeriv_apply_eq_fderiv, jetTotalDeriv_apply_eq_fderiv]
    have hfn : (fun Z ↦ jetIterTotalDeriv k G Z i) =
        fun Z ↦ jetIterTotalDeriv k (fun Z' ↦ ![G Z' i]) Z 0 :=
      funext fun Z ↦ ih Z
    rw [hfn]

private lemma jetIterTotalDeriv_one_eq_total {m : ℕ} {ι : Type*} [Finite ι] {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + MultiIndex.const m ((1 : ℕ) : ℤ))}
    (hF : DifferentiableAt ℝ F (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y)) :
    jetIterTotalDeriv 1 F Y =
      jetTotalDeriv F (jetRestrict le_rfl (add_le_add_left le_rfl _) Y) := by
  rw [jetIterTotalDeriv_succ]
  have h12 : B ≤ B + MultiIndex.const m ((0 : ℕ) : ℤ) := fun j ↦ by
    simp only [Pi.add_apply, MultiIndex.const_apply, Nat.cast_zero, add_zero, le_rfl]
  have hstep : B + MultiIndex.const m 1 ≤
      (B + MultiIndex.const m ((0 : ℕ) : ℤ)) + MultiIndex.const m 1 := fun j ↦ by
    simp only [Pi.add_apply, MultiIndex.const_apply, Nat.cast_zero, add_zero, le_rfl]
  refine (jetTotalDeriv_comp_restrict h12 hstep ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)).trans
    ?_
  · rw [jetRestrict_comp]; exact hF
  · rw [jetRestrict_comp]

private lemma prolongFu_derivs_eq {P : AerialManipulatorParams}
    {Y : JetSpace 0 ![6, 6, 6]} (hY : jetRestrict le_rfl h6_4 Y ∈ aerialManipulatorFlatDom4 P) :
    let Y₄ := jetRestrict le_rfl h6_4 Y
    let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
    let dφ := jetTotalDeriv phiVec (jetRestrict le_rfl h432 Y₄) 0
    let ddφ := jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl h442 Y₄) 0
    let U₁ : JetSpace 0 (![4, 4, 4] + MultiIndex.const 3 ((1 : ℕ) : ℤ)) :=
      jetRestrict le_rfl h6_41_nat Y
    let U₂ : JetSpace 0 (![4, 4, 4] + MultiIndex.const 3 ((2 : ℕ) : ℤ)) :=
      jetRestrict le_rfl h6_42_nat Y
    jetIterTotalDeriv 1 (aerialManipulatorFuTilde P) U₁ 0 = dφ ∧
    jetIterTotalDeriv 2 (aerialManipulatorFuTilde P) U₂ 0 = ddφ := by
  intro Y₄ phiVec dφ ddφ U₁ U₂
  have hY₂ : jetRestrict le_rfl h42 Y₄ ∈ aerialManipulatorFlatDom2 P := hY
  have hphiVec_cd : ContDiffOn ℝ ∞ phiVec (aerialManipulatorFlatDom2 P) :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i; exact smooth_aerialManipulatorPhi P
  have hphi_diff : DifferentiableAt ℝ phiVec (jetRestrict le_rfl h42 Y₄) :=
    (hphiVec_cd.differentiableOn (by decide) _ hY₂).differentiableAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hY₂)
  constructor
  · rw [jetIterTotalDeriv_coord0]
    have h1 := jetIterTotalDeriv_congr_restrict 1 h42
      (isOpen_aerialManipulatorFlatDom2 P) hphiVec_cd (fun _ _ ↦ rfl) (Y := U₁) hY₂
    change jetIterTotalDeriv 1 (fun Z ↦ phiVec (jetRestrict le_rfl h42 Z)) U₁ 0 = dφ
    rw [h1, jetIterTotalDeriv_one_eq_total
        (by rw [jetRestrict_comp, jetRestrict_comp]; exact hphi_diff),
      jetRestrict_comp, jetRestrict_comp]
    rfl
  · rw [jetIterTotalDeriv_coord0]
    have h2 := jetIterTotalDeriv_congr_restrict 2 h42
      (isOpen_aerialManipulatorFlatDom2 P) hphiVec_cd (fun _ _ ↦ rfl) (Y := U₂) hY₂
    change jetIterTotalDeriv 2 (fun Z ↦ phiVec (jetRestrict le_rfl h42 Z)) U₂ 0 = ddφ
    rw [h2, jetRestrict_comp]
    rfl

/-- Explicit ODE compatibility of `aerialManipulatorGenParamState` and `aerialManipulatorFuTilde`
with `aerialManipulatorGenRhs` throughout `{Y | Y|_{[0,4]} ∈ aerialManipulatorFlatDom4 P}`. -/
theorem aerialManipulatorGenFlat_ode_compat_on_dom4 (P : AerialManipulatorParams)
    {Y : JetSpace 0 ![6, 6, 6]}
    (hY : jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Y ∈
      aerialManipulatorFlatDom4 P) :
    jetTotalDeriv (aerialManipulatorGenParamState P)
        (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Y) =
      aerialManipulatorGenRhs P
        (aerialManipulatorGenParamState P
          (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Y))
        (prolongMap (aerialManipulatorFuTilde P) ![2, 0, 0]
          (MultiIndex.le_const_natBound _)
          (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Y)) := by
  let Y₄ := jetRestrict le_rfl h6_4 Y
  let Y_R := jetRestrict le_rfl h6_R Y
  let Y_R1 := jetRestrict le_rfl h6_R1 Y
  let Y₂ := jetRestrict le_rfl h42 Y₄
  let Y₃ := jetRestrict le_rfl h43 Y₄
  let Y₃₂ := jetRestrict le_rfl h432 Y₄
  let Y₄₂ := jetRestrict le_rfl h442 Y₄
  let Y₄₃ := jetRestrict le_rfl h443 Y₄
  have hY₂ : Y₂ ∈ aerialManipulatorFlatDom2 P := hY
  have hY₃ : Y₃ ∈ aerialManipulatorFlatDom3 P := hY
  have hY₄ : Y₄ ∈ aerialManipulatorFlatDom4 P := hY
  have hfq_diff : DifferentiableAt ℝ (aerialManipulatorFqTilde P) Y₂ :=
    ((smooth_aerialManipulatorFqTilde P).differentiableOn (by decide) Y₂ hY₂).differentiableAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hY₂)
  have hfv_diff : DifferentiableAt ℝ (aerialManipulatorFvTilde P) Y₃ :=
    ((smooth_aerialManipulatorFvTilde P).differentiableOn (by decide) Y₃ hY₃).differentiableAt
      ((isOpen_aerialManipulatorFlatDom3 P).mem_nhds hY₃)
  have hfq_deriv : jetTotalDeriv (fun Z ↦ aerialManipulatorFqTilde P
      (jetRestrict le_rfl hR1_2 Z)) Y_R1 = aerialManipulatorFvTilde P Y₃ := by
    rw [jetTotalDeriv_comp_restrict hR1_2 h3_R2 hfq_diff (Filter.Eventually.of_forall fun _ ↦ rfl)]
    rfl
  have hfv_deriv : jetTotalDeriv (fun Z ↦ aerialManipulatorFvTilde P
      (jetRestrict le_rfl hR1_3 Z)) Y_R1 = jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ :=
    jetTotalDeriv_comp_restrict hR1_3 h3_R' hfv_diff (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hfv2_eq : jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 2 =
      Y₄ ⟨2, ⟨2, by decide, by decide⟩⟩ := by
    have hcoord_eq :
        (fun W : JetSpace 0 ![3, 3, 3] ↦ ![aerialManipulatorFvTilde P W 2]) =ᶠ[𝓝 Y₃]
          fun W ↦ ![W ⟨2, ⟨1, by decide, by decide⟩⟩] := by
      filter_upwards [(isOpen_aerialManipulatorFlatDom3 P).mem_nhds hY₃] with W hW
      ext i; fin_cases i; exact (aerialManipulator_fvTilde_formula P hW) ▸ rfl
    have h2' : jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 2 =
        jetTotalDeriv (fun W : JetSpace 0 ![3, 3, 3] ↦ ![aerialManipulatorFvTilde P W 2])
          Y₄₃ 0 := by
      rw [jetTotalDeriv_apply_eq_fderiv, jetTotalDeriv_apply_eq_fderiv]; rfl
    rw [h2', jetTotalDeriv_congr hcoord_eq]
    let p21 : JetSpace 0 ![3, 3, 3] →L[ℝ] Fin 1 → ℝ :=
      ContinuousLinearMap.pi fun _ ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![3, 3, 3] ↦ ℝ)
          ⟨2, ⟨1, by decide, by decide⟩⟩
    change jetTotalDeriv (⇑p21) Y₄₃ 0 = _
    rw [jetTotalDeriv_eq_fderiv p21.differentiableAt, p21.fderiv]; rfl
  let x := aerialManipulatorGenParamState P Y_R
  let U_B := prolongMap (aerialManipulatorFuTilde P) ![2, 0, 0]
    (MultiIndex.le_const_natBound _) (jetRestrict le_rfl h6_42 Y)
  have hU00 : U_B ⟨0, ⟨0, by decide, by decide⟩⟩ = aerialManipulatorPhi P Y₂ := rfl
  obtain ⟨hU01, hU02⟩ := prolongFu_derivs_eq (P := P) hY
  have hU01' : U_B ⟨0, ⟨1, by decide, by decide⟩⟩ =
      jetTotalDeriv (fun W ↦ ![aerialManipulatorPhi P W]) Y₃₂ 0 := by
    change jetIterTotalDeriv 1 (aerialManipulatorFuTilde P) (jetRestrict le_rfl h6_41_nat Y) 0 = _
    exact hU01
  have hU02' : U_B ⟨0, ⟨2, by decide, by decide⟩⟩ =
      jetIterTotalDeriv 2 (fun W ↦ ![aerialManipulatorPhi P W]) Y₄₂ 0 := by
    change jetIterTotalDeriv 2 (aerialManipulatorFuTilde P) (jetRestrict le_rfl h6_42_nat Y) 0 = _
    exact hU02
  have hU10 : U_B ⟨1, ⟨0, by decide, by decide⟩⟩ = aerialManipulatorFuTilde P Y₄ 1 := rfl
  have hU20 : U_B ⟨2, ⟨0, by decide, by decide⟩⟩ = aerialManipulatorFuTilde P Y₄ 2 := rfl
  have hrow012 : ∀ r : Fin 3,
      jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 (Fin.castAdd 3 r) =
        aerialManipulatorGenRhs P x U_B (Fin.castAdd 3 r) := by
    intro r
    have hcomp : jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 (Fin.castAdd 3 r) =
        jetTotalDeriv (fun Z ↦ aerialManipulatorFqTilde P (jetRestrict le_rfl hR1_2 Z))
          Y_R1 r := by
      rw [jetTotalDeriv_apply_eq_fderiv, jetTotalDeriv_apply_eq_fderiv]
      fin_cases r <;> rfl
    rw [hcomp, hfq_deriv]
    fin_cases r <;> rfl
  have hrow345 :
      ![jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 3,
        jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 4,
        jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 5] =
      ![aerialManipulatorGenRhs P x U_B 3,
        aerialManipulatorGenRhs P x U_B 4,
        aerialManipulatorGenRhs P x U_B 5] := by
    have hlhs_vec : ![jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 3,
        jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 4,
        jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 5] =
        ![jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 0,
          jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 1,
          Y₄ ⟨2, ⟨2, by decide, by decide⟩⟩] := by
      have hsub0 : jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 3 =
          jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 0 := by
        rw [← hfv_deriv, jetTotalDeriv_apply_eq_fderiv, jetTotalDeriv_apply_eq_fderiv]; rfl
      have hsub1 : jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 4 =
          jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 1 := by
        rw [← hfv_deriv, jetTotalDeriv_apply_eq_fderiv, jetTotalDeriv_apply_eq_fderiv]; rfl
      have hsub2 : jetTotalDeriv (aerialManipulatorGenParamState P) Y_R1 5 =
          Y₄ ⟨2, ⟨2, by decide, by decide⟩⟩ := by
        rw [← hfv2_eq, ← hfv_deriv, jetTotalDeriv_apply_eq_fderiv,
          jetTotalDeriv_apply_eq_fderiv]; rfl
      rw [hsub0, hsub1, hsub2]
    rw [hlhs_vec]
    let φ := aerialManipulatorPhi P Y₂
    let dφ := jetTotalDeriv (fun W ↦ ![aerialManipulatorPhi P W]) Y₃₂ 0
    let ddφ := jetIterTotalDeriv 2 (fun W ↦ ![aerialManipulatorPhi P W]) Y₄₂ 0
    let fq := aerialManipulatorFqTilde P Y₂
    let fv := aerialManipulatorFvTilde P Y₃
    let aVec := jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃
    let q : Fin 4 → ℝ := ![fq 0, fq 1, fq 2, φ]
    let v : Fin 4 → ℝ := ![fv 0, fv 1, fv 2, dφ]
    let a : Fin 4 → ℝ := ![aVec 0, aVec 1, Y₄ ⟨2, ⟨2, by decide, by decide⟩⟩, ddφ]
    have hunitM :=
      (aerialManipulatorGenMass_posDef P (x 2) (U_B ⟨0, ⟨0, by decide, by decide⟩⟩)).isUnit
    apply Matrix.mulVec_injective_of_isUnit hunitM
    have hgen := aerialManipulatorGenRhs_eq_classical P x U_B
    have hx0 : x 0 = fq 0 := rfl
    have hx1 : x 1 = fq 1 := rfl
    have hx2 : x 2 = fq 2 := rfl
    have hx3 : x 3 = fv 0 := rfl
    have hx4 : x 4 = fv 1 := rfl
    have hx5 : x 5 = fv 2 := rfl
    rw [hx0, hx1, hx2, hx3, hx4, hx5, hU00, hU01', hU02', hU10, hU20] at hgen
    rw [hx2, hU00, hgen]
    have hacc := aerialManipulator_accel_eq_Fu P hY₄
    have hcl_q : aerialManipulatorClassicalFq P
        (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y₄) = q := by
      ext i; rw [aerialManipulatorClassicalFq_eq]; fin_cases i <;> rfl
    have hcl_v : aerialManipulatorClassicalFv P
        (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y₄) = v := by
      ext i; rw [aerialManipulatorClassicalFv_eq]; fin_cases i <;> rfl
    have hcl_a : jetTotalDeriv (aerialManipulatorClassicalFv P) Y_R1 = a := by
      have h012 : ∀ r : Fin 3, jetTotalDeriv (aerialManipulatorClassicalFv P) Y_R1 r.castSucc =
          a r.castSucc := by
        intro r
        have hev : (fun Z : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) ↦
              ![aerialManipulatorClassicalFv P Z 0, aerialManipulatorClassicalFv P Z 1,
                aerialManipulatorClassicalFv P Z 2]) =ᶠ[𝓝 (jetRestrict le_rfl
                (MultiIndex.le_add_const _ one_pos.le) Y_R1)]
            fun Z ↦ aerialManipulatorFvTilde P (jetRestrict le_rfl hR1_3 Z) :=
          Filter.Eventually.of_forall fun Z ↦ by
            dsimp only; ext i; fin_cases i <;> simp [aerialManipulatorClassicalFv_eq]
        have hc := jetTotalDeriv_comp_restrict hR1_3 h3_R' hfv_diff hev
        have h0 : jetTotalDeriv (aerialManipulatorClassicalFv P) Y_R1 r.castSucc =
            jetTotalDeriv (fun Z ↦ ![aerialManipulatorClassicalFv P Z 0,
              aerialManipulatorClassicalFv P Z 1, aerialManipulatorClassicalFv P Z 2])
              Y_R1 r := by
          rw [jetTotalDeriv_apply_eq_fderiv, jetTotalDeriv_apply_eq_fderiv]; fin_cases r <;> rfl
        rw [h0, hc]
        fin_cases r <;> first | rfl | exact hfv2_eq
      have h3 : jetTotalDeriv (aerialManipulatorClassicalFv P) Y_R1 3 = ddφ := by
        let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
        have hphiVec_cd : ContDiffOn ℝ ∞ phiVec (aerialManipulatorFlatDom2 P) :=
          contDiffOn_pi.mpr fun i ↦ by fin_cases i; exact smooth_aerialManipulatorPhi P
        let B₂ : MultiIndex 3 := ![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ)
        have hB₂_R : B₂ ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
          fun j ↦ by fin_cases j <;> decide
        have hB₂_step : B₂ + MultiIndex.const 3 1 ≤
            ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) + MultiIndex.const 3 1 :=
          fun j ↦ by fin_cases j <;> decide
        let dphiVec : JetSpace 0 B₂ → Fin 1 → ℝ := jetIterTotalDeriv 1 phiVec
        have hdphi_diff : DifferentiableAt ℝ dphiVec
            (jetRestrict le_rfl (MultiIndex.le_add_const B₂ one_pos.le)
              (jetRestrict le_rfl hB₂_step Y_R1)) :=
          (contDiffAt_jetIterTotalDeriv 1 (hphiVec_cd.contDiffAt
            ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds
              (by rw [jetRestrict_comp, jetRestrict_comp]; exact hY₂)))).differentiableAt
            (by decide)
        have hev : (fun Z : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) ↦
              ![aerialManipulatorClassicalFv P Z 3]) =ᶠ[𝓝 (jetRestrict le_rfl
                (MultiIndex.le_add_const _ one_pos.le) Y_R1)]
            fun Z ↦ dphiVec (jetRestrict le_rfl hB₂_R Z) := by
          have hopen : IsOpen {Z : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) -
                MultiIndex.const 3 1) |
              jetRestrict le_rfl hR1_2 Z ∈ aerialManipulatorFlatDom2 P} :=
            (isOpen_aerialManipulatorFlatDom2 P).preimage
              (contDiff_jetRestrict le_rfl hR1_2).continuous
          filter_upwards [hopen.mem_nhds (by rw [jetRestrict_comp]; exact hY₂)] with Z hZ
          ext j; fin_cases j
          have hdZ : DifferentiableAt ℝ phiVec (jetRestrict le_rfl hR1_2 Z) :=
            (hphiVec_cd.differentiableOn (by decide) _ hZ).differentiableAt
              ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hZ)
          have hone := congrFun (jetIterTotalDeriv_one_eq_total (F := phiVec)
            (Y := jetRestrict le_rfl hB₂_R Z) (by rw [jetRestrict_comp]; exact hdZ)) 0
          rw [jetRestrict_comp] at hone
          rw [aerialManipulatorClassicalFv_eq]
          exact hone.symm
        have hcomp := jetTotalDeriv_comp_restrict hB₂_R hB₂_step hdphi_diff hev
        have h0 : jetTotalDeriv (aerialManipulatorClassicalFv P) Y_R1 3 =
            jetTotalDeriv (fun Z ↦ ![aerialManipulatorClassicalFv P Z 3]) Y_R1 0 := by
          rw [jetTotalDeriv_apply_eq_fderiv, jetTotalDeriv_apply_eq_fderiv]; rfl
        rw [h0, hcomp]
        change jetTotalDeriv (jetIterTotalDeriv 1 phiVec)
          (jetRestrict le_rfl (MultiIndex.add_const_add_one_le ![2, 2, 2] 1) Y₄₂) 0 = _
        rw [← jetIterTotalDeriv_succ]
      ext i; fin_cases i
      · exact h012 0
      · exact h012 1
      · exact h012 2
      · exact h3
    change jetTotalDeriv (aerialManipulatorClassicalFv P) Y_R1 =
        (aerialManipulatorClassicalMech P).accelField
          (aerialManipulatorClassicalFq P
            (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y₄))
          (aerialManipulatorClassicalFv P
            (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y₄))
          (aerialManipulatorClassicalFu P Y₄) at hacc
    rw [hcl_a, hcl_q, hcl_v, MechanicalLagrangian.accelField_def,
      aerialManipulatorClassicalMech_metric, aerialManipulatorClassicalMech_potential,
      aerialManipulatorClassicalMech_inputMatrix] at hacc
    have hunitg := (aerialManipulatorMetric_posDef P q).isUnit
    have hdetg := (Matrix.isUnit_iff_isUnit_det _).mp hunitg
    have hg_mul := congrArg (fun v' ↦ aerialManipulatorMetric P q *ᵥ v') hacc
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetg, Matrix.one_mulVec] at hg_mul
    have hmass_eq : aerialManipulatorGenMass P (fq 2) φ =
        (aerialManipulatorMetric P q).submatrix Fin.castSucc Fin.castSucc := by
      simpa [q] using aerialManipulatorGenMass_eq_submatrix P q
    have hsub_a : ∀ i : Fin 3,
        (aerialManipulatorGenMass P (fq 2) φ *ᵥ
            ![aVec 0, aVec 1, Y₄ ⟨2, ⟨2, by decide, by decide⟩⟩]) i =
          (aerialManipulatorMetric P q *ᵥ a) i.castSucc -
            (aerialManipulatorMetric P q *ᵥ ![0, 0, 0, ddφ]) i.castSucc := by
      intro i
      rw [hmass_eq]
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, a]
    have hin_eq : ∀ i : Fin 3,
        (aerialManipulatorInputMatrix P q *ᵥ aerialManipulatorClassicalFu P Y₄) i.castSucc =
          (aerialManipulatorInputMatrix P q *ᵥ
            ![aerialManipulatorFuTilde P Y₄ 1, aerialManipulatorFuTilde P Y₄ 2, 0]) i.castSucc := by
      intro i
      rw [aerialManipulatorClassicalFu_eq]
      simp only [aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> simp
    ext i
    rw [hsub_a i, hg_mul, Pi.sub_apply, Pi.sub_apply, hin_eq i]
    change (aerialManipulatorInputMatrix P q *ᵥ
        ![aerialManipulatorFuTilde P Y₄ 1, aerialManipulatorFuTilde P Y₄ 2, 0]) i.castSucc -
        (aerialManipulatorClassicalMech P).coriolisVec q v i.castSucc -
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q i.castSucc -
        (aerialManipulatorMetric P q *ᵥ ![0, 0, 0, ddφ]) i.castSucc =
      (((aerialManipulatorClassicalMech P).inputMatrix q *ᵥ
          ![aerialManipulatorFuTilde P Y₄ 1, aerialManipulatorFuTilde P Y₄ 2, 0] -
          (aerialManipulatorClassicalMech P).coriolisVec q v -
          AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q -
          aerialManipulatorMetric P q *ᵥ ![0, 0, 0, ddφ]) i.castSucc)
    simp only [Pi.sub_apply, aerialManipulatorClassicalMech_inputMatrix]
  ext i
  fin_cases i
  · exact hrow012 0
  · exact hrow012 1
  · exact hrow012 2
  · exact congrFun hrow345 0
  · exact congrFun hrow345 1
  · exact congrFun hrow345 2

end FlatOutputAndCompatibility

end Papers.arxiv_2402_05023
