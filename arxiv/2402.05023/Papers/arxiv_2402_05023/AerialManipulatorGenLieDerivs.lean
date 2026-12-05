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

public import Papers.arxiv_2402_05023.AerialManipulatorGenCompat

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Output Lie Derivatives for the Generalized Planar Aerial Manipulator

This module computes the explicit global first and second output Lie derivatives of
`aerialManipulatorGenFlatOutput P` along `aerialManipulatorGenDynamics P`
(`aerialManipulatorGenFlat_sysIterDeriv1`, `aerialManipulatorGenFlat_sysIterDeriv2`) and proves
the center-of-mass thrust identity (`aerialManipulatorGenFlat_phiNum_den_eq`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.aerialManipulatorGenFlat_sysIterDeriv1`
* `Papers.arxiv_2402_05023.aerialManipulatorGenFlat_sysIterDeriv2`
* `Papers.arxiv_2402_05023.aerialManipulatorGenFlat_phiNum_den_eq`

## Source correspondence

Corresponds to `main.tex`, Section 5.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section OutputLieDerivatives

/-- Explicit global formula for the first output Lie derivative
`sysIterDeriv (aerialManipulatorGenDynamics P) _ 1 (aerialManipulatorGenFlatOutput P)`. -/
theorem aerialManipulatorGenFlat_sysIterDeriv1 (P : AerialManipulatorParams)
    (x : Fin 6 → ℝ) (U : JetSpace 0 (MultiIndex.const 3 (3 : ℤ))) :
    let φ := U ⟨0, ⟨0, by decide, by decide⟩⟩
    let dφ := U ⟨0, ⟨1, by decide, by decide⟩⟩
    sysIterDeriv (aerialManipulatorGenDynamics P) (aerialManipulatorGenDynamics_B_le_two P) 1
        (aerialManipulatorGenFlatOutput P) x U =
      ![x 3 + P.re * Real.sin (φ + x 2) * (dφ + x 5),
        x 4 - P.re * Real.cos (φ + x 2) * (dφ + x 5),
        x 5] := by
  intro φ dφ
  let U₀ := jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 2)) U
  let px : Fin 6 → (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (2 : ℤ)) →L[ℝ] ℝ :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).comp
      (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) (JetSpace 0 (MultiIndex.const 3 (2 : ℤ))))
  let pU : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (2 : ℤ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 (MultiIndex.const 3 2) ↦ ℝ)
      ⟨0, ⟨0, by decide, by decide⟩⟩).comp
      (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) (JetSpace 0 (MultiIndex.const 3 (2 : ℤ))))
  let L0 := px 0 + (P.re * Real.sin (φ + x 2)) • (pU + px 2)
  let L1 := px 1 - (P.re * Real.cos (φ + x 2)) • (pU + px 2)
  let L2 := px 2
  have hpx : ∀ k v1 v2, px k (v1, v2) = v1 k := fun _ _ _ ↦ rfl
  have hpU : ∀ v1 v2, pU (v1, v2) = v2 ⟨0, ⟨0, by decide, by decide⟩⟩ := fun _ _ ↦ rfl
  have hang : HasFDerivAt (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (2 : ℤ)) ↦
      p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2) (pU + px 2) (x, U₀) :=
    pU.hasFDerivAt.add (px 2).hasFDerivAt
  have h0 : HasFDerivAt (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (2 : ℤ)) ↦
      aerialManipulatorGenFlatOutput P p.1 p.2 0) L0 (x, U₀) := by
    have hd := (px 0).hasFDerivAt.sub
      (((Real.hasDerivAt_cos (φ + x 2)).comp_hasFDerivAt (x, U₀) hang).const_mul P.re)
    refine hd.congr_fderiv (DFunLike.ext _ _ fun V ↦ ?_)
    simp only [L0, add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have h1 : HasFDerivAt (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (2 : ℤ)) ↦
      aerialManipulatorGenFlatOutput P p.1 p.2 1) L1 (x, U₀) := by
    have hd := (px 1).hasFDerivAt.sub
      (((Real.hasDerivAt_sin (φ + x 2)).comp_hasFDerivAt (x, U₀) hang).const_mul P.re)
    refine hd.congr_fderiv (DFunLike.ext _ _ fun V ↦ ?_)
    simp only [L1, add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (2 : ℤ)) ↦
      aerialManipulatorGenFlatOutput P p.1 p.2 2) L2 (x, U₀) := (px 2).hasFDerivAt
  have htot : HasFDerivAt (Function.uncurry (aerialManipulatorGenFlatOutput P))
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with | 0 => L0 | 1 => L1 | 2 => L2)
      (x, U₀) :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> first | exact h0 | exact h1 | exact h2
  have hzero : sysIterDeriv (aerialManipulatorGenDynamics P)
      (aerialManipulatorGenDynamics_B_le_two P) 0 (aerialManipulatorGenFlatOutput P) =
      aerialManipulatorGenFlatOutput P := rfl
  rw [sysIterDeriv_succ, hzero, sysLieDeriv_eq_fderiv _ _ htot.differentiableAt, htot.fderiv]
  let U₁B : JetSpace 0 ![2, 0, 0] := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) U
  have hsys_rhs : ∀ (h : (aerialManipulatorGenDynamics P).B ≤ MultiIndex.const 3 3),
      (aerialManipulatorGenDynamics P).rhs x (jetRestrict le_rfl h U) =
        aerialManipulatorGenRhs P x U₁B := fun _ ↦ rfl
  have hrhs0 : aerialManipulatorGenRhs P x U₁B 0 = x 3 := rfl
  have hrhs1 : aerialManipulatorGenRhs P x U₁B 1 = x 4 := rfl
  have hrhs2 : aerialManipulatorGenRhs P x U₁B 2 = x 5 := rfl
  have hstep : ∀ (h1 : MultiIndex.const 3 ((2 : ℕ) : ℤ) + MultiIndex.const 3 1 ≤
      MultiIndex.const 3 3) h2 h3,
      jetStepVec (MultiIndex.const 3 ((2 : ℕ) : ℤ)) (jetRestrict le_rfl h1 U) ⟨0, ⟨0, h2, h3⟩⟩ =
        dφ := fun _ _ _ ↦ rfl
  ext i
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L0]
    rw [add_apply, smul_apply, add_apply, smul_eq_mul, hpx, hpx, hpU, hsys_rhs, hrhs0, hrhs2]
    rw [hstep]
    · change x 3 + P.re * Real.sin (φ + x 2) * (dφ + x 5) =
        x 3 + P.re * Real.sin (φ + x 2) * (dφ + x 5)
      rfl
    all_goals decide
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L1]
    rw [sub_apply, smul_apply, add_apply, smul_eq_mul, hpx, hpx, hpU, hsys_rhs, hrhs1, hrhs2]
    rw [hstep]
    · change x 4 - P.re * Real.cos (φ + x 2) * (dφ + x 5) =
        x 4 - P.re * Real.cos (φ + x 2) * (dφ + x 5)
      rfl
    all_goals decide
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L2]
    rw [hpx, hsys_rhs, hrhs2]
    rfl
  · omega

/-- Explicit global formula for the second output Lie derivative
`sysIterDeriv (aerialManipulatorGenDynamics P) _ 2 (aerialManipulatorGenFlatOutput P)`. -/
theorem aerialManipulatorGenFlat_sysIterDeriv2 (P : AerialManipulatorParams)
    (x : Fin 6 → ℝ) (U : JetSpace 0 (MultiIndex.const 3 (4 : ℤ))) :
    let U₂ : JetSpace 0 ![2, 0, 0] := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) U
    let a := ![aerialManipulatorGenRhs P x U₂ 3, aerialManipulatorGenRhs P x U₂ 4,
      aerialManipulatorGenRhs P x U₂ 5]
    let φ := U ⟨0, ⟨0, by decide, by decide⟩⟩
    let dφ := U ⟨0, ⟨1, by decide, by decide⟩⟩
    let ddφ := U ⟨0, ⟨2, by decide, by decide⟩⟩
    let u := φ + x 2
    let du := dφ + x 5
    let ddu := ddφ + a 2
    sysIterDeriv (aerialManipulatorGenDynamics P) (aerialManipulatorGenDynamics_B_le_two P) 2
        (aerialManipulatorGenFlatOutput P) x U =
      ![a 0 + P.re * Real.cos u * du ^ 2 + P.re * Real.sin u * ddu,
        a 1 + P.re * Real.sin u * du ^ 2 - P.re * Real.cos u * ddu,
        a 2] := by
  intro U₂ a φ dφ ddφ u du ddu
  let g1 : (Fin 6 → ℝ) → JetSpace 0 (MultiIndex.const 3 (3 : ℤ)) → (Fin 3 → ℝ) :=
    fun x' U' ↦
      let φ' := U' ⟨0, ⟨0, by decide, by decide⟩⟩
      let dφ' := U' ⟨0, ⟨1, by decide, by decide⟩⟩
      ![x' 3 + P.re * Real.sin (φ' + x' 2) * (dφ' + x' 5),
        x' 4 - P.re * Real.cos (φ' + x' 2) * (dφ' + x' 5),
        x' 5]
  have hcongr : Function.uncurry (sysIterDeriv (aerialManipulatorGenDynamics P)
      (aerialManipulatorGenDynamics_B_le_two P) 1 (aerialManipulatorGenFlatOutput P)) =ᶠ[𝓝 (x,
      jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 3)) U)] Function.uncurry g1 :=
    Filter.Eventually.of_forall fun p ↦ aerialManipulatorGenFlat_sysIterDeriv1 P p.1 p.2
  rw [sysIterDeriv_succ, sysLieDeriv_congr _ _ hcongr]
  let U₀ := jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 3)) U
  let px : Fin 6 → (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (3 : ℤ)) →L[ℝ] ℝ :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).comp
      (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) (JetSpace 0 (MultiIndex.const 3 (3 : ℤ))))
  let pU0 : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (3 : ℤ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 (MultiIndex.const 3 3) ↦ ℝ)
      ⟨0, ⟨0, by decide, by decide⟩⟩).comp
      (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) (JetSpace 0 (MultiIndex.const 3 (3 : ℤ))))
  let pU1 : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (3 : ℤ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 (MultiIndex.const 3 3) ↦ ℝ)
      ⟨0, ⟨1, by decide, by decide⟩⟩).comp
      (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) (JetSpace 0 (MultiIndex.const 3 (3 : ℤ))))
  let L0 := px 3 + (P.re * Real.cos u * du) • (pU0 + px 2) + (P.re * Real.sin u) • (pU1 + px 5)
  let L1 := px 4 - ((-P.re * Real.sin u * du) • (pU0 + px 2) + (P.re * Real.cos u) • (pU1 + px 5))
  let L2 := px 5
  have hpx : ∀ k v1 v2, px k (v1, v2) = v1 k := fun _ _ _ ↦ rfl
  have hpU0 : ∀ v1 v2, pU0 (v1, v2) = v2 ⟨0, ⟨0, by decide, by decide⟩⟩ := fun _ _ ↦ rfl
  have hpU1 : ∀ v1 v2, pU1 (v1, v2) = v2 ⟨0, ⟨1, by decide, by decide⟩⟩ := fun _ _ ↦ rfl
  have hU₀0 : U₀ ⟨0, ⟨0, by decide, by decide⟩⟩ = φ := rfl
  have hU₀1 : U₀ ⟨0, ⟨1, by decide, by decide⟩⟩ = dφ := rfl
  have hu : HasFDerivAt (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (3 : ℤ)) ↦
      p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2) (pU0 + px 2) (x, U₀) :=
    pU0.hasFDerivAt.add (px 2).hasFDerivAt
  have hdu : HasFDerivAt (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (3 : ℤ)) ↦
      p.2 ⟨0, ⟨1, by decide, by decide⟩⟩ + p.1 5) (pU1 + px 5) (x, U₀) :=
    pU1.hasFDerivAt.add (px 5).hasFDerivAt
  have hsin := ((Real.hasDerivAt_sin u).comp_hasFDerivAt (x, U₀) hu).const_mul P.re
  have hcos := ((Real.hasDerivAt_cos u).comp_hasFDerivAt (x, U₀) hu).const_mul P.re
  have h0 : HasFDerivAt (fun p ↦ g1 p.1 p.2 0) L0 (x, U₀) := by
    have hd := (px 3).hasFDerivAt.add (hsin.mul hdu)
    refine hd.congr_fderiv (DFunLike.ext _ _ fun V ↦ ?_)
    dsimp only [L0, u, du]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, hU₀0, hU₀1]
    ring
  have h1 : HasFDerivAt (fun p ↦ g1 p.1 p.2 1) L1 (x, U₀) := by
    have hd := (px 4).hasFDerivAt.sub (hcos.mul hdu)
    refine hd.congr_fderiv (DFunLike.ext _ _ fun V ↦ ?_)
    dsimp only [L1, u, du]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply, hU₀0, hU₀1]
    ring
  have h2 : HasFDerivAt (fun p ↦ g1 p.1 p.2 2) L2 (x, U₀) := (px 5).hasFDerivAt
  have htot : HasFDerivAt (Function.uncurry g1)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with | 0 => L0 | 1 => L1 | 2 => L2)
      (x, U₀) :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> first | exact h0 | exact h1 | exact h2
  rw [sysLieDeriv_eq_fderiv _ _ htot.differentiableAt, htot.fderiv]
  have hsys_rhs : ∀ (h : (aerialManipulatorGenDynamics P).B ≤ MultiIndex.const 3 4),
      (aerialManipulatorGenDynamics P).rhs x (jetRestrict le_rfl h U) =
        aerialManipulatorGenRhs P x U₂ := fun _ ↦ rfl
  have hrhs2 : aerialManipulatorGenRhs P x U₂ 2 = x 5 := rfl
  have hstep0 : ∀ h1 h2 h3, jetStepVec (MultiIndex.const 3 ((3 : ℕ) : ℤ))
      (jetRestrict le_rfl h1 U) ⟨0, ⟨0, h2, h3⟩⟩ = dφ := fun _ _ _ ↦ rfl
  have hstep1 : ∀ h1 h2 h3, jetStepVec (MultiIndex.const 3 ((3 : ℕ) : ℤ))
      (jetRestrict le_rfl h1 U) ⟨0, ⟨1, h2, h3⟩⟩ = ddφ := fun _ _ _ ↦ rfl
  have ha0 : a 0 = aerialManipulatorGenRhs P x U₂ 3 := rfl
  have ha1 : a 1 = aerialManipulatorGenRhs P x U₂ 4 := rfl
  have ha2 : a 2 = aerialManipulatorGenRhs P x U₂ 5 := rfl
  ext i
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L0]
    rw [add_apply, add_apply, smul_apply, smul_apply, add_apply, add_apply,
      smul_eq_mul, smul_eq_mul, hpx, hpx, hpx, hpU0, hpU1, hsys_rhs, hrhs2]
    rw [hstep0, hstep1]
    · change aerialManipulatorGenRhs P x U₂ 3 + P.re * Real.cos u * du * (dφ + x 5) +
          P.re * Real.sin u * (ddφ + aerialManipulatorGenRhs P x U₂ 5) =
        a 0 + P.re * Real.cos u * du ^ 2 + P.re * Real.sin u * ddu
      dsimp only [ddu]
      rw [ha0, ha2]
      dsimp only [u, du]
      ring
    all_goals decide
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L1]
    rw [sub_apply, add_apply, smul_apply, smul_apply, add_apply, add_apply,
      smul_eq_mul, smul_eq_mul, hpx, hpx, hpx, hpU0, hpU1, hsys_rhs, hrhs2]
    rw [hstep0, hstep1]
    · change aerialManipulatorGenRhs P x U₂ 4 - (-P.re * Real.sin u * du * (dφ + x 5) +
          P.re * Real.cos u * (ddφ + aerialManipulatorGenRhs P x U₂ 5)) =
        a 1 + P.re * Real.sin u * du ^ 2 - P.re * Real.cos u * ddu
      dsimp only [ddu]
      rw [ha1, ha2]
      dsimp only [u, du]
      ring
    all_goals decide
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L2]
    rw [hpx, hsys_rhs]
    rfl
  · omega

/-- Exact global center-of-mass thrust representation of `(PhiNum, PhiDen)` evaluated on the
output jet `sysOutputJet ... ![2, 2, 2] x U`:
`PhiNum = ((F₁ + F₂) / M) cos(φ + θ)` and `PhiDen = ((F₁ + F₂) / M) sin(φ + θ)`. -/
theorem aerialManipulatorGenFlat_phiNum_den_eq (P : AerialManipulatorParams)
    (x : Fin 6 → ℝ) (U : JetSpace 0 (MultiIndex.const 3 (4 : ℤ))) :
    let Y₂ := sysOutputJet (aerialManipulatorGenDynamics P)
      (aerialManipulatorGenDynamics_B_le_two P) (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
      (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) x U
    let f1 := U ⟨1, ⟨0, by decide, by decide⟩⟩
    let f2 := U ⟨2, ⟨0, by decide, by decide⟩⟩
    let u := U ⟨0, ⟨0, by decide, by decide⟩⟩ + x 2
    aerialManipulatorPhiNum P Y₂ = ((f1 + f2) / P.totalMass) * Real.cos u ∧
    aerialManipulatorPhiDen P Y₂ = ((f1 + f2) / P.totalMass) * Real.sin u := by
  intro Y₂ f1 f2 u
  let U₂ : JetSpace 0 ![2, 0, 0] := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) U
  have hy20 : Y₂ ⟨2, ⟨0, by decide, by decide⟩⟩ = x 2 := rfl
  have hy21 : Y₂ ⟨2, ⟨1, by decide, by decide⟩⟩ = x 5 := by
    change sysIterDeriv (aerialManipulatorGenDynamics P)
      (aerialManipulatorGenDynamics_B_le_two P) 1 (aerialManipulatorGenFlatOutput P) x _ 2 = x 5
    rw [aerialManipulatorGenFlat_sysIterDeriv1]; rfl
  have hy02 : Y₂ ⟨0, ⟨2, by decide, by decide⟩⟩ =
      aerialManipulatorGenRhs P x U₂ 3 +
        P.re * Real.cos u * (U ⟨0, ⟨1, by decide, by decide⟩⟩ + x 5) ^ 2 +
        P.re * Real.sin u *
          (U ⟨0, ⟨2, by decide, by decide⟩⟩ + aerialManipulatorGenRhs P x U₂ 5) := by
    change sysIterDeriv (aerialManipulatorGenDynamics P)
      (aerialManipulatorGenDynamics_B_le_two P) 2 (aerialManipulatorGenFlatOutput P) x U 0 = _
    rw [aerialManipulatorGenFlat_sysIterDeriv2]; rfl
  have hy12 : Y₂ ⟨1, ⟨2, by decide, by decide⟩⟩ =
      aerialManipulatorGenRhs P x U₂ 4 +
        P.re * Real.sin u * (U ⟨0, ⟨1, by decide, by decide⟩⟩ + x 5) ^ 2 -
        P.re * Real.cos u *
          (U ⟨0, ⟨2, by decide, by decide⟩⟩ + aerialManipulatorGenRhs P x U₂ 5) := by
    change sysIterDeriv (aerialManipulatorGenDynamics P)
      (aerialManipulatorGenDynamics_B_le_two P) 2 (aerialManipulatorGenFlatOutput P) x U 1 = _
    rw [aerialManipulatorGenFlat_sysIterDeriv2]; rfl
  have hy22 : Y₂ ⟨2, ⟨2, by decide, by decide⟩⟩ = aerialManipulatorGenRhs P x U₂ 5 := by
    change sysIterDeriv (aerialManipulatorGenDynamics P)
      (aerialManipulatorGenDynamics_B_le_two P) 2 (aerialManipulatorGenFlatOutput P) x U 2 = _
    rw [aerialManipulatorGenFlat_sysIterDeriv2]; rfl
  have hm_sum_ne : P.mg + P.mc ≠ 0 := (add_pos P.mg_pos P.mc_pos).ne'
  have hre : P.totalMass * P.re = P.mc * P.lc := by
    rw [AerialManipulatorParams.totalMass_def, AerialManipulatorParams.re_def]
    field_simp [hm_sum_ne]
  have hcg : P.totalMass * P.cgOffset = P.mg * (P.lg / 2) + P.mc * P.lg := by
    rw [AerialManipulatorParams.totalMass_def, AerialManipulatorParams.cgOffset_def]
    field_simp [hm_sum_ne]
  have hmf : aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩) *ᵥ
      ![aerialManipulatorGenRhs P x U₂ 3, aerialManipulatorGenRhs P x U₂ 4,
        aerialManipulatorGenRhs P x U₂ 5] =
      aerialManipulatorGenForce P x U₂ := by
    have hunitM :=
      (aerialManipulatorGenMass_posDef P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩)).isUnit
    have hdetM := (Matrix.isUnit_iff_isUnit_det _).mp hunitM
    have hvec : ![aerialManipulatorGenRhs P x U₂ 3, aerialManipulatorGenRhs P x U₂ 4,
        aerialManipulatorGenRhs P x U₂ 5] =
        (aerialManipulatorGenMass P (x 2) (U ⟨0, ⟨0, by decide, by decide⟩⟩))⁻¹ *ᵥ
          aerialManipulatorGenForce P x U₂ := by
      ext i; fin_cases i <;> rfl
    rw [hvec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetM, Matrix.one_mulVec]
  have hmf0 := congrFun hmf 0
  have hmf1 := congrFun hmf 1
  simp only [aerialManipulatorGenMass_def, aerialManipulatorGenForce_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    U₂, zero_mul, add_zero, zero_add] at hmf0 hmf1
  have hmf0' : P.totalMass * aerialManipulatorGenRhs P x U₂ 3 +
      ((P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin (x 2) + P.mc * P.lc * Real.sin u) *
        aerialManipulatorGenRhs P x U₂ 5 =
      (f1 + f2) * Real.cos u -
        (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos (x 2) * x 5 ^ 2 -
        P.mc * P.lc * Real.cos u * (x 5 + U ⟨0, ⟨1, by decide, by decide⟩⟩) ^ 2 -
        P.mc * P.lc * Real.sin u * U ⟨0, ⟨2, by decide, by decide⟩⟩ := by
    dsimp only [u, f1, f2]
    convert hmf0 <;> rfl
  have hmf1' : P.totalMass * aerialManipulatorGenRhs P x U₂ 4 +
      (-(P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos (x 2) - P.mc * P.lc * Real.cos u) *
        aerialManipulatorGenRhs P x U₂ 5 =
      (f1 + f2) * Real.sin u -
        (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin (x 2) * x 5 ^ 2 -
        P.mc * P.lc * Real.sin u * (x 5 + U ⟨0, ⟨1, by decide, by decide⟩⟩) ^ 2 -
        P.totalMass * P.grav +
        P.mc * P.lc * Real.cos u * U ⟨0, ⟨2, by decide, by decide⟩⟩ := by
    dsimp only [u, f1, f2]
    convert hmf1 <;> rfl
  have hm_ne : P.totalMass ≠ 0 := P.totalMass_pos.ne'
  constructor
  · rw [aerialManipulatorPhiNum_def, hy02, hy20, hy21, hy22]
    apply mul_left_cancel₀ hm_ne
    have hnum_mul : P.totalMass * ((aerialManipulatorGenRhs P x U₂ 3 +
          P.re * Real.cos u * (U ⟨0, ⟨1, by decide, by decide⟩⟩ + x 5) ^ 2 +
          P.re * Real.sin u *
            (U ⟨0, ⟨2, by decide, by decide⟩⟩ + aerialManipulatorGenRhs P x U₂ 5)) +
        P.cgOffset * Real.sin (x 2) * aerialManipulatorGenRhs P x U₂ 5 +
        P.cgOffset * Real.cos (x 2) * x 5 ^ 2) =
        (f1 + f2) * Real.cos u := by
      linear_combination hmf0' +
        (Real.cos u * (U ⟨0, ⟨1, by decide, by decide⟩⟩ + x 5) ^ 2 +
          Real.sin u * (U ⟨0, ⟨2, by decide, by decide⟩⟩ + aerialManipulatorGenRhs P x U₂ 5)) *
          hre +
        (Real.sin (x 2) * aerialManipulatorGenRhs P x U₂ 5 + Real.cos (x 2) * x 5 ^ 2) * hcg
    calc P.totalMass * _ = (f1 + f2) * Real.cos u := hnum_mul
      _ = P.totalMass * (((f1 + f2) / P.totalMass) * Real.cos u) := by
          field_simp [hm_ne]
  · rw [aerialManipulatorPhiDen_def, hy12, hy20, hy21, hy22]
    apply mul_left_cancel₀ hm_ne
    have hden_mul : P.totalMass * ((aerialManipulatorGenRhs P x U₂ 4 +
          P.re * Real.sin u * (U ⟨0, ⟨1, by decide, by decide⟩⟩ + x 5) ^ 2 -
          P.re * Real.cos u *
            (U ⟨0, ⟨2, by decide, by decide⟩⟩ + aerialManipulatorGenRhs P x U₂ 5)) -
        P.cgOffset * Real.cos (x 2) * aerialManipulatorGenRhs P x U₂ 5 +
        P.cgOffset * Real.sin (x 2) * x 5 ^ 2 + P.grav) =
        (f1 + f2) * Real.sin u := by
      linear_combination hmf1' +
        (Real.sin u * (U ⟨0, ⟨1, by decide, by decide⟩⟩ + x 5) ^ 2 -
          Real.cos u * (U ⟨0, ⟨2, by decide, by decide⟩⟩ + aerialManipulatorGenRhs P x U₂ 5)) *
          hre +
        (-Real.cos (x 2) * aerialManipulatorGenRhs P x U₂ 5 + Real.sin (x 2) * x 5 ^ 2) * hcg
    calc P.totalMass * _ = (f1 + f2) * Real.sin u := hden_mul
      _ = P.totalMass * (((f1 + f2) / P.totalMass) * Real.sin u) := by
          field_simp [hm_ne]

end OutputLieDerivatives

end Papers.arxiv_2402_05023
