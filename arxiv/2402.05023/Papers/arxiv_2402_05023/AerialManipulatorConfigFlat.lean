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

public import Papers.arxiv_2402_05023.AerialManipulatorClassicalSubmersion
public import Papers.arxiv_2402_05023.ClassicalLagrangianLemma1

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Configuration Flat Classical Lagrangian Structure for the Planar Aerial Manipulator

This module assembles the `ConfigFlatClassicalLC 4` instance `aerialManipulatorConfigFlat P ys`
(including classical left-inverse flatness `left_inv_state`), constructs
the regular configuration coordinate transformation `q̄ = g(q) = (φ(q), q_4)`
(`aerialManipulatorStateTransform P ys`), and specializes Lemma 1 (`lem_2`, `lem_1_rank`) to the
planar aerial manipulator of Section 5.1 of `arXiv:2402.05023`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.aerialManipulator_classical_left_inv_state`
* `Papers.arxiv_2402_05023.aerialManipulatorConfigFlat`
* `Papers.arxiv_2402_05023.aerialManipulatorStateTransform`
* `Papers.arxiv_2402_05023.aerialManipulator_classical_lem1`

## Source correspondence

Corresponds to `main.tex`, Section 3 and Section 5.1.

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

private lemma aerialManipulatorClassical_sysIterDeriv1 (P : AerialManipulatorParams)
    (x : Fin (2 * 4) → ℝ) (U : JetSpace 0 (MultiIndex.const 3 ((0 + 1 : ℕ) : ℤ))) :
    let φ : (Fin (2 * 4) → ℝ) → JetSpace 0 (MultiIndex.const 3 (0 : ℤ)) → (Fin 3 → ℝ) :=
      fun x' _ ↦ aerialManipulatorFlatOutput P (mechQPart x')
    let q := mechQPart x
    let v := mechVPart x
    sysIterDeriv (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl 1 φ x U =
      ![v 0 + P.re * Real.sin (q 3 + q 2) * (v 2 + v 3),
        v 1 - P.re * Real.cos (q 3 + q 2) * (v 2 + v 3),
        v 2] := by
  intro φ q v
  let U₀ := jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 0)) U
  let pq : Fin 4 → (Fin (2 * 4) → ℝ) × JetSpace 0 (MultiIndex.const 3 (0 : ℤ)) →L[ℝ] ℝ :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * 4) ↦ ℝ)
      ⟨k.1, by omega⟩).comp
      (ContinuousLinearMap.fst ℝ (Fin (2 * 4) → ℝ) (JetSpace 0 (MultiIndex.const 3 (0 : ℤ))))
  let L0 := pq 0 + (P.re * Real.sin (q 3 + q 2)) • (pq 3 + pq 2)
  let L1 := pq 1 - (P.re * Real.cos (q 3 + q 2)) • (pq 3 + pq 2)
  let L2 := pq 2
  have hpq : ∀ k x' U', pq k (x', U') = mechQPart x' k := fun _ _ _ ↦ rfl
  have hang : HasFDerivAt (fun p : (Fin (2 * 4) → ℝ) × JetSpace 0 (MultiIndex.const 3 (0 : ℤ)) ↦
      mechQPart p.1 3 + mechQPart p.1 2) (pq 3 + pq 2) (x, U₀) :=
    (pq 3).hasFDerivAt.add (pq 2).hasFDerivAt
  have h0 : HasFDerivAt (fun p : (Fin (2 * 4) → ℝ) × JetSpace 0 (MultiIndex.const 3 (0 : ℤ)) ↦
      aerialManipulatorFlatOutput P (mechQPart p.1) 0) L0 (x, U₀) := by
    have hd := (pq 0).hasFDerivAt.sub
      (((Real.hasDerivAt_cos (q 3 + q 2)).comp_hasFDerivAt (x, U₀) hang).const_mul P.re)
    refine hd.congr_fderiv (DFunLike.ext _ _ fun V ↦ ?_)
    simp only [L0, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have h1 : HasFDerivAt (fun p : (Fin (2 * 4) → ℝ) × JetSpace 0 (MultiIndex.const 3 (0 : ℤ)) ↦
      aerialManipulatorFlatOutput P (mechQPart p.1) 1) L1 (x, U₀) := by
    have hd := (pq 1).hasFDerivAt.sub
      (((Real.hasDerivAt_sin (q 3 + q 2)).comp_hasFDerivAt (x, U₀) hang).const_mul P.re)
    refine hd.congr_fderiv (DFunLike.ext _ _ fun V ↦ ?_)
    simp only [L1, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun p : (Fin (2 * 4) → ℝ) × JetSpace 0 (MultiIndex.const 3 (0 : ℤ)) ↦
      aerialManipulatorFlatOutput P (mechQPart p.1) 2) L2 (x, U₀) := (pq 2).hasFDerivAt
  have htot : HasFDerivAt (Function.uncurry
      (sysIterDeriv (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl 0 φ))
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with | 0 => L0 | 1 => L1 | 2 => L2)
      (x, U₀) :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> first | exact h0 | exact h1 | exact h2
  have hB0 : (aerialManipulatorClassicalMech P).toGeneralizedDynamics.B ≤
      MultiIndex.const 3 ((0 : ℕ) : ℤ) := le_rfl
  have hderiv := sysLieDeriv_eq_fderiv (aerialManipulatorClassicalMech P).toGeneralizedDynamics
    hB0 htot.differentiableAt
  rw [htot.fderiv] at hderiv
  refine hderiv.trans ?_
  have hrhs_q : ∀ k (h : (aerialManipulatorClassicalMech P).toGeneralizedDynamics.B ≤
      MultiIndex.const 3 1),
      mechQPart ((aerialManipulatorClassicalMech P).toGeneralizedDynamics.rhs x
        (jetRestrict le_rfl h U)) k = v k := fun k h ↦ by
    have hrhs := MechanicalLagrangian.toGeneralizedDynamics_rhs
      (aerialManipulatorClassicalMech P) x (jetRestrict le_rfl h U)
    exact (congrArg (fun z ↦ mechQPart z k) hrhs).trans
      (congr_fun (mechQPart_mechStatePair _ _) k)
  ext i
  fin_cases i
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L0]
    rw [add_apply, smul_apply, add_apply, smul_eq_mul, hpq, hpq, hpq, hrhs_q, hrhs_q, hrhs_q]
    change _ = v 0 + P.re * Real.sin (q 3 + q 2) * (v 2 + v 3)
    ring
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L1]
    rw [sub_apply, smul_apply, add_apply, smul_eq_mul, hpq, hpq, hpq, hrhs_q, hrhs_q, hrhs_q]
    change _ = v 1 - P.re * Real.cos (q 3 + q 2) * (v 2 + v 3)
    ring
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L2]
    rw [hpq, hrhs_q]
    rfl

private lemma aerialManipulatorClassical_sysIterDeriv2 (P : AerialManipulatorParams)
    (x : Fin (2 * 4) → ℝ) (U : JetSpace 0 (MultiIndex.const 3 ((0 + 2 : ℕ) : ℤ))) :
    let φ : (Fin (2 * 4) → ℝ) → JetSpace 0 (MultiIndex.const 3 (0 : ℤ)) → (Fin 3 → ℝ) :=
      fun x' _ ↦ aerialManipulatorFlatOutput P (mechQPart x')
    let q := mechQPart x
    let v := mechVPart x
    let u : Fin 3 → ℝ := fun j ↦ U ⟨j, ⟨0, le_rfl, by simp only [MultiIndex.const_apply]; norm_num⟩⟩
    let a := (aerialManipulatorClassicalMech P).accelField q v u
    sysIterDeriv (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl 2 φ x U =
      ![a 0 + P.re * Real.cos (q 3 + q 2) * (v 2 + v 3) ^ 2 +
          P.re * Real.sin (q 3 + q 2) * (a 2 + a 3),
        a 1 + P.re * Real.sin (q 3 + q 2) * (v 2 + v 3) ^ 2 -
          P.re * Real.cos (q 3 + q 2) * (a 2 + a 3),
        a 2] := by
  intro φ q v u a
  let g1 : (Fin (2 * 4) → ℝ) → JetSpace 0 (MultiIndex.const 3 ((0 + 1 : ℕ) : ℤ)) → (Fin 3 → ℝ) :=
    fun x' _ ↦
      let q' := mechQPart x'
      let v' := mechVPart x'
      ![v' 0 + P.re * Real.sin (q' 3 + q' 2) * (v' 2 + v' 3),
        v' 1 - P.re * Real.cos (q' 3 + q' 2) * (v' 2 + v' 3),
        v' 2]
  have hcongr : Function.uncurry (sysIterDeriv
      (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl 1 φ) =ᶠ[𝓝 (x,
      jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 1)) U)] Function.uncurry g1 :=
    Filter.Eventually.of_forall fun p ↦ aerialManipulatorClassical_sysIterDeriv1 P p.1 p.2
  have hB1 : (aerialManipulatorClassicalMech P).toGeneralizedDynamics.B ≤
      MultiIndex.const 3 ((0 + 1 : ℕ) : ℤ) := fun j ↦ by
    simp only [MechanicalLagrangian.toGeneralizedDynamics_B, Pi.zero_apply,
      MultiIndex.const_apply]
    norm_num
  have hcongr_lie := sysLieDeriv_congr (aerialManipulatorClassicalMech P).toGeneralizedDynamics
    hB1 hcongr
  refine hcongr_lie.trans ?_
  let U₁ := jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 1)) U
  let pq : Fin 4 →
      (Fin (2 * 4) → ℝ) × JetSpace 0 (MultiIndex.const 3 ((0 + 1 : ℕ) : ℤ)) →L[ℝ] ℝ :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * 4) ↦ ℝ)
      ⟨k.1, by omega⟩).comp
      (ContinuousLinearMap.fst ℝ (Fin (2 * 4) → ℝ)
        (JetSpace 0 (MultiIndex.const 3 ((0 + 1 : ℕ) : ℤ))))
  let pv : Fin 4 →
      (Fin (2 * 4) → ℝ) × JetSpace 0 (MultiIndex.const 3 ((0 + 1 : ℕ) : ℤ)) →L[ℝ] ℝ :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * 4) ↦ ℝ)
      ⟨4 + k.1, by omega⟩).comp
      (ContinuousLinearMap.fst ℝ (Fin (2 * 4) → ℝ)
        (JetSpace 0 (MultiIndex.const 3 ((0 + 1 : ℕ) : ℤ))))
  let w := q 3 + q 2
  let dw := v 2 + v 3
  let L0 := pv 0 + (P.re * Real.cos w * dw) • (pq 3 + pq 2) +
    (P.re * Real.sin w) • (pv 2 + pv 3)
  let L1 := pv 1 - ((-P.re * Real.sin w * dw) • (pq 3 + pq 2) +
    (P.re * Real.cos w) • (pv 2 + pv 3))
  let L2 := pv 2
  have hpq : ∀ k x' U', pq k (x', U') = mechQPart x' k := fun _ _ _ ↦ rfl
  have hpv : ∀ k x' U', pv k (x', U') = mechVPart x' k := fun _ _ _ ↦ rfl
  have hw_fd : HasFDerivAt (fun p : (Fin (2 * 4) → ℝ) ×
      JetSpace 0 (MultiIndex.const 3 ((0 + 1 : ℕ) : ℤ)) ↦
      mechQPart p.1 3 + mechQPart p.1 2) (pq 3 + pq 2) (x, U₁) :=
    (pq 3).hasFDerivAt.add (pq 2).hasFDerivAt
  have hdw_fd : HasFDerivAt (fun p : (Fin (2 * 4) → ℝ) ×
      JetSpace 0 (MultiIndex.const 3 ((0 + 1 : ℕ) : ℤ)) ↦
      mechVPart p.1 2 + mechVPart p.1 3) (pv 2 + pv 3) (x, U₁) :=
    (pv 2).hasFDerivAt.add (pv 3).hasFDerivAt
  have hsin := ((Real.hasDerivAt_sin w).comp_hasFDerivAt (x, U₁) hw_fd).const_mul P.re
  have hcos := ((Real.hasDerivAt_cos w).comp_hasFDerivAt (x, U₁) hw_fd).const_mul P.re
  have h0 : HasFDerivAt (fun p ↦ g1 p.1 p.2 0) L0 (x, U₁) := by
    have hd := (pv 0).hasFDerivAt.add (hsin.mul hdw_fd)
    refine hd.congr_fderiv (DFunLike.ext _ _ fun V ↦ ?_)
    dsimp only [L0, w, dw, q, v]
    simp only [add_apply, smul_apply, smul_eq_mul, hpq, hpv, Function.comp_apply]
    ring
  have h1 : HasFDerivAt (fun p ↦ g1 p.1 p.2 1) L1 (x, U₁) := by
    have hd := (pv 1).hasFDerivAt.sub (hcos.mul hdw_fd)
    refine hd.congr_fderiv (DFunLike.ext _ _ fun V ↦ ?_)
    dsimp only [L1, w, dw, q, v]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hpq, hpv, Function.comp_apply]
    ring
  have h2 : HasFDerivAt (fun p ↦ g1 p.1 p.2 2) L2 (x, U₁) := (pv 2).hasFDerivAt
  have htot : HasFDerivAt (Function.uncurry g1)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with | 0 => L0 | 1 => L1 | 2 => L2)
      (x, U₁) :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> first | exact h0 | exact h1 | exact h2
  have hderiv := sysLieDeriv_eq_fderiv (aerialManipulatorClassicalMech P).toGeneralizedDynamics
    hB1 htot.differentiableAt
  rw [htot.fderiv] at hderiv
  refine hderiv.trans ?_
  have hrhs_q : ∀ k (h : (aerialManipulatorClassicalMech P).toGeneralizedDynamics.B ≤
      MultiIndex.const 3 2),
      mechQPart ((aerialManipulatorClassicalMech P).toGeneralizedDynamics.rhs x
        (jetRestrict le_rfl h U)) k = v k := fun k h ↦ by
    have hrhs := MechanicalLagrangian.toGeneralizedDynamics_rhs
      (aerialManipulatorClassicalMech P) x (jetRestrict le_rfl h U)
    exact (congrArg (fun z ↦ mechQPart z k) hrhs).trans
      (congr_fun (mechQPart_mechStatePair _ _) k)
  have hrhs_v : ∀ k (h : (aerialManipulatorClassicalMech P).toGeneralizedDynamics.B ≤
      MultiIndex.const 3 2),
      mechVPart ((aerialManipulatorClassicalMech P).toGeneralizedDynamics.rhs x
        (jetRestrict le_rfl h U)) k = a k := fun k h ↦ by
    have hrhs := MechanicalLagrangian.toGeneralizedDynamics_rhs
      (aerialManipulatorClassicalMech P) x (jetRestrict le_rfl h U)
    exact (congrArg (fun z ↦ mechVPart z k) hrhs).trans
      (congr_fun (mechVPart_mechStatePair _ _) k)
  ext i
  fin_cases i
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L0]
    rw [add_apply, add_apply, smul_apply, smul_apply, add_apply, add_apply, smul_eq_mul,
      smul_eq_mul, hpv, hpq, hpq, hpv, hpv, hrhs_v, hrhs_q, hrhs_q, hrhs_v, hrhs_v]
    dsimp only [w, dw]
    change _ = a 0 + P.re * Real.cos (q 3 + q 2) * (v 2 + v 3) ^ 2 +
      P.re * Real.sin (q 3 + q 2) * (a 2 + a 3)
    ring
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L1]
    rw [sub_apply, add_apply, smul_apply, smul_apply, add_apply, add_apply, smul_eq_mul,
      smul_eq_mul, hpv, hpq, hpq, hpv, hpv, hrhs_v, hrhs_q, hrhs_q, hrhs_v, hrhs_v]
    dsimp only [w, dw]
    change _ = a 1 + P.re * Real.sin (q 3 + q 2) * (v 2 + v 3) ^ 2 -
      P.re * Real.cos (q 3 + q 2) * (a 2 + a 3)
    ring
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [L2]
    rw [hpv, hrhs_v]
    rfl

private lemma coriolisVec_aerialManipulator_rows01 (P : AerialManipulatorParams)
    (q v : Fin 4 → ℝ) :
    (aerialManipulatorClassicalMech P).coriolisVec q v 0 =
      (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos (q 2) * v 2 ^ 2 +
        P.mc * P.lc * Real.cos (q 3 + q 2) * (v 2 + v 3) ^ 2 ∧
    (aerialManipulatorClassicalMech P).coriolisVec q v 1 =
      (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin (q 2) * v 2 ^ 2 +
        P.mc * P.lc * Real.sin (q 3 + q 2) * (v 2 + v 3) ^ 2 := by
  let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
  let a2 := P.mc * P.lc
  let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hsin2 : ∀ l : Fin 4, AdjointSensitivity.coordGrad (fun y ↦ Real.sin (y 2)) q l =
      if l = 2 then Real.cos (q 2) else 0 := fun l ↦ by
    have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.sin (y 2))
        ((Real.cos (q 2)) • π 2) q := by
      change HasFDerivAt (Real.sin ∘ ⇑(π 2)) ((Real.cos (q 2)) • π 2) q
      exact (Real.hasDerivAt_sin (q 2)).comp_hasFDerivAt q ((π 2).hasFDerivAt (x := q))
    rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]; fin_cases l <;> simp [π]
  have hcos2 : ∀ l : Fin 4, AdjointSensitivity.coordGrad (fun y ↦ Real.cos (y 2)) q l =
      if l = 2 then -Real.sin (q 2) else 0 := fun l ↦ by
    have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.cos (y 2))
        ((-Real.sin (q 2)) • π 2) q := by
      change HasFDerivAt (Real.cos ∘ ⇑(π 2)) ((-Real.sin (q 2)) • π 2) q
      exact (Real.hasDerivAt_cos (q 2)).comp_hasFDerivAt q ((π 2).hasFDerivAt (x := q))
    rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]; fin_cases l <;> simp [π]
  have hsin32 : ∀ l : Fin 4,
      AdjointSensitivity.coordGrad (fun y ↦ Real.sin (y 3 + y 2)) q l =
        if l = 2 ∨ l = 3 then Real.cos (q 3 + q 2) else 0 := fun l ↦ by
    have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.sin (y 3 + y 2))
        ((Real.cos (q 3 + q 2)) • (π 3 + π 2)) q := by
      change HasFDerivAt (Real.sin ∘ ⇑(π 3 + π 2)) ((Real.cos (q 3 + q 2)) • (π 3 + π 2)) q
      exact (Real.hasDerivAt_sin (q 3 + q 2)).comp_hasFDerivAt q ((π 3 + π 2).hasFDerivAt (x := q))
    rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]; fin_cases l <;> simp [π]
  have hcos32 : ∀ l : Fin 4,
      AdjointSensitivity.coordGrad (fun y ↦ Real.cos (y 3 + y 2)) q l =
        if l = 2 ∨ l = 3 then -Real.sin (q 3 + q 2) else 0 := fun l ↦ by
    have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.cos (y 3 + y 2))
        ((-Real.sin (q 3 + q 2)) • (π 3 + π 2)) q := by
      change HasFDerivAt (Real.cos ∘ ⇑(π 3 + π 2)) ((-Real.sin (q 3 + q 2)) • (π 3 + π 2)) q
      exact (Real.hasDerivAt_cos (q 3 + q 2)).comp_hasFDerivAt q ((π 3 + π 2).hasFDerivAt (x := q))
    rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]; fin_cases l <;> simp [π]
  have hcos3 : ∀ l : Fin 4, AdjointSensitivity.coordGrad (fun y ↦ Real.cos (y 3)) q l =
      if l = 3 then -Real.sin (q 3) else 0 := fun l ↦ by
    have hd : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.cos (y 3))
        ((-Real.sin (q 3)) • π 3) q := by
      change HasFDerivAt (Real.cos ∘ ⇑(π 3)) ((-Real.sin (q 3)) • π 3) q
      exact (Real.hasDerivAt_cos (q 3)).comp_hasFDerivAt q ((π 3).hasFDerivAt (x := q))
    rw [AdjointSensitivity.coordGrad_apply, hd.fderiv]; fin_cases l <;> simp [π]
  have h00 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 0) q l = 0 :=
    fun l ↦ by
      change AdjointSensitivity.coordGrad (fun _ : Fin 4 → ℝ ↦ P.totalMass) q l = 0
      rw [AdjointSensitivity.coordGrad_const]; rfl
  have h01 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 1) q l = 0 :=
    fun l ↦ by
      change AdjointSensitivity.coordGrad (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) q l = 0
      rw [AdjointSensitivity.coordGrad_const]; rfl
  have h11 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 1 1) q l = 0 :=
    fun l ↦ by
      change AdjointSensitivity.coordGrad (fun _ : Fin 4 → ℝ ↦ P.totalMass) q l = 0
      rw [AdjointSensitivity.coordGrad_const]; rfl
  have h33 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 3 3) q l = 0 :=
    fun l ↦ by
      change AdjointSensitivity.coordGrad (fun _ : Fin 4 → ℝ ↦ P.Jc + P.mc * P.lc ^ 2) q l = 0
      rw [AdjointSensitivity.coordGrad_const]; rfl
  have h02 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 2) q l =
      if l = 2 then a1 * Real.cos (q 2) + a2 * Real.cos (q 3 + q 2)
      else if l = 3 then a2 * Real.cos (q 3 + q 2) else 0 := fun l ↦ by
    have heq : (fun y ↦ aerialManipulatorMetric P y 0 2) = fun y ↦
        a1 * Real.sin (y 2) + a2 * Real.sin (y 3 + y 2) := rfl
    rw [heq, AdjointSensitivity.coordGrad_add (by fun_prop) (by fun_prop),
      AdjointSensitivity.coordGrad_const_mul _ (by fun_prop),
      AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsin2, hsin32]
    fin_cases l <;> simp
  have h03 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 3) q l =
      if l = 2 ∨ l = 3 then a2 * Real.cos (q 3 + q 2) else 0 := fun l ↦ by
    have heq : (fun y ↦ aerialManipulatorMetric P y 0 3) = fun y ↦ a2 * Real.sin (y 3 + y 2) := rfl
    rw [heq, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.smul_apply, smul_eq_mul, hsin32]
    fin_cases l <;> simp
  have h12 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 1 2) q l =
      if l = 2 then a1 * Real.sin (q 2) + a2 * Real.sin (q 3 + q 2)
      else if l = 3 then a2 * Real.sin (q 3 + q 2) else 0 := fun l ↦ by
    have heq : (fun y ↦ aerialManipulatorMetric P y 1 2) = fun y ↦
        -a1 * Real.cos (y 2) - a2 * Real.cos (y 3 + y 2) := rfl
    rw [heq, AdjointSensitivity.coordGrad_sub (by fun_prop) (by fun_prop),
      AdjointSensitivity.coordGrad_const_mul _ (by fun_prop),
      AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcos2, hcos32]
    fin_cases l <;> simp
  have h13 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 1 3) q l =
      if l = 2 ∨ l = 3 then a2 * Real.sin (q 3 + q 2) else 0 := fun l ↦ by
    have heq : (fun y ↦ aerialManipulatorMetric P y 1 3) = fun y ↦
        -a2 * Real.cos (y 3 + y 2) := rfl
    rw [heq, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.smul_apply, smul_eq_mul, hcos32]
    fin_cases l <;> simp
  have h22 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 2 2) q l =
      if l = 3 then -2 * P.mc * P.lg * P.lc * Real.sin (q 3) else 0 := fun l ↦ by
    let c₀ := P.Jg + P.Jc + P.mg * (P.lg / 2) ^ 2 + P.mc * (P.lg ^ 2 + P.lc ^ 2)
    have heq : (fun y ↦ aerialManipulatorMetric P y 2 2) = fun y ↦
        c₀ + (P.mc * (2 * P.lg * P.lc)) * Real.cos (y 3) := by
      ext y; simp [aerialManipulatorMetric_def, c₀]; ring
    rw [heq, AdjointSensitivity.coordGrad_add (by fun_prop) (by fun_prop),
      AdjointSensitivity.coordGrad_const, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hcos3]
    fin_cases l
    · simp
    · simp
    · simp
    · split_ifs
      · ring
      · simp
  have h23 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 2 3) q l =
      if l = 3 then -P.mc * P.lg * P.lc * Real.sin (q 3) else 0 := fun l ↦ by
    let c₀ := P.Jc + P.mc * P.lc ^ 2
    have heq : (fun y ↦ aerialManipulatorMetric P y 2 3) = fun y ↦
        c₀ + (P.mc * (P.lg * P.lc)) * Real.cos (y 3) := by
      ext y; simp [aerialManipulatorMetric_def, c₀]; ring
    rw [heq, AdjointSensitivity.coordGrad_add (by fun_prop) (by fun_prop),
      AdjointSensitivity.coordGrad_const, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hcos3]
    fin_cases l
    · simp
    · simp
    · simp
    · split_ifs
      · ring
      · simp
  have hsymm : ∀ (i k l : Fin 4),
      AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y i k) q l =
        AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y k i) q l := fun i k l ↦ by
    have heq : (fun y ↦ aerialManipulatorMetric P y i k) =
        fun y ↦ aerialManipulatorMetric P y k i := by
      ext y; exact congr_fun (congr_fun (aerialManipulatorMetric_transpose P y) k) i
    rw [heq]
  constructor <;>
    (simp only [aerialManipulatorClassicalMech_metric, MechanicalLagrangian.coriolisVec_apply,
       Fin.sum_univ_four, hsymm 1 0, hsymm 2 0, hsymm 2 1, hsymm 3 0, hsymm 3 1, hsymm 3 2,
       h00, h01, h11, h33, h02, h03, h12, h13, h22, h23, a1, a2]
     norm_num; ring)

private lemma aerialManipulatorClassical_phiNum_den_eq (P : AerialManipulatorParams)
    (x : Fin (2 * 4) → ℝ) (Z_in : JetSpace 0 (MultiIndex.const 3 (6 : ℤ)))
    (hle : ∀ j, ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) j ≤
      ((6 - 0 : ℕ) : ℤ)) :
    let φ : (Fin (2 * 4) → ℝ) → JetSpace 0 (MultiIndex.const 3 (0 : ℤ)) → (Fin 3 → ℝ) :=
      fun x' _ ↦ aerialManipulatorFlatOutput P (mechQPart x')
    let Y₂ : JetSpace 0 ![2, 2, 2] := jetRestrict le_rfl two_le_r4_sub2
      (sysOutputJet (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl φ
        (![4, 4, 4] - MultiIndex.const 3 2) hle (Nat.zero_le 6) x Z_in)
    let q := mechQPart x
    let u0 := Z_in ⟨0, ⟨0, le_rfl, by decide⟩⟩
    let u1 := Z_in ⟨1, ⟨0, le_rfl, by decide⟩⟩
    aerialManipulatorPhiNum P Y₂ = ((u0 + u1) / P.totalMass) * Real.cos (q 3 + q 2) ∧
    aerialManipulatorPhiDen P Y₂ = ((u0 + u1) / P.totalMass) * Real.sin (q 3 + q 2) := by
  intro φ Y₂ q u0 u1
  let v := mechVPart x
  let u : Fin 3 → ℝ := fun j ↦
    Z_in ⟨j, ⟨0, le_rfl, by simp only [MultiIndex.const_apply]; norm_num⟩⟩
  let a := (aerialManipulatorClassicalMech P).accelField q v u
  have hy20 : Y₂ ⟨2, ⟨0, by decide, by decide⟩⟩ = q 2 := rfl
  have hy21 : Y₂ ⟨2, ⟨1, by decide, by decide⟩⟩ = v 2 := by
    change sysIterDeriv (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl 1 φ x _ 2 =
      v 2
    rw [aerialManipulatorClassical_sysIterDeriv1]; rfl
  have hy02 : Y₂ ⟨0, ⟨2, by decide, by decide⟩⟩ =
      a 0 + P.re * Real.cos (q 3 + q 2) * (v 2 + v 3) ^ 2 +
        P.re * Real.sin (q 3 + q 2) * (a 2 + a 3) := by
    change sysIterDeriv (aerialManipulatorClassicalMech P).toGeneralizedDynamics
      le_rfl 2 φ x _ 0 = _
    rw [aerialManipulatorClassical_sysIterDeriv2]; rfl
  have hy12 : Y₂ ⟨1, ⟨2, by decide, by decide⟩⟩ =
      a 1 + P.re * Real.sin (q 3 + q 2) * (v 2 + v 3) ^ 2 -
        P.re * Real.cos (q 3 + q 2) * (a 2 + a 3) := by
    change sysIterDeriv (aerialManipulatorClassicalMech P).toGeneralizedDynamics
      le_rfl 2 φ x _ 1 = _
    rw [aerialManipulatorClassical_sysIterDeriv2]; rfl
  have hy22 : Y₂ ⟨2, ⟨2, by decide, by decide⟩⟩ = a 2 := by
    change sysIterDeriv (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl 2 φ x _ 2 =
      a 2
    rw [aerialManipulatorClassical_sysIterDeriv2]; rfl
  have hEL := (aerialManipulatorClassicalMech P).metric_mulVec_accelField (q := q)
    (Set.mem_univ q) v u
  have hEL0 := congrFun hEL 0
  have hEL1 := congrFun hEL 1
  obtain ⟨hcor0, hcor1⟩ := coriolisVec_aerialManipulator_rows01 P q v
  have hgrad := coordGrad_aerialManipulatorPotential P q
  rw [Pi.sub_apply, Pi.sub_apply, aerialManipulatorClassicalMech_metric,
    aerialManipulatorClassicalMech_inputMatrix, aerialManipulatorClassicalMech_potential,
    hcor0, hgrad] at hEL0
  rw [Pi.sub_apply, Pi.sub_apply, aerialManipulatorClassicalMech_metric,
    aerialManipulatorClassicalMech_inputMatrix, aerialManipulatorClassicalMech_potential,
    hcor1, hgrad] at hEL1
  simp only [aerialManipulatorMetric_def, aerialManipulatorInputMatrix_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, zero_mul, add_zero, zero_add, sub_zero] at hEL0 hEL1
  have hm_sum_ne : P.mg + P.mc ≠ 0 := (add_pos P.mg_pos P.mc_pos).ne'
  have hre : P.totalMass * P.re = P.mc * P.lc := by
    rw [AerialManipulatorParams.totalMass_def, AerialManipulatorParams.re_def]
    field_simp [hm_sum_ne]
  have hcg : P.totalMass * P.cgOffset = P.mg * (P.lg / 2) + P.mc * P.lg := by
    rw [AerialManipulatorParams.totalMass_def, AerialManipulatorParams.cgOffset_def]
    field_simp [hm_sum_ne]
  have hm_ne : P.totalMass ≠ 0 := P.totalMass_pos.ne'
  constructor
  · rw [aerialManipulatorPhiNum_def, hy02, hy20, hy21, hy22]
    apply mul_left_cancel₀ hm_ne
    have hnum_mul : P.totalMass * ((a 0 + P.re * Real.cos (q 3 + q 2) * (v 2 + v 3) ^ 2 +
          P.re * Real.sin (q 3 + q 2) * (a 2 + a 3)) +
        P.cgOffset * Real.sin (q 2) * a 2 + P.cgOffset * Real.cos (q 2) * v 2 ^ 2) =
        (u0 + u1) * Real.cos (q 3 + q 2) := by
      dsimp only [a] at hEL0 ⊢
      linear_combination hEL0 +
        (Real.cos (q 3 + q 2) * (v 2 + v 3) ^ 2 +
          Real.sin (q 3 + q 2) * (a 2 + a 3)) * hre +
        (Real.sin (q 2) * a 2 + Real.cos (q 2) * v 2 ^ 2) * hcg
    calc P.totalMass * _ = (u0 + u1) * Real.cos (q 3 + q 2) := hnum_mul
      _ = P.totalMass * (((u0 + u1) / P.totalMass) * Real.cos (q 3 + q 2)) := by
          field_simp [hm_ne]
  · rw [aerialManipulatorPhiDen_def, hy12, hy20, hy21, hy22]
    apply mul_left_cancel₀ hm_ne
    have hden_mul : P.totalMass * ((a 1 + P.re * Real.sin (q 3 + q 2) * (v 2 + v 3) ^ 2 -
          P.re * Real.cos (q 3 + q 2) * (a 2 + a 3)) -
        P.cgOffset * Real.cos (q 2) * a 2 + P.cgOffset * Real.sin (q 2) * v 2 ^ 2 + P.grav) =
        (u0 + u1) * Real.sin (q 3 + q 2) := by
      dsimp only [a] at hEL1 ⊢
      linear_combination hEL1 +
        (Real.sin (q 3 + q 2) * (v 2 + v 3) ^ 2 -
          Real.cos (q 3 + q 2) * (a 2 + a 3)) * hre +
        (-Real.cos (q 2) * a 2 + Real.sin (q 2) * v 2 ^ 2) * hcg
    calc P.totalMass * _ = (u0 + u1) * Real.sin (q 3 + q 2) := hden_mul
      _ = P.totalMass * (((u0 + u1) / P.totalMass) * Real.sin (q 3 + q 2)) := by
          field_simp [hm_ne]

/-- Classical left-inverse flatness for the 4-DOF planar aerial
manipulator: near any equilibrium `(q_s, 0, u_s)`, `aerialManipulatorClassicalFq P` evaluated on
`sysOutputJet` of `aerialManipulatorFlatOutput P` recovers the configuration `q`. -/
theorem aerialManipulator_classical_left_inv_state (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    let R : MultiIndex 3 := ![4, 4, 4]
    let qs := aerialManipulatorClassicalFq P (eqJet 0 (R - MultiIndex.const 3 2) ys)
    let us := aerialManipulatorClassicalFu P (eqJet 0 R ys)
    let K_R := MultiIndex.natBound (R - MultiIndex.const 3 2)
    ∀ᶠ Z in 𝓝 (mechStatePair qs 0, eqJet 0 (MultiIndex.const 3 (K_R : ℤ)) us),
      aerialManipulatorClassicalFq P (sysOutputJet
        (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl
        (fun x _ ↦ aerialManipulatorFlatOutput P (mechQPart x))
        (R - MultiIndex.const 3 2)
        (fun j ↦ by
          have h := MultiIndex.le_const_natBound (R - MultiIndex.const 3 2) j
          simp only [MultiIndex.const_apply, Nat.sub_zero] at h ⊢; exact h)
        (Nat.zero_le K_R) Z.1 Z.2) =
      mechQPart Z.1 := by
  intro R qs us K_R
  have hK_R : K_R = 6 := by
    dsimp only [K_R, R]
    rw [MultiIndex.natBound_def]
    decide
  have hqs_eq : qs = ![ys 0, ys 1 + P.re, ys 2, Real.pi / 2 - ys 2] := by
    ext i
    dsimp only [qs, R]
    rw [aerialManipulatorClassicalFq_eq]
    fin_cases i
    · change aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 0 = _
      rw [aerialManipulatorFqTilde_eqJet]; rfl
    · change aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 1 = _
      rw [aerialManipulatorFqTilde_eqJet]; rfl
    · change aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) 2 = _
      rw [aerialManipulatorFqTilde_eqJet]; rfl
    · change aerialManipulatorPhi P (eqJet 0 ![2, 2, 2] ys) = _
      rw [aerialManipulatorPhi_eqJet]; rfl
  have hus_sum : us 0 + us 1 = P.totalMass * P.grav := by
    dsimp only [us, R]
    rw [aerialManipulatorClassicalFu_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys) 1 +
      aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys) 2 = P.totalMass * P.grav
    rw [aerialManipulatorFuTilde_eqJet]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    ring
  have h0_ang : mechQPart (mechStatePair qs 0) 3 + mechQPart (mechStatePair qs 0) 2 ∈
      Ioo (0 : ℝ) Real.pi := by
    rw [mechQPart_mechStatePair, hqs_eq]
    change (Real.pi / 2 - ys 2) + ys 2 ∈ Ioo (0 : ℝ) Real.pi
    rw [show Real.pi / 2 - ys 2 + ys 2 = Real.pi / 2 by ring]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h0_u : 0 < eqJet 0 (MultiIndex.const 3 (K_R : ℤ)) us
      ⟨0, ⟨0, le_rfl, by simp only [MultiIndex.const_apply]; omega⟩⟩ +
      eqJet 0 (MultiIndex.const 3 (K_R : ℤ)) us
      ⟨1, ⟨0, le_rfl, by simp only [MultiIndex.const_apply]; omega⟩⟩ := by
    change 0 < us 0 + us 1
    rw [hus_sum]; exact mul_pos P.totalMass_pos P.grav_pos
  have hcont_q : Continuous (fun Z : (Fin (2 * 4) → ℝ) ×
      JetSpace 0 (MultiIndex.const 3 (K_R : ℤ)) ↦ mechQPart Z.1) :=
    continuous_pi fun k ↦
      (continuous_apply (⟨k.1, by omega⟩ : Fin (2 * 4))).comp continuous_fst
  have hcont_ang : Continuous (fun Z : (Fin (2 * 4) → ℝ) ×
      JetSpace 0 (MultiIndex.const 3 (K_R : ℤ)) ↦ mechQPart Z.1 3 + mechQPart Z.1 2) :=
    ((continuous_apply (3 : Fin 4)).comp hcont_q).add
      ((continuous_apply (2 : Fin 4)).comp hcont_q)
  have hcont_u : Continuous (fun Z : (Fin (2 * 4) → ℝ) ×
      JetSpace 0 (MultiIndex.const 3 (K_R : ℤ)) ↦
      Z.2 ⟨0, ⟨0, le_rfl, by simp only [MultiIndex.const_apply]; omega⟩⟩ +
      Z.2 ⟨1, ⟨0, le_rfl, by simp only [MultiIndex.const_apply]; omega⟩⟩) :=
    ((continuous_apply (⟨0, ⟨0, le_rfl, by
        simp only [MultiIndex.const_apply]; omega⟩⟩ :
      JetIdx 0 (MultiIndex.const 3 (K_R : ℤ)))).comp continuous_snd).add
      ((continuous_apply (⟨1, ⟨0, le_rfl, by
        simp only [MultiIndex.const_apply]; omega⟩⟩ :
      JetIdx 0 (MultiIndex.const 3 (K_R : ℤ)))).comp continuous_snd)
  have hev_ang : ∀ᶠ Z in 𝓝 (mechStatePair qs 0, eqJet 0 (MultiIndex.const 3 (K_R : ℤ)) us),
      mechQPart Z.1 3 + mechQPart Z.1 2 ∈ Ioo (0 : ℝ) Real.pi :=
    ((isOpen_Ioo (a := (0 : ℝ)) (b := Real.pi)).preimage hcont_ang).mem_nhds h0_ang
  have hev_u : ∀ᶠ Z in 𝓝 (mechStatePair qs 0, eqJet 0 (MultiIndex.const 3 (K_R : ℤ)) us),
      0 < Z.2 ⟨0, ⟨0, le_rfl, by simp only [MultiIndex.const_apply]; omega⟩⟩ +
        Z.2 ⟨1, ⟨0, le_rfl, by simp only [MultiIndex.const_apply]; omega⟩⟩ :=
    (isOpen_lt (continuous_const : Continuous fun _ ↦ (0 : ℝ)) hcont_u).mem_nhds h0_u
  filter_upwards [hev_ang, hev_u] with Z ⟨hlo, hhi⟩ hupos
  let Z6 : JetSpace 0 (MultiIndex.const 3 (6 : ℤ)) :=
    jetRestrict le_rfl (fun _ ↦ by simp [hK_R]) Z.2
  have hZ6_eq : ∀ (hML1 hML2) (hL1 : 0 ≤ 6) (hL2 : 0 ≤ K_R),
      sysOutputJet (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl
        (fun x _ ↦ aerialManipulatorFlatOutput P (mechQPart x))
        (R - MultiIndex.const 3 2) hML2 hL2 Z.1 Z.2 =
      sysOutputJet (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl
        (fun x _ ↦ aerialManipulatorFlatOutput P (mechQPart x))
        (R - MultiIndex.const 3 2) hML1 hL1 Z.1 Z6 := by
    intro hML1 hML2 _ _
    ext ⟨j, ⟨β, _, hM⟩⟩
    rfl
  have hML6 : ∀ j,
      ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) j ≤ ((6 - 0 : ℕ) : ℤ) :=
    fun j ↦ by fin_cases j <;> decide
  rw [hZ6_eq hML6 _ (Nat.zero_le 6) (Nat.zero_le K_R)]
  obtain ⟨hnum, hden⟩ := aerialManipulatorClassical_phiNum_den_eq P Z.1 Z6 hML6
  let Y₂ := jetRestrict le_rfl two_le_r4_sub2 (sysOutputJet
    (aerialManipulatorClassicalMech P).toGeneralizedDynamics le_rfl
    (fun x _ ↦ aerialManipulatorFlatOutput P (mechQPart x))
    (R - MultiIndex.const 3 2) hML6 (Nat.zero_le 6) Z.1 Z6)
  set q := mechQPart Z.1
  set u0 := Z6 ⟨0, ⟨0, le_rfl, by decide⟩⟩
  set u1 := Z6 ⟨1, ⟨0, le_rfl, by decide⟩⟩
  have hu01_pos : 0 < u0 + u1 := hupos
  have hsin_pos : 0 < Real.sin (q 3 + q 2) := Real.sin_pos_of_pos_of_lt_pi hlo hhi
  have hnum' : aerialManipulatorPhiNum P Y₂ = ((u0 + u1) / P.totalMass) * Real.cos (q 3 + q 2) :=
    hnum
  have hden' : aerialManipulatorPhiDen P Y₂ = ((u0 + u1) / P.totalMass) * Real.sin (q 3 + q 2) :=
    hden
  have hden_pos : 0 < aerialManipulatorPhiDen P Y₂ := by
    rw [hden']; exact mul_pos (div_pos hu01_pos P.totalMass_pos) hsin_pos
  have hdiv_eq : aerialManipulatorPhiNum P Y₂ / aerialManipulatorPhiDen P Y₂ =
      Real.tan (Real.pi / 2 - (q 3 + q 2)) := by
    rw [hnum', hden', mul_div_mul_left _ _ (div_pos hu01_pos P.totalMass_pos).ne',
      Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have hphi_eq : aerialManipulatorPhi P Y₂ = q 3 := by
    have hy20 : Y₂ ⟨2, ⟨0, by decide, by decide⟩⟩ = q 2 := rfl
    rw [aerialManipulatorPhi_def, hy20, hdiv_eq, Real.arctan_tan (by linarith) (by linarith)]
    ring
  ext i
  rw [aerialManipulatorClassicalFq_eq]
  fin_cases i
  · change (aerialManipulatorFqTilde P Y₂) 0 = q 0
    rw [aerialManipulatorFqTilde_zero, hphi_eq]
    have hy00 : Y₂ ⟨0, ⟨0, by decide, by decide⟩⟩ = q 0 - P.re * Real.cos (q 3 + q 2) := rfl
    have hy20 : Y₂ ⟨2, ⟨0, by decide, by decide⟩⟩ = q 2 := rfl
    rw [hy00, hy20]; ring
  · change (aerialManipulatorFqTilde P Y₂) 1 = q 1
    rw [aerialManipulatorFqTilde_one, hphi_eq]
    have hy10 : Y₂ ⟨1, ⟨0, by decide, by decide⟩⟩ = q 1 - P.re * Real.sin (q 3 + q 2) := rfl
    have hy20 : Y₂ ⟨2, ⟨0, by decide, by decide⟩⟩ = q 2 := rfl
    rw [hy10, hy20]; ring
  · change (aerialManipulatorFqTilde P Y₂) 2 = q 2
    rw [aerialManipulatorFqTilde_two]; rfl
  · change aerialManipulatorPhi P Y₂ = q 3
    exact hphi_eq

end JetHelpers

section ConfigFlatAndTransform

/-- Concrete `ConfigFlatClassicalLC 4` instance for the planar aerial manipulator of Section 5.1
at any equilibrium output `ys : Fin 3 → ℝ`. -/
@[expose] noncomputable def aerialManipulatorConfigFlat (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) : ConfigFlatClassicalLC 4 where
  two_le_p := by decide
  mech := aerialManipulatorClassicalMech P
  rank_inputMatrix q _ := aerialManipulatorInputMatrix_rank P q
  flatOutput := aerialManipulatorFlatOutput P
  smooth_flatOutput := smooth_aerialManipulatorFlatOutput P
  R := ![4, 4, 4]
  two_le_R j := by fin_cases j <;> decide
  Fq := aerialManipulatorClassicalFq P
  Fv := aerialManipulatorClassicalFv P
  Fu := aerialManipulatorClassicalFu P
  ys := ys
  domFq := {Y | jetRestrict le_rfl (by decide) Y ∈ aerialManipulatorFlatDom2 P}
  domFv := {Y | jetRestrict le_rfl (by decide) Y ∈ aerialManipulatorFlatDom3 P}
  domFu := aerialManipulatorFlatDom4 P
  isOpen_domFq := (isOpen_aerialManipulatorFlatDom2 P).preimage
    (contDiff_jetRestrict le_rfl (by decide)).continuous
  isOpen_domFv := (isOpen_aerialManipulatorFlatDom3 P).preimage
    (contDiff_jetRestrict le_rfl (by decide)).continuous
  isOpen_domFu := isOpen_aerialManipulatorFlatDom4 P
  eqJet_mem_domFq := by
    change jetRestrict le_rfl (by decide) _ ∈ aerialManipulatorFlatDom2 P
    rw [jetRestrict_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom2 P ys
  eqJet_mem_domFv := by
    change jetRestrict le_rfl (by decide) _ ∈ aerialManipulatorFlatDom3 P
    rw [jetRestrict_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom3 P ys
  eqJet_mem_domFu := eqJet_mem_aerialManipulatorFlatDom4 P ys
  restrict_domFv_subset_domFq _ hY := hY
  restrict_domFu_subset_domFv _ hY := hY
  smooth_Fq := smooth_aerialManipulatorClassicalFq P
  smooth_Fv := smooth_aerialManipulatorClassicalFv P
  smooth_Fu := smooth_aerialManipulatorClassicalFu P
  mem_domain_Fq _ _ := Set.mem_univ _
  flatOutput_Fq Y _ := by
    ext j
    rw [aerialManipulatorClassicalFq_eq]
    have hrec := aerialManipulatorFlatOutput_reconstruct P (jetRestrict le_rfl (by decide) Y)
    have hj := congr_fun hrec j
    fin_cases j <;> exact hj
  left_inv_state := aerialManipulator_classical_left_inv_state P ys
  Fv_eq_deriv _ hY := aerialManipulator_Fv_eq_deriv_sub1 P hY
  accel_eq_Fu _ hY := aerialManipulator_accel_eq_Fu P hY
  submersive_state := aerialManipulator_submersive_state P ys
  minimal_R := aerialManipulator_minimal_R P ys

@[simp] theorem aerialManipulatorConfigFlat_mech (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    (aerialManipulatorConfigFlat P ys).mech = aerialManipulatorClassicalMech P := rfl

@[simp] theorem aerialManipulatorConfigFlat_flatOutput (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    (aerialManipulatorConfigFlat P ys).flatOutput = aerialManipulatorFlatOutput P := rfl

@[simp] theorem aerialManipulatorConfigFlat_R (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorConfigFlat P ys).R = ![4, 4, 4] := rfl

@[simp] theorem aerialManipulatorConfigFlat_Fq (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorConfigFlat P ys).Fq = aerialManipulatorClassicalFq P := rfl

@[simp] theorem aerialManipulatorConfigFlat_Fv (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorConfigFlat P ys).Fv = aerialManipulatorClassicalFv P := rfl

@[simp] theorem aerialManipulatorConfigFlat_Fu (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorConfigFlat P ys).Fu = aerialManipulatorClassicalFu P := rfl

@[simp] theorem aerialManipulatorConfigFlat_ys (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorConfigFlat P ys).ys = ys := rfl

@[simp] theorem aerialManipulatorConfigFlat_domFu (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorConfigFlat P ys).domFu = aerialManipulatorFlatDom4 P := rfl

/-- Regular configuration coordinate transformation `q̄ = g(q) = (φ(q), q_4)` adapting
coordinates of the planar aerial manipulator to its
configuration flat output. -/
@[expose] noncomputable def aerialManipulatorStateTransform (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) : ConfigStateTransform (aerialManipulatorConfigFlat P ys) where
  toFun q := ![q 0 - P.re * Real.cos (q 3 + q 2), q 1 - P.re * Real.sin (q 3 + q 2), q 2, q 3]
  smooth_toFun := by
    rw [contDiffOn_pi]; intro i; fin_cases i <;> dsimp <;> fun_prop
  first_components q _ j := by
    fin_cases j <;> simp
  isUnit_jacobian_eq := by
    let qs := aerialManipulatorClassicalFq P
      (eqJet 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) ys)
    let g : (Fin 4 → ℝ) → Fin 4 → ℝ :=
      fun q ↦ ![q 0 - P.re * Real.cos (q 3 + q 2), q 1 - P.re * Real.sin (q 3 + q 2), q 2, q 3]
    let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
      fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![![1, 0, P.re * Real.sin (qs 3 + qs 2), P.re * Real.sin (qs 3 + qs 2)],
        ![0, 1, -P.re * Real.cos (qs 3 + qs 2), -P.re * Real.cos (qs 3 + qs 2)],
        ![0, 0, 1, 0],
        ![0, 0, 0, 1]]
    have hg_jac : AdjointSensitivity.coordJacobian g qs = M := by
      ext i j
      rw [AdjointSensitivity.coordJacobian_apply]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases hi with rfl | rfl | rfl | rfl
      · have hd := (ContinuousLinearMap.hasFDerivAt (π 0) (x := qs)).fun_sub
          (((Real.hasDerivAt_cos (qs 3 + qs 2)).comp_hasFDerivAt qs
            (ContinuousLinearMap.hasFDerivAt (π 3 + π 2) (x := qs))).const_mul P.re)
        have h0_eq : (fun q : Fin 4 → ℝ ↦ q 0 - P.re * Real.cos (q 3 + q 2)) =
            fun q ↦ (π 0) q - P.re * (Real.cos ∘ ⇑(π 3 + π 2)) q := rfl
        change fderiv ℝ (fun q ↦ q 0 - P.re * Real.cos (q 3 + q 2)) qs (Pi.single j 1) = _
        rw [h0_eq, hd.fderiv]
        rcases hj with rfl | rfl | rfl | rfl <;> simp [M, π]
      · have hd := (ContinuousLinearMap.hasFDerivAt (π 1) (x := qs)).fun_sub
          (((Real.hasDerivAt_sin (qs 3 + qs 2)).comp_hasFDerivAt qs
            (ContinuousLinearMap.hasFDerivAt (π 3 + π 2) (x := qs))).const_mul P.re)
        have h1_eq : (fun q : Fin 4 → ℝ ↦ q 1 - P.re * Real.sin (q 3 + q 2)) =
            fun q ↦ (π 1) q - P.re * (Real.sin ∘ ⇑(π 3 + π 2)) q := rfl
        change fderiv ℝ (fun q ↦ q 1 - P.re * Real.sin (q 3 + q 2)) qs (Pi.single j 1) = _
        rw [h1_eq, hd.fderiv]
        rcases hj with rfl | rfl | rfl | rfl <;> simp [M, π]
      · have hd := ContinuousLinearMap.hasFDerivAt (π 2) (x := qs)
        have h2_eq : (fun q : Fin 4 → ℝ ↦ q 2) = ⇑(π 2) := rfl
        change fderiv ℝ (fun q ↦ q 2) qs (Pi.single j 1) = _
        rw [h2_eq, hd.fderiv]
        rcases hj with rfl | rfl | rfl | rfl <;> simp [M, π]
      · have hd := ContinuousLinearMap.hasFDerivAt (π 3) (x := qs)
        have h3_eq : (fun q : Fin 4 → ℝ ↦ q 3) = ⇑(π 3) := rfl
        change fderiv ℝ (fun q ↦ q 3) qs (Pi.single j 1) = _
        rw [h3_eq, hd.fderiv]
        rcases hj with rfl | rfl | rfl | rfl <;> simp [M, π]
    suffices IsUnit M by
      change IsUnit (AdjointSensitivity.coordJacobian g qs)
      rwa [hg_jac]
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M.det = 1 := by
      rw [Matrix.det_succ_row_zero]
      simp [M, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    rw [hdet]
    exact isUnit_one

theorem aerialManipulatorStateTransform_toFun_def (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    (aerialManipulatorStateTransform P ys).toFun = fun q ↦
      ![q 0 - P.re * Real.cos (q 3 + q 2), q 1 - P.re * Real.sin (q 3 + q 2), q 2, q 3] := rfl

@[simp] theorem aerialManipulatorStateTransform_toFun (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    (aerialManipulatorStateTransform P ys).toFun q =
      ![q 0 - P.re * Real.cos (q 3 + q 2), q 1 - P.re * Real.sin (q 3 + q 2), q 2, q 3] := rfl

/-- Specialization of Lemma 1 to the planar aerial
manipulator classical LC system: block equilibrium Jacobian structure, `rank(∂_y F_q|_{y_s}) = 3`,
and `rank(∂_{y_{[2]}} F_q|_{y_s}) ≤ 1`. -/
theorem aerialManipulator_classical_lem1 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    classicalStateEqJacobian (aerialManipulatorConfigFlat P ys) =
      classicalStateEqBlockMatrix (aerialManipulatorConfigFlat P ys) ∧
    (jacFq0 (aerialManipulatorConfigFlat P ys)).rank = 3 ∧
    (jacFq2 (aerialManipulatorConfigFlat P ys)).rank ≤ 1 :=
  ⟨lem_2_jacobian_block_structure _, lem_1_rank_y _, lem_1_rank_y2 _⟩

end ConfigFlatAndTransform

end Papers.arxiv_2402_05023
