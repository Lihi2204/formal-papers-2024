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

public import Papers.arxiv_2402_05023.AerialManipulatorIndep
public import Papers.arxiv_2402_05023.AerialManipulatorJacobian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 6.1 Repaired Case ii) Local Inversion and Reduced Quasi-Static Feedback

This module completes the formalization of Section 6.1 (`\label{quasistat_fb_manip_2}`, lines
500–515) of `arXiv:2402.05023` on top of `AerialManipulatorJacobian`:
1. Repaired Case ii) (`κ̃₂ = (0, 2, 4)`) local state-space Inverse Function Theorem chart
   `aerialManipulatorKappa2Chart` under the required horizontal-gripper regularity condition
   `Real.sin (y_s 2) ≠ 0`.
2. Structural independence `aerialManipulatorFuTilde_indep` of `F_{ũ}` from
   `(y^1_{[0,1]}, y^2_{[0,1]})`, yielding the reduced Case ii) local state chart
   `aerialManipulatorKappa2RedChart` and reduced quasi-static feedback law
   `aerialManipulatorKappa2Feedback` depending only on
   `(x_e, θ, v_{x_e}, ω_θ)` and `(y^1_{[2,4]}, y^2_{[2,4]})`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Repaired Case ii) local IFT inverse**:
  `Papers.arxiv_2402_05023.kappa2JetEquiv`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa2Residual`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa2Chart`,
  `Papers.arxiv_2402_05023.mem_domain_aerialManipulatorKappa2Chart`,
  `Papers.arxiv_2402_05023.stateMap_aerialManipulatorKappa2Chart_self`.
* **Feedback independence and reduced Case ii) feedback**:
  `Papers.arxiv_2402_05023.aerialManipulatorFuTilde_indep`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa2RedChart`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa2Feedback`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa2Feedback_eq_FuTilde_of_jet`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa2Feedback_self`.

## Source correspondence

Corresponds to `main.tex`, Section 6.1 (lines 499–515):
* Repaired Case ii) state-space inversion under `sin(y^3_s) ≠ 0`:
  `aerialManipulatorKappa2Chart`.
* Equation: `aerialManipulatorFuTilde_indep`,
  `aerialManipulatorKappa2RedChart`, `aerialManipulatorKappa2Feedback`,
  `aerialManipulatorKappa2Feedback_eq_FuTilde_of_jet`,
  `aerialManipulatorKappa2Feedback_self`.

## Formalization Notes

* See `Papers/arxiv_2402_05023/AerialManipulatorJacobian.lean` and
  `README.md#formalization-notes` for the missing `sin(y^3_s) ≠ 0` regularity condition at
  line 499 of `main.tex`.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

private theorem idx32 : (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 1 ≤ ![3, 3, 3] :=
  fun j ↦ by fin_cases j <;> decide
private abbrev idx42 : (![2, 2, 2] : MultiIndex 3) ≤ ![4, 4, 4] := two_le_four_idx
private abbrev idx43 : (![3, 3, 3] : MultiIndex 3) ≤ ![4, 4, 4] := three_le_four_idx
private theorem idx432 : (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private theorem idx442 :
    (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private theorem idx443 : (![3, 3, 3] : MultiIndex 3) + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma eqJet_apply_idx {m : ℕ} {A B : MultiIndex m} (ys : Fin m → ℝ)
    (idx : JetIdx A B) : eqJet A B ys idx = if idx.2.1 = 0 then ys idx.1 else 0 := rfl

/-! ### 1. Repaired Case ii) Local State-Space Inverse Function Theorem -/

section CaseIIChart

private lemma le_three_of_mem' {j : Fin 3} : (![3, 3, 3] : MultiIndex 3) j = 3 := by
  fin_cases j <;> rfl

/-- Splitting of `JetIdx 0 ![3, 3, 3]` into Case ii) state-jet variables
`x = (y^2, y^3, y^3_{[2]}, y^2_{[1]}, y^3_{[1]}, y^3_{[3]})` (`Fin 3 ⊕ Fin 3`) and exogenous
flat coordinates `p = (y^1, y^1_{[1]}, y^1_{[2]}, y^1_{[3]}, y^2_{[2]}, y^2_{[3]})`
(`Fin 3 ⊕ Fin 3`). -/
@[expose] def kappa2JetEquiv : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) ≃ JetIdx 0 ![3, 3, 3] where
  toFun
    | Sum.inl (Sum.inl 0) => ⟨1, ⟨0, by decide, by decide⟩⟩
    | Sum.inl (Sum.inl 1) => ⟨2, ⟨0, by decide, by decide⟩⟩
    | Sum.inl (Sum.inl 2) => ⟨2, ⟨2, by decide, by decide⟩⟩
    | Sum.inl (Sum.inr 0) => ⟨1, ⟨1, by decide, by decide⟩⟩
    | Sum.inl (Sum.inr 1) => ⟨2, ⟨1, by decide, by decide⟩⟩
    | Sum.inl (Sum.inr 2) => ⟨2, ⟨3, by decide, by decide⟩⟩
    | Sum.inr (Sum.inl 0) => ⟨0, ⟨0, by decide, by decide⟩⟩
    | Sum.inr (Sum.inl 1) => ⟨0, ⟨1, by decide, by decide⟩⟩
    | Sum.inr (Sum.inl 2) => ⟨0, ⟨2, by decide, by decide⟩⟩
    | Sum.inr (Sum.inr 0) => ⟨0, ⟨3, by decide, by decide⟩⟩
    | Sum.inr (Sum.inr 1) => ⟨1, ⟨2, by decide, by decide⟩⟩
    | Sum.inr (Sum.inr 2) => ⟨1, ⟨3, by decide, by decide⟩⟩
  invFun idx := match idx.1, idx.2.1 with
    | 1, 0 => Sum.inl (Sum.inl 0) | 2, 0 => Sum.inl (Sum.inl 1) | 2, 2 => Sum.inl (Sum.inl 2)
    | 1, 1 => Sum.inl (Sum.inr 0) | 2, 1 => Sum.inl (Sum.inr 1) | 2, 3 => Sum.inl (Sum.inr 2)
    | 0, 0 => Sum.inr (Sum.inl 0) | 0, 1 => Sum.inr (Sum.inl 1) | 0, 2 => Sum.inr (Sum.inl 2)
    | 0, 3 => Sum.inr (Sum.inr 0) | 1, 2 => Sum.inr (Sum.inr 1) | _, _ => Sum.inr (Sum.inr 2)
  left_inv z := by rcases z with (a | a) | (a | a) <;> fin_cases a <;> rfl
  right_inv idx := by
    rcases idx with ⟨j, ⟨α, h0, h3⟩⟩
    have hle : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by
      have h3' : (![3, 3, 3] : MultiIndex 3) j = 3 := le_three_of_mem'; omega
    fin_cases j <;> rcases hle with rfl | rfl | rfl | rfl <;> rfl

/-- Assemble an order-3 jet in `JetSpace 0 ![3, 3, 3]` from Case ii) state-jet coordinates `x`
and exogenous flat coordinates `p`. -/
@[expose] def kappa2Assemble3 (x p : Fin 3 ⊕ Fin 3 → ℝ) : JetSpace 0 ![3, 3, 3] :=
  fun idx ↦ Sum.elim x p (kappa2JetEquiv.symm idx)

/-- Extract Case ii) state-jet coordinates `x` from an order-3 jet `Y`. -/
@[expose] def kappa2ProjX3 (Y : JetSpace 0 ![3, 3, 3]) : Fin 3 ⊕ Fin 3 → ℝ :=
  fun c ↦ Y (kappa2JetEquiv (Sum.inl c))

/-- Extract exogenous flat coordinates `p` from an order-3 jet `Y`. -/
@[expose] def kappa2ProjP3 (Y : JetSpace 0 ![3, 3, 3]) : Fin 3 ⊕ Fin 3 → ℝ :=
  fun c ↦ Y (kappa2JetEquiv (Sum.inr c))

lemma kappa2Assemble3_proj (Y : JetSpace 0 ![3, 3, 3]) :
    kappa2Assemble3 (kappa2ProjX3 Y) (kappa2ProjP3 Y) = Y := by
  ext idx; dsimp only [kappa2Assemble3, kappa2ProjX3, kappa2ProjP3]
  cases h : kappa2JetEquiv.symm idx <;> simp [kappa2JetEquiv.symm_apply_eq.mp h] <;> rfl

/-- Parameter index set `(p, q̃, ṽ)` for the Case ii) state-space map
`y_{[0, κ̃₂ - 1]} ↦ (F_{q̃}, F_{ṽ})`. -/
abbrev Kappa2FullParamIdx : Type := (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)

/-- Residual map `g(x, (p, q̃, ṽ)) = (F_{q̃}(Y) - q̃, F_{ṽ}(Y) - ṽ)` for Case ii) local state
inversion around equilibrium. -/
noncomputable def aerialManipulatorKappa2Residual (P : AerialManipulatorParams)
    (x : Fin 3 ⊕ Fin 3 → ℝ) (u : Kappa2FullParamIdx → ℝ) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim
    (fun i ↦ aerialManipulatorFqTilde3 P (kappa2Assemble3 x (u ∘ Sum.inl)) i -
      u (Sum.inr (Sum.inl i)))
    (fun i ↦ aerialManipulatorFvTilde P (kappa2Assemble3 x (u ∘ Sum.inl)) i -
      u (Sum.inr (Sum.inr i)))

/-- Equilibrium Case ii) state-jet coordinates `x_s = (ys 1, ys 2, 0, 0, 0, 0)`. -/
@[expose] def aerialManipulatorKappa2EqX (ys : Fin 3 → ℝ) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim ![ys 1, ys 2, 0] 0

/-- Equilibrium Case ii) parameter vector `(p_s, q̃_s, ṽ_s)`. -/
@[expose] noncomputable def aerialManipulatorKappa2EqU (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) : Kappa2FullParamIdx → ℝ :=
  Sum.elim (Sum.elim ![ys 0, 0, 0] 0) (Sum.elim ![ys 0, ys 1 + P.re, ys 2] 0)

lemma kappa2Assemble3_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    kappa2Assemble3 (aerialManipulatorKappa2EqX ys)
      ((aerialManipulatorKappa2EqU P ys) ∘ Sum.inl) = eqJet 0 ![3, 3, 3] ys := by
  ext ⟨j, ⟨α, h0, h3⟩⟩
  have hle : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by
    have h3' : (![3, 3, 3] : MultiIndex 3) j = 3 := le_three_of_mem'; omega
  fin_cases j <;> rcases hle with rfl | rfl | rfl | rfl <;> rfl

lemma aerialManipulatorKappa2Residual_eq_zero_at_eq (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    aerialManipulatorKappa2Residual P (aerialManipulatorKappa2EqX ys)
      (aerialManipulatorKappa2EqU P ys) = 0 := by
  ext r
  rcases r with i | i
  · change aerialManipulatorFqTilde3 P
        (kappa2Assemble3 (aerialManipulatorKappa2EqX ys)
          ((aerialManipulatorKappa2EqU P ys) ∘ Sum.inl)) i -
      ![ys 0, ys 1 + P.re, ys 2] i = 0
    rw [kappa2Assemble3_eqJet]
    change aerialManipulatorFqTilde P (eqJet 0 ![2, 2, 2] ys) i -
      ![ys 0, ys 1 + P.re, ys 2] i = 0
    rw [aerialManipulatorFqTilde_eqJet, sub_self]
  · change aerialManipulatorFvTilde P
        (kappa2Assemble3 (aerialManipulatorKappa2EqX ys)
          ((aerialManipulatorKappa2EqU P ys) ∘ Sum.inl)) i - 0 = 0
    rw [kappa2Assemble3_eqJet, aerialManipulatorFvTilde_eqJet, Pi.zero_apply, sub_zero]

private lemma contDiff_kappa2Assemble3 :
    ContDiff ℝ ∞ (fun xu : (Fin 3 ⊕ Fin 3 → ℝ) × (Kappa2FullParamIdx → ℝ) ↦
      kappa2Assemble3 xu.1 (xu.2 ∘ Sum.inl)) := by
  rw [contDiff_pi]; intro idx
  dsimp only [kappa2Assemble3]
  rcases kappa2JetEquiv.symm idx <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private lemma partialJacX_aerialManipulatorKappa2Residual (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    AdjointSensitivity.partialJacX (aerialManipulatorKappa2Residual P)
      (aerialManipulatorKappa2EqX ys) (aerialManipulatorKappa2EqU P ys) =
      aerialManipulatorKappa2StateJac P ys := by
  let u₀ := aerialManipulatorKappa2EqU P ys
  let x₀ := aerialManipulatorKappa2EqX ys
  let L : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] JetSpace 0 ![3, 3, 3] :=
    { toFun := fun v ↦ kappa2Assemble3 v 0
      map_add' := fun v w ↦ funext fun idx ↦ by
        simp only [kappa2Assemble3, Pi.add_apply]; rcases kappa2JetEquiv.symm idx <;> simp
      map_smul' := fun c v ↦ funext fun idx ↦ by
        simp only [kappa2Assemble3, Pi.smul_apply, RingHom.id_apply]
        rcases kappa2JetEquiv.symm idx <;> simp
      cont := by
        refine continuous_pi fun idx ↦ ?_
        dsimp only [kappa2Assemble3]
        rcases kappa2JetEquiv.symm idx <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop }
  have haff : ∀ v : Fin 3 ⊕ Fin 3 → ℝ,
      kappa2Assemble3 v (u₀ ∘ Sum.inl) = eqJet 0 ![3, 3, 3] ys + L (v - x₀) := by
    intro v; ext idx
    rw [← kappa2Assemble3_eqJet P ys]
    simp only [kappa2Assemble3, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply]
    rcases kappa2JetEquiv.symm idx <;> simp [x₀, u₀]
  have hL_single : ∀ c : Fin 3 ⊕ Fin 3,
      L (Pi.single c (1 : ℝ)) =
        Pi.single (jetIdx3Equiv
          (Sum.elim ![(0, 1), (0, 2), (2, 2)] ![(1, 1), (1, 2), (3, 2)] c)) (1 : ℝ) := by
    intro c; ext idx
    change Sum.elim (Pi.single c (1 : ℝ)) (0 : Fin 3 ⊕ Fin 3 → ℝ) (kappa2JetEquiv.symm idx) =
      (Pi.single (jetIdx3Equiv
        (Sum.elim ![(0, 1), (0, 2), (2, 2)] ![(1, 1), (1, 2), (3, 2)] c)) (1 : ℝ) :
        JetSpace 0 ![3, 3, 3]) idx
    rw [Pi.single_apply]
    rcases idx with ⟨j, ⟨α, h0, h3⟩⟩
    have hle : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by
      have h3' : (![3, 3, 3] : MultiIndex 3) j = 3 := le_three_of_mem'; omega
    rcases c with a | a <;> fin_cases a <;>
      simp only [Sum.elim_inl, Sum.elim_inr, jetIdx3Equiv_apply] <;>
      (fin_cases j <;> rcases hle with rfl | rfl | rfl | rfl <;> rfl)
  ext r c
  rw [AdjointSensitivity.partialJacX_apply, aerialManipulatorKappa2StateJac_apply,
    aerialManipulatorStateEqJac_apply]
  have hcomp : (fun v ↦ aerialManipulatorKappa2Residual P v u₀) =
      (fun Y ↦ Sum.elim
        (fun i ↦ aerialManipulatorFqTilde3 P Y i - u₀ (Sum.inr (Sum.inl i)))
        (fun i ↦ aerialManipulatorFvTilde P Y i - u₀ (Sum.inr (Sum.inr i)))) ∘
      (fun v ↦ eqJet 0 ![3, 3, 3] ys + L (v - x₀)) := by
    ext v; simp only [Function.comp_apply, ← haff v]; rfl
  have hx0 : eqJet 0 ![3, 3, 3] ys + L (x₀ - x₀) = eqJet 0 ![3, 3, 3] ys := by simp
  have hdiffY : DifferentiableAt ℝ (aerialManipulatorStateParam P) (eqJet 0 ![3, 3, 3] ys) := by
    rw [differentiableAt_pi]; intro s
    have hnhds := (isOpen_aerialManipulatorFlatDom3 P).mem_nhds
      (eqJet_mem_aerialManipulatorFlatDom3 P ys)
    rcases s with i | i
    · exact ((contDiffOn_pi.mp ((smooth_aerialManipulatorFqTilde P).comp
        (contDiff_jetRestrict le_rfl two_le_three_idx).contDiffOn fun _ h ↦ h)
        i).differentiableOn (by decide)).differentiableAt hnhds
    · exact ((contDiffOn_pi.mp (smooth_aerialManipulatorFvTilde P) i).differentiableOn
        (by decide)).differentiableAt hnhds
  have hfSub : HasFDerivAt
      (fun Y : JetSpace 0 ![3, 3, 3] ↦ Sum.elim
        (fun i ↦ aerialManipulatorFqTilde3 P Y i - u₀ (Sum.inr (Sum.inl i)))
        (fun i ↦ aerialManipulatorFvTilde P Y i - u₀ (Sum.inr (Sum.inr i))))
      (fderiv ℝ (aerialManipulatorStateParam P) (eqJet 0 ![3, 3, 3] ys))
      (eqJet 0 ![3, 3, 3] ys + L (x₀ - x₀)) := by
    rw [hx0]
    have heq : (fun Y : JetSpace 0 ![3, 3, 3] ↦ Sum.elim
        (fun i ↦ aerialManipulatorFqTilde3 P Y i - u₀ (Sum.inr (Sum.inl i)))
        (fun i ↦ aerialManipulatorFvTilde P Y i - u₀ (Sum.inr (Sum.inr i)))) =
        fun Y ↦ aerialManipulatorStateParam P Y -
          Sum.elim (fun i ↦ u₀ (Sum.inr (Sum.inl i))) (fun i ↦ u₀ (Sum.inr (Sum.inr i))) := by
      ext Y s; rcases s with i | i <;> rfl
    rw [heq]
    exact hdiffY.hasFDerivAt.sub_const _
  have hchain : HasFDerivAt (fun v ↦ aerialManipulatorKappa2Residual P v u₀)
      ((fderiv ℝ (aerialManipulatorStateParam P) (eqJet 0 ![3, 3, 3] ys)).comp L) x₀ := by
    rw [hcomp]
    have hlin : HasFDerivAt (fun v ↦ eqJet 0 ![3, 3, 3] ys + L (v - x₀)) L x₀ := by
      simpa using L.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀) |>.const_add
        (eqJet 0 ![3, 3, 3] ys)
    exact hfSub.comp x₀ hlin
  have hchain_r : HasFDerivAt (fun x' ↦ aerialManipulatorKappa2Residual P x' u₀ r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).comp
        ((fderiv ℝ (aerialManipulatorStateParam P) (eqJet 0 ![3, 3, 3] ys)).comp L)) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).hasFDerivAt.comp x₀ hchain
  have hdiffY_r : HasFDerivAt (fun z' ↦ aerialManipulatorStateParam P z' r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).comp
        (fderiv ℝ (aerialManipulatorStateParam P) (eqJet 0 ![3, 3, 3] ys)))
      (eqJet 0 ![3, 3, 3] ys) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).hasFDerivAt.comp _ hdiffY.hasFDerivAt
  rw [AdjointSensitivity.coordJacobian_apply, hdiffY_r.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ← hL_single c]
  change (fderiv ℝ (fun x' ↦ aerialManipulatorKappa2Residual P x' u₀ r) x₀) (Pi.single c 1) = _
  rw [hchain_r.fderiv]
  rfl

private lemma smooth_aerialManipulatorKappa2Residual (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (Function.uncurry (aerialManipulatorKappa2Residual P))
      {xu : (Fin 3 ⊕ Fin 3 → ℝ) × (Kappa2FullParamIdx → ℝ) |
        kappa2Assemble3 xu.1 (xu.2 ∘ Sum.inl) ∈ aerialManipulatorFlatDom3 P} := by
  rw [contDiffOn_pi]; intro r; rcases r with i | i
  · exact ((contDiffOn_pi.mp ((smooth_aerialManipulatorFqTilde P).comp
      ((contDiff_jetRestrict le_rfl two_le_three_idx).contDiffOn
        (s := aerialManipulatorFlatDom3 P)) fun _ h ↦ h) i).comp
      contDiff_kappa2Assemble3.contDiffOn fun _ hxu ↦ hxu).sub (by fun_prop)
  · exact ((contDiffOn_pi.mp (smooth_aerialManipulatorFvTilde P) i).comp
      contDiff_kappa2Assemble3.contDiffOn fun _ hxu ↦ hxu).sub (by fun_prop)

/-- Repaired Case ii) local state-space inverse chart (`C^∞` implicit state map `ψ_full`)
around any equilibrium `ys` with `Real.sin (ys 2) ≠ 0`, inverting `(F_{q̃}, F_{ṽ}) = (q̃, ṽ)` for
`x = (y^2, y^3, y^3_{[2]}, y^2_{[1]}, y^3_{[1]}, y^3_{[3]})`. -/
noncomputable def aerialManipulatorKappa2Chart (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    AdjointSensitivity.ImplicitStateChart (aerialManipulatorKappa2Residual P) ∞ :=
  AdjointSensitivity.ImplicitStateChart.ofRegularZero
    (Ω := {xu : (Fin 3 ⊕ Fin 3 → ℝ) × (Kappa2FullParamIdx → ℝ) |
      kappa2Assemble3 xu.1 (xu.2 ∘ Sum.inl) ∈ aerialManipulatorFlatDom3 P})
    ((isOpen_aerialManipulatorFlatDom3 P).preimage contDiff_kappa2Assemble3.continuous)
    (smooth_aerialManipulatorKappa2Residual P) (by decide)
    (by
      change kappa2Assemble3 _ _ ∈ aerialManipulatorFlatDom3 P
      rw [kappa2Assemble3_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom3 P ys)
    (aerialManipulatorKappa2Residual_eq_zero_at_eq P ys)
    (by rw [partialJacX_aerialManipulatorKappa2Residual, aerialManipulator_kappa2_state_regular_iff]
        exact hsin)

theorem mem_domain_aerialManipulatorKappa2Chart (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    aerialManipulatorKappa2EqU P ys ∈ (aerialManipulatorKappa2Chart P ys hsin).domain :=
  AdjointSensitivity.ImplicitStateChart.mem_domain_ofRegularZero _ _ _ _ _ _

theorem stateMap_aerialManipulatorKappa2Chart_self (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    (aerialManipulatorKappa2Chart P ys hsin).stateMap (aerialManipulatorKappa2EqU P ys) =
      aerialManipulatorKappa2EqX ys :=
  AdjointSensitivity.ImplicitStateChart.stateMap_ofRegularZero_self _ _ _ _ _ _

end CaseIIChart

/-! ### 2. Reduced Case ii) Quasi-Static Feedback -/

section ReducedFeedback

private lemma le_four_of_mem {j : Fin 3} : (![4, 4, 4] : MultiIndex 3) j = 4 := by
  fin_cases j <;> rfl

/-- Parameter index type `(Fin 4 ⊕ Fin 5 ⊕ Fin 3 ⊕ Unit)` for the reduced Case ii) feedback law,
indexing `(x_e, θ, v_{x_e}, ω_θ)` and
`(w̃^1_{[0,4]}, w̃^2_{[0,2]}, w̃^3)`. -/
abbrev Kappa2RedParamIdx : Type := Fin 4 ⊕ Fin 5 ⊕ Fin 3 ⊕ Unit

/-- Pack `(qRed, w1, w2, w3)` into a reduced parameter vector `Kappa2RedParamIdx → ℝ`. -/
@[expose] def kappa2RedPackU (qRed : Fin 4 → ℝ) (w1 : Fin 5 → ℝ) (w2 : Fin 3 → ℝ) (w3 : ℝ) :
    Kappa2RedParamIdx → ℝ
  | Sum.inl i => qRed i
  | Sum.inr (Sum.inl k) => w1 k
  | Sum.inr (Sum.inr (Sum.inl k)) => w2 k
  | Sum.inr (Sum.inr (Sum.inr ())) => w3

@[simp] lemma kappa2RedPackU_inl (qRed : Fin 4 → ℝ) (w1 : Fin 5 → ℝ) (w2 : Fin 3 → ℝ) (w3 : ℝ)
    (i : Fin 4) : kappa2RedPackU qRed w1 w2 w3 (Sum.inl i) = qRed i := rfl

@[simp] lemma kappa2RedPackU_inr_inl (qRed : Fin 4 → ℝ) (w1 : Fin 5 → ℝ) (w2 : Fin 3 → ℝ)
    (w3 : ℝ) (k : Fin 5) :
    kappa2RedPackU qRed w1 w2 w3 (Sum.inr (Sum.inl k)) = w1 k := rfl

@[simp] lemma kappa2RedPackU_inr_inr_inl (qRed : Fin 4 → ℝ) (w1 : Fin 5 → ℝ) (w2 : Fin 3 → ℝ)
    (w3 : ℝ) (k : Fin 3) :
    kappa2RedPackU qRed w1 w2 w3 (Sum.inr (Sum.inr (Sum.inl k))) = w2 k := rfl

@[simp] lemma kappa2RedPackU_inr_inr_inr (qRed : Fin 4 → ℝ) (w1 : Fin 5 → ℝ) (w2 : Fin 3 → ℝ)
    (w3 : ℝ) :
    kappa2RedPackU qRed w1 w2 w3 (Sum.inr (Sum.inr (Sum.inr ()))) = w3 := rfl

/-- Assemble an order-4 flat jet from `x = (y^3_0, y^3_1, y^3_2, y^3_3)` and reduced parameters `u`,
setting the decoupled coordinates `(y^2_0, y^2_1)` to `0`. -/
@[expose] def kappa2RedAssemble4 (x : Fin 4 → ℝ) (u : Kappa2RedParamIdx → ℝ) :
    JetSpace 0 ![4, 4, 4] :=
  fun idx ↦
    have h4 : idx.2.1 ≤ 4 := by
      have := idx.2.2.2; have := le_four_of_mem (j := idx.1); omega
    match idx.1 with
    | ⟨0, _⟩ => u (Sum.inr (Sum.inl ⟨idx.2.1, by omega⟩))
    | ⟨1, _⟩ =>
        if h2 : 2 ≤ idx.2.1 then
          u (Sum.inr (Sum.inr (Sum.inl ⟨idx.2.1 - 2, by omega⟩)))
        else 0
    | ⟨2, _⟩ =>
        if h3 : idx.2.1 ≤ 3 then
          x ⟨idx.2.1, by omega⟩
        else u (Sum.inr (Sum.inr (Sum.inr ())))

lemma kappa2RedAssemble4_def (x : Fin 4 → ℝ) (u : Kappa2RedParamIdx → ℝ) :
    kappa2RedAssemble4 x u = fun (idx : JetIdx 0 ![4, 4, 4]) ↦
      have h4 : idx.2.1 ≤ 4 := by
        have := idx.2.2.2; have := le_four_of_mem (j := idx.1); omega
      match idx.1 with
      | ⟨0, _⟩ => u (Sum.inr (Sum.inl ⟨idx.2.1, by omega⟩))
      | ⟨1, _⟩ =>
          if h2 : 2 ≤ idx.2.1 then
            u (Sum.inr (Sum.inr (Sum.inl ⟨idx.2.1 - 2, by omega⟩)))
          else 0
      | ⟨2, _⟩ =>
          if h3 : idx.2.1 ≤ 3 then
            x ⟨idx.2.1, by omega⟩
          else u (Sum.inr (Sum.inr (Sum.inr ()))) := rfl

@[simp] lemma kappa2RedAssemble4_zero (x : Fin 4 → ℝ) (u : Kappa2RedParamIdx → ℝ)
    (α : ℕ) (h0 : (0 : ℤ) ≤ α) (h4 : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) 0) :
    kappa2RedAssemble4 x u ⟨0, ⟨α, h0, h4⟩⟩ =
      u (Sum.inr (Sum.inl ⟨α, by change (α : ℤ) ≤ 4 at h4; omega⟩)) := rfl

@[simp] lemma kappa2RedAssemble4_one (x : Fin 4 → ℝ) (u : Kappa2RedParamIdx → ℝ)
    (α : ℕ) (h0 : (0 : ℤ) ≤ α) (h4 : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) 1) :
    kappa2RedAssemble4 x u ⟨1, ⟨α, h0, h4⟩⟩ =
      if h2 : 2 ≤ α then
        u (Sum.inr (Sum.inr (Sum.inl ⟨α - 2, by change (α : ℤ) ≤ 4 at h4; omega⟩)))
      else 0 := rfl

@[simp] lemma kappa2RedAssemble4_two (x : Fin 4 → ℝ) (u : Kappa2RedParamIdx → ℝ)
    (α : ℕ) (h0 : (0 : ℤ) ≤ α) (h4 : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) 2) :
    kappa2RedAssemble4 x u ⟨2, ⟨α, h0, h4⟩⟩ =
      if h3 : α ≤ 3 then x ⟨α, by omega⟩ else u (Sum.inr (Sum.inr (Sum.inr ()))) := rfl

/-- Extract `(y^3_0, y^3_1, y^3_2, y^3_3)` from an order-4 jet `Y`. -/
@[expose] def kappa2RedProjX (Y : JetSpace 0 ![4, 4, 4]) : Fin 4 → ℝ :=
  fun k ↦ Y ⟨2, ⟨k.1, Int.natCast_nonneg k.1, by have := k.2; simp⟩⟩

/-- Extract `((x_e, θ, v_{x_e}, ω_θ), w̃^1_{[0,4]}, w̃^2_{[0,2]}, w̃^3)` from an order-4 jet `Y`. -/
noncomputable def kappa2RedProjU (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![4, 4, 4]) : Kappa2RedParamIdx → ℝ :=
  let fq := aerialManipulatorFqTilde P (jetRestrict le_rfl idx42 Y)
  let fv := aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 Y)
  kappa2RedPackU ![fq 0, fq 2, fv 0, fv 2]
    (fun k ↦ Y ⟨0, ⟨k.1, Int.natCast_nonneg k.1, Int.ofNat_le.mpr (Nat.le_of_lt_succ k.2)⟩⟩)
    (fun k ↦ Y ⟨1, ⟨k.1 + 2, Int.natCast_nonneg (k.1 + 2),
      Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.le_of_lt_succ k.2) 2)⟩⟩)
    (Y ⟨2, ⟨4, by decide, by decide⟩⟩)

private lemma kappa2RedAssemble4_proj_agreeHigh4 (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![4, 4, 4]) :
    AgreeHigh4 (kappa2RedAssemble4 (kappa2RedProjX Y) (kappa2RedProjU P Y)) Y := by
  intro j α h0 h4 hj0 hj1
  have h4' : α ≤ 4 := by have := le_four_of_mem (j := j); omega
  fin_cases j
  · rfl
  · have h2 : 2 ≤ α := hj1 rfl
    dsimp only [kappa2RedAssemble4, kappa2RedProjU, kappa2RedPackU]
    rw [dite_eq_left h2]
    congr 1; refine Sigma.ext rfl (heq_of_eq (JetOrderRange.ext ?_)); dsimp; omega
  · by_cases h3 : α ≤ 3
    · change (if h : α ≤ 3 then Y ⟨2, ⟨α, by omega, Int.ofNat_le.mpr (by omega)⟩⟩ else _) =
        Y ⟨2, ⟨α, h0, h4⟩⟩
      rw [dite_eq_left h3]
    · have h4eq : α = 4 := by omega
      subst h4eq; rfl

/-- Equilibrium `4`-vector `x_s = (y^3_s, 0, 0, 0)` for the reduced Case ii) inversion. -/
@[expose] def aerialManipulatorKappa2RedEqX (ys : Fin 3 → ℝ) : Fin 4 → ℝ := ![ys 2, 0, 0, 0]

lemma aerialManipulatorKappa2RedEqX_def (ys : Fin 3 → ℝ) :
    aerialManipulatorKappa2RedEqX ys = ![ys 2, 0, 0, 0] := rfl

/-- Equilibrium `13`-parameter vector `((y^1_s, y^3_s, 0, 0), (y^1_s, 0, 0, 0, 0),
(0, 0, 0), 0)` for the reduced Case ii) inversion. -/
@[expose] def aerialManipulatorKappa2RedEqU (ys : Fin 3 → ℝ) : Kappa2RedParamIdx → ℝ :=
  kappa2RedPackU ![ys 0, ys 2, 0, 0] ![ys 0, 0, 0, 0, 0] ![0, 0, 0] 0

lemma aerialManipulatorKappa2RedEqU_def (ys : Fin 3 → ℝ) :
    aerialManipulatorKappa2RedEqU ys =
      kappa2RedPackU ![ys 0, ys 2, 0, 0] ![ys 0, 0, 0, 0, 0] ![0, 0, 0] 0 := rfl

lemma kappa2RedAssemble4_eqJet (ys : Fin 3 → ℝ) :
    kappa2RedAssemble4 (aerialManipulatorKappa2RedEqX ys) (aerialManipulatorKappa2RedEqU ys) =
      eqJet 0 ![4, 4, 4] ![ys 0, 0, ys 2] := by
  ext ⟨j, ⟨α, h0, h4⟩⟩
  have h4' : α ≤ 4 := by have := le_four_of_mem (j := j); omega
  have hle : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 ∨ α = 4 := by omega
  rw [eqJet_apply_idx]
  fin_cases j <;> rcases hle with rfl | rfl | rfl | rfl | rfl <;>
    simp [kappa2RedAssemble4, aerialManipulatorKappa2RedEqX, aerialManipulatorKappa2RedEqU,
      kappa2RedPackU]

/-- Reduced `4 × 4` Case ii) state-matching residual
`(F_{q̃}^1 - x_e, F_{q̃}^3 - θ, F_{ṽ}^1 - v_{x_e}, F_{ṽ}^3 - ω_θ)` solving for
`x = (y^3_0, y^3_1, y^3_2, y^3_3)` from
`u = ((x_e, θ, v_{x_e}, ω_θ), w̃^1_{[0,4]}, w̃^2_{[0,2]}, w̃^3)`. -/
noncomputable def aerialManipulatorKappa2RedResidual (P : AerialManipulatorParams)
    (x : Fin 4 → ℝ) (u : Kappa2RedParamIdx → ℝ) : Fin 4 → ℝ :=
  let Y := kappa2RedAssemble4 x u
  let fq := aerialManipulatorFqTilde P
    (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y)
  let fv := aerialManipulatorFvTilde P
    (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y)
  ![fq 0 - u (Sum.inl 0), fq 2 - u (Sum.inl 1), fv 0 - u (Sum.inl 2), fv 2 - u (Sum.inl 3)]

private def aerialManipulatorKappa2RedDom (P : AerialManipulatorParams) :
    Set ((Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ)) :=
  {p | kappa2RedAssemble4 p.1 p.2 ∈ aerialManipulatorFlatDom4 P}

private lemma contDiff_kappa2RedAssemble4 :
    ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦
      kappa2RedAssemble4 p.1 p.2) := by
  rw [contDiff_pi]; intro ⟨j, ⟨α, h0, h4⟩⟩
  fin_cases j <;> dsimp only [kappa2RedAssemble4]
  · fun_prop
  · by_cases h2 : 2 ≤ α <;> simp only [h2, ↓reduceDIte] <;> [fun_prop; exact contDiff_const]
  · by_cases h3 : α ≤ 3 <;> simp only [h3, ↓reduceDIte] <;> fun_prop

private lemma isOpen_aerialManipulatorKappa2RedDom (P : AerialManipulatorParams) :
    IsOpen (aerialManipulatorKappa2RedDom P) :=
  (isOpen_aerialManipulatorFlatDom4 P).preimage contDiff_kappa2RedAssemble4.continuous

private lemma mem_aerialManipulatorKappa2RedDom_eq (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    (aerialManipulatorKappa2RedEqX ys, aerialManipulatorKappa2RedEqU ys) ∈
      aerialManipulatorKappa2RedDom P := by
  change kappa2RedAssemble4 (aerialManipulatorKappa2RedEqX ys)
    (aerialManipulatorKappa2RedEqU ys) ∈ aerialManipulatorFlatDom4 P
  rw [kappa2RedAssemble4_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom4 P ![ys 0, 0, ys 2]

private lemma smooth_aerialManipulatorKappa2RedResidual (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (Function.uncurry (aerialManipulatorKappa2RedResidual P))
      (aerialManipulatorKappa2RedDom P) := by
  have hass := contDiff_kappa2RedAssemble4.contDiffOn (s := aerialManipulatorKappa2RedDom P)
  have hfq : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦
      aerialManipulatorFqTilde P (jetRestrict le_rfl idx42 (kappa2RedAssemble4 p.1 p.2)))
      (aerialManipulatorKappa2RedDom P) :=
    (smooth_aerialManipulatorFqTilde P).comp
      ((contDiff_jetRestrict le_rfl idx42).contDiffOn.comp hass fun _ hp ↦ Set.mem_univ _)
      fun _ hp ↦ hp
  have hfv : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦
      aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 (kappa2RedAssemble4 p.1 p.2)))
      (aerialManipulatorKappa2RedDom P) :=
    (smooth_aerialManipulatorFvTilde P).comp
      ((contDiff_jetRestrict le_rfl idx43).contDiffOn.comp hass fun _ hp ↦ Set.mem_univ _)
      fun _ hp ↦ hp
  rw [contDiffOn_pi]; intro i
  fin_cases i
  · exact (contDiffOn_pi.mp hfq 0).sub (by fun_prop)
  · exact (contDiffOn_pi.mp hfq 2).sub (by fun_prop)
  · exact (contDiffOn_pi.mp hfv 0).sub (by fun_prop)
  · exact (contDiffOn_pi.mp hfv 2).sub (by fun_prop)

private lemma aerialManipulatorKappa2RedResidual_eq_zero_at_eq (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    aerialManipulatorKappa2RedResidual P (aerialManipulatorKappa2RedEqX ys)
      (aerialManipulatorKappa2RedEqU ys) = 0 := by
  rw [aerialManipulatorKappa2RedResidual, kappa2RedAssemble4_eqJet, jetRestrict_eqJet,
    jetRestrict_eqJet, aerialManipulatorFqTilde_eqJet, aerialManipulatorFvTilde_eqJet]
  ext i; fin_cases i <;> simp [aerialManipulatorKappa2RedEqU, kappa2RedPackU]

private def kappa2RedLift (n : MultiIndex 3) (hn : n ≤ ![4, 4, 4]) :
    (Fin 4 → ℝ) →L[ℝ] JetSpace 0 n where
  toFun δ := jetRestrict le_rfl hn (kappa2RedAssemble4 δ 0)
  map_add' a b := by
    ext ⟨j, ⟨α, h0, h4⟩⟩
    have h4' : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) j := le_trans h4 (hn j)
    change kappa2RedAssemble4 (a + b) 0 ⟨j, ⟨α, h0, h4'⟩⟩ =
      kappa2RedAssemble4 a 0 ⟨j, ⟨α, h0, h4'⟩⟩ + kappa2RedAssemble4 b 0 ⟨j, ⟨α, h0, h4'⟩⟩
    fin_cases j
    · simp [kappa2RedAssemble4]
    · dsimp only [kappa2RedAssemble4, Pi.add_apply]; split_ifs <;> simp
    · dsimp only [kappa2RedAssemble4, Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    ext ⟨j, ⟨α, h0, h4⟩⟩
    have h4' : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) j := le_trans h4 (hn j)
    change kappa2RedAssemble4 (c • a) 0 ⟨j, ⟨α, h0, h4'⟩⟩ =
      c * kappa2RedAssemble4 a 0 ⟨j, ⟨α, h0, h4'⟩⟩
    fin_cases j
    · simp [kappa2RedAssemble4]
    · dsimp only [kappa2RedAssemble4, Pi.smul_apply]; split_ifs <;> simp
    · dsimp only [kappa2RedAssemble4, Pi.smul_apply]; split_ifs <;> simp
  cont := by
    refine continuous_pi fun ⟨j, ⟨α, h0, h4⟩⟩ ↦ ?_
    have h4' : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) j := le_trans h4 (hn j)
    change Continuous fun δ : Fin 4 → ℝ ↦ kappa2RedAssemble4 δ 0 ⟨j, ⟨α, h0, h4'⟩⟩
    fin_cases j
    · simp only [kappa2RedAssemble4]; exact continuous_const
    · dsimp only [kappa2RedAssemble4]; split_ifs <;> exact continuous_const
    · dsimp only [kappa2RedAssemble4]; split_ifs <;> [fun_prop; exact continuous_const]

private lemma partialJacX_aerialManipulatorKappa2RedResidual_eq (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    AdjointSensitivity.partialJacX (aerialManipulatorKappa2RedResidual P)
      (aerialManipulatorKappa2RedEqX ys) (aerialManipulatorKappa2RedEqU ys) =
    ![![0, 0, aerialManipulatorBeta P (ys 2), 0],
      ![1, 0, 0, 0],
      ![0, 0, 0, aerialManipulatorBeta P (ys 2)],
      ![0, 1, 0, 0]] := by
  let xEq := aerialManipulatorKappa2RedEqX ys
  let uEq := aerialManipulatorKappa2RedEqU ys
  let ys0 : Fin 3 → ℝ := ![ys 0, 0, ys 2]
  have haff : ∀ x : Fin 4 → ℝ,
      kappa2RedAssemble4 x uEq = eqJet 0 ![4, 4, 4] ys0 + kappa2RedAssemble4 (x - xEq) 0 := by
    intro x
    rw [← kappa2RedAssemble4_eqJet ys]
    ext ⟨j, ⟨α, h0, h4⟩⟩
    fin_cases j
    · simp [kappa2RedAssemble4, uEq]
    · dsimp only [kappa2RedAssemble4, Pi.add_apply]; split_ifs <;> simp [uEq]
    · dsimp only [kappa2RedAssemble4, Pi.add_apply]; split_ifs <;> simp [xEq, uEq]
  let L3 := kappa2RedLift ![3, 3, 3] idx43
  have hfq_diff : DifferentiableAt ℝ (aerialManipulatorFqTilde3 P) (eqJet 0 ![3, 3, 3] ys0) :=
    (((smooth_aerialManipulatorFqTilde P).comp
      (contDiff_jetRestrict le_rfl two_le_three_idx).contDiffOn fun _ h ↦ h).differentiableOn
      (by decide) _ (eqJet_mem_aerialManipulatorFlatDom3 P ys0)).differentiableAt
      ((isOpen_aerialManipulatorFlatDom3 P).mem_nhds (eqJet_mem_aerialManipulatorFlatDom3 P ys0))
  have hfv_diff : DifferentiableAt ℝ (aerialManipulatorFvTilde P) (eqJet 0 ![3, 3, 3] ys0) :=
    ((smooth_aerialManipulatorFvTilde P).differentiableOn (by decide) _
      (eqJet_mem_aerialManipulatorFlatDom3 P ys0)).differentiableAt
      ((isOpen_aerialManipulatorFlatDom3 P).mem_nhds (eqJet_mem_aerialManipulatorFlatDom3 P ys0))
  have h0 : eqJet 0 ![3, 3, 3] ys0 + L3 (xEq - xEq) = eqJet 0 ![3, 3, 3] ys0 := by simp
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ eqJet 0 ![3, 3, 3] ys0 + L3 (x - xEq)) L3 xEq := by
    simpa using L3.hasFDerivAt.comp xEq ((hasFDerivAt_id xEq).sub_const xEq) |>.const_add
      (eqJet 0 ![3, 3, 3] ys0)
  have hrow_fq : ∀ (k : Fin 3) (uIdx : Kappa2RedParamIdx) (c : Fin 4),
      AdjointSensitivity.coordGrad
        (fun x : Fin 4 → ℝ ↦
          aerialManipulatorFqTilde P (jetRestrict le_rfl idx42 (kappa2RedAssemble4 x uEq)) k -
            uEq uIdx) xEq c =
      ∑ idx : JetIdx 0 ![3, 3, 3],
        aerialManipulatorFqTildeEqJac P ys0 k (jetIdx3Equiv.symm idx) * L3 (Pi.single c 1) idx := by
    intro k uIdx c
    have hrow : (fun x : Fin 4 → ℝ ↦
        aerialManipulatorFqTilde P (jetRestrict le_rfl idx42 (kappa2RedAssemble4 x uEq)) k -
          uEq uIdx) =
        fun x ↦ aerialManipulatorFqTilde3 P (eqJet 0 ![3, 3, 3] ys0 + L3 (x - xEq)) k -
          uEq uIdx := funext fun x ↦ by
      have hres3 : jetRestrict le_rfl idx43 (kappa2RedAssemble4 x uEq) =
          eqJet 0 ![3, 3, 3] ys0 + L3 (x - xEq) := by rw [haff]; rfl
      change aerialManipulatorFqTilde3 P (jetRestrict le_rfl idx43 (kappa2RedAssemble4 x uEq)) k -
        uEq uIdx = _
      rw [hres3]
    have hd : HasFDerivAt (fun x : Fin 4 → ℝ ↦
        aerialManipulatorFqTilde P (jetRestrict le_rfl idx42 (kappa2RedAssemble4 x uEq)) k -
          uEq uIdx)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
          ((fderiv ℝ (aerialManipulatorFqTilde3 P) (eqJet 0 ![3, 3, 3] ys0)).comp L3)) xEq := by
      rw [hrow]
      have hfq0 : HasFDerivAt (aerialManipulatorFqTilde3 P)
          (fderiv ℝ (aerialManipulatorFqTilde3 P) (eqJet 0 ![3, 3, 3] ys0))
          (eqJet 0 ![3, 3, 3] ys0 + L3 (xEq - xEq)) := by rw [h0]; exact hfq_diff.hasFDerivAt
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt).comp
        _ (hfq0.comp xEq h1)).sub_const (uEq uIdx)
    rw [AdjointSensitivity.coordGrad_apply, hd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    conv_lhs => rw [pi_eq_sum_univ' (L3 (Pi.single c 1)), map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hk_proj : HasFDerivAt (fun z' ↦ aerialManipulatorFqTilde3 P z' k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
          (fderiv ℝ (aerialManipulatorFqTilde3 P) (eqJet 0 ![3, 3, 3] ys0)))
        (eqJet 0 ![3, 3, 3] ys0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt).comp
        _ hfq_diff.hasFDerivAt
    rw [mul_comm, aerialManipulatorFqTildeEqJac_apply, AdjointSensitivity.coordJacobian_apply,
      hk_proj.fderiv]
    simp only [jetIdx3Equiv.apply_symm_apply]; rfl
  have hrow_fv : ∀ (k : Fin 3) (uIdx : Kappa2RedParamIdx) (c : Fin 4),
      AdjointSensitivity.coordGrad
        (fun x : Fin 4 → ℝ ↦
          aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 (kappa2RedAssemble4 x uEq)) k -
            uEq uIdx) xEq c =
      ∑ idx : JetIdx 0 ![3, 3, 3],
        aerialManipulatorStateEqJac P ys0 (Sum.inr k) (jetIdx3Equiv.symm idx) *
          L3 (Pi.single c 1) idx := by
    intro k uIdx c
    have hrow : (fun x : Fin 4 → ℝ ↦
        aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 (kappa2RedAssemble4 x uEq)) k -
          uEq uIdx) =
        fun x ↦ aerialManipulatorFvTilde P (eqJet 0 ![3, 3, 3] ys0 + L3 (x - xEq)) k -
          uEq uIdx := funext fun x ↦ by
      have hres3 : jetRestrict le_rfl idx43 (kappa2RedAssemble4 x uEq) =
          eqJet 0 ![3, 3, 3] ys0 + L3 (x - xEq) := by rw [haff]; rfl
      rw [hres3]
    have hd : HasFDerivAt (fun x : Fin 4 → ℝ ↦
        aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 (kappa2RedAssemble4 x uEq)) k -
          uEq uIdx)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
          ((fderiv ℝ (aerialManipulatorFvTilde P) (eqJet 0 ![3, 3, 3] ys0)).comp L3)) xEq := by
      rw [hrow]
      have hfv0 : HasFDerivAt (aerialManipulatorFvTilde P)
          (fderiv ℝ (aerialManipulatorFvTilde P) (eqJet 0 ![3, 3, 3] ys0))
          (eqJet 0 ![3, 3, 3] ys0 + L3 (xEq - xEq)) := by rw [h0]; exact hfv_diff.hasFDerivAt
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt).comp
        _ (hfv0.comp xEq h1)).sub_const (uEq uIdx)
    rw [AdjointSensitivity.coordGrad_apply, hd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    conv_lhs => rw [pi_eq_sum_univ' (L3 (Pi.single c 1)), map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hk_proj : HasFDerivAt (fun z' ↦ aerialManipulatorFvTilde P z' k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
          (fderiv ℝ (aerialManipulatorFvTilde P) (eqJet 0 ![3, 3, 3] ys0)))
        (eqJet 0 ![3, 3, 3] ys0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt).comp
        _ hfv_diff.hasFDerivAt
    rw [mul_comm, aerialManipulatorStateEqJac_apply, AdjointSensitivity.coordJacobian_apply]
    simp_rw [aerialManipulatorStateParam_apply_inr]
    rw [hk_proj.fderiv]
    simp only [jetIdx3Equiv.apply_symm_apply]; rfl
  have hL3_eval : ∀ (c : Fin 4) (x : JetIdx 0 ![3, 3, 3]),
      L3 (Pi.single c (1 : ℝ)) x =
        if x.1 = 2 then (Pi.single c (1 : ℝ) : Fin 4 → ℝ) ⟨x.2.1, by
          have := x.2.2.2; have := le_three_of_mem' (j := x.1); omega⟩ else 0 := by
    intro c ⟨j, ⟨α, h0, h3⟩⟩
    have h3' : α ≤ 3 := by have := le_three_of_mem' (j := j); omega
    change jetRestrict le_rfl idx43 (kappa2RedAssemble4 (Pi.single c (1 : ℝ)) 0)
      ⟨j, ⟨α, h0, h3⟩⟩ = _
    rw [jetRestrict_apply (hαA := h0) (hαB := h3)]
    fin_cases j <;> simp [kappa2RedAssemble4, show α ≤ 3 from h3']
  ext r c
  rw [AdjointSensitivity.partialJacX_apply]
  fin_cases r
  · have h := hrow_fq 0 (Sum.inl 0) c
    simp_rw [aerialManipulatorFqTildeEqJac_eq_case4, hL3_eval] at h
    refine h.trans ?_
    let idx₀ : JetIdx 0 ![3, 3, 3] := ⟨2, ⟨2, by decide, by decide⟩⟩
    rw [Finset.sum_eq_single idx₀]
    · simp only [idx₀, jetIdx3Equiv_symm_apply, aerialManipulatorFqTildeCase4Matrix_apply,
        ys0, ↓reduceIte, Fin.isValue]
      fin_cases c <;> simp
    · rintro ⟨j, ⟨α, h0, h3⟩⟩ _ hne
      have h3' : α ≤ 3 := by have := le_three_of_mem' (j := j); omega
      fin_cases j
      · simp
      · simp
      · have hα : α ≠ 2 := fun heq ↦ hne (by subst heq; rfl)
        rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3) with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hα | simp [aerialManipulatorFqTildeCase4Matrix_apply]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · have h := hrow_fq 2 (Sum.inl 1) c
    simp_rw [aerialManipulatorFqTildeEqJac_eq_case4, hL3_eval] at h
    refine h.trans ?_
    let idx₀ : JetIdx 0 ![3, 3, 3] := ⟨2, ⟨0, by decide, by decide⟩⟩
    rw [Finset.sum_eq_single idx₀]
    · simp only [idx₀, jetIdx3Equiv_symm_apply, aerialManipulatorFqTildeCase4Matrix_apply,
        ys0, ↓reduceIte, Fin.isValue]
      fin_cases c <;> simp
    · rintro ⟨j, ⟨α, h0, h3⟩⟩ _ hne
      have h3' : α ≤ 3 := by have := le_three_of_mem' (j := j); omega
      fin_cases j
      · simp
      · simp
      · have hα : α ≠ 0 := fun heq ↦ hne (by subst heq; rfl)
        rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3) with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hα | simp [aerialManipulatorFqTildeCase4Matrix_apply]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · have h := hrow_fv 0 (Sum.inl 2) c
    simp_rw [aerialManipulatorStateEqJac_eq_case4, hL3_eval] at h
    refine h.trans ?_
    let idx₀ : JetIdx 0 ![3, 3, 3] := ⟨2, ⟨3, by decide, by decide⟩⟩
    rw [Finset.sum_eq_single idx₀]
    · simp only [idx₀, jetIdx3Equiv_symm_apply, aerialManipulatorStateCase4Matrix_apply_inr,
        ys0, ↓reduceIte, Fin.isValue]
      fin_cases c <;> simp
    · rintro ⟨j, ⟨α, h0, h3⟩⟩ _ hne
      have h3' : α ≤ 3 := by have := le_three_of_mem' (j := j); omega
      fin_cases j
      · simp
      · simp
      · have hα : α ≠ 3 := fun heq ↦ hne (by subst heq; rfl)
        rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3) with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hα | simp [aerialManipulatorStateCase4Matrix_apply_inr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · have h := hrow_fv 2 (Sum.inl 3) c
    simp_rw [aerialManipulatorStateEqJac_eq_case4, hL3_eval] at h
    refine h.trans ?_
    let idx₀ : JetIdx 0 ![3, 3, 3] := ⟨2, ⟨1, by decide, by decide⟩⟩
    rw [Finset.sum_eq_single idx₀]
    · simp only [idx₀, jetIdx3Equiv_symm_apply, aerialManipulatorStateCase4Matrix_apply_inr,
        ys0, ↓reduceIte, Fin.isValue]
      fin_cases c <;> simp
    · rintro ⟨j, ⟨α, h0, h3⟩⟩ _ hne
      have h3' : α ≤ 3 := by have := le_three_of_mem' (j := j); omega
      fin_cases j
      · simp
      · simp
      · have hα : α ≠ 1 := fun heq ↦ hne (by subst heq; rfl)
        rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3) with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hα | simp [aerialManipulatorStateCase4Matrix_apply_inr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma isUnit_partialJacX_aerialManipulatorKappa2RedResidual
    (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    IsUnit (AdjointSensitivity.partialJacX (aerialManipulatorKappa2RedResidual P)
      (aerialManipulatorKappa2RedEqX ys) (aerialManipulatorKappa2RedEqU ys)) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, 0, aerialManipulatorBeta P (ys 2), 0], ![1, 0, 0, 0],
      ![0, 0, 0, aerialManipulatorBeta P (ys 2)], ![0, 1, 0, 0]]
  have hmat : AdjointSensitivity.partialJacX (aerialManipulatorKappa2RedResidual P)
      (aerialManipulatorKappa2RedEqX ys) (aerialManipulatorKappa2RedEqU ys) = M :=
    partialJacX_aerialManipulatorKappa2RedResidual_eq P ys
  suffices IsUnit M by rwa [hmat]
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : M.det = -(aerialManipulatorBeta P (ys 2)) ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp [M, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]; ring
  rw [hdet]
  exact (neg_ne_zero.mpr (pow_ne_zero 2 (by
    rw [ne_eq, aerialManipulatorBeta_eq_zero_iff]; exact hsin))).isUnit

private theorem kappa2RedExists (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (hsin : Real.sin (ys 2) ≠ 0) :
    ∃ (W : Set (Kappa2RedParamIdx → ℝ)) (V : Set ((Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ)))
      (xMap : (Kappa2RedParamIdx → ℝ) → (Fin 4 → ℝ)),
      IsOpen W ∧ IsOpen V ∧
      (aerialManipulatorKappa2RedEqX ys, aerialManipulatorKappa2RedEqU ys) ∈ V ∧
      V ⊆ aerialManipulatorKappa2RedDom P ∧ aerialManipulatorKappa2RedEqU ys ∈ W ∧
      xMap (aerialManipulatorKappa2RedEqU ys) = aerialManipulatorKappa2RedEqX ys ∧
      ContDiffOn ℝ ∞ xMap W ∧
      (∀ u ∈ W, (xMap u, u) ∈ V ∧ aerialManipulatorKappa2RedResidual P (xMap u) u = 0 ∧
        IsUnit (AdjointSensitivity.partialJacX (aerialManipulatorKappa2RedResidual P)
          (xMap u) u)) ∧
      ∀ (x : Fin 4 → ℝ) (u : Kappa2RedParamIdx → ℝ),
        (x, u) ∈ V → (aerialManipulatorKappa2RedResidual P x u = 0 ↔ u ∈ W ∧ x = xMap u) :=
  AdjointSensitivity.exists_implicitStateMap (isOpen_aerialManipulatorKappa2RedDom P)
    (smooth_aerialManipulatorKappa2RedResidual P) (by decide)
    (mem_aerialManipulatorKappa2RedDom_eq P ys)
    (aerialManipulatorKappa2RedResidual_eq_zero_at_eq P ys)
    (isUnit_partialJacX_aerialManipulatorKappa2RedResidual P ys hsin)

private noncomputable def kappa2RedOpenParam (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (hsin : Real.sin (ys 2) ≠ 0) : Set (Kappa2RedParamIdx → ℝ) :=
  Classical.choose (kappa2RedExists P ys hsin)

private noncomputable def kappa2RedOpenJoint (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (hsin : Real.sin (ys 2) ≠ 0) : Set ((Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ)) :=
  Classical.choose (Classical.choose_spec (kappa2RedExists P ys hsin))

/-- Implicit state map `u ↦ (y^3_0, y^3_1, y^3_2, y^3_3)` of the reduced Case ii) chart. -/
noncomputable def kappa2RedStateMap (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (hsin : Real.sin (ys 2) ≠ 0) : (Kappa2RedParamIdx → ℝ) → (Fin 4 → ℝ) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (kappa2RedExists P ys hsin)))

private theorem kappa2RedSpec (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (hsin : Real.sin (ys 2) ≠ 0) :
    IsOpen (kappa2RedOpenParam P ys hsin) ∧ IsOpen (kappa2RedOpenJoint P ys hsin) ∧
      (aerialManipulatorKappa2RedEqX ys, aerialManipulatorKappa2RedEqU ys) ∈
        kappa2RedOpenJoint P ys hsin ∧
      kappa2RedOpenJoint P ys hsin ⊆ aerialManipulatorKappa2RedDom P ∧
      aerialManipulatorKappa2RedEqU ys ∈ kappa2RedOpenParam P ys hsin ∧
      kappa2RedStateMap P ys hsin (aerialManipulatorKappa2RedEqU ys) =
        aerialManipulatorKappa2RedEqX ys ∧
      ContDiffOn ℝ ∞ (kappa2RedStateMap P ys hsin) (kappa2RedOpenParam P ys hsin) ∧
      (∀ u ∈ kappa2RedOpenParam P ys hsin,
        (kappa2RedStateMap P ys hsin u, u) ∈ kappa2RedOpenJoint P ys hsin ∧
        aerialManipulatorKappa2RedResidual P (kappa2RedStateMap P ys hsin u) u = 0 ∧
        IsUnit (AdjointSensitivity.partialJacX (aerialManipulatorKappa2RedResidual P)
          (kappa2RedStateMap P ys hsin u) u)) ∧
      ∀ (x : Fin 4 → ℝ) (u : Kappa2RedParamIdx → ℝ),
        (x, u) ∈ kappa2RedOpenJoint P ys hsin →
          (aerialManipulatorKappa2RedResidual P x u = 0 ↔
            u ∈ kappa2RedOpenParam P ys hsin ∧ x = kappa2RedStateMap P ys hsin u) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (kappa2RedExists P ys hsin)))

/-- Reduced `4 × 4` Case ii) local state-space Inverse Function Theorem chart solving for
`(y^3_0, y^3_1, y^3_2, y^3_3)` solely in terms of `(x_e, θ, v_{x_e}, ω_θ)` and
`(w̃^1_{[0,4]}, w̃^2_{[0,2]}, w̃^3)` around an equilibrium with `Real.sin (y_s 2) ≠ 0`. -/
noncomputable def aerialManipulatorKappa2RedChart (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    AdjointSensitivity.ImplicitStateChart (aerialManipulatorKappa2RedResidual P) ∞ where
  domain := kappa2RedOpenParam P ys hsin
  stateMap := kappa2RedStateMap P ys hsin
  isOpen_domain := (kappa2RedSpec P ys hsin).1
  contDiffOn_stateMap := (kappa2RedSpec P ys hsin).2.2.2.2.2.2.1
  eq_zero := fun u hu ↦ ((kappa2RedSpec P ys hsin).2.2.2.2.2.2.2.1 u hu).2.1
  isUnit_jacX := fun u hu ↦ ((kappa2RedSpec P ys hsin).2.2.2.2.2.2.2.1 u hu).2.2

theorem mem_domain_aerialManipulatorKappa2RedChart (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    aerialManipulatorKappa2RedEqU ys ∈ (aerialManipulatorKappa2RedChart P ys hsin).domain :=
  (kappa2RedSpec P ys hsin).2.2.2.2.1

theorem stateMap_aerialManipulatorKappa2RedChart_self (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    (aerialManipulatorKappa2RedChart P ys hsin).stateMap (aerialManipulatorKappa2RedEqU ys) =
      aerialManipulatorKappa2RedEqX ys :=
  (kappa2RedSpec P ys hsin).2.2.2.2.2.1

theorem kappa2RedAssemble4_stateMap_mem_flatDom4 (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) {u : Kappa2RedParamIdx → ℝ}
    (hu : u ∈ (aerialManipulatorKappa2RedChart P ys hsin).domain) :
    kappa2RedAssemble4 ((aerialManipulatorKappa2RedChart P ys hsin).stateMap u) u ∈
      aerialManipulatorFlatDom4 P :=
  (kappa2RedSpec P ys hsin).2.2.2.1 ((kappa2RedSpec P ys hsin).2.2.2.2.2.2.2.1 u hu).1

/-- Open neighborhood of `eqJet 0 ![4, 4, 4] ys` in `JetSpace 0 ![4, 4, 4]` on which the reduced
Case ii) quasi-static feedback law `aerialManipulatorKappa2Feedback` equals `F_{ũ}`. -/
def aerialManipulatorKappa2RedNeighborhood (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) : Set (JetSpace 0 ![4, 4, 4]) :=
  {Y | Y ∈ aerialManipulatorFlatDom4 P ∧
    (kappa2RedProjX Y, kappa2RedProjU P Y) ∈ kappa2RedOpenJoint P ys hsin}

theorem isOpen_aerialManipulatorKappa2RedNeighborhood (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    IsOpen (aerialManipulatorKappa2RedNeighborhood P ys hsin) := by
  have hprojX : Continuous kappa2RedProjX := continuous_pi fun _ ↦ continuous_apply _
  have hprojU : ContinuousOn (kappa2RedProjU P) (aerialManipulatorFlatDom4 P) := by
    rw [continuousOn_pi]; intro idx
    have hfq := ((smooth_aerialManipulatorFqTilde P).continuousOn).comp
      ((contDiff_jetRestrict le_rfl idx42).continuous.continuousOn
        (s := aerialManipulatorFlatDom4 P)) fun _ hY ↦ hY
    have hfv := ((smooth_aerialManipulatorFvTilde P).continuousOn).comp
      ((contDiff_jetRestrict le_rfl idx43).continuous.continuousOn
        (s := aerialManipulatorFlatDom4 P)) fun _ hY ↦ hY
    rcases idx with i | _ | _ | _
    · fin_cases i <;> [exact continuousOn_pi.mp hfq 0; exact continuousOn_pi.mp hfq 2;
        exact continuousOn_pi.mp hfv 0; exact continuousOn_pi.mp hfv 2]
    all_goals exact (continuous_apply _).continuousOn
  exact (hprojX.continuousOn.prodMk hprojU).isOpen_inter_preimage
    (isOpen_aerialManipulatorFlatDom4 P) (kappa2RedSpec P ys hsin).2.1

theorem eqJet_mem_aerialManipulatorKappa2RedNeighborhood (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    eqJet 0 ![4, 4, 4] ys ∈ aerialManipulatorKappa2RedNeighborhood P ys hsin := by
  refine And.intro (eqJet_mem_aerialManipulatorFlatDom4 P ys) ?_
  have hX : kappa2RedProjX (eqJet 0 ![4, 4, 4] ys) = aerialManipulatorKappa2RedEqX ys := by
    ext k; fin_cases k <;> rfl
  have hU : kappa2RedProjU P (eqJet 0 ![4, 4, 4] ys) = aerialManipulatorKappa2RedEqU ys := by
    ext idx; dsimp only [kappa2RedProjU]
    rw [jetRestrict_eqJet, jetRestrict_eqJet, aerialManipulatorFqTilde_eqJet,
      aerialManipulatorFvTilde_eqJet]
    rcases idx with i | k | k | u
    · fin_cases i <;> rfl
    · fin_cases k <;> rfl
    · dsimp only [kappa2RedPackU, aerialManipulatorKappa2RedEqU]
      rw [eqJet_apply_idx]; fin_cases k <;> simp
    · rfl
  rw [hX, hU]; exact (kappa2RedSpec P ys hsin).2.2.1

/-- Reduced Case ii) linearizing quasi-static feedback law
`ũ = α̃(x_e, θ, v_{x_e}, ω_θ, w̃^1_{[0,4]}, w̃^2_{[0,2]}, w̃^3)`
for `κ̃₂ = (0, 2, 4)`, depending solely on the four reduced generalized state coordinates
`(x_e, θ, v_{x_e}, ω_θ)` and the new flat inputs `(w̃^1_{[0,4]}, w̃^2_{[0,2]}, w̃^3)`. -/
noncomputable def aerialManipulatorKappa2Feedback (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0)
    (qRed : Fin 4 → ℝ) (w1 : Fin 5 → ℝ) (w2 : Fin 3 → ℝ) (w3 : ℝ) : Fin 3 → ℝ :=
  let u := kappa2RedPackU qRed w1 w2 w3
  let x := (aerialManipulatorKappa2RedChart P ys hsin).stateMap u
  aerialManipulatorFuTilde P (kappa2RedAssemble4 x u)

lemma aerialManipulatorKappa2Feedback_def (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0)
    (qRed : Fin 4 → ℝ) (w1 : Fin 5 → ℝ) (w2 : Fin 3 → ℝ) (w3 : ℝ) :
    aerialManipulatorKappa2Feedback P ys hsin qRed w1 w2 w3 =
      let u := kappa2RedPackU qRed w1 w2 w3
      let x := (aerialManipulatorKappa2RedChart P ys hsin).stateMap u
      aerialManipulatorFuTilde P (kappa2RedAssemble4 x u) := by
  rw [aerialManipulatorKappa2Feedback]

/-- On the open neighborhood `aerialManipulatorKappa2RedNeighborhood P ys hsin` around the
equilibrium jet `eqJet 0 ![4, 4, 4] ys` (with `Real.sin (ys 2) ≠ 0`), the generalized input
flat parameterization `aerialManipulatorFuTilde P Y` is identically reproduced by the reduced
quasi-static feedback law `aerialManipulatorKappa2Feedback`. -/
theorem aerialManipulatorKappa2Feedback_eq_FuTilde_of_jet (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0)
    {Y : JetSpace 0 ![4, 4, 4]}
    (hY : Y ∈ aerialManipulatorKappa2RedNeighborhood P ys hsin) :
    let qTilde := aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_four_idx Y)
    let vTilde := aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_four_idx Y)
    aerialManipulatorKappa2Feedback P ys hsin
      ![qTilde 0, qTilde 2, vTilde 0, vTilde 2]
      (fun k ↦ Y ⟨0, ⟨k.1, Int.natCast_nonneg k.1, Int.ofNat_le.mpr (Nat.le_of_lt_succ k.2)⟩⟩)
      (fun k ↦ Y ⟨1, ⟨k.1 + 2, Int.natCast_nonneg (k.1 + 2),
        Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.le_of_lt_succ k.2) 2)⟩⟩)
      (Y ⟨2, ⟨4, by decide, by decide⟩⟩) =
    aerialManipulatorFuTilde P Y := by
  dsimp only
  let x := kappa2RedProjX Y
  let u := kappa2RedProjU P Y
  have hagree : AgreeHigh4 (kappa2RedAssemble4 x u) Y := kappa2RedAssemble4_proj_agreeHigh4 P Y
  have hY_eq : Y = kappa2RedAssemble4 x u + low4Shift (kappa2RedAssemble4 x u) Y := by
    ext idx; simp [low4Shift_apply]
  have hphi_eq : aerialManipulatorPhi P (jetRestrict le_rfl idx42 Y) =
      aerialManipulatorPhi P (jetRestrict le_rfl idx42 (kappa2RedAssemble4 x u)) := by
    rw [hY_eq]; exact phi_add_low4Shift P hagree (kappa2RedAssemble4 x u)
  have hfq0 : aerialManipulatorFqTilde P (jetRestrict le_rfl idx42 Y) 0 =
      aerialManipulatorFqTilde P (jetRestrict le_rfl idx42 (kappa2RedAssemble4 x u)) 0 := by
    simp only [aerialManipulatorFqTilde_zero, hphi_eq]; rfl
  have hfq2 : aerialManipulatorFqTilde P (jetRestrict le_rfl idx42 Y) 2 =
      aerialManipulatorFqTilde P (jetRestrict le_rfl idx42 (kappa2RedAssemble4 x u)) 2 := rfl
  have hdom3 : jetRestrict le_rfl idx43 (kappa2RedAssemble4 x u) ∈ aerialManipulatorFlatDom3 P :=
    (kappa2RedSpec P ys hsin).2.2.2.1 hY.2
  have hfv_eq : aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 Y) =
      aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 (kappa2RedAssemble4 x u)) +
        ![low4Shift (kappa2RedAssemble4 x u) Y ⟨0, ⟨1, by decide, by decide⟩⟩,
          low4Shift (kappa2RedAssemble4 x u) Y ⟨1, ⟨1, by decide, by decide⟩⟩, 0] := by
    have h := fvTilde_add_low4Shift P hagree hdom3
    change aerialManipulatorFvTilde P
        (jetRestrict le_rfl idx43 (kappa2RedAssemble4 x u + low4Shift (kappa2RedAssemble4 x u) Y)) =
      _ at h
    rwa [← hY_eq] at h
  have hfv0 : aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 Y) 0 =
      aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 (kappa2RedAssemble4 x u)) 0 := by
    rw [hfv_eq]
    have h01 : low4Shift (kappa2RedAssemble4 x u) Y ⟨0, ⟨1, by decide, by decide⟩⟩ = 0 :=
      sub_eq_zero.mpr rfl
    rw [h01]; simp
  have hfv2 : aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 Y) 2 =
      aerialManipulatorFvTilde P (jetRestrict le_rfl idx43 (kappa2RedAssemble4 x u)) 2 := by
    rw [hfv_eq]; simp
  have hres_zero : aerialManipulatorKappa2RedResidual P x u = 0 := by
    rw [aerialManipulatorKappa2RedResidual]; ext i; fin_cases i <;>
      first | exact sub_eq_zero.mpr hfq0.symm | exact sub_eq_zero.mpr hfq2.symm
            | exact sub_eq_zero.mpr hfv0.symm | exact sub_eq_zero.mpr hfv2.symm
  have hx_eq : x = (aerialManipulatorKappa2RedChart P ys hsin).stateMap u :=
    (((kappa2RedSpec P ys hsin).2.2.2.2.2.2.2.2 x u hY.2).mp hres_zero).2
  change aerialManipulatorFuTilde P
    (kappa2RedAssemble4 ((aerialManipulatorKappa2RedChart P ys hsin).stateMap u) u) = _
  rw [← hx_eq]
  exact aerialManipulatorFuTilde_indep P ((kappa2RedSpec P ys hsin).2.2.2.1 hY.2) hagree

/-- At any equilibrium jet `eqJet 0 ![4, 4, 4] ys` with `Real.sin (ys 2) ≠ 0`, evaluating
`aerialManipulatorKappa2Feedback` recovers the equilibrium input `aerialManipulatorFuTilde P
(eqJet 0 ![4, 4, 4] ys)`. -/
theorem aerialManipulatorKappa2Feedback_self (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    aerialManipulatorKappa2Feedback P ys hsin
      ![ys 0, ys 2, 0, 0] ![ys 0, 0, 0, 0, 0] ![0, 0, 0] 0 =
      aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys) := by
  have heq := aerialManipulatorKappa2Feedback_eq_FuTilde_of_jet P ys hsin
    (eqJet_mem_aerialManipulatorKappa2RedNeighborhood P ys hsin)
  rw [jetRestrict_eqJet, jetRestrict_eqJet, aerialManipulatorFqTilde_eqJet,
    aerialManipulatorFvTilde_eqJet] at heq
  simp only [eqJet_apply_idx] at heq
  convert heq using 2 <;> [ext k; ext k; ext k; skip] <;>
    first | (fin_cases k <;> simp) | rfl

end ReducedFeedback

end Papers.arxiv_2402_05023
