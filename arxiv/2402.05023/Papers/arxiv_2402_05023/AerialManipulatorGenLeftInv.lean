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

public import Papers.arxiv_2402_05023.AerialManipulatorGenLieDerivs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local Left-Inverse Prolongation for the Generalized Planar Aerial Manipulator

This module proves local left-inverse recovery of the generalized state and input of
`aerialManipulatorGenDynamics P` up to order `4` around any equilibrium `ys`
(`aerialManipulatorGenFlat_left_inv_order2`, `aerialManipulatorGenFlat_left_inv_order3`,
`aerialManipulatorGenFlat_left_inv_order4`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.aerialManipulatorGenFlat_left_inv_order2`
* `Papers.arxiv_2402_05023.aerialManipulatorGenFlat_left_inv_order3`
* `Papers.arxiv_2402_05023.aerialManipulatorGenFlat_left_inv_order4`

## Source correspondence

Corresponds to `main.tex`, Section 5.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section LocalLeftInverse

private lemma h42' : (![2, 2, 2] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h43' : (![3, 3, 3] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h432' : ![2, 2, 2] + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h442' : ![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma h443' : ![3, 3, 3] + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

/-- Local left-inverse recovery up to order `2` around any equilibrium `ys`: `Y₂ ∈ flatDom2`,
`0 < F₁ + F₂`, `aerialManipulatorPhi Y₂ = φ`, and `aerialManipulatorFqTilde Y₂ = (x_e, z_e, θ)`. -/
theorem aerialManipulatorGenFlat_left_inv_order2 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    let sys := aerialManipulatorGenDynamics P
    let hl₀ := aerialManipulatorGenDynamics_B_le_two P
    let x₀ : Fin 6 → ℝ := ![ys 0, ys 1 + P.re, ys 2, 0, 0, 0]
    let uSeq₀ := eqSeq (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys))
    ∀ᶠ p in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ)) uSeq₀),
      let Y₂ := sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2
      Y₂ ∈ aerialManipulatorFlatDom2 P ∧
      0 < p.2 ⟨1, ⟨0, by decide, by decide⟩⟩ + p.2 ⟨2, ⟨0, by decide, by decide⟩⟩ ∧
      aerialManipulatorPhi P Y₂ = p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ ∧
      aerialManipulatorFqTilde P Y₂ = ![p.1 0, p.1 1, p.1 2] := by
  intro sys hl₀ x₀ uSeq₀
  let u₀ := aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys)
  have hu₀0 : u₀ 0 = Real.pi / 2 - ys 2 := by
    dsimp only [u₀]; rw [aerialManipulatorFuTilde_eqJet]; rfl
  have hu₀12 : u₀ 1 + u₀ 2 = P.totalMass * P.grav := by
    dsimp only [u₀]; rw [aerialManipulatorFuTilde_eqJet]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    ring
  have hcont_ang : Continuous (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (4 : ℤ)) ↦
      p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2) :=
    ((continuous_apply _).comp continuous_snd).add ((continuous_apply _).comp continuous_fst)
  have hcont_f : Continuous (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (4 : ℤ)) ↦
      p.2 ⟨1, ⟨0, by decide, by decide⟩⟩ + p.2 ⟨2, ⟨0, by decide, by decide⟩⟩) :=
    ((continuous_apply _).comp continuous_snd).add ((continuous_apply _).comp continuous_snd)
  have h0_ang : jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ)) uSeq₀ ⟨0, ⟨0, by decide, by decide⟩⟩ +
      x₀ 2 ∈ Ioo (0 : ℝ) Real.pi := by
    have h1 : jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ)) uSeq₀ ⟨0, ⟨0, by decide, by decide⟩⟩ =
        Real.pi / 2 - ys 2 := hu₀0
    have h2 : x₀ 2 = ys 2 := rfl
    rw [h1, h2, show Real.pi / 2 - ys 2 + ys 2 = Real.pi / 2 by ring]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h0_f : 0 < jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ)) uSeq₀ ⟨1, ⟨0, by decide, by decide⟩⟩ +
      jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ)) uSeq₀ ⟨2, ⟨0, by decide, by decide⟩⟩ := by
    change 0 < u₀ 1 + u₀ 2
    rw [hu₀12]; exact mul_pos P.totalMass_pos P.grav_pos
  have hev_ang : ∀ᶠ p in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ)) uSeq₀),
      p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2 ∈ Ioo (0 : ℝ) Real.pi :=
    (isOpen_Ioo.preimage hcont_ang).mem_nhds h0_ang
  have hev_f : ∀ᶠ p in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ)) uSeq₀),
      0 < p.2 ⟨1, ⟨0, by decide, by decide⟩⟩ + p.2 ⟨2, ⟨0, by decide, by decide⟩⟩ :=
    (isOpen_lt continuous_const hcont_f).mem_nhds h0_f
  filter_upwards [hev_ang, hev_f] with p ⟨hlo, hhi⟩ hfpos
  obtain ⟨hnum, hden⟩ := aerialManipulatorGenFlat_phiNum_den_eq P p.1 p.2
  set u := p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hlo hhi
  have hden_pos : 0 < aerialManipulatorPhiDen P
      (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2) := by
    rw [hden]; exact mul_pos (div_pos hfpos P.totalMass_pos) hsin_pos
  have hdiv_eq : aerialManipulatorPhiNum P
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
          (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2) /
      aerialManipulatorPhiDen P
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
          (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2) =
      Real.tan (Real.pi / 2 - u) := by
    rw [hnum, hden, mul_div_mul_left _ _ (div_pos hfpos P.totalMass_pos).ne',
      Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have hphi_eq : aerialManipulatorPhi P
      (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2) =
      p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ := by
    have h20 : sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2
        ⟨2, ⟨0, by decide, by decide⟩⟩ = p.1 2 := rfl
    rw [aerialManipulatorPhi_def, h20, hdiv_eq, Real.arctan_tan (by linarith) (by linarith)]
    dsimp only [u]; ring
  refine ⟨hden_pos, hfpos, hphi_eq, ?_⟩
  ext i; fin_cases i
  · change aerialManipulatorFqTilde P _ 0 = p.1 0
    rw [aerialManipulatorFqTilde_zero, hphi_eq]
    have h00 : sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2
        ⟨0, ⟨0, by decide, by decide⟩⟩ =
        p.1 0 - P.re * Real.cos (p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2) := rfl
    have h20 : sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2
        ⟨2, ⟨0, by decide, by decide⟩⟩ = p.1 2 := rfl
    rw [h00, h20]; ring
  · change aerialManipulatorFqTilde P _ 1 = p.1 1
    rw [aerialManipulatorFqTilde_one, hphi_eq]
    have h10 : sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2
        ⟨1, ⟨0, by decide, by decide⟩⟩ =
        p.1 1 - P.re * Real.sin (p.2 ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2) := rfl
    have h20 : sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1 p.2
        ⟨2, ⟨0, by decide, by decide⟩⟩ = p.1 2 := rfl
    rw [h10, h20]; ring
  · rfl

private lemma prod_tendsto_restrict (m n : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂)
    (x₀ : Fin n → ℝ) (seq : ℕ → Fin m → ℝ) :
    Filter.Tendsto (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (l₂ : ℤ)) ↦
      (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le h) p.2))
      (𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m (l₂ : ℤ)) seq))
      (𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m (l₁ : ℤ)) seq)) := by
  have hcont : Continuous (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (l₂ : ℤ)) ↦
      (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le h) p.2)) :=
    continuous_fst.prodMk ((contDiff_jetRestrict le_rfl (MultiIndex.const_nat_le h)).continuous.comp
      continuous_snd)
  have hpt : (x₀, jetRestrict le_rfl (MultiIndex.const_nat_le h)
      (jetOfSeq 0 (MultiIndex.const m (l₂ : ℤ)) seq)) =
      (x₀, jetOfSeq 0 (MultiIndex.const m (l₁ : ℤ)) seq) := by
    rw [jetRestrict_jetOfSeq]
  rw [← hpt]
  exact hcont.continuousAt.tendsto

/-- Local left-inverse recovery at order `3` around equilibrium `ys`: `Y₃ ∈ flatDom3`,
`d/dt φ = ũ^1_{[1]}`, and `aerialManipulatorFvTilde Y₃ = (v_{x_e}, v_{z_e}, ω_θ)`. -/
theorem aerialManipulatorGenFlat_left_inv_order3 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    let sys := aerialManipulatorGenDynamics P
    let hl₀ := aerialManipulatorGenDynamics_B_le_two P
    let x₀ : Fin 6 → ℝ := ![ys 0, ys 1 + P.re, ys 2, 0, 0, 0]
    let uSeq₀ := eqSeq (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys))
    let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
    ∀ᶠ p in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const 3 (5 : ℤ)) uSeq₀),
      let Y₃ := sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) p.1 p.2
      let Y₃₂ := jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y₃
      Y₃ ∈ aerialManipulatorFlatDom3 P ∧
      jetTotalDeriv phiVec Y₃₂ 0 = p.2 ⟨0, ⟨1, by decide, by decide⟩⟩ ∧
      aerialManipulatorFvTilde P Y₃ = ![p.1 3, p.1 4, p.1 5] := by
  intro sys hl₀ x₀ uSeq₀ phiVec
  have h2 := (prod_tendsto_restrict 3 6 (by decide : 4 ≤ 5) x₀ uSeq₀).eventually
    (aerialManipulatorGenFlat_left_inv_order2 P ys)
  have h2_nhds := (prod_tendsto_restrict 3 6 (by decide : 4 ≤ 5) x₀ uSeq₀).eventually
    (aerialManipulatorGenFlat_left_inv_order2 P ys).eventually_nhds
  filter_upwards [h2, h2_nhds] with p ⟨hdom2, _, _, _⟩ h2ev
  have hφ_cd : ContDiffAt ℝ ∞ (Function.uncurry (aerialManipulatorGenFlatOutput P))
      (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 2 ≤ 5)) p.2) :=
    (smooth_aerialManipulatorGenFlatOutput P).contDiffAt
  have hphiVec_cd : ContDiffOn ℝ ∞ phiVec (aerialManipulatorFlatDom2 P) :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i; exact smooth_aerialManipulatorPhi P
  have hphi_diff : DifferentiableAt ℝ phiVec (sysOutputJet sys hl₀
      (aerialManipulatorGenFlatOutput P) ![2, 2, 2] (fun j ↦ by fin_cases j <;> decide)
      (by decide : 2 ≤ 4) p.1 (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 4))
      p.2)) :=
    (hphiVec_cd.differentiableOn (by decide) _ hdom2).differentiableAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hdom2)
  have hfq_diff : DifferentiableAt ℝ (aerialManipulatorFqTilde P) (sysOutputJet sys hl₀
      (aerialManipulatorGenFlatOutput P) ![2, 2, 2] (fun j ↦ by fin_cases j <;> decide)
      (by decide : 2 ≤ 4) p.1 (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 4))
      p.2)) :=
    ((smooth_aerialManipulatorFqTilde P).differentiableOn (by decide) _ hdom2).differentiableAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hdom2)
  have hlie_phi := sysLieDeriv_comp_sysOutputJet sys hl₀ ![2, 2, 2]
    (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) phiVec (Set.mem_univ _)
    hφ_cd hphi_diff
  have hcongr_phi : Function.uncurry (fun x' U' ↦ phiVec (sysOutputJet sys hl₀
        (aerialManipulatorGenFlatOutput P) ![2, 2, 2] (fun j ↦ by fin_cases j <;> decide)
        (by decide : 2 ≤ 4) x' U')) =ᶠ[𝓝 (p.1,
        jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 4)) p.2)]
      Function.uncurry (fun (_ : Fin 6 → ℝ) (U' : JetSpace 0 (MultiIndex.const 3 4)) ↦
        ![U' ⟨0, ⟨0, by decide, by decide⟩⟩]) := by
    filter_upwards [h2ev] with q hq
    ext j; fin_cases j; exact hq.2.2.1
  rw [sysLieDeriv_congr sys _ hcongr_phi] at hlie_phi
  have hrhs_phi : sysLieDeriv sys (hl₀.trans (MultiIndex.const_nat_le (by decide : 2 ≤ 4)))
      (fun (_ : Fin 6 → ℝ) (U' : JetSpace 0 (MultiIndex.const 3 4)) ↦
        ![U' ⟨0, ⟨0, by decide, by decide⟩⟩]) p.1 p.2 =
      ![p.2 ⟨0, ⟨1, by decide, by decide⟩⟩] := by
    let pU_sc : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 4) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 (MultiIndex.const 3 4) ↦ ℝ)
        ⟨0, ⟨0, by decide, by decide⟩⟩).comp
        (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) (JetSpace 0 (MultiIndex.const 3 4)))
    have hpU : HasFDerivAt (Function.uncurry
        (fun (_ : Fin 6 → ℝ) (U' : JetSpace 0 (MultiIndex.const 3 4)) ↦
          ![U' ⟨0, ⟨0, by decide, by decide⟩⟩]))
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ pU_sc)
        (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 4)) p.2) :=
      hasFDerivAt_pi.mpr fun j ↦ by fin_cases j; exact pU_sc.hasFDerivAt
    rw [sysLieDeriv_eq_fderiv _ _ hpU.differentiableAt, hpU.fderiv]
    ext j; fin_cases j; rfl
  have hlie_fq := sysLieDeriv_comp_sysOutputJet sys hl₀ ![2, 2, 2]
    (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4)
    (aerialManipulatorFqTilde P) (Set.mem_univ _) hφ_cd hfq_diff
  have hcongr_fq : Function.uncurry (fun x' U' ↦ aerialManipulatorFqTilde P
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
          (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) x' U')) =ᶠ[𝓝 (p.1,
        jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 4)) p.2)]
      Function.uncurry (fun (x' : Fin 6 → ℝ) (_ : JetSpace 0 (MultiIndex.const 3 4)) ↦
        ![x' 0, x' 1, x' 2]) := by
    filter_upwards [h2ev] with q hq
    exact hq.2.2.2
  rw [sysLieDeriv_congr sys _ hcongr_fq] at hlie_fq
  have hrhs_fq : sysLieDeriv sys (hl₀.trans (MultiIndex.const_nat_le (by decide : 2 ≤ 4)))
      (fun (x' : Fin 6 → ℝ) (_ : JetSpace 0 (MultiIndex.const 3 4)) ↦ ![x' 0, x' 1, x' 2])
      p.1 p.2 = ![p.1 3, p.1 4, p.1 5] := by
    let px_sc : Fin 6 → (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 4) →L[ℝ] ℝ := fun k ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).comp
        (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) (JetSpace 0 (MultiIndex.const 3 4)))
    have hpX : HasFDerivAt (Function.uncurry
        (fun (x' : Fin 6 → ℝ) (_ : JetSpace 0 (MultiIndex.const 3 4)) ↦ ![x' 0, x' 1, x' 2]))
        (ContinuousLinearMap.pi fun i : Fin 3 ↦ px_sc (Fin.castLE (by decide) i))
        (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 4)) p.2) :=
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> exact (px_sc _).hasFDerivAt
    rw [sysLieDeriv_eq_fderiv _ _ hpX.differentiableAt, hpX.fderiv]
    ext i; fin_cases i <;> rfl
  refine ⟨hdom2, ?_, ?_⟩
  · have hstep_dphi : jetTotalDeriv phiVec
        (jetRestrict le_rfl (by intro j; fin_cases j <;> decide)
          (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
            (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) p.1 p.2)) 0 =
        jetTotalDeriv phiVec (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
          (![2, 2, 2] + MultiIndex.const 3 1) (fun j ↦ by fin_cases j <;> decide)
          (Nat.le_succ_of_le (by decide : 2 ≤ 4)) p.1 p.2) 0 := rfl
    rw [hstep_dphi, ← hlie_phi, hrhs_phi]; rfl
  · change jetTotalDeriv (aerialManipulatorFqTilde P)
      (jetRestrict le_rfl (by intro j; fin_cases j <;> decide)
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
          (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) p.1 p.2)) = _
    have harg_fv : jetRestrict le_rfl (by intro j; fin_cases j <;> decide)
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
          (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) p.1 p.2) =
        sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
          (![2, 2, 2] + MultiIndex.const 3 1) (fun j ↦ by fin_cases j <;> decide)
          (Nat.le_succ_of_le (by decide : 2 ≤ 4)) p.1 p.2 := rfl
    rw [harg_fv, ← hlie_fq, hrhs_fq]

/-- Local left-inverse recovery at order `4` around equilibrium `ys`:
`aerialManipulatorFuTilde P Y₄ = (ũ^1, ũ^2, ũ^3)`. -/
theorem aerialManipulatorGenFlat_left_inv_order4 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    let sys := aerialManipulatorGenDynamics P
    let hl₀ := aerialManipulatorGenDynamics_B_le_two P
    let x₀ : Fin 6 → ℝ := ![ys 0, ys 1 + P.re, ys 2, 0, 0, 0]
    let uSeq₀ := eqSeq (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys))
    ∀ᶠ p in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const 3 (6 : ℤ)) uSeq₀),
      let Y₄ := sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![4, 4, 4]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 6) p.1 p.2
      aerialManipulatorFuTilde P Y₄ =
        fun j ↦ p.2 ⟨j, ⟨0, Nat.cast_nonneg 0, by simp⟩⟩ := by
  intro sys hl₀ x₀ uSeq₀
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
  have hphiVec_cd : ContDiffOn ℝ ∞ phiVec (aerialManipulatorFlatDom2 P) :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i; exact smooth_aerialManipulatorPhi P
  have h2 := (prod_tendsto_restrict 3 6 (by decide : 4 ≤ 6) x₀ uSeq₀).eventually
    (aerialManipulatorGenFlat_left_inv_order2 P ys)
  have h3 := (prod_tendsto_restrict 3 6 (by decide : 5 ≤ 6) x₀ uSeq₀).eventually
    (aerialManipulatorGenFlat_left_inv_order3 P ys)
  have h3_nhds := (prod_tendsto_restrict 3 6 (by decide : 5 ≤ 6) x₀ uSeq₀).eventually
    (aerialManipulatorGenFlat_left_inv_order3 P ys).eventually_nhds
  filter_upwards [h2, h3, h3_nhds] with p ⟨hdom2, hf_sum_pos, hphi_p, hfq_p⟩
      ⟨hdom3, hdphi_p, hfv_p⟩ h3ev
  have hφ_cd : ContDiffAt ℝ ∞ (Function.uncurry (aerialManipulatorGenFlatOutput P))
      (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 2 ≤ 6)) p.2) :=
    (smooth_aerialManipulatorGenFlatOutput P).contDiffAt
  have hdom2_arg : jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
      (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        (![2, 2, 2] + MultiIndex.const 3 1) (fun j ↦ by fin_cases j <;> decide)
        (by decide : 2 ≤ 5) p.1
        (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 5)) p.2)) ∈
      aerialManipulatorFlatDom2 P := hdom2
  have hdphi_diff : DifferentiableAt ℝ (jetIterTotalDeriv 1 phiVec) (sysOutputJet sys hl₀
      (aerialManipulatorGenFlatOutput P) (![2, 2, 2] + MultiIndex.const 3 1)
      (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) p.1
      (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 5)) p.2)) :=
    (contDiffAt_jetIterTotalDeriv 1 (hphiVec_cd.contDiffAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hdom2_arg))).differentiableAt (by decide)
  have hfv_diff : DifferentiableAt ℝ (aerialManipulatorFvTilde P) (sysOutputJet sys hl₀
      (aerialManipulatorGenFlatOutput P) ![3, 3, 3] (fun j ↦ by fin_cases j <;> decide)
      (by decide : 2 ≤ 5) p.1 (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 5))
      p.2)) :=
    ((smooth_aerialManipulatorFvTilde P).differentiableOn (by decide) _ hdom3).differentiableAt
      ((isOpen_aerialManipulatorFlatDom3 P).mem_nhds hdom3)
  have hlie_dphi := sysLieDeriv_comp_sysOutputJet sys hl₀ (![2, 2, 2] + MultiIndex.const 3 1)
    (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5)
    (jetIterTotalDeriv 1 phiVec) (Set.mem_univ _) hφ_cd hdphi_diff
  have hcongr_dphi : Function.uncurry (fun x' U' ↦ jetIterTotalDeriv 1 phiVec
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
          (![2, 2, 2] + MultiIndex.const 3 1) (fun j ↦ by fin_cases j <;> decide)
          (by decide : 2 ≤ 5) x' U')) =ᶠ[𝓝 (p.1,
        jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 5)) p.2)]
      Function.uncurry (fun (_ : Fin 6 → ℝ) (U' : JetSpace 0 (MultiIndex.const 3 5)) ↦
        ![U' ⟨0, ⟨1, by decide, by decide⟩⟩]) := by
    filter_upwards [h3ev] with q ⟨hq_dom3, hq_dphi, _⟩
    ext j; fin_cases j
    have hq_dom2 : jetRestrict le_rfl two_le_three_idx
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
          (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) q.1 q.2) ∈
        aerialManipulatorFlatDom2 P := hq_dom3
    have h10 : (![2, 2, 2] : MultiIndex 3) ≤
        ![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ) :=
      MultiIndex.le_add_const ![2, 2, 2] le_rfl
    have h11_to : (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 ((0 : ℕ) : ℤ) +
          MultiIndex.const 3 1 ≤ ![2, 2, 2] + MultiIndex.const 3 1 :=
      MultiIndex.add_const_add_one_le ![2, 2, 2] 0
    have h11_from : ![2, 2, 2] + MultiIndex.const 3 1 ≤
        (![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ)) + MultiIndex.const 3 1 :=
      fun j ↦ by fin_cases j <;> decide
    have hq_diff : DifferentiableAt ℝ phiVec
        (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
          (jetRestrict le_rfl h11_from (jetRestrict le_rfl h11_to
            (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
              (![2, 2, 2] + MultiIndex.const 3 1) (fun j ↦ by fin_cases j <;> decide)
              (by decide : 2 ≤ 5) q.1 q.2)))) := by
      rw [jetRestrict_comp, jetRestrict_comp]
      exact (hphiVec_cd.differentiableOn (by decide) _ hq_dom2).differentiableAt
        ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hq_dom2)
    have htc := congrFun (jetTotalDeriv_comp_restrict (m := 3) h10 h11_from hq_diff
      (Filter.Eventually.of_forall fun _ ↦ rfl)) 0
    change jetTotalDeriv (fun Z ↦ phiVec (jetRestrict le_rfl h10 Z))
      (jetRestrict le_rfl h11_to (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        (![2, 2, 2] + MultiIndex.const 3 1) (fun j ↦ by fin_cases j <;> decide)
        (by decide : 2 ≤ 5) q.1 q.2)) 0 = _
    have harg_eq : jetRestrict le_rfl h11_from (jetRestrict le_rfl h11_to
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
          (![2, 2, 2] + MultiIndex.const 3 1) (fun j ↦ by fin_cases j <;> decide)
          (by decide : 2 ≤ 5) q.1 q.2)) =
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide)
          (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
            (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) q.1 q.2) := rfl
    rw [htc, harg_eq]; exact hq_dphi
  rw [sysLieDeriv_congr sys _ hcongr_dphi] at hlie_dphi
  have hrhs_dphi : sysLieDeriv sys (hl₀.trans (MultiIndex.const_nat_le (by decide : 2 ≤ 5)))
      (fun (_ : Fin 6 → ℝ) (U' : JetSpace 0 (MultiIndex.const 3 5)) ↦
        ![U' ⟨0, ⟨1, by decide, by decide⟩⟩]) p.1 p.2 =
      ![p.2 ⟨0, ⟨2, by decide, by decide⟩⟩] := by
    let pU_sc : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 5) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 (MultiIndex.const 3 5) ↦ ℝ)
        ⟨0, ⟨1, by decide, by decide⟩⟩).comp
        (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) (JetSpace 0 (MultiIndex.const 3 5)))
    have hpU : HasFDerivAt (Function.uncurry
        (fun (_ : Fin 6 → ℝ) (U' : JetSpace 0 (MultiIndex.const 3 5)) ↦
          ![U' ⟨0, ⟨1, by decide, by decide⟩⟩]))
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ pU_sc)
        (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 5)) p.2) :=
      hasFDerivAt_pi.mpr fun j ↦ by fin_cases j; exact pU_sc.hasFDerivAt
    rw [sysLieDeriv_eq_fderiv _ _ hpU.differentiableAt, hpU.fderiv]
    ext j; fin_cases j; rfl
  have hddphi_p : jetIterTotalDeriv 2 phiVec
      (jetRestrict le_rfl h442' (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        ![4, 4, 4] (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 6) p.1 p.2)) 0 =
      p.2 ⟨0, ⟨2, by decide, by decide⟩⟩ := by
    rw [jetIterTotalDeriv_succ]
    change jetTotalDeriv (jetIterTotalDeriv 1 phiVec)
      (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        ((![2, 2, 2] + MultiIndex.const 3 1) + MultiIndex.const 3 1)
        (fun j ↦ by fin_cases j <;> decide) (Nat.le_succ_of_le (by decide : 2 ≤ 5))
        p.1 p.2) 0 = _
    rw [← hlie_dphi, hrhs_dphi]; rfl
  have hlie_fv := sysLieDeriv_comp_sysOutputJet sys hl₀ ![3, 3, 3]
    (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5)
    (aerialManipulatorFvTilde P) (Set.mem_univ _) hφ_cd hfv_diff
  have hcongr_fv : Function.uncurry (fun x' U' ↦ aerialManipulatorFvTilde P
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
          (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) x' U')) =ᶠ[𝓝 (p.1,
        jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 5)) p.2)]
      Function.uncurry (fun (x' : Fin 6 → ℝ) (_ : JetSpace 0 (MultiIndex.const 3 5)) ↦
        ![x' 3, x' 4, x' 5]) := by
    filter_upwards [h3ev] with q ⟨_, _, hq_fv⟩
    exact hq_fv
  rw [sysLieDeriv_congr sys _ hcongr_fv] at hlie_fv
  let U_B : JetSpace 0 ![2, 0, 0] :=
    jetRestrict le_rfl (hl₀.trans (MultiIndex.const_nat_le (by decide : 2 ≤ 6))) p.2
  have hrhs_fv : sysLieDeriv sys (hl₀.trans (MultiIndex.const_nat_le (by decide : 2 ≤ 5)))
      (fun (x' : Fin 6 → ℝ) (_ : JetSpace 0 (MultiIndex.const 3 5)) ↦ ![x' 3, x' 4, x' 5])
      p.1 p.2 =
      ![aerialManipulatorGenRhs P p.1 U_B 3, aerialManipulatorGenRhs P p.1 U_B 4,
        aerialManipulatorGenRhs P p.1 U_B 5] := by
    let px_sc : Fin 6 → (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 5) →L[ℝ] ℝ := fun k ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).comp
        (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) (JetSpace 0 (MultiIndex.const 3 5)))
    have hpX : HasFDerivAt (Function.uncurry
        (fun (x' : Fin 6 → ℝ) (_ : JetSpace 0 (MultiIndex.const 3 5)) ↦ ![x' 3, x' 4, x' 5]))
        (ContinuousLinearMap.pi fun i : Fin 3 ↦ px_sc ⟨3 + i.1, by omega⟩)
        (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ 5)) p.2) :=
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> exact (px_sc _).hasFDerivAt
    rw [sysLieDeriv_eq_fderiv _ _ hpX.differentiableAt, hpX.fderiv]
    ext i; fin_cases i <;> rfl
  have haVec_p : jetTotalDeriv (aerialManipulatorFvTilde P)
      (jetRestrict le_rfl h443' (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        ![4, 4, 4] (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 6) p.1 p.2)) =
      ![aerialManipulatorGenRhs P p.1 U_B 3, aerialManipulatorGenRhs P p.1 U_B 4,
        aerialManipulatorGenRhs P p.1 U_B 5] := by
    have harg : jetRestrict le_rfl h443' (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        ![4, 4, 4] (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 6) p.1 p.2) =
        sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
          (![3, 3, 3] + MultiIndex.const 3 1) (fun j ↦ by fin_cases j <;> decide)
          (Nat.le_succ_of_le (by decide : 2 ≤ 5)) p.1 p.2 := rfl
    rw [harg, ← hlie_fv, hrhs_fv]
  let Y₄ := sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![4, 4, 4]
    (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 6) p.1 p.2
  have hY₂_eq : jetRestrict le_rfl h42' Y₄ =
      sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 4) p.1
        (jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 4 ≤ 6)) p.2) := rfl
  have hY₃_eq : jetRestrict le_rfl h43' Y₄ =
      sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
        (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) p.1
        (jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 5 ≤ 6)) p.2) := rfl
  obtain ⟨hnum, hden⟩ := aerialManipulatorGenFlat_phiNum_den_eq P p.1
    (jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 4 ≤ 6)) p.2)
  rw [← hY₂_eq] at hnum hden hphi_p hfq_p
  rw [← hY₃_eq] at hfv_p
  have hy22 : Y₄ ⟨2, ⟨2, by decide, by decide⟩⟩ = aerialManipulatorGenRhs P p.1 U_B 5 := by
    change sysIterDeriv sys hl₀ 2 (aerialManipulatorGenFlatOutput P) p.1
      (jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 4 ≤ 6)) p.2) 2 = _
    rw [aerialManipulatorGenFlat_sysIterDeriv2]; rfl
  let f1 := p.2 ⟨1, ⟨0, by decide, by decide⟩⟩
  let f2 := p.2 ⟨2, ⟨0, by decide, by decide⟩⟩
  let φ := p.2 ⟨0, ⟨0, by decide, by decide⟩⟩
  let dφ := p.2 ⟨0, ⟨1, by decide, by decide⟩⟩
  let ddφ := p.2 ⟨0, ⟨2, by decide, by decide⟩⟩
  have hf_sum_pos' : 0 < f1 + f2 := hf_sum_pos
  have hsum_val : P.totalMass * Real.sqrt
      ((aerialManipulatorPhiNum P (jetRestrict le_rfl h42' Y₄)) ^ 2 +
        (aerialManipulatorPhiDen P (jetRestrict le_rfl h42' Y₄)) ^ 2) = f1 + f2 := by
    have hsq_eq : (aerialManipulatorPhiNum P (jetRestrict le_rfl h42' Y₄)) ^ 2 +
        (aerialManipulatorPhiDen P (jetRestrict le_rfl h42' Y₄)) ^ 2 =
        ((f1 + f2) / P.totalMass) ^ 2 := by
      have hu_eq : (jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 4 ≤ 6)) p.2)
          ⟨0, ⟨0, by decide, by decide⟩⟩ + p.1 2 = φ + p.1 2 := rfl
      have hf1_eq : (jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 4 ≤ 6)) p.2)
          ⟨1, ⟨0, by decide, by decide⟩⟩ = f1 := rfl
      have hf2_eq : (jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 4 ≤ 6)) p.2)
          ⟨2, ⟨0, by decide, by decide⟩⟩ = f2 := rfl
      rw [hnum, hden, hu_eq, hf1_eq, hf2_eq]
      linear_combination ((f1 + f2) / P.totalMass) ^ 2 * Real.cos_sq_add_sin_sq (φ + p.1 2)
    rw [hsq_eq, Real.sqrt_sq (div_nonneg hf_sum_pos'.le P.totalMass_pos.le)]
    field_simp [P.totalMass_pos.ne']
  have hdphi_eq : jetTotalDeriv phiVec (jetRestrict le_rfl h432' Y₄) 0 = dφ := by
    have hY₃₂_eq : jetRestrict le_rfl h432' Y₄ =
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide)
          (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
            (fun j ↦ by fin_cases j <;> decide) (by decide : 2 ≤ 5) p.1
            (jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 5 ≤ 6)) p.2)) := rfl
    rw [hY₃₂_eq, hdphi_p]; rfl
  have hy20 : Y₄ ⟨2, ⟨0, by decide, by decide⟩⟩ = p.1 2 := rfl
  have hy21 : Y₄ ⟨2, ⟨1, by decide, by decide⟩⟩ = p.1 5 := by
    change sysIterDeriv sys hl₀ 1 (aerialManipulatorGenFlatOutput P) p.1
      (jetRestrict le_rfl (MultiIndex.const_nat_le (by decide : 3 ≤ 6)) p.2) 2 = p.1 5
    rw [aerialManipulatorGenFlat_sysIterDeriv1]; rfl
  have hq_eq : ![aerialManipulatorFqTilde P (jetRestrict le_rfl h42' Y₄) 0,
      aerialManipulatorFqTilde P (jetRestrict le_rfl h42' Y₄) 1,
      Y₄ ⟨2, ⟨0, by decide, by decide⟩⟩,
      aerialManipulatorPhi P (jetRestrict le_rfl h42' Y₄)] =
      ![p.1 0, p.1 1, p.1 2, φ] := by
    rw [hfq_p, hy20, hphi_p]; rfl
  have hv_eq : ![aerialManipulatorFvTilde P (jetRestrict le_rfl h43' Y₄) 0,
      aerialManipulatorFvTilde P (jetRestrict le_rfl h43' Y₄) 1,
      Y₄ ⟨2, ⟨1, by decide, by decide⟩⟩,
      jetTotalDeriv phiVec (jetRestrict le_rfl h432' Y₄) 0] =
      ![p.1 3, p.1 4, p.1 5, dφ] := by
    rw [hfv_p, hy21, hdphi_eq]; rfl
  have hrow2 := congrFun (aerialManipulatorGenRhs_eq_classical P p.1 U_B) 2
  have hm_row2 : (aerialManipulatorGenMass P (p.1 2) φ *ᵥ
      ![aerialManipulatorGenRhs P p.1 U_B 3, aerialManipulatorGenRhs P p.1 U_B 4,
        aerialManipulatorGenRhs P p.1 U_B 5]) 2 =
      aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 0 *
        aerialManipulatorGenRhs P p.1 U_B 3 +
      aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 1 *
        aerialManipulatorGenRhs P p.1 U_B 4 +
      aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 2 *
        aerialManipulatorGenRhs P p.1 U_B 5 := by
    have hsub : ∀ a : Fin 3, aerialManipulatorGenMass P (p.1 2) φ 2 a =
        (aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ]).submatrix
          Fin.castSucc Fin.castSucc 2 a :=
      congrFun (congrFun (aerialManipulatorGenMass_eq_submatrix P ![p.1 0, p.1 1, p.1 2, φ]) 2)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hsub 0, hsub 1, hsub 2]; rfl
  have ha_mul3 : (aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] *ᵥ
      ![0, 0, 0, ddφ]) 2 =
      aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 3 * ddφ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hU_φ : U_B ⟨0, ⟨0, by decide, by decide⟩⟩ = φ := rfl
  have hU_dφ : U_B ⟨0, ⟨1, by decide, by decide⟩⟩ = dφ := rfl
  have hU_ddφ : U_B ⟨0, ⟨2, by decide, by decide⟩⟩ = ddφ := rfl
  have hU_f1 : U_B ⟨1, ⟨0, by decide, by decide⟩⟩ = f1 := rfl
  have hU_f2 : U_B ⟨2, ⟨0, by decide, by decide⟩⟩ = f2 := rfl
  have hcast2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  rw [hU_φ, hU_dφ, hU_ddφ, hU_f1, hU_f2, hm_row2, hcast2, Pi.sub_apply, Pi.sub_apply,
    Pi.sub_apply, ha_mul3] at hrow2
  have hin2 : ((aerialManipulatorClassicalMech P).inputMatrix ![p.1 0, p.1 1, p.1 2, φ] *ᵥ
      ![f1, f2, 0]) 2 =
      (-P.lg * Real.sin φ - P.lr) * f1 + (-P.lg * Real.sin φ + P.lr) * f2 := by
    simp [aerialManipulatorClassicalMech_inputMatrix, aerialManipulatorInputMatrix_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdiff_val :
      (aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 0 *
          jetTotalDeriv (aerialManipulatorFvTilde P) (jetRestrict le_rfl h443' Y₄) 0 +
        aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 1 *
          jetTotalDeriv (aerialManipulatorFvTilde P) (jetRestrict le_rfl h443' Y₄) 1 +
        aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 2 *
          Y₄ ⟨2, ⟨2, by decide, by decide⟩⟩ +
        aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 3 *
          jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl h442' Y₄) 0 +
        (aerialManipulatorClassicalMech P).coriolisVec
          ![p.1 0, p.1 1, p.1 2, φ] ![p.1 3, p.1 4, p.1 5, dφ] 2 +
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P)
          ![p.1 0, p.1 1, p.1 2, φ] 2 +
        P.lg * Real.sin φ * (f1 + f2)) / P.lr = f2 - f1 := by
    rw [haVec_p, hy22, hddphi_p]
    have ha0 : (![aerialManipulatorGenRhs P p.1 U_B 3, aerialManipulatorGenRhs P p.1 U_B 4,
        aerialManipulatorGenRhs P p.1 U_B 5] : Fin 3 → ℝ) 0 =
        aerialManipulatorGenRhs P p.1 U_B 3 := rfl
    have ha1 : (![aerialManipulatorGenRhs P p.1 U_B 3, aerialManipulatorGenRhs P p.1 U_B 4,
        aerialManipulatorGenRhs P p.1 U_B 5] : Fin 3 → ℝ) 1 =
        aerialManipulatorGenRhs P p.1 U_B 4 := rfl
    rw [ha0, ha1, hrow2, hin2]
    field_simp [P.lr_pos.ne']
    ring
  dsimp only
  rw [aerialManipulatorFuTilde_def]
  dsimp only [phiVec] at hq_eq hv_eq hsum_val hdiff_val ⊢
  have hphi_p' : aerialManipulatorPhi P (jetRestrict le_rfl h42' Y₄) = φ := hphi_p
  rw [hq_eq, hv_eq, hsum_val, hphi_p']
  have hdiff_eq :
      (aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 0 *
          jetTotalDeriv (aerialManipulatorFvTilde P)
            (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y₄) 0 +
        aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 1 *
          jetTotalDeriv (aerialManipulatorFvTilde P)
            (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y₄) 1 +
        aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 2 *
          Y₄ ⟨2, ⟨2, by decide, by decide⟩⟩ +
        aerialManipulatorMetric P ![p.1 0, p.1 1, p.1 2, φ] 2 3 *
          jetIterTotalDeriv 2 (fun Y' ↦ ![aerialManipulatorPhi P Y'])
            (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y₄) 0 +
        (aerialManipulatorClassicalMech P).coriolisVec
          ![p.1 0, p.1 1, p.1 2, φ] ![p.1 3, p.1 4, p.1 5, dφ] 2 +
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P)
          ![p.1 0, p.1 1, p.1 2, φ] 2 +
        P.lg * Real.sin φ * (f1 + f2)) / P.lr = f2 - f1 := by
    convert hdiff_val
  ext j; fin_cases j
  · rfl
  · change ((f1 + f2) - _) / 2 = f1
    rw [hdiff_eq]; ring
  · change ((f1 + f2) + _) / 2 = f2
    rw [hdiff_eq]; ring

end LocalLeftInverse

end Papers.arxiv_2402_05023
