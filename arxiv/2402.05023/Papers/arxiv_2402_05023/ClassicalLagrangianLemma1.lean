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

public import Papers.arxiv_2402_05023.ClassicalLagrangianBounds

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Lower Order Witness `∃ j, R j = 4` and Lemma 1 Block Structure

This module proves the remaining Section 3 derivative-order condition (`∃ j, C.R j = 4`) and the
full equilibrium state Jacobian block structure
(`lem_2_jacobian_block_structure`) for any
minimally underactuated configuration flat classical Lagrangian control system
(`ConfigFlatClassicalLC p`) in `arXiv:2402.05023`, with zero auxiliary order or
quadratic-dependence binders.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.ConfigFlatClassicalLC.exists_R_eq_four`
* `Papers.arxiv_2402_05023.Fv_apply_eq_sum_three_orders`
* `Papers.arxiv_2402_05023.partial_y2_Fv_eqJet_zero`
* `Papers.arxiv_2402_05023.lem_2_jacobian_block_structure`

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{R_1}`, lines
152–153; Lemma 1 `\label{lem_2}`, lines 178–216).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section ExistenceOfOrderFour

/-- Existence of at least one output component reaching the upper bound `R j = 4` (`\label{R_1}`,
`main.tex:152–153`) for every minimally underactuated configuration flat classical LC system. -/
theorem ConfigFlatClassicalLC.exists_R_eq_four {p : ℕ} (C : ConfigFlatClassicalLC p) :
    ∃ j : Fin (p - 1), C.R j = 4 := by
  by_contra hnot
  have hle3 : ∀ j : Fin (p - 1), C.R j ≤ 3 := fun j ↦ by
    have h4 := C.R_le_four j
    simp only [MultiIndex.const_apply] at h4
    have hne : C.R j ≠ 4 := fun heq ↦ hnot ⟨j, heq⟩
    omega
  let Yvs := eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys
  let Yqs := eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys
  let π₂₁ : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) →L[ℝ]
      JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) :=
    { toFun := jetRestrict le_rfl C.R_sub_two_le_R_sub_one
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl C.R_sub_two_le_R_sub_one).continuous }
  let Φ : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) → (Fin p → ℝ) × (Fin p → ℝ) :=
    fun Y ↦ (C.Fq (π₂₁ Y), C.Fv Y)
  let L : (Fin (p - 1) → ℝ) × (Fin (p - 1) → ℝ) →ₗ[ℝ] (Fin p → ℝ) × (Fin p → ℝ) :=
    { toFun := fun ab ↦ (jacFq0 C *ᵥ ab.1, jacFq0 C *ᵥ ab.2)
      map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
  have hFq_diff : DifferentiableAt ℝ C.Fq Yqs :=
    (C.smooth_Fq.differentiableOn (by simp) Yqs C.eqJet_mem_domFq).differentiableAt
      (C.isOpen_domFq.mem_nhds C.eqJet_mem_domFq)
  have hFqπ_diff : DifferentiableAt ℝ (C.Fq ∘ π₂₁) Yvs :=
    hFq_diff.comp Yvs π₂₁.differentiableAt
  have hFv_diff : DifferentiableAt ℝ C.Fv Yvs :=
    (C.smooth_Fv.differentiableOn (by simp) Yvs C.eqJet_mem_domFv).differentiableAt
      (C.isOpen_domFv.mem_nhds C.eqJet_mem_domFv)
  have hfderiv_eq : ∀ V : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1),
      fderiv ℝ Φ Yvs V = L (fun j ↦ V ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_one j⟩⟩,
        fun j ↦ V ⟨j, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one j⟩⟩) := by
    intro V
    have hprod := (hFqπ_diff.hasFDerivAt.prodMk hFv_diff.hasFDerivAt).fderiv
    change fderiv ℝ Φ Yvs = _ at hprod
    rw [hprod]
    ext i
    · change (fderiv ℝ (C.Fq ∘ π₂₁) Yvs V) i = _
      rw [← AdjointSensitivity.coordJacobian_mulVec hFqπ_diff, Matrix.mulVec, dotProduct,
        Fintype.sum_sigma]
      change (∑ j : Fin (p - 1),
          ∑ α : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 1) j),
            AdjointSensitivity.coordJacobian (C.Fq ∘ π₂₁) Yvs i ⟨j, α⟩ * V ⟨j, α⟩) =
        ∑ j : Fin (p - 1), jacFq0 C i j * V ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_one j⟩⟩
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let α₀ : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 1) j) :=
        ⟨0, le_rfl, C.zero_le_R_sub_one j⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀)]
      have h0 : AdjointSensitivity.coordJacobian (C.Fq ∘ π₂₁) Yvs i ⟨j, α₀⟩ = jacFq0 C i j := by
        rw [AdjointSensitivity.coordJacobian_apply]
        have hcomp_f : (fun z' ↦ (C.Fq ∘ π₂₁) z' i) = (fun Z ↦ C.Fq Z i) ∘ π₂₁ := rfl
        rw [hcomp_f, fderiv_comp Yvs (differentiableAt_pi.mp hFq_diff i) π₂₁.differentiableAt,
          ContinuousLinearMap.comp_apply, π₂₁.fderiv]
        have hpi0 : π₂₁ (Pi.single ⟨j, α₀⟩ (1 : ℝ)) =
            Pi.single (⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩ :
              JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) (1 : ℝ) := by
          ext ⟨r, ⟨β, hβ0, hβ⟩⟩
          by_cases h : r = j ∧ β = 0
          · rcases h with ⟨rfl, rfl⟩
            change (Pi.single ⟨r, α₀⟩ (1 : ℝ) : JetSpace 0 _) ⟨r, α₀⟩ =
              (Pi.single ⟨r, ⟨0, le_rfl, C.zero_le_R_sub_two r⟩⟩ (1 : ℝ) : JetSpace 0 _) _
            rw [Pi.single_eq_same, Pi.single_eq_same]
          · have hne1 : (⟨r, ⟨β, hβ0, hβ.trans (C.R_sub_two_le_R_sub_one r)⟩⟩ :
                JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ ⟨j, α₀⟩ := fun heq ↦
              h ⟨congrArg Sigma.fst heq, congrArg (fun z ↦ z.2.1) heq⟩
            have hne2 : (⟨r, ⟨β, hβ0, hβ⟩⟩ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) ≠
                ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩ := fun heq ↦
              h ⟨congrArg Sigma.fst heq, congrArg (fun z ↦ z.2.1) heq⟩
            change (Pi.single ⟨j, α₀⟩ (1 : ℝ) : JetSpace 0 _) _ = _
            rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
        rw [hpi0, ← AdjointSensitivity.coordJacobian_apply]
        rfl
      have hrest : ∑ α ∈ Finset.univ.erase α₀,
          AdjointSensitivity.coordJacobian (C.Fq ∘ π₂₁) Yvs i ⟨j, α⟩ * V ⟨j, α⟩ = 0 := by
        refine Finset.sum_eq_zero fun α hmem ↦ ?_
        have hα_ne0 : α.val ≠ 0 := fun h0' ↦
          (Finset.mem_erase.mp hmem).1 (JetOrderRange.ext h0')
        have hα_le2 : α.val ≤ 2 := by
          have := α.2.2; have := hle3 j
          simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega
        have hzero : AdjointSensitivity.coordJacobian (C.Fq ∘ π₂₁) Yvs i ⟨j, α⟩ = 0 := by
          rw [AdjointSensitivity.coordJacobian_apply]
          have hcomp_f : (fun z' ↦ (C.Fq ∘ π₂₁) z' i) = (fun Z ↦ C.Fq Z i) ∘ π₂₁ := rfl
          rw [hcomp_f, fderiv_comp Yvs (differentiableAt_pi.mp hFq_diff i) π₂₁.differentiableAt,
            ContinuousLinearMap.comp_apply, π₂₁.fderiv]
          by_cases h1 : α.val = 1
          · by_cases h3 : 3 ≤ C.R j
            · have hpi1 : π₂₁ (Pi.single ⟨j, α⟩ (1 : ℝ)) =
                  Pi.single (⟨j, ⟨1, Nat.cast_nonneg _,
                    by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ :
                    JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) (1 : ℝ) := by
                ext ⟨r, ⟨β, hβ0, hβ⟩⟩
                by_cases h : r = j ∧ β = 1
                · rcases h with ⟨rfl, rfl⟩
                  have heq1 : (⟨r, ⟨1, hβ0, hβ.trans (C.R_sub_two_le_R_sub_one r)⟩⟩ :
                      JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) = ⟨r, α⟩ :=
                    congrArg (Sigma.mk r) (JetOrderRange.ext h1.symm)
                  have heq2 : (⟨r, ⟨1, hβ0, hβ⟩⟩ :
                      JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) =
                      ⟨r, ⟨1, Nat.cast_nonneg _,
                        by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ := rfl
                  change (Pi.single ⟨r, α⟩ (1 : ℝ) : JetSpace 0 _)
                    ⟨r, ⟨1, hβ0, hβ.trans (C.R_sub_two_le_R_sub_one r)⟩⟩ = _
                  rw [heq1, heq2, Pi.single_eq_same, Pi.single_eq_same]
                · have hne1 : (⟨r, ⟨β, hβ0, hβ.trans (C.R_sub_two_le_R_sub_one r)⟩⟩ :
                      JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ ⟨j, α⟩ := fun heq ↦
                    h ⟨congrArg Sigma.fst heq, (congrArg (fun z ↦ z.2.1) heq).trans h1⟩
                  have hne2 : (⟨r, ⟨β, hβ0, hβ⟩⟩ :
                      JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) ≠
                      ⟨j, ⟨1, Nat.cast_nonneg _,
                        by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ :=
                    fun heq ↦ h ⟨congrArg Sigma.fst heq, congrArg (fun z ↦ z.2.1) heq⟩
                  change (Pi.single ⟨j, α⟩ (1 : ℝ) : JetSpace 0 _) _ = _
                  rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
              rw [hpi1, ← AdjointSensitivity.coordJacobian_apply]
              exact partial_y1_Fq_eqJet C i j h3
            · have hpi0 : π₂₁ (Pi.single ⟨j, α⟩ (1 : ℝ)) = 0 := by
                ext ⟨r, ⟨β, hβ0, hβ⟩⟩
                have hne : (⟨r, ⟨β, hβ0, hβ.trans (C.R_sub_two_le_R_sub_one r)⟩⟩ :
                    JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ ⟨j, α⟩ := fun heq ↦ by
                  have hr : r = j := congrArg Sigma.fst heq
                  have hβα : β = α.val := congrArg (fun z ↦ z.2.1) heq
                  subst hr; rw [hβα, h1] at hβ
                  simp only [Pi.sub_apply, MultiIndex.const_apply] at hβ; omega
                change (Pi.single ⟨j, α⟩ (1 : ℝ) : JetSpace 0 _) _ = 0
                rw [Pi.single_eq_of_ne hne]
              rw [hpi0, map_zero]
          · have hα2 : α.val = 2 := by omega
            have hpi0 : π₂₁ (Pi.single ⟨j, α⟩ (1 : ℝ)) = 0 := by
              ext ⟨r, ⟨β, hβ0, hβ⟩⟩
              have hne : (⟨r, ⟨β, hβ0, hβ.trans (C.R_sub_two_le_R_sub_one r)⟩⟩ :
                  JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ ⟨j, α⟩ := fun heq ↦ by
                have hr : r = j := congrArg Sigma.fst heq
                have hβα : β = α.val := congrArg (fun z ↦ z.2.1) heq
                have hr3 := hle3 r
                subst hr; rw [hβα, hα2] at hβ
                simp only [Pi.sub_apply, MultiIndex.const_apply] at hβ; omega
              change (Pi.single ⟨j, α⟩ (1 : ℝ) : JetSpace 0 _) _ = 0
              rw [Pi.single_eq_of_ne hne]
            rw [hpi0, map_zero]
        rw [hzero, zero_mul]
      rw [h0, hrest, add_zero]
    · change (fderiv ℝ C.Fv Yvs V) i = _
      rw [← AdjointSensitivity.coordJacobian_mulVec hFv_diff, Matrix.mulVec, dotProduct,
        Fintype.sum_sigma]
      change (∑ j : Fin (p - 1),
          ∑ α : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 1) j),
            AdjointSensitivity.coordJacobian C.Fv Yvs i ⟨j, α⟩ * V ⟨j, α⟩) =
        ∑ j : Fin (p - 1), jacFq0 C i j * V ⟨j, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one j⟩⟩
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let α₁ : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 1) j) :=
        ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one j⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₁)]
      have h1 : AdjointSensitivity.coordJacobian C.Fv Yvs i ⟨j, α₁⟩ = jacFq0 C i j :=
        partial_y1_Fv_eqJet C i j
      have hrest : ∑ α ∈ Finset.univ.erase α₁,
          AdjointSensitivity.coordJacobian C.Fv Yvs i ⟨j, α⟩ * V ⟨j, α⟩ = 0 := by
        refine Finset.sum_eq_zero fun α hmem ↦ ?_
        have hα_ne1 : α.val ≠ 1 := fun h1' ↦
          (Finset.mem_erase.mp hmem).1 (JetOrderRange.ext h1')
        have hα_le2 : α.val ≤ 2 := by
          have := α.2.2; have := hle3 j
          simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega
        have hzero : AdjointSensitivity.coordJacobian C.Fv Yvs i ⟨j, α⟩ = 0 := by
          by_cases h0 : α.val = 0
          · have heq : α = ⟨0, le_rfl, C.zero_le_R_sub_one j⟩ := JetOrderRange.ext h0
            rw [heq]; exact partial_y0_Fv_eqJet C i j
          · have hα2 : α.val = 2 := by omega
            have h3 : 3 ≤ C.R j := by
              have := α.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at this; omega
            have heq : α = ⟨2, Nat.cast_nonneg _,
                by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩ := JetOrderRange.ext hα2
            rw [heq, partial_y2_Fv_eqJet C i j h3, partial_y1_Fq_eqJet C i j h3]
        rw [hzero, zero_mul]
      rw [h1, hrest, add_zero]
  have hsurj : Function.Surjective L := fun w ↦ by
    obtain ⟨V, hV⟩ := C.submersive_state w
    exact ⟨(fun j ↦ V ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_one j⟩⟩,
        fun j ↦ V ⟨j, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one j⟩⟩),
      (hfderiv_eq V).symm.trans hV⟩
  have hle : Module.finrank ℝ ((Fin p → ℝ) × (Fin p → ℝ)) ≤
      Module.finrank ℝ ((Fin (p - 1) → ℝ) × (Fin (p - 1) → ℝ)) := by
    calc Module.finrank ℝ ((Fin p → ℝ) × (Fin p → ℝ))
        = Module.finrank ℝ (⊤ : Submodule ℝ ((Fin p → ℝ) × (Fin p → ℝ))) :=
          (finrank_top ℝ _).symm
      _ = Module.finrank ℝ (LinearMap.range L) := by rw [LinearMap.range_eq_top.mpr hsurj]
      _ ≤ Module.finrank ℝ ((Fin (p - 1) → ℝ) × (Fin (p - 1) → ℝ)) := LinearMap.finrank_range_le L
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hle
  have := C.two_le_p
  omega

end ExistenceOfOrderFour

section Lemma1BlockStructure

/-- On `C.domFv`, the kinematic compatibility `F_v = d/dt F_q` expands into the sum over
`j = 1, ..., p - 1` of orders `α ∈ {0, 1, 2}` (`y^j_{[1]} ∂_{y^j} F^i_q`,
`y^j_{[2]} ∂_{y^j_{[1]}} F^i_q`, and `y^j_{[3]} ∂_{y^j_{[2]}} F^i_q`). -/
theorem Fv_apply_eq_sum_three_orders {p : ℕ} (C : ConfigFlatClassicalLC p)
    {Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1)} (hY : Y ∈ C.domFv) (i : Fin p) :
    C.Fv Y i = ∑ j : Fin (p - 1),
      (Y ⟨j, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one j⟩⟩ *
          AdjointSensitivity.coordJacobian C.Fq
            (jetRestrict le_rfl C.R_sub_two_le_R_sub_one Y) i
            ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩ +
        (if h3 : 3 ≤ C.R j then
          Y ⟨j, ⟨2, Nat.cast_nonneg _,
              by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ *
            AdjointSensitivity.coordJacobian C.Fq
              (jetRestrict le_rfl C.R_sub_two_le_R_sub_one Y) i
              ⟨j, ⟨1, Nat.cast_nonneg _,
                by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
        else 0) +
        (if h4 : 4 ≤ C.R j then
          Y ⟨j, ⟨3, Nat.cast_nonneg _,
              by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ *
            AdjointSensitivity.coordJacobian C.Fq
              (jetRestrict le_rfl C.R_sub_two_le_R_sub_one Y) i
              ⟨j, ⟨2, Nat.cast_nonneg _,
                by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
        else 0)) := by
  rw [C.Fv_eq_deriv Y hY, jetTotalDeriv_def, jetRestrict_comp, Matrix.mulVec, dotProduct,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let Yq := jetRestrict le_rfl C.R_sub_two_le_R_sub_one Y
  have hRj2 : 2 ≤ C.R j := C.two_le_R j
  have hRj4 : C.R j ≤ 4 := C.R_le_four j
  have hb : (C.R - MultiIndex.const (p - 1) 2) j ≤ 2 := by
    simp only [Pi.sub_apply, MultiIndex.const_apply]
    omega
  let f : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 2) j) → ℝ := fun α ↦
    AdjointSensitivity.coordJacobian C.Fq Yq i ⟨j, α⟩ *
      Y ⟨j, ⟨α.1 + 1, Nat.cast_nonneg _,
        by have := α.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩
  change ∑ α : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 2) j), f α = _
  let α₀ : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 2) j) :=
    ⟨0, le_rfl, C.zero_le_R_sub_two j⟩
  have hsplit₀ : ∑ α, f α = f α₀ + ∑ α ∈ Finset.univ.erase α₀, f α :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ α₀)).symm
  rw [hsplit₀]
  have hf₀ : f α₀ = Y ⟨j, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one j⟩⟩ *
      AdjointSensitivity.coordJacobian C.Fq Yq i ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩ := by
    dsimp only [f, α₀]
    rw [mul_comm]
  rw [hf₀]
  split_ifs with h3 h4
  · let α₁ : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 2) j) :=
      ⟨1, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩
    have hne₁₀ : α₁ ≠ α₀ := fun h ↦ by
      have hval := congrArg JetOrderRange.val h
      simp [α₀, α₁] at hval
    have hmem₁ : α₁ ∈ Finset.univ.erase α₀ :=
      Finset.mem_erase.mpr ⟨hne₁₀, Finset.mem_univ α₁⟩
    rw [← Finset.add_sum_erase _ f hmem₁]
    have hf₁ : f α₁ =
        Y ⟨j, ⟨2, Nat.cast_nonneg _,
            by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ *
          AdjointSensitivity.coordJacobian C.Fq Yq i
            ⟨j, ⟨1, Nat.cast_nonneg _,
              by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ := by
      dsimp only [f, α₁]
      rw [mul_comm]
    rw [hf₁, ← add_assoc]
    congr 1
    let α₂ : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 2) j) :=
      ⟨2, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩
    have hne₂₁ : α₂ ≠ α₁ := fun h ↦ by
      have hval := congrArg JetOrderRange.val h
      simp [α₁, α₂] at hval
    have hne₂₀ : α₂ ≠ α₀ := fun h ↦ by
      have hval := congrArg JetOrderRange.val h
      simp [α₀, α₂] at hval
    have hmem₂ : α₂ ∈ (Finset.univ.erase α₀).erase α₁ :=
      Finset.mem_erase.mpr ⟨hne₂₁, Finset.mem_erase.mpr ⟨hne₂₀, Finset.mem_univ α₂⟩⟩
    rw [← Finset.add_sum_erase _ f hmem₂]
    have hempty : ((Finset.univ.erase α₀).erase α₁).erase α₂ = ∅ := by
      ext ⟨k, hk0, hk2⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_and]
      intro hk2_ne hk1_ne hk0_ne
      have hk0' : k ≠ 0 := fun h ↦ hk0_ne (JetOrderRange.ext h)
      have hk1' : k ≠ 1 := fun h ↦ hk1_ne (JetOrderRange.ext h)
      have hk2' : k ≠ 2 := fun h ↦ hk2_ne (JetOrderRange.ext h)
      omega
    rw [hempty, Finset.sum_empty, add_zero]
    dsimp only [f, α₂]
    rw [mul_comm]
  · let α₁ : JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 2) j) :=
      ⟨1, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩
    have hne₁₀ : α₁ ≠ α₀ := fun h ↦ by
      have hval := congrArg JetOrderRange.val h
      simp [α₀, α₁] at hval
    have hmem₁ : α₁ ∈ Finset.univ.erase α₀ :=
      Finset.mem_erase.mpr ⟨hne₁₀, Finset.mem_univ α₁⟩
    rw [← Finset.add_sum_erase _ f hmem₁]
    have hf₁ : f α₁ =
        Y ⟨j, ⟨2, Nat.cast_nonneg _,
            by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ *
          AdjointSensitivity.coordJacobian C.Fq Yq i
            ⟨j, ⟨1, Nat.cast_nonneg _,
              by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ := by
      dsimp only [f, α₁]
      rw [mul_comm]
    rw [hf₁, ← add_assoc]
    congr 1
    refine Finset.sum_eq_zero fun α hmem ↦ ?_
    rcases α with ⟨k, hk0, hk2⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hmem
    have hk1' : k ≠ 1 := fun h ↦ hmem.1 (JetOrderRange.ext h)
    have hk0' : k ≠ 0 := fun h ↦ hmem.2 (JetOrderRange.ext h)
    simp only [Pi.sub_apply, MultiIndex.const_apply] at hk2
    omega
  · exfalso
    omega
  · rw [add_zero]
    congr 1
    refine Finset.sum_eq_zero fun α hmem ↦ ?_
    rcases α with ⟨k, hk0, hk2⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hmem
    have hk0' : k ≠ 0 := fun h ↦ hmem (JetOrderRange.ext h)
    simp only [Pi.sub_apply, MultiIndex.const_apply] at hk2
    omega

/-- Equilibrium vanishing `∂_{y^j_{[2]}} F^i_v|_{y_s} = 0` (`\label{plan_manip_class}`,
`main.tex:213`), derived from `partial_y2_Fv_eqJet` and `partial_y1_Fq_eqJet`. -/
theorem partial_y2_Fv_eqJet_zero {p : ℕ} (C : ConfigFlatClassicalLC p)
    (i : Fin p) (j : Fin (p - 1)) (h3 : 3 ≤ C.R j) :
    AdjointSensitivity.coordJacobian C.Fv
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) i
      ⟨j, ⟨2, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ =
    0 := by
  rw [partial_y2_Fv_eqJet C i j h3, partial_y1_Fq_eqJet C i j h3]

/-- Lemma 1, eq.: the equilibrium Jacobian
`∂_{y_{[0, 3]}} (F_q, F_v)|_{y_s}` of any minimally underactuated configuration flat classical LC
system `C : ConfigFlatClassicalLC p` equals the block matrix
`[[∂_y F_q|_{y_s}, 0, ∂_{y_{[2]}} F_q|_{y_s}, 0],`
`[0, ∂_y F_q|_{y_s}, 0, ∂_{y_{[2]}} F_q|_{y_s}]]`. -/
theorem lem_2_jacobian_block_structure {p : ℕ} (C : ConfigFlatClassicalLC p) :
    classicalStateEqJacobian C = classicalStateEqBlockMatrix C := by
  ext r ⟨⟨α, hαlt⟩, j⟩
  have hRj2 : 2 ≤ C.R j := C.two_le_R j
  have hRj4 : C.R j ≤ 4 := C.R_le_four j
  rcases r with i | i
  · simp only [classicalStateEqJacobian_apply_inl, classicalStateEqBlockMatrix_apply_inl]
    match α with
    | 0 =>
      simp only [↓reduceIte]
      split_ifs with hα
      · rfl
      · exact (hα (C.zero_le_R_sub_two j)).elim
    | 1 =>
      simp only [one_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      split_ifs with hα
      · exact partial_y1_Fq_eqJet C i j
          (by simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega)
      · rfl
    | 2 =>
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, jacFq2_apply]
      split_ifs with hα h4 h4
      · rfl
      · exfalso; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega
      · exfalso; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega
      · rfl
    | 3 =>
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      split_ifs with hα
      · exfalso; simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega
      · rfl
  · simp only [classicalStateEqJacobian_apply_inr, classicalStateEqBlockMatrix_apply_inr]
    match α with
    | 0 =>
      simp only [zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat]
      split_ifs with hα
      · exact partial_y0_Fv_eqJet C i j
      · exact (hα (C.zero_le_R_sub_one j)).elim
    | 1 =>
      simp only [↓reduceIte]
      split_ifs with hα
      · exact partial_y1_Fv_eqJet C i j
      · exact (hα (C.one_le_R_sub_one j)).elim
    | 2 =>
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff]
      split_ifs with hα
      · exact partial_y2_Fv_eqJet_zero C i j
          (by simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega)
      · rfl
    | 3 =>
      simp only [Nat.reduceEqDiff, ↓reduceIte, jacFq2_apply]
      split_ifs with hα h4 h4
      · exact partial_y3_Fv_eqJet C i j h4
      · exfalso; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega
      · exfalso; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega
      · rfl

end Lemma1BlockStructure

end Papers.arxiv_2402_05023
