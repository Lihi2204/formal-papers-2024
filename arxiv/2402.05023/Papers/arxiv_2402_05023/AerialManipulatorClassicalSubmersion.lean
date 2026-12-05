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

public import Papers.arxiv_2402_05023.AerialManipulatorClassicalVerify

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equilibrium Submersion and Minimality of `R = (4, 4, 4)` for the Planar Aerial Manipulator

This module establishes the equilibrium Fréchet derivative of `aerialManipulatorPhi`, the
equilibrium submersion property of `(F_q, F_v)`, and the componentwise minimality of
`R = (4, 4, 4)` for the classical flat parameterization of the planar aerial manipulator of
Section 5.1 of `arXiv:2402.05023`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.hasFDerivAt_phi_eqJet`
* `Papers.arxiv_2402_05023.aerialManipulator_submersive_state`
* `Papers.arxiv_2402_05023.aerialManipulator_minimal_R`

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

private lemma two_le_r4_sub2_sub :
    ![2, 2, 2] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2 :=
  fun j ↦ by fin_cases j <;> decide

private lemma three_le_r4_sub1_sub :
    ![3, 3, 3] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_le_r4_sub1_sub :
    ![2, 2, 2] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_add1_le_r4_sub1_sub :
    ![2, 2, 2] + MultiIndex.const 3 1 ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide

private lemma r4_sub2_le_r4_sub1_sub :
    (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2 ≤
      (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide

private lemma r4_sub2_le_r4_sub : (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_le_r4_sub : (![2, 2, 2] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma le_two_of_mem_sub {j : Fin 3} : (![2, 2, 2] : MultiIndex 3) j = 2 := by
  fin_cases j <;> rfl

private lemma r4_apply_sub {j : Fin 3} : (![4, 4, 4] : MultiIndex 3) j = 4 := by
  fin_cases j <;> rfl

private lemma r4_sub1_apply_sub {j : Fin 3} :
    ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) j = 3 := by
  fin_cases j <;> rfl

private lemma eqJet_apply_sub {m : ℕ} {A B : MultiIndex m} (ys : Fin m → ℝ)
    (idx : JetIdx A B) : eqJet A B ys idx = if idx.2.1 = 0 then ys idx.1 else 0 := rfl

private lemma single_jet_apply {B : MultiIndex 3} (a b : JetIdx 0 B) :
    (Pi.single a (1 : ℝ) : JetSpace 0 B) b = if a.1 = b.1 ∧ a.2.1 = b.2.1 then 1 else 0 := by
  rcases a with ⟨k1, ⟨α1, _, _⟩⟩
  rcases b with ⟨k2, ⟨α2, _, _⟩⟩
  by_cases h : k1 = k2 ∧ α1 = α2
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [Pi.single_eq_of_ne (fun heq ↦
        h ⟨(congrArg Sigma.fst heq).symm, (congrArg (fun z ↦ z.2.1) heq).symm⟩),
      ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h'))]

private noncomputable def jetRestrictCLMSub {m : ℕ} {B B' : MultiIndex m} (h : B ≤ B') :
    JetSpace 0 B' →L[ℝ] JetSpace 0 B where
  toFun := jetRestrict le_rfl h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (contDiff_jetRestrict le_rfl h).continuous

end JetHelpers

section SubmersionAndMinimalR

private def jetIdx2PairEquiv : Fin 3 × Fin 3 ≃ JetIdx 0 ![2, 2, 2] where
  toFun p := ⟨p.1, ⟨p.2.1, Nat.cast_nonneg _, by
    have h2 : (![2, 2, 2] : MultiIndex 3) p.1 = 2 := le_two_of_mem_sub
    have := p.2.2; omega⟩⟩
  invFun idx := (idx.1, ⟨idx.2.1, by
    have := idx.2.2.2; have h2 : (![2, 2, 2] : MultiIndex 3) idx.1 = 2 := le_two_of_mem_sub
    omega⟩)
  left_inv _ := rfl
  right_inv _ := by rfl

/-- Exact Fréchet derivative of `aerialManipulatorPhi P` at the equilibrium jet
`eqJet 0 ![2, 2, 2] ys`. -/
theorem hasFDerivAt_phi_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    let p2 : JetIdx 0 ![2, 2, 2] → (JetSpace 0 ![2, 2, 2] →L[ℝ] ℝ) :=
      fun idx ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx
    HasFDerivAt (aerialManipulatorPhi P)
      (-(p2 ⟨2, ⟨0, by decide, by decide⟩⟩) -
        (1 / P.grav) • p2 ⟨0, ⟨2, by decide, by decide⟩⟩ -
        (P.cgOffset * Real.sin (ys 2) / P.grav) • p2 ⟨2, ⟨2, by decide, by decide⟩⟩)
      (eqJet 0 ![2, 2, 2] ys) := by
  intro p2
  let Y₂s := eqJet 0 ![2, 2, 2] ys
  have hnum0 : aerialManipulatorPhiNum P Y₂s = 0 := by
    change (0 : ℝ) + P.cgOffset * Real.sin (ys 2) * 0 + P.cgOffset * Real.cos (ys 2) * 0 ^ 2 = 0
    ring
  have hden0 : aerialManipulatorPhiDen P Y₂s = P.grav := by
    change (0 : ℝ) - P.cgOffset * Real.cos (ys 2) * 0 +
      P.cgOffset * Real.sin (ys 2) * 0 ^ 2 + P.grav = P.grav; ring
  have hp20 : HasFDerivAt (p2 ⟨2, ⟨0, by decide, by decide⟩⟩)
      (p2 ⟨2, ⟨0, by decide, by decide⟩⟩) Y₂s := ContinuousLinearMap.hasFDerivAt _
  have hnum_fd : HasFDerivAt (aerialManipulatorPhiNum P)
      (p2 ⟨0, ⟨2, by decide, by decide⟩⟩ +
        (P.cgOffset * Real.sin (ys 2)) • p2 ⟨2, ⟨2, by decide, by decide⟩⟩) Y₂s := by
    have hsin0 : HasFDerivAt (fun Y : JetSpace 0 ![2, 2, 2] ↦
        Real.sin (Y ⟨2, ⟨0, by decide, by decide⟩⟩))
        (Real.cos (ys 2) • p2 ⟨2, ⟨0, by decide, by decide⟩⟩) Y₂s := by
      change HasFDerivAt (Real.sin ∘ ⇑(p2 ⟨2, ⟨0, by decide, by decide⟩⟩)) _ Y₂s
      exact (Real.hasDerivAt_sin (ys 2)).comp_hasFDerivAt Y₂s hp20
    have h2 := (hsin0.const_mul P.cgOffset).mul
      (ContinuousLinearMap.hasFDerivAt (p2 ⟨2, ⟨2, by decide, by decide⟩⟩) (x := Y₂s))
    dsimp only [p2, ContinuousLinearMap.proj_apply] at h2
    have h22 : Y₂s ⟨2, ⟨2, by decide, by decide⟩⟩ = 0 := rfl
    have h20 : Y₂s ⟨2, ⟨0, by decide, by decide⟩⟩ = ys 2 := rfl
    rw [h22, h20, zero_smul, add_zero] at h2
    have hsq : HasFDerivAt (fun Y : JetSpace 0 ![2, 2, 2] ↦
        (Y ⟨2, ⟨1, by decide, by decide⟩⟩) ^ 2) (0 : JetSpace 0 ![2, 2, 2] →L[ℝ] ℝ) Y₂s := by
      have hp := (ContinuousLinearMap.hasFDerivAt
        (p2 ⟨2, ⟨1, by decide, by decide⟩⟩) (x := Y₂s)).pow 2
      dsimp only [p2, ContinuousLinearMap.proj_apply] at hp
      have h21 : Y₂s ⟨2, ⟨1, by decide, by decide⟩⟩ = 0 := rfl
      rw [h21] at hp; simpa using hp
    have hcos0 : HasFDerivAt (fun Y : JetSpace 0 ![2, 2, 2] ↦
        Real.cos (Y ⟨2, ⟨0, by decide, by decide⟩⟩))
        ((-Real.sin (ys 2)) • p2 ⟨2, ⟨0, by decide, by decide⟩⟩) Y₂s := by
      change HasFDerivAt (Real.cos ∘ ⇑(p2 ⟨2, ⟨0, by decide, by decide⟩⟩)) _ Y₂s
      exact (Real.hasDerivAt_cos (ys 2)).comp_hasFDerivAt Y₂s hp20
    have h3 := (hcos0.const_mul P.cgOffset).mul hsq
    have h21 : Y₂s ⟨2, ⟨1, by decide, by decide⟩⟩ = 0 := rfl
    rw [h21, sq, mul_zero, zero_smul, smul_zero, add_zero] at h3
    have hs := ((ContinuousLinearMap.hasFDerivAt
      (p2 ⟨0, ⟨2, by decide, by decide⟩⟩) (x := Y₂s)).add h2).add h3
    rw [add_zero] at hs; exact hs
  have hden_diff : DifferentiableAt ℝ (aerialManipulatorPhiDen P) Y₂s := by
    change DifferentiableAt ℝ (fun Y : JetSpace 0 ![2, 2, 2] ↦
      Y ⟨1, ⟨2, by decide, by decide⟩⟩ -
        P.cgOffset * Real.cos (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
          Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
        P.cgOffset * Real.sin (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
          (Y ⟨2, ⟨1, by decide, by decide⟩⟩) ^ 2 + P.grav) Y₂s
    fun_prop
  have hinv := (hasFDerivAt_inv (by rw [hden0]; exact P.grav_pos.ne')).comp Y₂s
    hden_diff.hasFDerivAt
  have hdiv_d : HasFDerivAt (fun Y ↦ aerialManipulatorPhiNum P Y / aerialManipulatorPhiDen P Y)
      ((1 / P.grav) • p2 ⟨0, ⟨2, by decide, by decide⟩⟩ +
        (P.cgOffset * Real.sin (ys 2) / P.grav) • p2 ⟨2, ⟨2, by decide, by decide⟩⟩) Y₂s := by
    have hmul := hnum_fd.mul hinv
    have hfn : (aerialManipulatorPhiNum P * (fun x ↦ x⁻¹) ∘ aerialManipulatorPhiDen P) =
        fun Y ↦ aerialManipulatorPhiNum P Y / aerialManipulatorPhiDen P Y :=
      funext fun _ ↦ (div_eq_mul_inv _ _).symm
    rw [hfn] at hmul
    refine hmul.congr_fderiv ?_
    ext U
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      smul_eq_mul, hnum0, hden0, zero_mul, zero_add, one_div]
    ring
  have harc := (Real.hasDerivAt_arctan
    (aerialManipulatorPhiNum P Y₂s / aerialManipulatorPhiDen P Y₂s)).comp_hasFDerivAt Y₂s hdiv_d
  have hphi_fd := ((hasFDerivAt_const (Real.pi / 2) Y₂s).sub hp20).sub harc
  refine hphi_fd.congr_fderiv ?_
  ext U
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul,
    hnum0, zero_div, sq, zero_sub]
  ring

private lemma fderiv_phiDot_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (V : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1)) :
    let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
    let Bv := (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1
    fderiv ℝ (fun Z : JetSpace 0 Bv ↦
        jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_r4_sub1_sub Z) 0)
      (eqJet 0 Bv ys) V =
      ∑ idx : JetIdx 0 ![2, 2, 2],
        fderiv ℝ (aerialManipulatorPhi P) (eqJet 0 ![2, 2, 2] ys) (Pi.single idx 1) *
          V ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
            have := idx.2.2.2; have h2 := le_two_of_mem_sub (j := idx.1)
            have hB : ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) idx.1 = 3 :=
              r4_sub1_apply_sub
            omega⟩⟩ := by
  intro phiVec Bv
  let Yvs := eqJet 0 Bv ys
  let Y₂s := eqJet 0 ![2, 2, 2] ys
  let π := jetRestrictCLMSub two_le_r4_sub1_sub
  have hπ_eq : π Yvs = Y₂s := rfl
  have hphi_cont : ContDiffAt ℝ ∞ (aerialManipulatorPhi P) Y₂s :=
    (smooth_aerialManipulatorPhi P).contDiffAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds (eqJet_mem_aerialManipulatorFlatDom2 P ys))
  have hterm : ∀ idx : JetIdx 0 ![2, 2, 2],
      HasFDerivAt (fun Z : JetSpace 0 Bv ↦
        fderiv ℝ (aerialManipulatorPhi P) (π Z) (Pi.single idx 1) *
          Z ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
            have := idx.2.2.2; have h2 := le_two_of_mem_sub (j := idx.1)
            have hB : Bv idx.1 = 3 := r4_sub1_apply_sub
            dsimp only [Bv] at hB ⊢; omega⟩⟩)
        (fderiv ℝ (aerialManipulatorPhi P) Y₂s (Pi.single idx 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
              have := idx.2.2.2; have h2 := le_two_of_mem_sub (j := idx.1)
              have hB : Bv idx.1 = 3 := r4_sub1_apply_sub
              dsimp only [Bv] at hB ⊢; omega⟩⟩) Yvs := by
    intro idx
    have hA_cont : ContDiffAt ℝ ∞
        (fun Z ↦ fderiv ℝ (aerialManipulatorPhi P) Z (Pi.single idx 1)) Y₂s :=
      (hphi_cont.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hA_diff : DifferentiableAt ℝ
        (fun Z ↦ fderiv ℝ (aerialManipulatorPhi P) (π Z) (Pi.single idx 1)) Yvs := by
      change DifferentiableAt ℝ
        ((fun Z ↦ fderiv ℝ (aerialManipulatorPhi P) Z (Pi.single idx 1)) ∘ π) Yvs
      exact (hA_cont.differentiableAt (by simp)).comp Yvs π.differentiableAt
    let nextIdx : JetIdx 0 Bv := ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
      have := idx.2.2.2; have h2 := le_two_of_mem_sub (j := idx.1)
      have hB : Bv idx.1 = 3 := r4_sub1_apply_sub
      dsimp only [Bv] at hB ⊢; omega⟩⟩
    let p : JetSpace 0 Bv →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) nextIdx
    have hprod := hA_diff.hasFDerivAt.mul (ContinuousLinearMap.hasFDerivAt p)
    have hp0 : p Yvs = 0 := rfl
    rw [hp0, zero_smul, add_zero, hπ_eq] at hprod
    exact hprod
  have hsum := HasFDerivAt.fun_sum fun idx (_ : idx ∈ Finset.univ) ↦ hterm idx
  have hfn : (fun Z : JetSpace 0 Bv ↦
      jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_r4_sub1_sub Z) 0) =
      fun Z ↦ ∑ idx : JetIdx 0 ![2, 2, 2],
        fderiv ℝ (aerialManipulatorPhi P) (π Z) (Pi.single idx 1) *
          Z ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
            have := idx.2.2.2; have h2 := le_two_of_mem_sub (j := idx.1)
            have hB : Bv idx.1 = 3 := r4_sub1_apply_sub
            dsimp only [Bv] at hB ⊢; omega⟩⟩ := by
    ext Z
    rw [jetTotalDeriv_def, jetRestrict_comp, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [AdjointSensitivity.coordJacobian_apply]
    rfl
  rw [hfn, hsum.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rfl

/-- Local equilibrium submersion of `(F_q, F_v)` at `eqJet 0 (![4, 4, 4] - 1) ys` for the
classical planar aerial manipulator parameterization. -/
theorem aerialManipulator_submersive_state (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    Function.Surjective (fderiv ℝ (fun Y : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) -
        MultiIndex.const 3 1) ↦
      (aerialManipulatorClassicalFq P (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
          simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y),
        aerialManipulatorClassicalFv P Y))
      (eqJet 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) ys)) := by
  let Bq : MultiIndex 3 := (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2
  let Bv : MultiIndex 3 := (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1
  let Yvs := eqJet 0 Bv ys
  let Yqs := eqJet 0 Bq ys
  let Y₂s := eqJet 0 ![2, 2, 2] ys
  let Y₃s := eqJet 0 ![3, 3, 3] ys
  let πv := jetRestrictCLMSub three_le_r4_sub1_sub
  let πq := jetRestrictCLMSub two_le_r4_sub2_sub
  let πvq := jetRestrictCLMSub r4_sub2_le_r4_sub1_sub
  have hFq_cd : ContDiffAt ℝ ∞ (aerialManipulatorClassicalFq P) Yqs :=
    (smooth_aerialManipulatorClassicalFq P).contDiffAt
      (((isOpen_aerialManipulatorFlatDom2 P).preimage
        (contDiff_jetRestrict le_rfl two_le_r4_sub2_sub).continuous).mem_nhds
        (by change jetRestrict le_rfl two_le_r4_sub2_sub (eqJet 0 Bq ys) ∈
              aerialManipulatorFlatDom2 P
            rw [jetRestrict_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom2 P ys))
  have hFv_cd : ContDiffAt ℝ ∞ (aerialManipulatorClassicalFv P) Yvs :=
    (smooth_aerialManipulatorClassicalFv P).contDiffAt
      (((isOpen_aerialManipulatorFlatDom3 P).preimage
        (contDiff_jetRestrict le_rfl three_le_r4_sub1_sub).continuous).mem_nhds
        (by change jetRestrict le_rfl three_le_r4_sub1_sub (eqJet 0 Bv ys) ∈
              aerialManipulatorFlatDom3 P
            rw [jetRestrict_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom3 P ys))
  have hFq_diff := hFq_cd.differentiableAt (by decide)
  have hFv_diff := hFv_cd.differentiableAt (by decide)
  have hfq2 := hasFDerivAt_aerialManipulatorFqTilde_eqJet P ys
  have hphi2 := hasFDerivAt_phi_eqJet P ys
  have hfv3 : DifferentiableAt ℝ (aerialManipulatorFvTilde P) Y₃s :=
    ((smooth_aerialManipulatorFvTilde P).differentiableOn (by decide) Y₃s
      (eqJet_mem_aerialManipulatorFlatDom3 P ys)).differentiableAt
      ((isOpen_aerialManipulatorFlatDom3 P).mem_nhds (eqJet_mem_aerialManipulatorFlatDom3 P ys))
  intro ⟨dq, dv⟩
  let V : JetSpace 0 Bv := fun idx ↦
    if idx.1 = 0 ∧ idx.2.1 = 0 then dq 0 + P.re * (dq 3 + dq 2)
    else if idx.1 = 1 ∧ idx.2.1 = 0 then dq 1
    else if idx.1 = 2 ∧ idx.2.1 = 0 then dq 2
    else if idx.1 = 0 ∧ idx.2.1 = 2 then -P.grav * (dq 3 + dq 2)
    else if idx.1 = 0 ∧ idx.2.1 = 1 then dv 0 + P.re * (dv 3 + dv 2)
    else if idx.1 = 1 ∧ idx.2.1 = 1 then dv 1
    else if idx.1 = 2 ∧ idx.2.1 = 1 then dv 2
    else if idx.1 = 0 ∧ idx.2.1 = 3 then -P.grav * (dv 3 + dv 2)
    else 0
  refine ⟨V, ?_⟩
  have hpair := ((hFq_diff.hasFDerivAt.comp Yvs πvq.hasFDerivAt).prodMk
    hFv_diff.hasFDerivAt).fderiv
  change fderiv ℝ (fun Y ↦ ((aerialManipulatorClassicalFq P ∘ ⇑πvq) Y,
      aerialManipulatorClassicalFv P Y)) Yvs V = (dq, dv)
  rw [hpair, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
  have hV_fq : fderiv ℝ (aerialManipulatorClassicalFq P) Yqs (πvq V) = dq := by
    let π2 := πq.comp πvq
    have hπq_eq : πq Yqs = Y₂s := rfl
    have hfq_pi : ∀ i, fderiv ℝ (aerialManipulatorClassicalFq P) Yqs (πvq V) i =
        fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFq P Z i) Yqs (πvq V) := fun i ↦ by
      rw [fderiv_pi (fun k ↦ differentiableAt_pi.mp hFq_diff k)]; rfl
    ext i; rw [hfq_pi i]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · have hc : (fun Z ↦ aerialManipulatorClassicalFq P Z 0) =
          (fun W ↦ aerialManipulatorFqTilde P W 0) ∘ πq := by
        ext Z; rw [aerialManipulatorClassicalFq_eq]; rfl
      have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 3)).hasFDerivAt.comp
        Y₂s hfq2
      have h0_fd : fderiv ℝ (fun W ↦ aerialManipulatorFqTilde P W 0) Y₂s = _ := h0.fderiv
      rw [hc, fderiv_comp Yqs (by rw [hπq_eq]; exact h0.differentiableAt) πq.differentiableAt,
        ContinuousLinearMap.comp_apply, πq.fderiv, hπq_eq, h0_fd]
      change (π2 V) ⟨0, ⟨0, by decide, by decide⟩⟩ +
        aerialManipulatorAlpha P (ys 2) * (π2 V) ⟨0, ⟨2, by decide, by decide⟩⟩ +
        aerialManipulatorBeta P (ys 2) * (π2 V) ⟨2, ⟨2, by decide, by decide⟩⟩ = dq 0
      change V ⟨0, ⟨0, by decide, by decide⟩⟩ + (P.re / P.grav) * V ⟨0, ⟨2, by decide, by decide⟩⟩ +
        (P.re * P.cgOffset * Real.sin (ys 2) / P.grav) * V ⟨2, ⟨2, by decide, by decide⟩⟩ = dq 0
      simp [V]; field_simp [P.grav_pos.ne']; ring
    · have hc : (fun Z ↦ aerialManipulatorClassicalFq P Z 1) =
          (fun W ↦ aerialManipulatorFqTilde P W 1) ∘ πq := by
        ext Z; rw [aerialManipulatorClassicalFq_eq]; rfl
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 3)).hasFDerivAt.comp
        Y₂s hfq2
      have h1_fd : fderiv ℝ (fun W ↦ aerialManipulatorFqTilde P W 1) Y₂s = _ := h1.fderiv
      rw [hc, fderiv_comp Yqs (by rw [hπq_eq]; exact h1.differentiableAt) πq.differentiableAt,
        ContinuousLinearMap.comp_apply, πq.fderiv, hπq_eq, h1_fd]
      change V ⟨1, ⟨0, by decide, by decide⟩⟩ = dq 1; simp [V]
    · have hc : (fun Z ↦ aerialManipulatorClassicalFq P Z 2) =
          (fun W ↦ aerialManipulatorFqTilde P W 2) ∘ πq := by
        ext Z; rw [aerialManipulatorClassicalFq_eq]; rfl
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (2 : Fin 3)).hasFDerivAt.comp
        Y₂s hfq2
      have h2_fd : fderiv ℝ (fun W ↦ aerialManipulatorFqTilde P W 2) Y₂s = _ := h2.fderiv
      rw [hc, fderiv_comp Yqs (by rw [hπq_eq]; exact h2.differentiableAt) πq.differentiableAt,
        ContinuousLinearMap.comp_apply, πq.fderiv, hπq_eq, h2_fd]
      change V ⟨2, ⟨0, by decide, by decide⟩⟩ = dq 2; simp [V]
    · have hc : (fun Z ↦ aerialManipulatorClassicalFq P Z 3) = aerialManipulatorPhi P ∘ πq := by
        ext Z; rw [aerialManipulatorClassicalFq_eq]; rfl
      rw [hc, fderiv_comp Yqs (by rw [hπq_eq]; exact hphi2.differentiableAt) πq.differentiableAt,
        ContinuousLinearMap.comp_apply, πq.fderiv, hπq_eq, hphi2.fderiv]
      simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      change -V ⟨2, ⟨0, by decide, by decide⟩⟩ -
        (1 / P.grav) * V ⟨0, ⟨2, by decide, by decide⟩⟩ -
        (P.cgOffset * Real.sin (ys 2) / P.grav) * V ⟨2, ⟨2, by decide, by decide⟩⟩ = dq 3
      simp [V]; field_simp [P.grav_pos.ne']; ring
  have hV_fv : fderiv ℝ (aerialManipulatorClassicalFv P) Yvs V = dv := by
    have hπv_eq : πv Yvs = Y₃s := rfl
    have hfv_pi : ∀ i, fderiv ℝ (aerialManipulatorClassicalFv P) Yvs V i =
        fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFv P Z i) Yvs V := fun i ↦ by
      rw [fderiv_pi (fun k ↦ differentiableAt_pi.mp hFv_diff k)]; rfl
    ext i; rw [hfv_pi i]
    have hfv_comp : ∀ (k : Fin 3),
        fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFv P Z (Fin.castLT k (by omega))) Yvs V =
          ∑ idx : JetIdx 0 ![2, 2, 2],
            AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) Y₂s k idx *
              (πv V) (stepIdx23 idx) := fun k ↦ by
      have hc : (fun Z ↦ aerialManipulatorClassicalFv P Z (Fin.castLT k (by omega))) =
          (fun W ↦ aerialManipulatorFvTilde P W k) ∘ πv := by
        ext Z; rw [aerialManipulatorClassicalFv_eq]; fin_cases k <;> rfl
      rw [hc, fderiv_comp Yvs (by rw [hπv_eq]; exact differentiableAt_pi.mp hfv3 k)
          πv.differentiableAt, ContinuousLinearMap.comp_apply, πv.fderiv, hπv_eq]
      exact fderiv_aerialManipulatorFvTilde_eqJet P ys k (πv V)
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · rw [show (0 : Fin 4) = Fin.castLT (0 : Fin 3) (by omega) from rfl, hfv_comp 0,
        ← jetIdx2PairEquiv.sum_comp]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, jetIdx2PairEquiv, Equiv.coe_fn_mk,
        Y₂s, coordJacobian_aerialManipulatorFqTilde_eqJet, Fin.val_zero, Fin.val_one, Fin.val_two]
      change (1 * V ⟨0, ⟨1, by decide, by decide⟩⟩ + 0 * V ⟨0, ⟨2, by decide, by decide⟩⟩ +
          aerialManipulatorAlpha P (ys 2) * V ⟨0, ⟨3, by decide, by decide⟩⟩) +
        (0 * V ⟨1, ⟨1, by decide, by decide⟩⟩ + 0 * V ⟨1, ⟨2, by decide, by decide⟩⟩ +
          0 * V ⟨1, ⟨3, by decide, by decide⟩⟩) +
        (0 * V ⟨2, ⟨1, by decide, by decide⟩⟩ + 0 * V ⟨2, ⟨2, by decide, by decide⟩⟩ +
          aerialManipulatorBeta P (ys 2) * V ⟨2, ⟨3, by decide, by decide⟩⟩) = dv 0
      simp [V, aerialManipulatorAlpha_apply, aerialManipulatorBeta_apply]
      field_simp [P.grav_pos.ne']; ring
    · rw [show (1 : Fin 4) = Fin.castLT (1 : Fin 3) (by omega) from rfl, hfv_comp 1,
        ← jetIdx2PairEquiv.sum_comp]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, jetIdx2PairEquiv, Equiv.coe_fn_mk,
        Y₂s, coordJacobian_aerialManipulatorFqTilde_eqJet, Fin.val_zero, Fin.val_one, Fin.val_two,
        ↓reduceIte, Fin.isValue, one_ne_zero, zero_mul, add_zero, OfNat.ofNat_ne_zero, and_false,
        one_mul, zero_add, Fin.reduceEq, Fin.reduceCastLT]
      change V ⟨1, ⟨1, by decide, by decide⟩⟩ = dv 1; simp [V]
    · rw [show (2 : Fin 4) = Fin.castLT (2 : Fin 3) (by omega) from rfl, hfv_comp 2,
        ← jetIdx2PairEquiv.sum_comp]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, jetIdx2PairEquiv, Equiv.coe_fn_mk,
        Y₂s, coordJacobian_aerialManipulatorFqTilde_eqJet, Fin.val_zero, Fin.val_one, Fin.val_two,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, one_ne_zero, add_zero,
        OfNat.ofNat_ne_zero, and_false, one_mul, zero_add, Fin.reduceCastLT]
      change V ⟨2, ⟨1, by decide, by decide⟩⟩ = dv 2; simp [V]
    · have h3_eq : (fun Z ↦ aerialManipulatorClassicalFv P Z 3) = fun Z ↦
          jetTotalDeriv (fun W ↦ ![aerialManipulatorPhi P W])
            (jetRestrict le_rfl two_add1_le_r4_sub1_sub Z) 0 := by
        ext Z; rw [aerialManipulatorClassicalFv_eq]; rfl
      rw [h3_eq, fderiv_phiDot_eqJet P ys V, hphi2.fderiv, ← jetIdx2PairEquiv.sum_comp]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, jetIdx2PairEquiv, Equiv.coe_fn_mk,
        sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        single_jet_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp [V]; field_simp [P.grav_pos.ne']; ring
  exact Prod.ext hV_fq hV_fv

private lemma fderiv_phi_single_ne_zero_of_hasDerivAt {P : AerialManipulatorParams}
    {W v : JetSpace 0 ![2, 2, 2]} (hW : W ∈ aerialManipulatorFlatDom2 P)
    {d : ℝ} (hd0 : d ≠ 0)
    (hderiv : HasDerivAt (fun t : ℝ ↦ aerialManipulatorPhi P (W + t • v)) d 0) :
    fderiv ℝ (aerialManipulatorPhi P) W v ≠ 0 := by
  have hphi_diff : DifferentiableAt ℝ (aerialManipulatorPhi P) W :=
    ((smooth_aerialManipulatorPhi P).differentiableOn (by decide) W hW).differentiableAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hW)
  have hline : HasDerivAt (fun t : ℝ ↦ W + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add W
  have hchain : HasDerivAt (aerialManipulatorPhi P ∘ fun t : ℝ ↦ W + t • v)
      (fderiv ℝ (aerialManipulatorPhi P) W v) 0 :=
    hphi_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [hchain.unique hderiv]; exact hd0

/-- Minimality of each component `R j = 4` (`j = 0, 1, 2`) near equilibrium `eqJet 0 ![4, 4, 4] ys`:
`(F_q, F_v, F_u)` cannot simultaneously have vanishing partial derivatives with respect to
`y^j_{[2]}`, `y^j_{[3]}`, and `y^j_{[4]}` on any neighborhood of equilibrium. -/
theorem aerialManipulator_minimal_R (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (j : Fin 3) :
    ¬ (∀ᶠ Y in 𝓝 (eqJet 0 (![4, 4, 4] : MultiIndex 3) ys),
      (∀ i, AdjointSensitivity.coordJacobian (aerialManipulatorClassicalFq P)
        (jetRestrict le_rfl (Pi.le_def.mpr fun k ↦ by
          simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y) i
        ⟨j, ⟨((![4, 4, 4] : MultiIndex 3) j - 2).toNat, Nat.cast_nonneg _, by
          have h4 : (![4, 4, 4] : MultiIndex 3) j = 4 := by
            match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
          simp only [Pi.sub_apply, MultiIndex.const_apply, h4]; decide⟩⟩ = 0) ∧
      (∀ i, AdjointSensitivity.coordJacobian (aerialManipulatorClassicalFv P)
        (jetRestrict le_rfl (Pi.le_def.mpr fun k ↦ by
          simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y) i
        ⟨j, ⟨((![4, 4, 4] : MultiIndex 3) j - 1).toNat, Nat.cast_nonneg _, by
          have h4 : (![4, 4, 4] : MultiIndex 3) j = 4 := by
            match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
          simp only [Pi.sub_apply, MultiIndex.const_apply, h4]; decide⟩⟩ = 0) ∧
      (∀ l, AdjointSensitivity.coordJacobian (aerialManipulatorClassicalFu P) Y l
        ⟨j, ⟨((![4, 4, 4] : MultiIndex 3) j).toNat, Nat.cast_nonneg _, by
          have h4 : (![4, 4, 4] : MultiIndex 3) j = 4 := by
            match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
          simp only [h4]; decide⟩⟩ = 0)) := by
  intro hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  let Yeq := eqJet 0 (![4, 4, 4] : MultiIndex 3) ys
  let Weq := eqJet 0 ![2, 2, 2] ys
  let πq := jetRestrictCLMSub two_le_r4_sub2_sub
  have hdom_eq : jetRestrict le_rfl two_le_r4_sub Yeq ∈ aerialManipulatorFlatDom2 P := by
    change jetRestrict le_rfl two_le_r4_sub (eqJet 0 ![4, 4, 4] ys) ∈ aerialManipulatorFlatDom2 P
    rw [jetRestrict_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom2 P ys
  have hFq_phi : ∀ (Y : JetSpace 0 ![4, 4, 4])
      (hj2 : (2 : ℤ) ≤ ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) j),
      jetRestrict le_rfl two_le_r4_sub Y ∈ aerialManipulatorFlatDom2 P →
      Y ∈ Metric.ball Yeq r →
      fderiv ℝ (aerialManipulatorPhi P) (jetRestrict le_rfl two_le_r4_sub Y)
        (Pi.single ⟨j, ⟨2, Nat.cast_nonneg _, by
          have := le_two_of_mem_sub (j := j); omega⟩⟩ 1) = 0 := by
    intro Y hj2 hdom hY
    have hcj := (hball hY).1 3
    have hidx : ((![4, 4, 4] : MultiIndex 3) j - 2).toNat = 2 := by
      have h := r4_apply_sub (j := j); simp only [h]; decide
    rw [AdjointSensitivity.coordJacobian_apply] at hcj
    have hcomp : (fun Z ↦ aerialManipulatorClassicalFq P Z 3) = aerialManipulatorPhi P ∘ πq := by
      ext Z; rw [aerialManipulatorClassicalFq_eq]; rfl
    have hphi_diff : DifferentiableAt ℝ (aerialManipulatorPhi P)
        (jetRestrict le_rfl two_le_r4_sub Y) :=
      ((smooth_aerialManipulatorPhi P).differentiableOn (by decide) _ hdom).differentiableAt
        ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hdom)
    have hπ_arg : πq (jetRestrict le_rfl r4_sub2_le_r4_sub Y) =
        jetRestrict le_rfl two_le_r4_sub Y := rfl
    rw [hcomp, fderiv_comp _ (by rw [hπ_arg]; exact hphi_diff) πq.differentiableAt,
      ContinuousLinearMap.comp_apply, πq.fderiv, hπ_arg] at hcj
    have hpi : Pi.single (⟨j, ⟨2, Nat.cast_nonneg _, by
          have := le_two_of_mem_sub (j := j); omega⟩⟩ : JetIdx 0 ![2, 2, 2]) (1 : ℝ) =
        πq (Pi.single ⟨j, ⟨((![4, 4, 4] : MultiIndex 3) j - 2).toNat, Nat.cast_nonneg _, by
          have h := r4_apply_sub (j := j)
          simp only [Pi.sub_apply, MultiIndex.const_apply, h]; decide⟩⟩ 1) := by
      ext ⟨k, ⟨α, h0, h2⟩⟩
      change (Pi.single _ (1 : ℝ) : JetSpace 0 ![2, 2, 2]) ⟨k, ⟨α, h0, h2⟩⟩ =
        (Pi.single ⟨j, ⟨((![4, 4, 4] : MultiIndex 3) j - 2).toNat, Nat.cast_nonneg _, by
          have h := r4_apply_sub (j := j)
          simp only [Pi.sub_apply, MultiIndex.const_apply, h]; decide⟩⟩ (1 : ℝ) :
          JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2))
          ⟨k, ⟨α, h0, h2.trans (two_le_r4_sub2_sub k)⟩⟩
      rcases eq_or_ne k j with rfl | hkj
      · rcases eq_or_ne α 2 with rfl | hα2
        · have heq1 : (⟨k, ⟨2, h0, h2⟩⟩ : JetIdx 0 ![2, 2, 2]) = ⟨k, ⟨2, Nat.cast_nonneg _, by
              have := le_two_of_mem_sub (j := k); omega⟩⟩ := rfl
          have heq2 : (⟨k, ⟨2, h0, h2.trans (two_le_r4_sub2_sub k)⟩⟩ :
              JetIdx 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2)) =
              ⟨k, ⟨((![4, 4, 4] : MultiIndex 3) k - 2).toNat, Nat.cast_nonneg _, by
                have h := r4_apply_sub (j := k)
                simp only [Pi.sub_apply, MultiIndex.const_apply, h]; decide⟩⟩ :=
            Sigma.ext rfl (heq_of_eq (JetOrderRange.ext hidx.symm))
          rw [heq1, heq2, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (fun h ↦ hα2 (congrArg (fun z ↦ z.2.1) h)),
            Pi.single_eq_of_ne (fun h ↦ hα2 (by
              have := congrArg (fun z ↦ z.2.1) h; simp only at this; omega))]
      · rw [Pi.single_eq_of_ne (fun h ↦ hkj (congrArg Sigma.fst h)),
          Pi.single_eq_of_ne (fun h ↦ hkj (congrArg Sigma.fst h))]
    rw [hpi, hcj]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · have h0 := hFq_phi Yeq (by decide) hdom_eq (Metric.mem_ball_self hr)
    change fderiv ℝ (aerialManipulatorPhi P)
      (jetRestrict le_rfl two_le_r4_sub (eqJet 0 ![4, 4, 4] ys)) _ = 0 at h0
    rw [jetRestrict_eqJet, (hasFDerivAt_phi_eqJet P ys).fderiv] at h0
    simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      single_jet_apply] at h0
    have hz : -(1 / P.grav) = 0 := by simpa using h0
    exact (neg_ne_zero.mpr (one_div_ne_zero P.grav_pos.ne')) hz
  · let ε := min (r / 2) 1
    have hε_pos : 0 < ε := lt_min (half_pos hr) one_pos
    have hε_lt : ε < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    let δ : JetSpace 0 ![4, 4, 4] := ε • Pi.single ⟨0, ⟨2, by decide, by decide⟩⟩ (1 : ℝ)
    let Y := Yeq + δ
    have hY_ball : Y ∈ Metric.ball Yeq r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [δ, norm_smul, Pi.norm_single, abs_of_pos hε_pos] using hε_lt
    let W := jetRestrict le_rfl two_le_r4_sub Y
    have hW_eq : ∀ idx : JetIdx 0 ![2, 2, 2],
        W idx = Weq idx + if idx.1 = 0 ∧ idx.2.1 = 2 then ε else 0 := by
      rintro ⟨k, ⟨α, h0, h2⟩⟩
      change Yeq ⟨k, ⟨α, h0, h2.trans (two_le_r4_sub k)⟩⟩ +
        ε * (Pi.single ⟨0, ⟨2, by decide, by decide⟩⟩ (1 : ℝ) : JetSpace 0 ![4, 4, 4])
          ⟨k, ⟨α, h0, h2.trans (two_le_r4_sub k)⟩⟩ = _
      rw [single_jet_apply]
      have heq_y : Yeq ⟨k, ⟨α, h0, h2.trans (two_le_r4_sub k)⟩⟩ = Weq ⟨k, ⟨α, h0, h2⟩⟩ := rfl
      rw [heq_y]; by_cases hk : k = 0 <;> by_cases hα : α = 2
      · subst hk; subst hα; simp
      all_goals simp [hk, hα, eq_comm]
    have hW_dom : W ∈ aerialManipulatorFlatDom2 P := by
      change 0 < aerialManipulatorPhiDen P W
      rw [aerialManipulatorPhiDen_def]; simp [hW_eq, Weq, eqJet_apply_sub, P.grav_pos]
    have hzero := hFq_phi Y (by decide) hW_dom hY_ball
    let v : JetSpace 0 ![2, 2, 2] := Pi.single ⟨1, ⟨2, by decide, by decide⟩⟩ 1
    have hval : (fun t : ℝ ↦ aerialManipulatorPhi P (W + t • v)) =
        fun t ↦ Real.pi / 2 - ys 2 - Real.arctan (ε / (t + P.grav)) := by
      ext t
      have hnum : aerialManipulatorPhiNum P (W + t • v) = ε := by
        rw [aerialManipulatorPhiNum_def]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hW_eq,
          v, Weq, eqJet_apply_sub, Sigma.ext_iff]
      have hden : aerialManipulatorPhiDen P (W + t • v) = t + P.grav := by
        rw [aerialManipulatorPhiDen_def]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hW_eq,
          v, Weq, eqJet_apply_sub, Sigma.ext_iff]
      have h20 : (W + t • v) ⟨2, ⟨0, by decide, by decide⟩⟩ = ys 2 := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hW_eq, v, Weq, eqJet_apply_sub,
          Sigma.ext_iff]
      rw [aerialManipulatorPhi_def, h20, hnum, hden]
    have hdiv_d : HasDerivAt (fun t : ℝ ↦ ε / (t + P.grav)) (-(ε / P.grav ^ 2)) 0 := by
      have hden_d : HasDerivAt (fun t : ℝ ↦ t + P.grav) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).add_const P.grav
      convert (hden_d.inv (by simpa using P.grav_pos.ne')).const_mul ε using 1
      · ext t; exact div_eq_mul_inv ε (t + P.grav)
      · ring
    have harc := (Real.hasDerivAt_arctan (ε / (0 + P.grav))).comp 0 hdiv_d
    have hd_nz : -(1 / (1 + (ε / (0 + P.grav)) ^ 2) * -(ε / P.grav ^ 2)) ≠ 0 := by
      rw [zero_add]
      exact neg_ne_zero.mpr (mul_ne_zero (one_div_ne_zero (by positivity))
        (neg_ne_zero.mpr (div_ne_zero hε_pos.ne' (pow_ne_zero 2 P.grav_pos.ne'))))
    exact fderiv_phi_single_ne_zero_of_hasDerivAt hW_dom hd_nz
      (by rw [hval]; exact harc.const_sub (Real.pi / 2 - ys 2)) hzero
  · by_cases hsin : Real.sin (ys 2) = 0
    · let ε := min (r / 2) (Real.pi / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos Real.pi_pos)
      have hε_lt : ε < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      have hε_pi : ε < Real.pi :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
      let δ : JetSpace 0 ![4, 4, 4] := ε • Pi.single ⟨2, ⟨0, by decide, by decide⟩⟩ (1 : ℝ)
      let Y := Yeq + δ
      have hY_ball : Y ∈ Metric.ball Yeq r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        simpa [δ, norm_smul, Pi.norm_single, abs_of_pos hε_pos] using hε_lt
      let W := jetRestrict le_rfl two_le_r4_sub Y
      have hW_eq : ∀ idx : JetIdx 0 ![2, 2, 2],
          W idx = Weq idx + if idx.1 = 2 ∧ idx.2.1 = 0 then ε else 0 := by
        rintro ⟨k, ⟨α, h0, h2⟩⟩
        change Yeq ⟨k, ⟨α, h0, h2.trans (two_le_r4_sub k)⟩⟩ +
          ε * (Pi.single ⟨2, ⟨0, by decide, by decide⟩⟩ (1 : ℝ) : JetSpace 0 ![4, 4, 4])
            ⟨k, ⟨α, h0, h2.trans (two_le_r4_sub k)⟩⟩ = _
        rw [single_jet_apply]
        have heq_y : Yeq ⟨k, ⟨α, h0, h2.trans (two_le_r4_sub k)⟩⟩ = Weq ⟨k, ⟨α, h0, h2⟩⟩ := rfl
        rw [heq_y]; by_cases hk : k = 2 <;> by_cases hα : α = 0
        · subst hk; subst hα; simp
        all_goals simp [hk, hα, eq_comm]
      have hW_dom : W ∈ aerialManipulatorFlatDom2 P := by
        change 0 < aerialManipulatorPhiDen P W
        rw [aerialManipulatorPhiDen_def]; simp [hW_eq, Weq, eqJet_apply_sub, P.grav_pos]
      have hzero := hFq_phi Y (by decide) hW_dom hY_ball
      let v : JetSpace 0 ![2, 2, 2] := Pi.single ⟨2, ⟨2, by decide, by decide⟩⟩ 1
      have hval : (fun t : ℝ ↦ aerialManipulatorPhi P (W + t • v)) =
          fun t ↦ Real.pi / 2 - (ys 2 + ε) -
            Real.arctan ((P.cgOffset * Real.sin (ys 2 + ε) * t) /
              (-P.cgOffset * Real.cos (ys 2 + ε) * t + P.grav)) := by
        ext t
        have hnum : aerialManipulatorPhiNum P (W + t • v) =
            P.cgOffset * Real.sin (ys 2 + ε) * t := by
          rw [aerialManipulatorPhiNum_def]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hW_eq,
            v, Weq, eqJet_apply_sub, Sigma.ext_iff, JetOrderRange.ext_iff]
        have hden : aerialManipulatorPhiDen P (W + t • v) =
            -P.cgOffset * Real.cos (ys 2 + ε) * t + P.grav := by
          rw [aerialManipulatorPhiDen_def]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hW_eq,
            v, Weq, eqJet_apply_sub, Sigma.ext_iff, JetOrderRange.ext_iff]
        have h20 : (W + t • v) ⟨2, ⟨0, by decide, by decide⟩⟩ = ys 2 + ε := by
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hW_eq, v, Weq, eqJet_apply_sub,
            Sigma.ext_iff, JetOrderRange.ext_iff]
        rw [aerialManipulatorPhi_def, h20, hnum, hden]
      have hnum_d : HasDerivAt (fun t : ℝ ↦ P.cgOffset * Real.sin (ys 2 + ε) * t)
          (P.cgOffset * Real.sin (ys 2 + ε)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (P.cgOffset * Real.sin (ys 2 + ε))
      have hden_d : HasDerivAt (fun t : ℝ ↦ -P.cgOffset * Real.cos (ys 2 + ε) * t + P.grav)
          (-P.cgOffset * Real.cos (ys 2 + ε)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
          (-P.cgOffset * Real.cos (ys 2 + ε))).add_const P.grav
      have hdiv_d : HasDerivAt (fun t : ℝ ↦ (P.cgOffset * Real.sin (ys 2 + ε) * t) /
            (-P.cgOffset * Real.cos (ys 2 + ε) * t + P.grav))
          (P.cgOffset * Real.sin (ys 2 + ε) / P.grav) 0 := by
        convert hnum_d.div hden_d (by simp [P.grav_pos.ne']) using 1
        field_simp [P.grav_pos.ne']; ring
      have harc := (Real.hasDerivAt_arctan ((P.cgOffset * Real.sin (ys 2 + ε) * 0) /
        (-P.cgOffset * Real.cos (ys 2 + ε) * 0 + P.grav))).comp 0 hdiv_d
      have hsin_ne : Real.sin (ys 2 + ε) ≠ 0 := by
        rw [Real.sin_add, hsin, zero_mul, zero_add]
        have hcos_ne : Real.cos (ys 2) ≠ 0 := by
          have h1 := Real.sin_sq_add_cos_sq (ys 2)
          rw [hsin, sq, zero_mul, zero_add] at h1
          exact fun h ↦ by rw [h, sq, zero_mul] at h1; norm_num at h1
        exact mul_ne_zero hcos_ne (Real.sin_pos_of_pos_of_lt_pi hε_pos hε_pi).ne'
      have hd_nz : -(1 / (1 + ((P.cgOffset * Real.sin (ys 2 + ε) * 0) /
          (-P.cgOffset * Real.cos (ys 2 + ε) * 0 + P.grav)) ^ 2) *
          (P.cgOffset * Real.sin (ys 2 + ε) / P.grav)) ≠ 0 := by
        norm_num; exact ⟨⟨P.cgOffset_pos.ne', hsin_ne⟩, P.grav_pos.ne'⟩
      exact fderiv_phi_single_ne_zero_of_hasDerivAt hW_dom hd_nz
        (by rw [hval]; exact harc.const_sub (Real.pi / 2 - (ys 2 + ε))) hzero
    · have h0 := hFq_phi Yeq (by decide) hdom_eq (Metric.mem_ball_self hr)
      change fderiv ℝ (aerialManipulatorPhi P)
        (jetRestrict le_rfl two_le_r4_sub (eqJet 0 ![4, 4, 4] ys)) _ = 0 at h0
      rw [jetRestrict_eqJet, (hasFDerivAt_phi_eqJet P ys).fderiv] at h0
      simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        single_jet_apply] at h0
      have hz : -(P.cgOffset * Real.sin (ys 2) / P.grav) = 0 := by simpa using h0
      rw [neg_eq_zero, div_eq_zero_iff] at hz
      rcases hz with h1 | h2
      · exact absurd ((mul_eq_zero.mp h1).resolve_left P.cgOffset_pos.ne') hsin
      · exact P.grav_pos.ne' h2

end SubmersionAndMinimalR

end Papers.arxiv_2402_05023
