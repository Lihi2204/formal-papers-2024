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

public import Papers.arxiv_2402_05023.AerialManipulatorClassical

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dynamic Compatibility of the Classical Planar Aerial Manipulator Parameterization

This module verifies that the classical flat parameterization `(F_q, F_v, F_u)` with
`R = (4, 4, 4)` of the planar aerial manipulator (`arXiv:2402.05023`, Section 5.1) satisfies the
Euler–Lagrange dynamic compatibility `d/dt F_v = accelField (F_q) (F_v) (F_u)` on the open
order-4 flat jet domain `aerialManipulatorFlatDom4 P`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.aerialManipulator_accel_eq_Fu`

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

private lemma two_le_r4_sub2_v :
    ![2, 2, 2] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2 :=
  fun j ↦ by fin_cases j <;> decide

private lemma three_le_r4_sub1_v :
    ![3, 3, 3] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide

private lemma r4_sub1_le_r4_v :
    (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma r4_sub2_le_r4_v :
    (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma three_add1_le_r4_v :
    ![3, 3, 3] + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_add1_le_three_v :
    ![2, 2, 2] + MultiIndex.const 3 1 ≤ ![3, 3, 3] :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_add2_le_r4_v :
    ![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_add1_le_r4_v :
    ![2, 2, 2] + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma two_le_r4_v : (![2, 2, 2] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma three_le_r4_v : (![3, 3, 3] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma r4_sub1_add1_le_r4_v :
    ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private def jetStepVecV {m : ℕ} (B : MultiIndex m)
    (Y : JetSpace 0 (B + MultiIndex.const m 1)) : JetSpace 0 B :=
  fun idx ↦ Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
    by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩

private noncomputable def jetRestrictCLMV {m : ℕ} {B B' : MultiIndex m} (h : B ≤ B') :
    JetSpace 0 B' →L[ℝ] JetSpace 0 B where
  toFun := jetRestrict le_rfl h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (contDiff_jetRestrict le_rfl h).continuous

private lemma jetTotalDeriv_apply_of_hasFDerivAt_v {m : ℕ} {ι : Type*} {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + MultiIndex.const m 1)} {i : ι}
    {D : JetSpace 0 B →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun Z ↦ F Z i) D
      (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y)) :
    jetTotalDeriv F Y i = D (jetStepVecV B Y) := by
  rw [jetTotalDeriv_def, Matrix.mulVec, dotProduct]
  change ∑ idx : JetIdx 0 B,
      AdjointSensitivity.coordJacobian F
        (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y) i idx *
        jetStepVecV B Y idx = D (jetStepVecV B Y)
  simp_rw [AdjointSensitivity.coordJacobian_apply, hD.fderiv, mul_comm _ (jetStepVecV B Y _),
    ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1; exact (pi_eq_sum_univ' (jetStepVecV B Y)).symm

private lemma jetTotalDeriv_apply_eq_fderiv_v {m : ℕ} {ι : Type*} {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + MultiIndex.const m 1)} {i : ι} :
    jetTotalDeriv F Y i =
      fderiv ℝ (fun Z ↦ F Z i)
        (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y) (jetStepVecV B Y) := by
  by_cases hD : DifferentiableAt ℝ (fun Z ↦ F Z i)
      (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y)
  · exact jetTotalDeriv_apply_of_hasFDerivAt_v hD.hasFDerivAt
  · rw [jetTotalDeriv_def, Matrix.mulVec, dotProduct]
    simp_rw [AdjointSensitivity.coordJacobian_apply, fderiv_zero_of_not_differentiableAt hD,
      zero_apply, zero_mul, Finset.sum_const_zero]

private lemma contDiffOn_fderiv_eval_v {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (v : E) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ g x v) U := by
  have hun : ContDiffOn ℝ (∞ + 1) (Function.uncurry fun (_ : Unit) z ↦ g z) (Set.univ ×ˢ U) :=
    hg.comp contDiffOn_snd fun _ h ↦ h.2
  have hfd : ContDiffOn ℝ ∞ (fun p : Unit × E ↦ fderiv ℝ g p.2) (Set.univ ×ˢ U) :=
    hun.fderiv_right hU
  have hpair : ContDiffOn ℝ ∞ (fun x : E ↦ ((), x)) U := contDiffOn_const.prodMk contDiffOn_id
  exact (hfd.clm_apply contDiffOn_const).comp hpair fun x hx ↦ ⟨Set.mem_univ (), hx⟩

private lemma contDiffOn_jetTotalDeriv_v {m : ℕ} {ι : Type*} [Fintype ι]
    {B B' : MultiIndex m} (hBB' : B + MultiIndex.const m 1 ≤ B')
    {F : JetSpace 0 B → ι → ℝ} {U : Set (JetSpace 0 B)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun Y : JetSpace 0 B' ↦ jetTotalDeriv F (jetRestrict le_rfl hBB' Y))
      {Y : JetSpace 0 B' |
        jetRestrict le_rfl
          (fun j ↦ le_trans (le_add_of_nonneg_right zero_le_one) (hBB' j)) Y ∈ U} := by
  let hB : B ≤ B' := fun j ↦ le_trans (le_add_of_nonneg_right zero_le_one) (hBB' j)
  let π := jetRestrictCLMV hB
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
      (contDiffOn_fderiv_eval_v hU hFi (Pi.single idx 1)).comp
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

private lemma jetTotalDeriv_comp_restrict_v {m : ℕ} {ι : Type*} {B₁ B₂ : MultiIndex m}
    (h₁₂ : B₂ ≤ B₁) (h₂₁ : B₁ ≤ B₂)
    (hstep : B₁ + MultiIndex.const m 1 ≤ B₂ + MultiIndex.const m 1)
    (F : JetSpace 0 B₂ → (ι → ℝ)) (Y : JetSpace 0 (B₂ + MultiIndex.const m 1)) :
    jetTotalDeriv (fun Z : JetSpace 0 B₁ ↦ F (jetRestrict le_rfl h₁₂ Z))
        (jetRestrict le_rfl hstep Y) =
      jetTotalDeriv F Y := by
  let π := jetRestrictCLMV h₁₂
  let π_inv := jetRestrictCLMV h₂₁
  have hcomp_id : ∀ Z : JetSpace 0 B₂, π (π_inv Z) = Z := fun _ ↦ rfl
  have hstep_pt : π (jetStepVecV B₁ (jetRestrict le_rfl hstep Y)) = jetStepVecV B₂ Y := by
    ext ⟨j, ⟨α, h0, h2⟩⟩; rfl
  have harg_pt : π (jetRestrict le_rfl (MultiIndex.le_add_const B₁ one_pos.le)
      (jetRestrict le_rfl hstep Y)) =
      jetRestrict le_rfl (MultiIndex.le_add_const B₂ one_pos.le) Y := rfl
  ext i
  rw [jetTotalDeriv_apply_eq_fderiv_v, jetTotalDeriv_apply_eq_fderiv_v]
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

private lemma jetTotalDeriv_phiVec_restrict_step_v {P : AerialManipulatorParams}
    (Y : JetSpace 0 ![4, 4, 4]) :
    let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
    let dphiFn : JetSpace 0 ![3, 3, 3] → ℝ :=
      fun W₃ ↦ jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_three_v W₃) 0
    fderiv ℝ dphiFn (jetRestrict le_rfl three_le_r4_v Y)
        (jetStepVecV ![3, 3, 3] (jetRestrict le_rfl three_add1_le_r4_v Y)) =
      jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl two_add2_le_r4_v Y) 0 := by
  intro phiVec dphiFn
  have h1_le_3 : ![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ) ≤ ![3, 3, 3] :=
    fun j ↦ by fin_cases j <;> decide
  have h3_le_1 : ![3, 3, 3] ≤ ![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ) :=
    fun j ↦ by fin_cases j <;> decide
  have h4_le_11 : (![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ)) + MultiIndex.const 3 1 ≤
      ![3, 3, 3] + MultiIndex.const 3 1 :=
    fun j ↦ by fin_cases j <;> decide
  have h01_eq : ∀ Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 ((1 : ℕ) : ℤ)),
      jetIterTotalDeriv 1 phiVec Z =
        jetTotalDeriv phiVec (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Z) := by
    intro Z
    rw [jetIterTotalDeriv_succ]
    change jetTotalDeriv (fun W ↦ phiVec (jetRestrict le_rfl (MultiIndex.le_add_const _ le_rfl) W))
        (jetRestrict le_rfl (MultiIndex.add_const_add_one_le ![2, 2, 2] 0) Z) = _
    have h0_le : ![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ) ≤ ![2, 2, 2] :=
      fun j ↦ by fin_cases j <;> decide
    have hstep0 : (![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ)) + MultiIndex.const 3 1 ≤
        ![2, 2, 2] + MultiIndex.const 3 1 :=
      fun j ↦ by fin_cases j <;> decide
    rw [← jetTotalDeriv_comp_restrict_v (B₁ := ![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ))
      (B₂ := ![2, 2, 2]) (MultiIndex.le_add_const _ le_rfl) h0_le hstep0 phiVec
      (jetRestrict le_rfl (fun j ↦ by fin_cases j <;> decide) Z)]
    rfl
  have hdd_eq : jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl two_add2_le_r4_v Y) 0 =
      jetTotalDeriv (fun W₃ : JetSpace 0 ![3, 3, 3] ↦ ![dphiFn W₃])
        (jetRestrict le_rfl three_add1_le_r4_v Y) 0 := by
    rw [jetIterTotalDeriv_succ]
    have hfn : jetIterTotalDeriv 1 phiVec =
        fun Z ↦ ![dphiFn (jetRestrict le_rfl h3_le_1 Z)] := by
      ext Z j; fin_cases j; rw [h01_eq]; rfl
    have hc := congr_fun (jetTotalDeriv_comp_restrict_v h3_le_1 h1_le_3 h4_le_11
      (fun W₃ : JetSpace 0 ![3, 3, 3] ↦ ![dphiFn W₃])
      (jetRestrict le_rfl three_add1_le_r4_v Y)) 0
    rw [← hc]
    refine congr_fun (congr_arg₂ jetTotalDeriv hfn rfl) 0
  rw [hdd_eq, jetTotalDeriv_apply_eq_fderiv_v]; rfl

end JetHelpers

section CoriolisAndDynamics

private lemma coordGrad_const_v (q : Fin 4 → ℝ) (l : Fin 4) (c : ℝ) :
    AdjointSensitivity.coordGrad (fun _ : Fin 4 → ℝ ↦ c) q l = 0 := by
  rw [AdjointSensitivity.coordGrad_const]; rfl

private lemma coordGrad_sin2_v (q : Fin 4 → ℝ) (l : Fin 4) :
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

private lemma coordGrad_cos2_v (q : Fin 4 → ℝ) (l : Fin 4) :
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

private lemma coordGrad_sin32_v (q : Fin 4 → ℝ) (l : Fin 4) :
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

private lemma coordGrad_cos32_v (q : Fin 4 → ℝ) (l : Fin 4) :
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

private lemma coordGrad_cos3_v (q : Fin 4 → ℝ) (l : Fin 4) :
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

private lemma coriolisVec_aerialManipulator_rows_v (P : AerialManipulatorParams)
    (q v : Fin 4 → ℝ) :
    (aerialManipulatorClassicalMech P).coriolisVec q v 0 =
      (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos (q 2) * v 2 ^ 2 +
        P.mc * P.lc * Real.cos (q 3 + q 2) * (v 2 + v 3) ^ 2 ∧
    (aerialManipulatorClassicalMech P).coriolisVec q v 1 =
      (P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin (q 2) * v 2 ^ 2 +
        P.mc * P.lc * Real.sin (q 3 + q 2) * (v 2 + v 3) ^ 2 ∧
    (aerialManipulatorClassicalMech P).coriolisVec q v 2 =
      -P.mc * P.lg * P.lc * Real.sin (q 3) * (2 * v 2 + v 3) * v 3 := by
  let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
  let a2 := P.mc * P.lc
  have h00 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 0) q l = 0 :=
    fun l ↦ coordGrad_const_v q l P.totalMass
  have h01 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 1) q l = 0 :=
    fun l ↦ coordGrad_const_v q l 0
  have h11 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 1 1) q l = 0 :=
    fun l ↦ coordGrad_const_v q l P.totalMass
  have h33 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 3 3) q l = 0 :=
    fun l ↦ coordGrad_const_v q l (P.Jc + P.mc * P.lc ^ 2)
  have h02 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 2) q l =
      if l = 2 then a1 * Real.cos (q 2) + a2 * Real.cos (q 3 + q 2)
      else if l = 3 then a2 * Real.cos (q 3 + q 2) else 0 := fun l ↦ by
    have heq : (fun y ↦ aerialManipulatorMetric P y 0 2) = fun y ↦
        a1 * Real.sin (y 2) + a2 * Real.sin (y 3 + y 2) := rfl
    rw [heq, AdjointSensitivity.coordGrad_add (by fun_prop) (by fun_prop),
      AdjointSensitivity.coordGrad_const_mul _ (by fun_prop),
      AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordGrad_sin2_v, coordGrad_sin32_v]
    fin_cases l <;> simp
  have h03 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 0 3) q l =
      if l = 2 ∨ l = 3 then a2 * Real.cos (q 3 + q 2) else 0 := fun l ↦ by
    have heq : (fun y ↦ aerialManipulatorMetric P y 0 3) = fun y ↦ a2 * Real.sin (y 3 + y 2) := rfl
    rw [heq, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.smul_apply, smul_eq_mul, coordGrad_sin32_v]
    fin_cases l <;> simp
  have h12 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 1 2) q l =
      if l = 2 then a1 * Real.sin (q 2) + a2 * Real.sin (q 3 + q 2)
      else if l = 3 then a2 * Real.sin (q 3 + q 2) else 0 := fun l ↦ by
    have heq : (fun y ↦ aerialManipulatorMetric P y 1 2) = fun y ↦
        -a1 * Real.cos (y 2) - a2 * Real.cos (y 3 + y 2) := rfl
    rw [heq, AdjointSensitivity.coordGrad_sub (by fun_prop) (by fun_prop),
      AdjointSensitivity.coordGrad_const_mul _ (by fun_prop),
      AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordGrad_cos2_v, coordGrad_cos32_v]
    fin_cases l <;> simp
  have h13 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 1 3) q l =
      if l = 2 ∨ l = 3 then a2 * Real.sin (q 3 + q 2) else 0 := fun l ↦ by
    have heq : (fun y ↦ aerialManipulatorMetric P y 1 3) = fun y ↦
        -a2 * Real.cos (y 3 + y 2) := rfl
    rw [heq, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.smul_apply, smul_eq_mul, coordGrad_cos32_v]
    fin_cases l <;> simp
  have h22 : ∀ l, AdjointSensitivity.coordGrad (fun y ↦ aerialManipulatorMetric P y 2 2) q l =
      if l = 3 then -2 * P.mc * P.lg * P.lc * Real.sin (q 3) else 0 := fun l ↦ by
    let c₀ := P.Jg + P.Jc + P.mg * (P.lg / 2) ^ 2 + P.mc * (P.lg ^ 2 + P.lc ^ 2)
    have heq : (fun y ↦ aerialManipulatorMetric P y 2 2) = fun y ↦
        c₀ + (P.mc * (2 * P.lg * P.lc)) * Real.cos (y 3) := by
      ext y; simp [aerialManipulatorMetric_def, c₀]; ring
    rw [heq, AdjointSensitivity.coordGrad_add (by fun_prop) (by fun_prop),
      AdjointSensitivity.coordGrad_const, AdjointSensitivity.coordGrad_const_mul _ (by fun_prop)]
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, coordGrad_cos3_v]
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
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, coordGrad_cos3_v]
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
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [aerialManipulatorClassicalMech_metric, MechanicalLagrangian.coriolisVec_apply,
       Fin.sum_univ_four, hsymm 1 0, hsymm 2 0, hsymm 2 1, hsymm 3 0, hsymm 3 1, hsymm 3 2,
       h00, h01, h11, h33, h02, h03, h12, h13, h22, h23, a1, a2]
     norm_num; ring)

/-- Dynamic Euler–Lagrange compatibility `d/dt F_v = accelField (F_q) (F_v) (F_u)` for the
classical flat parameterization of the planar aerial manipulator on
`aerialManipulatorFlatDom4 P`. -/
theorem aerialManipulator_accel_eq_Fu (P : AerialManipulatorParams)
    {Y : JetSpace 0 ![4, 4, 4]} (hY : Y ∈ aerialManipulatorFlatDom4 P) :
    jetTotalDeriv (aerialManipulatorClassicalFv P)
        (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y) =
      (aerialManipulatorClassicalMech P).accelField
        (aerialManipulatorClassicalFq P
          (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y))
        (aerialManipulatorClassicalFv P
          (jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y))
        (aerialManipulatorClassicalFu P Y) := by
  let Y₂ := jetRestrict le_rfl two_le_r4_v Y
  let Y₃ := jetRestrict le_rfl three_le_r4_v Y
  let Y₃₂ := jetRestrict le_rfl two_add1_le_r4_v Y
  let Y₄₂ := jetRestrict le_rfl two_add2_le_r4_v Y
  let Y₄₃ := jetRestrict le_rfl three_add1_le_r4_v Y
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
  let fq := aerialManipulatorFqTilde P Y₂
  let fv := aerialManipulatorFvTilde P Y₃
  let φ := aerialManipulatorPhi P Y₂
  let dφ := jetTotalDeriv phiVec Y₃₂ 0
  let ddφ := jetIterTotalDeriv 2 phiVec Y₄₂ 0
  let aVec := jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃
  let y02 := Y ⟨0, ⟨2, by decide, by decide⟩⟩
  let y12 := Y ⟨1, ⟨2, by decide, by decide⟩⟩
  let y20 := Y ⟨2, ⟨0, by decide, by decide⟩⟩
  let y21 := Y ⟨2, ⟨1, by decide, by decide⟩⟩
  let y22 := Y ⟨2, ⟨2, by decide, by decide⟩⟩
  let q : Fin 4 → ℝ := ![fq 0, fq 1, y20, φ]
  let v : Fin 4 → ℝ := ![fv 0, fv 1, y21, dφ]
  let a : Fin 4 → ℝ := ![aVec 0, aVec 1, y22, ddφ]
  have hY₃ : Y₃ ∈ aerialManipulatorFlatDom3 P := hY
  have hY₂ : Y₂ ∈ aerialManipulatorFlatDom2 P := hY
  have hq_eq : aerialManipulatorClassicalFq P (jetRestrict le_rfl r4_sub2_le_r4_v Y) = q := by
    ext i; rw [aerialManipulatorClassicalFq_eq]; fin_cases i <;> rfl
  have hv_eq : aerialManipulatorClassicalFv P (jetRestrict le_rfl r4_sub1_le_r4_v Y) = v := by
    ext i; rw [aerialManipulatorClassicalFv_eq]; fin_cases i
    · rfl
    · rfl
    · change aerialManipulatorFvTilde P Y₃ 2 = _
      rw [aerialManipulator_fvTilde_formula P hY₃]; rfl
    · rfl
  have ha_eq : jetTotalDeriv (aerialManipulatorClassicalFv P)
      (jetRestrict le_rfl r4_sub1_add1_le_r4_v Y) = a := by
    let π := jetRestrictCLMV three_le_r4_sub1_v
    have hfv_diff : DifferentiableAt ℝ (aerialManipulatorFvTilde P) Y₃ :=
      ((smooth_aerialManipulatorFvTilde P).differentiableOn (by decide) Y₃ hY₃).differentiableAt
        ((isOpen_aerialManipulatorFlatDom3 P).mem_nhds hY₃)
    have hstep : π (jetStepVecV ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1)
        (jetRestrict le_rfl r4_sub1_add1_le_r4_v Y)) = jetStepVecV ![3, 3, 3] Y₄₃ := by
      ext ⟨j, ⟨α, h0, h3⟩⟩; rfl
    have hπarg : π (jetRestrict le_rfl r4_sub1_le_r4_v Y) = Y₃ := rfl
    have harg3 : jetRestrict le_rfl (MultiIndex.le_add_const ![3, 3, 3] one_pos.le) Y₄₃ = Y₃ := rfl
    ext i
    rw [jetTotalDeriv_apply_eq_fderiv_v]
    have harg : jetRestrict le_rfl
        (MultiIndex.le_add_const ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) one_pos.le)
        (jetRestrict le_rfl r4_sub1_add1_le_r4_v Y) =
        jetRestrict le_rfl r4_sub1_le_r4_v Y := rfl
    rw [harg]
    fin_cases i
    · change fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFv P Z 0)
          (jetRestrict le_rfl r4_sub1_le_r4_v Y) _ = a 0
      have hcomp : (fun Z ↦ aerialManipulatorClassicalFv P Z 0) =
          (fun W ↦ aerialManipulatorFvTilde P W 0) ∘ π := by
        ext Z; rw [aerialManipulatorClassicalFv_eq]; rfl
      have hd : DifferentiableAt ℝ (fun W ↦ aerialManipulatorFvTilde P W 0)
          (π (jetRestrict le_rfl r4_sub1_le_r4_v Y)) := by
        rw [hπarg]; exact differentiableAt_pi.mp hfv_diff 0
      rw [hcomp, fderiv_comp _ hd π.differentiableAt, ContinuousLinearMap.comp_apply, π.fderiv,
        hstep, hπarg]
      have hd0 : HasFDerivAt (fun Z ↦ aerialManipulatorFvTilde P Z 0)
          (fderiv ℝ (fun W ↦ aerialManipulatorFvTilde P W 0) Y₃)
          (jetRestrict le_rfl (MultiIndex.le_add_const ![3, 3, 3] one_pos.le) Y₄₃) := by
        rw [harg3]; exact (differentiableAt_pi.mp hfv_diff 0).hasFDerivAt
      change _ = jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 0
      exact (jetTotalDeriv_apply_of_hasFDerivAt_v hd0).symm
    · change fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFv P Z 1)
          (jetRestrict le_rfl r4_sub1_le_r4_v Y) _ = a 1
      have hcomp : (fun Z ↦ aerialManipulatorClassicalFv P Z 1) =
          (fun W ↦ aerialManipulatorFvTilde P W 1) ∘ π := by
        ext Z; rw [aerialManipulatorClassicalFv_eq]; rfl
      have hd : DifferentiableAt ℝ (fun W ↦ aerialManipulatorFvTilde P W 1)
          (π (jetRestrict le_rfl r4_sub1_le_r4_v Y)) := by
        rw [hπarg]; exact differentiableAt_pi.mp hfv_diff 1
      rw [hcomp, fderiv_comp _ hd π.differentiableAt, ContinuousLinearMap.comp_apply, π.fderiv,
        hstep, hπarg]
      have hd1 : HasFDerivAt (fun Z ↦ aerialManipulatorFvTilde P Z 1)
          (fderiv ℝ (fun W ↦ aerialManipulatorFvTilde P W 1) Y₃)
          (jetRestrict le_rfl (MultiIndex.le_add_const ![3, 3, 3] one_pos.le) Y₄₃) := by
        rw [harg3]; exact (differentiableAt_pi.mp hfv_diff 1).hasFDerivAt
      change _ = jetTotalDeriv (aerialManipulatorFvTilde P) Y₄₃ 1
      exact (jetTotalDeriv_apply_of_hasFDerivAt_v hd1).symm
    · change fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFv P Z 2)
          (jetRestrict le_rfl r4_sub1_le_r4_v Y) _ = a 2
      have hev : (fun Z ↦ aerialManipulatorClassicalFv P Z 2) =ᶠ[𝓝 (jetRestrict le_rfl
          r4_sub1_le_r4_v Y)] fun Z ↦ Z ⟨2, ⟨1, by decide, by decide⟩⟩ := by
        have hopen : IsOpen {Z : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) -
            MultiIndex.const 3 1) |
            jetRestrict le_rfl three_le_r4_sub1_v Z ∈ aerialManipulatorFlatDom3 P} :=
          (isOpen_aerialManipulatorFlatDom3 P).preimage
            (contDiff_jetRestrict le_rfl three_le_r4_sub1_v).continuous
        filter_upwards [hopen.mem_nhds hY₃] with Z hZ
        rw [aerialManipulatorClassicalFv_eq]
        change aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_r4_sub1_v Z) 2 = _
        rw [aerialManipulator_fvTilde_formula P hZ]; rfl
      let p21 : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨2, ⟨1, by decide, by decide⟩⟩
      have hp : HasFDerivAt
          (fun Z : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) ↦
            Z ⟨2, ⟨1, by decide, by decide⟩⟩)
          p21 (jetRestrict le_rfl r4_sub1_le_r4_v Y) := by
        change HasFDerivAt (⇑p21) p21 (jetRestrict le_rfl r4_sub1_le_r4_v Y)
        exact p21.hasFDerivAt
      rw [hev.fderiv_eq, hp.fderiv]; rfl
    · change fderiv ℝ (fun Z ↦ aerialManipulatorClassicalFv P Z 3)
          (jetRestrict le_rfl r4_sub1_le_r4_v Y) _ = a 3
      let dphiFn : JetSpace 0 ![3, 3, 3] → ℝ :=
        fun W₃ ↦ jetTotalDeriv phiVec (jetRestrict le_rfl two_add1_le_three_v W₃) 0
      have hcomp : (fun Z ↦ aerialManipulatorClassicalFv P Z 3) = dphiFn ∘ π := by
        ext Z; rw [aerialManipulatorClassicalFv_eq]; rfl
      have hphiVec : ContDiffOn ℝ ∞ phiVec (aerialManipulatorFlatDom2 P) :=
        contDiffOn_pi.mpr fun i ↦ by fin_cases i; exact smooth_aerialManipulatorPhi P
      have hdphi_direct : ContDiffOn ℝ ∞ (jetTotalDeriv phiVec)
          {Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) |
            jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le) Z ∈
              aerialManipulatorFlatDom2 P} :=
        contDiffOn_jetTotalDeriv_v le_rfl (isOpen_aerialManipulatorFlatDom2 P) hphiVec
      have hdphi_cd : ContDiffOn ℝ ∞ dphiFn (aerialManipulatorFlatDom3 P) :=
        (contDiffOn_pi.mp hdphi_direct 0).comp
          (contDiff_jetRestrict le_rfl two_add1_le_three_v).contDiffOn fun _ hW ↦ hW
      have hdphi_diff : DifferentiableAt ℝ dphiFn (π (jetRestrict le_rfl r4_sub1_le_r4_v Y)) := by
        rw [hπarg]
        exact (hdphi_cd.differentiableOn (by decide) Y₃ hY₃).differentiableAt
          ((isOpen_aerialManipulatorFlatDom3 P).mem_nhds hY₃)
      rw [hcomp, fderiv_comp _ hdphi_diff π.differentiableAt, ContinuousLinearMap.comp_apply,
        π.fderiv, hstep, hπarg]
      exact jetTotalDeriv_phiVec_restrict_step_v (P := P) Y
  rw [hq_eq, hv_eq, ha_eq]
  have hunit := aerialManipulatorMetric_posDef P q |>.isUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [MechanicalLagrangian.accelField_def, aerialManipulatorClassicalMech_metric,
    aerialManipulatorClassicalMech_potential]
  apply Matrix.mulVec_injective_of_isUnit hunit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  obtain ⟨ha0', ha1'⟩ := aerialManipulator_aVec_formula P hY
  have ha0 : aVec 0 = y02 - P.re * Real.cos (φ + y20) * (dφ + y21) ^ 2 -
      P.re * Real.sin (φ + y20) * (ddφ + y22) := ha0'
  have ha1 : aVec 1 = y12 - P.re * Real.sin (φ + y20) * (dφ + y21) ^ 2 +
      P.re * Real.cos (φ + y20) * (ddφ + y22) := ha1'
  obtain ⟨hcor0, hcor1, _⟩ := coriolisVec_aerialManipulator_rows_v P q v
  have hgrad := coordGrad_aerialManipulatorPotential P q
  obtain ⟨hcos', hsin'⟩ := aerialManipulatorPhi_trig_eq P hY₂
  set aNum := aerialManipulatorPhiNum P Y₂
  set bDen := aerialManipulatorPhiDen P Y₂
  set sqr := Real.sqrt (aNum ^ 2 + bDen ^ 2)
  have hcos : Real.cos (φ + y20) = aNum / sqr := hcos'
  have hsin : Real.sin (φ + y20) = bDen / sqr := hsin'
  have hsqpos : 0 < sqr := Real.sqrt_pos.mpr (by have hb : 0 < bDen := hY₂; positivity)
  have hmass : P.mg + P.mc ≠ 0 := P.totalMass_pos.ne'
  have hre_mass : P.totalMass * P.re = P.mc * P.lc := by
    rw [AerialManipulatorParams.totalMass_def, AerialManipulatorParams.re_def]
    field_simp [hmass]
  have hcg_mass : P.totalMass * P.cgOffset = P.mg * (P.lg / 2) + P.mc * P.lg := by
    rw [AerialManipulatorParams.totalMass_def, AerialManipulatorParams.cgOffset_def]
    field_simp [hmass]
  have haNum_Y : aNum = y02 + P.cgOffset * Real.sin y20 * y22 +
      P.cgOffset * Real.cos y20 * y21 ^ 2 := rfl
  have hbDen_Y : bDen = y12 - P.cgOffset * Real.cos y20 * y22 +
      P.cgOffset * Real.sin y20 * y21 ^ 2 + P.grav := rfl
  have hf12 : aerialManipulatorFuTilde P Y 1 + aerialManipulatorFuTilde P Y 2 =
      P.totalMass * sqr := by
    simp only [aerialManipulatorFuTilde_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply]
    ring
  ext i; fin_cases i
  · change (aerialManipulatorMetric P q *ᵥ a) 0 =
      ((aerialManipulatorClassicalMech P).inputMatrix q *ᵥ aerialManipulatorClassicalFu P Y -
        (aerialManipulatorClassicalMech P).coriolisVec q v -
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q) 0
    rw [Pi.sub_apply, Pi.sub_apply, hcor0, hgrad]
    simp only [aerialManipulatorClassicalMech_inputMatrix, aerialManipulatorInputMatrix_def,
      aerialManipulatorMetric_def, aerialManipulatorClassicalFu_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, q, v, a, zero_mul, add_zero, sub_zero]
    rw [ha0]
    have hlhs : P.totalMass * (y02 - P.re * Real.cos (φ + y20) * (dφ + y21) ^ 2 -
          P.re * Real.sin (φ + y20) * (ddφ + y22)) +
        ((P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin y20 +
          P.mc * P.lc * Real.sin (φ + y20)) * y22 +
        P.mc * P.lc * Real.sin (φ + y20) * ddφ +
        ((P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos y20 * y21 ^ 2 +
          P.mc * P.lc * Real.cos (φ + y20) * (y21 + dφ) ^ 2) =
        P.totalMass * aNum := by
      rw [haNum_Y]
      linear_combination
        -(Real.cos (φ + y20) * (dφ + y21) ^ 2 +
          Real.sin (φ + y20) * (ddφ + y22)) * hre_mass -
        (Real.sin y20 * y22 + Real.cos y20 * y21 ^ 2) * hcg_mass
    have hrhs : Real.cos (φ + y20) * aerialManipulatorFuTilde P Y 1 +
        Real.cos (φ + y20) * aerialManipulatorFuTilde P Y 2 = P.totalMass * aNum := by
      calc Real.cos (φ + y20) * aerialManipulatorFuTilde P Y 1 +
          Real.cos (φ + y20) * aerialManipulatorFuTilde P Y 2
          = Real.cos (φ + y20) *
              (aerialManipulatorFuTilde P Y 1 + aerialManipulatorFuTilde P Y 2) := by ring
        _ = (aNum / sqr) * (P.totalMass * sqr) := congrArg₂ (· * ·) hcos hf12
        _ = P.totalMass * aNum := by field_simp [hsqpos.ne']
    linear_combination hlhs - hrhs
  · change (aerialManipulatorMetric P q *ᵥ a) 1 =
      ((aerialManipulatorClassicalMech P).inputMatrix q *ᵥ aerialManipulatorClassicalFu P Y -
        (aerialManipulatorClassicalMech P).coriolisVec q v -
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q) 1
    rw [Pi.sub_apply, Pi.sub_apply, hcor1, hgrad]
    simp only [aerialManipulatorClassicalMech_inputMatrix, aerialManipulatorInputMatrix_def,
      aerialManipulatorMetric_def, aerialManipulatorClassicalFu_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, q, v, a, zero_mul, add_zero, zero_add]
    rw [ha1]
    have hlhs : P.totalMass * (y12 - P.re * Real.sin (φ + y20) * (dφ + y21) ^ 2 +
          P.re * Real.cos (φ + y20) * (ddφ + y22)) +
        (-(P.mg * (P.lg / 2) + P.mc * P.lg) * Real.cos y20 -
          P.mc * P.lc * Real.cos (φ + y20)) * y22 +
        -(P.mc * P.lc) * Real.cos (φ + y20) * ddφ +
        ((P.mg * (P.lg / 2) + P.mc * P.lg) * Real.sin y20 * y21 ^ 2 +
          P.mc * P.lc * Real.sin (φ + y20) * (y21 + dφ) ^ 2) +
        P.totalMass * P.grav =
        P.totalMass * bDen := by
      rw [hbDen_Y]
      linear_combination
        -(Real.sin (φ + y20) * (dφ + y21) ^ 2 -
          Real.cos (φ + y20) * (ddφ + y22)) * hre_mass +
        (Real.cos y20 * y22 - Real.sin y20 * y21 ^ 2) * hcg_mass
    have hrhs : Real.sin (φ + y20) * aerialManipulatorFuTilde P Y 1 +
        Real.sin (φ + y20) * aerialManipulatorFuTilde P Y 2 = P.totalMass * bDen := by
      calc Real.sin (φ + y20) * aerialManipulatorFuTilde P Y 1 +
          Real.sin (φ + y20) * aerialManipulatorFuTilde P Y 2
          = Real.sin (φ + y20) *
              (aerialManipulatorFuTilde P Y 1 + aerialManipulatorFuTilde P Y 2) := by ring
        _ = (bDen / sqr) * (P.totalMass * sqr) := congrArg₂ (· * ·) hsin hf12
        _ = P.totalMass * bDen := by field_simp [hsqpos.ne']
    linear_combination hlhs - hrhs
  · change (aerialManipulatorMetric P q *ᵥ a) 2 =
      ((aerialManipulatorClassicalMech P).inputMatrix q *ᵥ aerialManipulatorClassicalFu P Y -
        (aerialManipulatorClassicalMech P).coriolisVec q v -
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q) 2
    rw [Pi.sub_apply, Pi.sub_apply, aerialManipulatorClassicalMech_inputMatrix,
      aerialManipulatorClassicalFu_eq]
    have hgu2 : (aerialManipulatorInputMatrix P q *ᵥ
        ![aerialManipulatorFuTilde P Y 1, aerialManipulatorFuTilde P Y 2,
          aerialManipulatorClassicalTau P Y]) 2 =
        (-P.lg * Real.sin φ - P.lr) * aerialManipulatorFuTilde P Y 1 +
          (-P.lg * Real.sin φ + P.lr) * aerialManipulatorFuTilde P Y 2 := by
      have hq3 : q 3 = φ := rfl
      simp [aerialManipulatorInputMatrix_def, hq3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hfdiff : aerialManipulatorFuTilde P Y 2 - aerialManipulatorFuTilde P Y 1 =
        ((aerialManipulatorMetric P q *ᵥ a) 2 +
          (aerialManipulatorClassicalMech P).coriolisVec q v 2 +
          AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q 2 +
          P.lg * Real.sin φ * (P.totalMass * sqr)) /
          P.lr := by
      have hma2 : (aerialManipulatorMetric P q *ᵥ a) 2 =
          aerialManipulatorMetric P q 2 0 * aVec 0 + aerialManipulatorMetric P q 2 1 * aVec 1 +
          aerialManipulatorMetric P q 2 2 * y22 + aerialManipulatorMetric P q 2 3 * ddφ := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, a]
      rw [hma2]
      change (P.totalMass * sqr +
          (aerialManipulatorMetric P q 2 0 * aVec 0 + aerialManipulatorMetric P q 2 1 * aVec 1 +
            aerialManipulatorMetric P q 2 2 * y22 + aerialManipulatorMetric P q 2 3 * ddφ +
            (aerialManipulatorClassicalMech P).coriolisVec q v 2 +
            AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q 2 +
            P.lg * Real.sin φ * (P.totalMass * sqr)) / P.lr) / 2 -
        (P.totalMass * sqr -
          (aerialManipulatorMetric P q 2 0 * aVec 0 + aerialManipulatorMetric P q 2 1 * aVec 1 +
            aerialManipulatorMetric P q 2 2 * y22 + aerialManipulatorMetric P q 2 3 * ddφ +
            (aerialManipulatorClassicalMech P).coriolisVec q v 2 +
            AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q 2 +
            P.lg * Real.sin φ * (P.totalMass * sqr)) / P.lr) / 2 = _
      ring
    rw [hgu2]
    calc (aerialManipulatorMetric P q *ᵥ a) 2
        = (-P.lg * Real.sin φ - P.lr) * aerialManipulatorFuTilde P Y 1 +
            (-P.lg * Real.sin φ + P.lr) * aerialManipulatorFuTilde P Y 2 -
            (aerialManipulatorClassicalMech P).coriolisVec q v 2 -
            AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q 2 := by
          have h1 : (-P.lg * Real.sin φ - P.lr) * aerialManipulatorFuTilde P Y 1 +
                (-P.lg * Real.sin φ + P.lr) * aerialManipulatorFuTilde P Y 2 =
              -P.lg * Real.sin φ *
                  (aerialManipulatorFuTilde P Y 1 + aerialManipulatorFuTilde P Y 2) +
                P.lr * (aerialManipulatorFuTilde P Y 2 - aerialManipulatorFuTilde P Y 1) := by ring
          rw [h1, hf12, hfdiff]
          field_simp [P.lr_pos.ne']; ring
      _ = _ := rfl
  · have htau : aerialManipulatorClassicalTau P Y =
        (aerialManipulatorMetric P q *ᵥ a) 3 +
          (aerialManipulatorClassicalMech P).coriolisVec q v 3 +
          AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q 3 +
          P.lr * (aerialManipulatorFuTilde P Y 1 - aerialManipulatorFuTilde P Y 2) := by
      rw [aerialManipulatorClassicalTau_eq]; rfl
    change (aerialManipulatorMetric P q *ᵥ a) 3 =
      ((aerialManipulatorClassicalMech P).inputMatrix q *ᵥ aerialManipulatorClassicalFu P Y -
        (aerialManipulatorClassicalMech P).coriolisVec q v -
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q) 3
    rw [Pi.sub_apply, Pi.sub_apply, aerialManipulatorClassicalMech_inputMatrix,
      aerialManipulatorClassicalFu_eq]
    have hgu : (aerialManipulatorInputMatrix P q *ᵥ
        ![aerialManipulatorFuTilde P Y 1, aerialManipulatorFuTilde P Y 2,
          aerialManipulatorClassicalTau P Y]) 3 =
        -P.lr * aerialManipulatorFuTilde P Y 1 + P.lr * aerialManipulatorFuTilde P Y 2 +
          aerialManipulatorClassicalTau P Y := by
      simp [aerialManipulatorInputMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hgu, htau]; ring

end CoriolisAndDynamics

end Papers.arxiv_2402_05023
