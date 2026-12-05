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

/-!
# Structural Input-Parameterization Independence for the Planar Aerial Manipulator

This module proves the structural independence (`aerialManipulatorFuTilde_indep`) of the
generalized input flat parameterization `aerialManipulatorFuTilde P` from the four low-order
coordinates `(y^1_0, y^1_1, y^2_0, y^2_1)` on `aerialManipulatorFlatDom4 P` (Section 6.1 of
`arXiv:2402.05023`, lines 501–515, leading to `\label{quasistat_fb_manip_2}`), together with the
auxiliary shift lemmas for `aerialManipulatorPhi` and `aerialManipulatorFvTilde` used to build
the reduced Case ii) feedback law.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.AgreeHigh4`
* `Papers.arxiv_2402_05023.low4Shift`
* `Papers.arxiv_2402_05023.phi_add_low4Shift`
* `Papers.arxiv_2402_05023.fvTilde_add_low4Shift`
* `Papers.arxiv_2402_05023.aerialManipulatorFuTilde_indep`

## Source correspondence

Corresponds to `main.tex`, Section 6.1 (lines 501–515):
the independence of `F_{ũ}` from `y^1_{[0,1]}` and `y^2_{[0,1]}` underlying equation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

private lemma le_two_of_mem {j : Fin 3} : (![2, 2, 2] : MultiIndex 3) j = 2 := by
  fin_cases j <;> rfl

private lemma le_three_of_mem {j : Fin 3} : (![3, 3, 3] : MultiIndex 3) j = 3 := by
  fin_cases j <;> rfl

private lemma le_four_of_mem {j : Fin 3} : (![4, 4, 4] : MultiIndex 3) j = 4 := by
  fin_cases j <;> rfl

private lemma zero_idx_at (j : Fin 3) : (0 : MultiIndex 3) j = 0 := by fin_cases j <;> rfl

private lemma idx2_mem (j : Fin 3) {α : ℕ} (hα : α ≤ 2) :
    (α : ℤ) ≤ (![2, 2, 2] : MultiIndex 3) j := by
  have := le_two_of_mem (j := j); omega

private lemma idx3_mem (j : Fin 3) {α : ℕ} (hα : α ≤ 3) :
    (α : ℤ) ≤ (![3, 3, 3] : MultiIndex 3) j := by
  have := le_three_of_mem (j := j); omega

private lemma idx4_mem (j : Fin 3) {α : ℕ} (hα : α ≤ 4) :
    (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) j := by
  have := le_four_of_mem (j := j); omega

private theorem idx32 : (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 1 ≤ ![3, 3, 3] :=
  fun j ↦ by fin_cases j <;> decide

private theorem idx432 : (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private theorem idx442 :
    (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private theorem two_le_two_add_one :
    (![2, 2, 2] : MultiIndex 3) ≤ ![2, 2, 2] + MultiIndex.const 3 1 :=
  MultiIndex.le_add_const _ one_pos.le

private theorem three_le_three_add_one :
    (![3, 3, 3] : MultiIndex 3) ≤ ![3, 3, 3] + MultiIndex.const 3 1 :=
  MultiIndex.le_add_const _ one_pos.le

private lemma fderiv_add_right_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x a : E) :
    fderiv ℝ f (x + a) = fderiv ℝ (fun y ↦ f (y + a)) x :=
  (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) a).symm

/-- Agreement of two order-4 flat jets on `(y^1_{[2,4]}, y^2_{[2,4]}, y^3_{[0,4]})`. -/
@[expose] def AgreeHigh4 (Y Y' : JetSpace 0 ![4, 4, 4]) : Prop :=
  ∀ (j : Fin 3) (α : ℕ) (h0 : (0 : MultiIndex 3) j ≤ α)
    (h4 : α ≤ (![4, 4, 4] : MultiIndex 3) j),
    (j = 0 → 2 ≤ α) → (j = 1 → 2 ≤ α) → Y ⟨j, ⟨α, h0, h4⟩⟩ = Y' ⟨j, ⟨α, h0, h4⟩⟩

/-- Additive jet difference `Y' - Y` between two order-4 flat jets. -/
@[expose] def low4Shift (Y Y' : JetSpace 0 ![4, 4, 4]) : JetSpace 0 ![4, 4, 4] :=
  fun idx ↦ Y' idx - Y idx

lemma low4Shift_def (Y Y' : JetSpace 0 ![4, 4, 4]) :
    low4Shift Y Y' = fun idx ↦ Y' idx - Y idx := rfl

@[simp, grind =] lemma low4Shift_apply (Y Y' : JetSpace 0 ![4, 4, 4])
    (idx : JetIdx 0 ![4, 4, 4]) :
    low4Shift Y Y' idx = Y' idx - Y idx := rfl

lemma add_low4Shift (Y Y' : JetSpace 0 ![4, 4, 4]) :
    Y + low4Shift Y Y' = Y' := by
  ext idx; simp [low4Shift_apply]

lemma low4Shift_zero_of_agree {Y Y' : JetSpace 0 ![4, 4, 4]} (h : AgreeHigh4 Y Y')
    (j : Fin 3) (α : ℕ) (h0 : (0 : MultiIndex 3) j ≤ α)
    (h4 : α ≤ (![4, 4, 4] : MultiIndex 3) j)
    (hj0 : j = 0 → 2 ≤ α) (hj1 : j = 1 → 2 ≤ α) :
    low4Shift Y Y' ⟨j, ⟨α, h0, h4⟩⟩ = 0 :=
  sub_eq_zero.mpr (h j α h0 h4 hj0 hj1).symm

private def IsLow4Shift {B : MultiIndex 3} (δ : JetSpace 0 B) : Prop :=
  ∀ (j : Fin 3) (α : ℕ) (h0 : (0 : MultiIndex 3) j ≤ α) (hB : (α : ℤ) ≤ B j),
    (j = 0 → 2 ≤ α) → (j = 1 → 2 ≤ α) → δ ⟨j, ⟨α, h0, hB⟩⟩ = 0

private lemma isLow4Shift_low4Shift {Y Y' : JetSpace 0 ![4, 4, 4]} (h : AgreeHigh4 Y Y') :
    IsLow4Shift (low4Shift Y Y') :=
  fun j α h0 h4 hj0 hj1 ↦ low4Shift_zero_of_agree h j α h0 h4 hj0 hj1

private lemma isLow4Shift_jetRestrict {B B' : MultiIndex 3} (hB : B ≤ B')
    {δ : JetSpace 0 B'} (hδ : IsLow4Shift δ) :
    IsLow4Shift (jetRestrict le_rfl hB δ) :=
  fun j α h0 hB_j hj0 hj1 ↦ hδ j α h0 (hB_j.trans (hB j)) hj0 hj1

private lemma isLow4Shift_single {B : MultiIndex 3} {j : Fin 3} (hj : j = 0 ∨ j = 1)
    {α : ℕ} (hα : α ≤ 1) (h0 : (0 : MultiIndex 3) j ≤ α) (hB : (α : ℤ) ≤ B j) (t : ℝ) :
    IsLow4Shift (t • Pi.single (⟨j, ⟨α, h0, hB⟩⟩ : JetIdx 0 B) (1 : ℝ)) := by
  intro j' α' h0' hB' hj0 hj1
  have hne : (⟨j', ⟨α', h0', hB'⟩⟩ : JetIdx 0 B) ≠ ⟨j, ⟨α, h0, hB⟩⟩ := by
    intro heq
    have hj_eq : j' = j := congrArg Sigma.fst heq
    have hα_eq : α' = α := congrArg (fun z : JetIdx 0 B ↦ z.2.1) heq
    rcases hj with rfl | rfl
    · have := hj0 hj_eq; omega
    · have := hj1 hj_eq; omega
  rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]

private lemma hasDerivAt_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {W v : E} (hdiff : DifferentiableAt ℝ f W)
    (hconst : (fun t : ℝ ↦ f (W + t • v)) = fun _ ↦ f W) :
    fderiv ℝ f W v = 0 := by
  have hd : HasDerivAt (f ∘ fun t : ℝ ↦ W + t • v) 0 0 := by
    change HasDerivAt (fun t : ℝ ↦ f (W + t • v)) 0 0
    rw [hconst]; exact hasDerivAt_const 0 _
  have hline : HasDerivAt (fun t : ℝ ↦ W + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add W
  have hdiff' : HasFDerivAt f (fderiv ℝ f W) (W + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  exact (hdiff'.comp_hasDerivAt 0 hline).unique hd

private lemma coordJacobian_zero_of_inv_low4Shift {ι : Type*} {B : MultiIndex 3}
    (F : JetSpace 0 B → ι → ℝ)
    (hinv : ∀ (W δ : JetSpace 0 B), IsLow4Shift δ → F (W + δ) = F W)
    (W : JetSpace 0 B) (i : ι) {j : Fin 3} (hj : j = 0 ∨ j = 1)
    {α : ℕ} (hα : α ≤ 1) (h0 : (0 : MultiIndex 3) j ≤ α) (hB : (α : ℤ) ≤ B j) :
    AdjointSensitivity.coordJacobian F W i ⟨j, ⟨α, h0, hB⟩⟩ = 0 := by
  let idx : JetIdx 0 B := ⟨j, ⟨α, h0, hB⟩⟩
  rw [AdjointSensitivity.coordJacobian_apply]
  by_cases hdiff : DifferentiableAt ℝ (fun Z ↦ F Z i) W
  · exact hasDerivAt_add_smul hdiff <|
      funext fun t ↦ congrFun (hinv W _ (isLow4Shift_single hj hα h0 hB t)) i
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

private lemma coordJacobian_add_of_inv_low4Shift {ι : Type*} {B : MultiIndex 3}
    (F : JetSpace 0 B → ι → ℝ)
    (hinv : ∀ (W δ : JetSpace 0 B), IsLow4Shift δ → F (W + δ) = F W)
    (W δ : JetSpace 0 B) (hδ : IsLow4Shift δ) (i : ι) (idx : JetIdx 0 B) :
    AdjointSensitivity.coordJacobian F (W + δ) i idx =
      AdjointSensitivity.coordJacobian F W i idx := by
  have hfn : (fun W' : JetSpace 0 B ↦ F (W' + δ) i) = fun W' ↦ F W' i :=
    funext fun W' ↦ congrFun (hinv W' δ hδ) i
  rw [AdjointSensitivity.coordJacobian_apply, AdjointSensitivity.coordJacobian_apply,
    fderiv_add_right_eq, hfn]

private lemma jetTotalDeriv_add_of_inv_low4Shift {ι : Type*} {B : MultiIndex 3}
    (F : JetSpace 0 B → ι → ℝ)
    (hinv : ∀ (W Δ : JetSpace 0 B), IsLow4Shift Δ → F (W + Δ) = F W)
    {W δ : JetSpace 0 (B + MultiIndex.const 3 1)} (hδ : IsLow4Shift δ) :
    jetTotalDeriv F (W + δ) = jetTotalDeriv F W := by
  have hδB : IsLow4Shift (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) δ) :=
    isLow4Shift_jetRestrict (MultiIndex.le_add_const B one_pos.le) hδ
  ext i
  rw [jetTotalDeriv_def, jetTotalDeriv_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have h0j := zero_idx_at idx.1
  by_cases hlow : idx.2.1 ≤ 1 ∧ (idx.1 = 0 ∨ idx.1 = 1)
  · have hz1 := coordJacobian_zero_of_inv_low4Shift F hinv
      (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) (W + δ))
      i hlow.2 hlow.1 idx.2.2.1 idx.2.2.2
    have hz2 := coordJacobian_zero_of_inv_low4Shift F hinv
      (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) W)
      i hlow.2 hlow.1 idx.2.2.1 idx.2.2.2
    change AdjointSensitivity.coordJacobian F
        (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) (W + δ)) i idx * _ =
      AdjointSensitivity.coordJacobian F
        (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) W) i idx * _
    rw [hz1, hz2, zero_mul, zero_mul]
  · have hjac : AdjointSensitivity.coordJacobian F
        (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) (W + δ)) i idx =
        AdjointSensitivity.coordJacobian F
          (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) W) i idx :=
      coordJacobian_add_of_inv_low4Shift F hinv _ _ hδB i idx
    have hstep0 : δ ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
        have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega⟩⟩ = 0 := by
      refine hδ idx.1 (idx.2.1 + 1) (by have := idx.2.2.1; omega) (by
          have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega) ?_ ?_
      · intro hj0; by_contra hlt; exact hlow ⟨by omega, Or.inl hj0⟩
      · intro hj1; by_contra hlt; exact hlow ⟨by omega, Or.inr hj1⟩
    have hstep : (W + δ) ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
        have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega⟩⟩ =
        W ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
          have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega⟩⟩ := by
      rw [Pi.add_apply, hstep0, add_zero]
    rw [hjac, hstep]

private lemma jetIterTotalDeriv_add_of_inv_low4Shift {ι : Type*} {B : MultiIndex 3}
    (F : JetSpace 0 B → ι → ℝ)
    (hinv : ∀ (W Δ : JetSpace 0 B), IsLow4Shift Δ → F (W + Δ) = F W) :
    ∀ (k : ℕ) {W Δ : JetSpace 0 (B + MultiIndex.const 3 (k : ℤ))},
      IsLow4Shift Δ → jetIterTotalDeriv k F (W + Δ) = jetIterTotalDeriv k F W
  | 0, W, Δ, hΔ => by
    rw [jetIterTotalDeriv_zero, jetIterTotalDeriv_zero]
    exact hinv _ _ (isLow4Shift_jetRestrict (MultiIndex.le_add_const B le_rfl) hΔ)
  | k + 1, W, Δ, hΔ => by
    rw [jetIterTotalDeriv_succ, jetIterTotalDeriv_succ]
    exact jetTotalDeriv_add_of_inv_low4Shift (jetIterTotalDeriv k F)
      (fun U δ hδ ↦ jetIterTotalDeriv_add_of_inv_low4Shift F hinv k hδ)
      (isLow4Shift_jetRestrict (MultiIndex.add_const_add_one_le B k) hΔ)

private lemma phiNum_add_of_isLow4Shift (P : AerialManipulatorParams)
    {W δ : JetSpace 0 ![2, 2, 2]} (hδ : IsLow4Shift δ) :
    aerialManipulatorPhiNum P (W + δ) = aerialManipulatorPhiNum P W := by
  have h02 := hδ 0 2 (by decide) (by decide) (fun _ ↦ le_rfl) (by decide)
  have h20 := hδ 2 0 (by decide) (by decide) (by decide) (by decide)
  have h21 := hδ 2 1 (by decide) (by decide) (by decide) (by decide)
  have h22 := hδ 2 2 (by decide) (by decide) (by decide) (by decide)
  simp only [aerialManipulatorPhiNum_def, Pi.add_apply, h02, h20, h21, h22, add_zero]

private lemma phiDen_add_of_isLow4Shift (P : AerialManipulatorParams)
    {W δ : JetSpace 0 ![2, 2, 2]} (hδ : IsLow4Shift δ) :
    aerialManipulatorPhiDen P (W + δ) = aerialManipulatorPhiDen P W := by
  have h12 := hδ 1 2 (by decide) (by decide) (by decide) (fun _ ↦ le_rfl)
  have h20 := hδ 2 0 (by decide) (by decide) (by decide) (by decide)
  have h21 := hδ 2 1 (by decide) (by decide) (by decide) (by decide)
  have h22 := hδ 2 2 (by decide) (by decide) (by decide) (by decide)
  simp only [aerialManipulatorPhiDen_def, Pi.add_apply, h12, h20, h21, h22, add_zero]

private lemma phi_add_of_isLow4Shift (P : AerialManipulatorParams)
    {W δ : JetSpace 0 ![2, 2, 2]} (hδ : IsLow4Shift δ) :
    aerialManipulatorPhi P (W + δ) = aerialManipulatorPhi P W := by
  have h20 := hδ 2 0 (by decide) (by decide) (by decide) (by decide)
  rw [aerialManipulatorPhi_def, aerialManipulatorPhi_def, phiNum_add_of_isLow4Shift P hδ,
    phiDen_add_of_isLow4Shift P hδ]
  simp only [Pi.add_apply, h20, add_zero]

/-- `aerialManipulatorPhi P` is invariant under additive shifts supported on `(y^1_{[0,1]},
y^2_{[0,1]})`. -/
theorem phi_add_low4Shift (P : AerialManipulatorParams) {Y Y' : JetSpace 0 ![4, 4, 4]}
    (h : AgreeHigh4 Y Y') (Z : JetSpace 0 ![4, 4, 4]) :
    aerialManipulatorPhi P (jetRestrict le_rfl two_le_four_idx (Z + low4Shift Y Y')) =
      aerialManipulatorPhi P (jetRestrict le_rfl two_le_four_idx Z) :=
  phi_add_of_isLow4Shift P (isLow4Shift_jetRestrict two_le_four_idx (isLow4Shift_low4Shift h))

private lemma dphi_add_low4Shift (P : AerialManipulatorParams) {Y Y' : JetSpace 0 ![4, 4, 4]}
    (h : AgreeHigh4 Y Y') (Z : JetSpace 0 ![4, 4, 4]) :
    let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
    jetTotalDeriv phiVec (jetRestrict le_rfl idx432 (Z + low4Shift Y Y')) 0 =
      jetTotalDeriv phiVec (jetRestrict le_rfl idx432 Z) 0 := by
  intro phiVec
  have hphiVec : ∀ (U Δ : JetSpace 0 ![2, 2, 2]), IsLow4Shift Δ → phiVec (U + Δ) = phiVec U :=
    fun U Δ hΔ ↦ by simp only [phiVec, phi_add_of_isLow4Shift P hΔ]
  exact congrFun
    (jetTotalDeriv_add_of_inv_low4Shift phiVec hphiVec
      (isLow4Shift_jetRestrict idx432 (isLow4Shift_low4Shift h))) 0

private lemma ddphi_add_low4Shift (P : AerialManipulatorParams) {Y Y' : JetSpace 0 ![4, 4, 4]}
    (h : AgreeHigh4 Y Y') (Z : JetSpace 0 ![4, 4, 4]) :
    let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun W ↦ ![aerialManipulatorPhi P W]
    jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl idx442 (Z + low4Shift Y Y')) 0 =
      jetIterTotalDeriv 2 phiVec (jetRestrict le_rfl idx442 Z) 0 := by
  intro phiVec
  have hphiVec : ∀ (U Δ : JetSpace 0 ![2, 2, 2]), IsLow4Shift Δ → phiVec (U + Δ) = phiVec U :=
    fun U Δ hΔ ↦ by simp only [phiVec, phi_add_of_isLow4Shift P hΔ]
  exact congrFun
    (jetIterTotalDeriv_add_of_inv_low4Shift phiVec hphiVec 2
      (isLow4Shift_jetRestrict idx442 (isLow4Shift_low4Shift h))) 0

private lemma fvTilde_add_single_pos0 (P : AerialManipulatorParams)
    (W3 : JetSpace 0 ![3, 3, 3]) {j : Fin 3} (hj : j = 0 ∨ j = 1) (t : ℝ) :
    aerialManipulatorFvTilde P
        (W3 + t • Pi.single (⟨j, ⟨0, zero_idx_at j ▸ le_rfl, idx3_mem j (by decide)⟩⟩ :
          JetIdx 0 ![3, 3, 3]) (1 : ℝ)) =
      aerialManipulatorFvTilde P W3 := by
  let idx0 : JetIdx 0 ![3, 3, 3] := ⟨j, ⟨0, zero_idx_at j ▸ le_rfl, idx3_mem j (by decide)⟩⟩
  let idx20 : JetIdx 0 ![2, 2, 2] := ⟨j, ⟨0, zero_idx_at j ▸ le_rfl, idx2_mem j (by decide)⟩⟩
  have hfq : ∀ r : Fin 3,
      (fun W2 : JetSpace 0 ![2, 2, 2] ↦ aerialManipulatorFqTilde P
        (W2 + t • Pi.single idx20 (1 : ℝ)) r) =
      fun W2 ↦ aerialManipulatorFqTilde P W2 r + (if r = j then t else 0) := by
    intro r; ext W2
    have hphi_eq : aerialManipulatorPhi P (W2 + t • Pi.single idx20 (1 : ℝ)) =
        aerialManipulatorPhi P W2 :=
      phi_add_of_isLow4Shift P
        (isLow4Shift_single hj (α := 0) (by decide) (zero_idx_at j ▸ le_rfl)
          (idx2_mem j (by decide)) t)
    rw [aerialManipulatorFqTilde_def, hphi_eq]
    rcases hj with rfl | rfl <;> fin_cases r <;> simp [idx20, Sigma.ext_iff] <;> ring
  ext i
  rw [aerialManipulatorFvTilde_def, aerialManipulatorFvTilde_def, jetTotalDeriv_def,
    jetTotalDeriv_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun idx2 _ ↦ ?_
  have h0k := zero_idx_at idx2.1
  have h2k := le_two_of_mem (j := idx2.1)
  have h3k := le_three_of_mem (j := idx2.1)
  have hstep0 : (t • Pi.single idx0 (1 : ℝ) : JetSpace 0 ![3, 3, 3])
      ⟨idx2.1, ⟨idx2.2.1 + 1, by have := idx2.2.2.1; omega,
        by have := idx2.2.2.2; omega⟩⟩ = 0 := by
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    intro heq; have : idx2.2.1 + 1 = 0 := congrArg (fun z ↦ z.2.1) heq; omega
  have hstep_eq : jetRestrict le_rfl idx32 (W3 + t • Pi.single idx0 (1 : ℝ))
      ⟨idx2.1, ⟨idx2.2.1 + 1, by have := idx2.2.2.1; omega,
        by have := idx2.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega⟩⟩ =
      jetRestrict le_rfl idx32 W3
        ⟨idx2.1, ⟨idx2.2.1 + 1, by have := idx2.2.2.1; omega,
          by have := idx2.2.2.2
             simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega⟩⟩ := by
    have hlo : (0 : MultiIndex 3) idx2.1 ≤ ((idx2.2.1 + 1 : ℕ) : ℤ) := by omega
    have hhi : ((idx2.2.1 + 1 : ℕ) : ℤ) ≤ (![3, 3, 3] : MultiIndex 3) idx2.1 := by
      have := idx2.2.2.2; omega
    change W3 ⟨idx2.1, ⟨idx2.2.1 + 1, hlo, hhi⟩⟩ +
      (t • Pi.single idx0 (1 : ℝ)) ⟨idx2.1, ⟨idx2.2.1 + 1, hlo, hhi⟩⟩ =
      W3 ⟨idx2.1, ⟨idx2.2.1 + 1, hlo, hhi⟩⟩
    rw [hstep0, add_zero]
  rw [hstep_eq]
  congr 1
  have hres : jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
      (jetRestrict le_rfl idx32 (W3 + t • Pi.single idx0 (1 : ℝ))) =
      jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
        (jetRestrict le_rfl idx32 W3) + t • Pi.single idx20 (1 : ℝ) := by
    ext ⟨r, ⟨γ, hr0, hr2⟩⟩
    have hr3 : (γ : ℤ) ≤ (![3, 3, 3] : MultiIndex 3) r := hr2.trans (two_le_three_idx r)
    change W3 ⟨r, ⟨γ, hr0, hr3⟩⟩ + (t • Pi.single idx0 (1 : ℝ)) ⟨r, ⟨γ, hr0, hr3⟩⟩ =
      W3 ⟨r, ⟨γ, hr0, hr3⟩⟩ + (t • Pi.single idx20 (1 : ℝ)) ⟨r, ⟨γ, hr0, hr2⟩⟩
    simp only [Pi.smul_apply, Pi.single_apply]
    congr 2
    by_cases h1 : (⟨r, ⟨γ, hr0, hr3⟩⟩ : JetIdx 0 ![3, 3, 3]) = idx0
    · have hj_eq : r = j := congrArg Sigma.fst h1
      have h2 : (⟨r, ⟨γ, hr0, hr2⟩⟩ : JetIdx 0 ![2, 2, 2]) = idx20 := by
        subst hj_eq
        exact Sigma.ext rfl (heq_of_eq (JetOrderRange.ext (congrArg (fun z ↦ z.2.1) h1)))
      simp [h1, h2]
    · have h2 : (⟨r, ⟨γ, hr0, hr2⟩⟩ : JetIdx 0 ![2, 2, 2]) ≠ idx20 := fun h ↦ by
        have hj_eq : r = j := congrArg Sigma.fst h
        apply h1; subst hj_eq
        exact Sigma.ext rfl (heq_of_eq (JetOrderRange.ext (congrArg (fun z ↦ z.2.1) h)))
      simp [h1, h2]
  change AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
      (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
        (jetRestrict le_rfl idx32 (W3 + t • Pi.single idx0 (1 : ℝ)))) i idx2 =
    AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
      (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
        (jetRestrict le_rfl idx32 W3)) i idx2
  rw [AdjointSensitivity.coordJacobian_apply, AdjointSensitivity.coordJacobian_apply, hres,
    fderiv_add_right_eq, hfq i, fderiv_add_const]

private lemma coordJacobian_fvTilde_zero_of_pos0 (P : AerialManipulatorParams)
    (W3 : JetSpace 0 ![3, 3, 3]) (i : Fin 3) {j : Fin 3} (hj : j = 0 ∨ j = 1) :
    AdjointSensitivity.coordJacobian (aerialManipulatorFvTilde P) W3 i
      ⟨j, ⟨0, zero_idx_at j ▸ le_rfl, idx3_mem j (by decide)⟩⟩ = 0 := by
  let idx0 : JetIdx 0 ![3, 3, 3] := ⟨j, ⟨0, zero_idx_at j ▸ le_rfl, idx3_mem j (by decide)⟩⟩
  rw [AdjointSensitivity.coordJacobian_apply]
  by_cases hdiff : DifferentiableAt ℝ (fun Z ↦ aerialManipulatorFvTilde P Z i) W3
  · exact hasDerivAt_add_smul hdiff <|
      funext fun t ↦ congrFun (fvTilde_add_single_pos0 P W3 hj t) i
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

private lemma coordJacobian_fqTilde_pos0 (P : AerialManipulatorParams)
    {U : JetSpace 0 ![2, 2, 2]} (hU : U ∈ aerialManipulatorFlatDom2 P)
    (k : Fin 3) {j : Fin 3} (hj : j = 0 ∨ j = 1) :
    AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) U k
      ⟨j, ⟨0, zero_idx_at j ▸ le_rfl, idx2_mem j (by decide)⟩⟩ = if k = j then 1 else 0 := by
  let idx0 : JetIdx 0 ![2, 2, 2] := ⟨j, ⟨0, zero_idx_at j ▸ le_rfl, idx2_mem j (by decide)⟩⟩
  let idxK0 : JetIdx 0 ![2, 2, 2] := ⟨k, ⟨0, zero_idx_at k ▸ le_rfl, idx2_mem k (by decide)⟩⟩
  let g : JetSpace 0 ![2, 2, 2] → ℝ := fun W ↦
    match k with
    | 0 => P.re * Real.cos (aerialManipulatorPhi P W + W ⟨2, ⟨0, by decide, by decide⟩⟩)
    | 1 => P.re * Real.sin (aerialManipulatorPhi P W + W ⟨2, ⟨0, by decide, by decide⟩⟩)
    | 2 => 0
  have hsplit : (fun W ↦ aerialManipulatorFqTilde P W k) = fun W ↦ W idxK0 + g W := by
    ext W; fin_cases k <;> simp [g, idxK0]
  have hphi_diff : DifferentiableAt ℝ (aerialManipulatorPhi P) U :=
    ((smooth_aerialManipulatorPhi P).differentiableOn (by decide) U hU).differentiableAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds hU)
  have hdg : DifferentiableAt ℝ g U := by
    fin_cases k
    · change DifferentiableAt ℝ (fun W : JetSpace 0 ![2, 2, 2] ↦
        P.re * Real.cos (aerialManipulatorPhi P W + W ⟨2, ⟨0, by decide, by decide⟩⟩)) U
      exact (Real.differentiable_cos.differentiableAt.comp U
        (hphi_diff.add (by fun_prop))).const_mul P.re
    · change DifferentiableAt ℝ (fun W : JetSpace 0 ![2, 2, 2] ↦
        P.re * Real.sin (aerialManipulatorPhi P W + W ⟨2, ⟨0, by decide, by decide⟩⟩)) U
      exact (Real.differentiable_sin.differentiableAt.comp U
        (hphi_diff.add (by fun_prop))).const_mul P.re
    · exact differentiableAt_const _
  have hfg0 : fderiv ℝ g U (Pi.single idx0 (1 : ℝ)) = 0 := by
    refine hasDerivAt_add_smul hdg (funext fun t ↦ ?_)
    have hphi := phi_add_of_isLow4Shift P (W := U)
      (isLow4Shift_single hj (α := 0) (by decide) (zero_idx_at j ▸ le_rfl)
        (idx2_mem j (by decide)) t)
    dsimp only [g]; rw [hphi]
    rcases hj with rfl | rfl <;> fin_cases k <;> simp [idx0, Sigma.ext_iff]
  have hlin : fderiv ℝ (fun W : JetSpace 0 ![2, 2, 2] ↦ W idxK0) U (Pi.single idx0 (1 : ℝ)) =
      if k = j then 1 else 0 := by
    have hp : HasFDerivAt (fun W : JetSpace 0 ![2, 2, 2] ↦ W idxK0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![2, 2, 2] ↦ ℝ) idxK0) U := by
      fun_prop
    rw [hp.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
    congr 1; exact propext ⟨fun h ↦ congrArg Sigma.fst h, fun h ↦ by subst h; rfl⟩
  have hlin_diff : DifferentiableAt ℝ (fun W : JetSpace 0 ![2, 2, 2] ↦ W idxK0) U := by fun_prop
  rw [AdjointSensitivity.coordJacobian_apply, hsplit, fderiv_fun_add hlin_diff hdg,
    add_apply, hlin, hfg0, add_zero]

/-- Shifting a jet in `JetSpace 0 ![3, 3, 3]` by the low-order shift of two `AgreeHigh4` jets
adds `(δ_{1,1}, δ_{2,1}, 0)` to `aerialManipulatorFvTilde P`. -/
theorem fvTilde_add_low4Shift (P : AerialManipulatorParams) {Y Y' : JetSpace 0 ![4, 4, 4]}
    (h : AgreeHigh4 Y Y') {W3 : JetSpace 0 ![3, 3, 3]} (hW3 : W3 ∈ aerialManipulatorFlatDom3 P) :
    aerialManipulatorFvTilde P (W3 + jetRestrict le_rfl three_le_four_idx (low4Shift Y Y')) =
      aerialManipulatorFvTilde P W3 +
        ![low4Shift Y Y' ⟨0, ⟨1, by decide, by decide⟩⟩,
          low4Shift Y Y' ⟨1, ⟨1, by decide, by decide⟩⟩, 0] := by
  let δ3 : JetSpace 0 ![3, 3, 3] := jetRestrict le_rfl three_le_four_idx (low4Shift Y Y')
  have hδ2 : IsLow4Shift (jetRestrict le_rfl two_le_three_idx δ3) :=
    isLow4Shift_jetRestrict two_le_three_idx
      (isLow4Shift_jetRestrict three_le_four_idx (isLow4Shift_low4Shift h))
  have h20 : jetRestrict le_rfl two_le_three_idx δ3 ⟨2, ⟨0, by decide, by decide⟩⟩ = 0 :=
    hδ2 2 0 (by decide) (by decide) (by decide) (by decide)
  have hU2 : jetRestrict le_rfl two_le_three_idx W3 ∈ aerialManipulatorFlatDom2 P := hW3
  have hfq_fn : ∀ r : Fin 3, (fun W2 : JetSpace 0 ![2, 2, 2] ↦
      aerialManipulatorFqTilde P (W2 + jetRestrict le_rfl two_le_three_idx δ3) r) =
      fun W2 : JetSpace 0 ![2, 2, 2] ↦ aerialManipulatorFqTilde P W2 r +
        ![low4Shift Y Y' ⟨0, ⟨0, by decide, by decide⟩⟩,
          low4Shift Y Y' ⟨1, ⟨0, by decide, by decide⟩⟩, 0] r := by
    intro r; ext W2
    have hphi_w2 := phi_add_of_isLow4Shift P (W := W2) hδ2
    rw [aerialManipulatorFqTilde_def, hphi_w2]
    fin_cases r
    · simp only [aerialManipulatorFqTilde_def, Pi.add_apply, h20, add_zero, Matrix.cons_val_zero]
      change W2 ⟨0, ⟨0, by decide, by decide⟩⟩ +
          (Y' ⟨0, ⟨0, by decide, by decide⟩⟩ - Y ⟨0, ⟨0, by decide, by decide⟩⟩) + _ =
        W2 ⟨0, ⟨0, by decide, by decide⟩⟩ + _ +
          (Y' ⟨0, ⟨0, by decide, by decide⟩⟩ - Y ⟨0, ⟨0, by decide, by decide⟩⟩)
      ring
    · simp only [aerialManipulatorFqTilde_def, Pi.add_apply, h20, add_zero, Matrix.cons_val_one]
      change W2 ⟨1, ⟨0, by decide, by decide⟩⟩ +
          (Y' ⟨1, ⟨0, by decide, by decide⟩⟩ - Y ⟨1, ⟨0, by decide, by decide⟩⟩) + _ =
        W2 ⟨1, ⟨0, by decide, by decide⟩⟩ + _ +
          (Y' ⟨1, ⟨0, by decide, by decide⟩⟩ - Y ⟨1, ⟨0, by decide, by decide⟩⟩)
      ring
    · change W2 ⟨2, ⟨0, by decide, by decide⟩⟩ +
          jetRestrict le_rfl two_le_three_idx δ3 ⟨2, ⟨0, by decide, by decide⟩⟩ =
        W2 ⟨2, ⟨0, by decide, by decide⟩⟩ + 0
      rw [h20, add_zero]
  have hjac_eq : ∀ (i : Fin 3) (idx2 : JetIdx 0 ![2, 2, 2]),
      AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
        (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
          (jetRestrict le_rfl idx32 (W3 + δ3))) i idx2 =
      AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
        (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
          (jetRestrict le_rfl idx32 W3)) i idx2 := by
    intro i idx2
    have harg1 : jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
        (jetRestrict le_rfl idx32 (W3 + δ3)) =
        jetRestrict le_rfl two_le_three_idx W3 + jetRestrict le_rfl two_le_three_idx δ3 := rfl
    have harg2 : jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
        (jetRestrict le_rfl idx32 W3) = jetRestrict le_rfl two_le_three_idx W3 := rfl
    rw [harg1, harg2, AdjointSensitivity.coordJacobian_apply,
      AdjointSensitivity.coordJacobian_apply, fderiv_add_right_eq, hfq_fn i, fderiv_add_const]
  ext i
  rw [aerialManipulatorFvTilde_def, aerialManipulatorFvTilde_def, jetTotalDeriv_def,
    jetTotalDeriv_def, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hterm : ∀ idx2 : JetIdx 0 ![2, 2, 2],
      AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
          (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
            (jetRestrict le_rfl idx32 (W3 + δ3))) i idx2 *
        jetRestrict le_rfl idx32 (W3 + δ3)
          ⟨idx2.1, ⟨idx2.2.1 + 1, by have := idx2.2.2.1; omega, by
            have := idx2.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega⟩⟩ =
      AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
          (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
            (jetRestrict le_rfl idx32 W3)) i idx2 *
        (jetRestrict le_rfl idx32 W3
          ⟨idx2.1, ⟨idx2.2.1 + 1, by have := idx2.2.2.1; omega, by
            have := idx2.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega⟩⟩ +
          low4Shift Y Y' ⟨idx2.1, ⟨idx2.2.1 + 1,
            by have := zero_idx_at idx2.1; omega,
            idx4_mem idx2.1 (by
              have := idx2.2.2.2; have := le_two_of_mem (j := idx2.1); omega)⟩⟩) := by
    intro idx2; rw [hjac_eq i idx2]; rfl
  calc (∑ idx2 : JetIdx 0 ![2, 2, 2], _)
      = ∑ idx2 : JetIdx 0 ![2, 2, 2],
          AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
            (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
              (jetRestrict le_rfl idx32 W3)) i idx2 *
            (jetRestrict le_rfl idx32 W3
              ⟨idx2.1, ⟨idx2.2.1 + 1, by have := idx2.2.2.1; omega, by
                have := idx2.2.2.2
                simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega⟩⟩ +
              low4Shift Y Y' ⟨idx2.1, ⟨idx2.2.1 + 1,
                by have := zero_idx_at idx2.1; omega,
                idx4_mem idx2.1 (by
                  have := idx2.2.2.2; have := le_two_of_mem (j := idx2.1); omega)⟩⟩) :=
        Finset.sum_congr rfl fun idx2 _ ↦ hterm idx2
    _ = (∑ idx2 : JetIdx 0 ![2, 2, 2],
          AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
            (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
              (jetRestrict le_rfl idx32 W3)) i idx2 *
            jetRestrict le_rfl idx32 W3
              ⟨idx2.1, ⟨idx2.2.1 + 1, by have := idx2.2.2.1; omega, by
                have := idx2.2.2.2
                simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega⟩⟩) +
        (∑ idx2 : JetIdx 0 ![2, 2, 2],
          AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
            (jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
              (jetRestrict le_rfl idx32 W3)) i idx2 *
            low4Shift Y Y' ⟨idx2.1, ⟨idx2.2.1 + 1,
              by have := zero_idx_at idx2.1; omega,
              idx4_mem idx2.1 (by
                have := idx2.2.2.2; have := le_two_of_mem (j := idx2.1); omega)⟩⟩) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
    _ = _ := ?_
  congr 1
  let idx00 : JetIdx 0 ![2, 2, 2] := ⟨0, ⟨0, by decide, by decide⟩⟩
  let idx10 : JetIdx 0 ![2, 2, 2] := ⟨1, ⟨0, by decide, by decide⟩⟩
  have hne01 : idx00 ≠ idx10 := by decide
  rw [Finset.sum_eq_add idx00 idx10 hne01]
  · have harg : jetRestrict le_rfl (MultiIndex.le_add_const ![2, 2, 2] one_pos.le)
        (jetRestrict le_rfl idx32 W3) = jetRestrict le_rfl two_le_three_idx W3 := rfl
    rw [harg, coordJacobian_fqTilde_pos0 P hU2 i (Or.inl rfl),
      coordJacobian_fqTilde_pos0 P hU2 i (Or.inr rfl)]
    fin_cases i <;> simp [idx00, idx10]
  · intro idx2 _ ⟨hne0, hne1⟩
    rcases idx2 with ⟨r, ⟨β, hr0, hr2⟩⟩
    have h0r := zero_idx_at r
    have h2r := le_two_of_mem (j := r)
    have h4r := le_four_of_mem (j := r)
    have hlo4' : (0 : MultiIndex 3) r ≤ ((β + 1 : ℕ) : ℤ) := by omega
    have hhi4' : ((β + 1 : ℕ) : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) r := by omega
    have hzero : low4Shift Y Y' ⟨r, ⟨β + 1, hlo4', hhi4'⟩⟩ = 0 := by
      refine low4Shift_zero_of_agree h r (β + 1) hlo4' hhi4' ?_ ?_
      · intro hr; subst hr; by_contra hlt; apply hne0
        have hβ0 : β = 0 := by omega
        subst hβ0; rfl
      · intro hr; subst hr; by_contra hlt; apply hne1
        have hβ0 : β = 0 := by omega
        subst hβ0; rfl
    change _ * low4Shift Y Y' ⟨r, ⟨β + 1, hlo4', hhi4'⟩⟩ = 0
    rw [hzero, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ idx00)).elim
  · intro hnot; exact (hnot (Finset.mem_univ idx10)).elim

private lemma aVec_add_low4Shift (P : AerialManipulatorParams) {Y Y' : JetSpace 0 ![4, 4, 4]}
    (h : AgreeHigh4 Y Y') {Z : JetSpace 0 ![4, 4, 4]} (hZ : Z ∈ aerialManipulatorFlatDom4 P) :
    jetTotalDeriv (aerialManipulatorFvTilde P)
        (jetRestrict le_rfl three_add_one_le_four (Z + low4Shift Y Y')) =
      jetTotalDeriv (aerialManipulatorFvTilde P)
        (jetRestrict le_rfl three_add_one_le_four Z) := by
  let δ3 : JetSpace 0 ![3, 3, 3] := jetRestrict le_rfl three_le_four_idx (low4Shift Y Y')
  let W3₀ : JetSpace 0 ![3, 3, 3] :=
    jetRestrict le_rfl (MultiIndex.le_add_const ![3, 3, 3] one_pos.le)
      (jetRestrict le_rfl three_add_one_le_four Z)
  have hW3_mem : W3₀ ∈ aerialManipulatorFlatDom3 P := hZ
  ext i
  rw [jetTotalDeriv_def, jetTotalDeriv_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun idx3 _ ↦ ?_
  have h3j := le_three_of_mem (j := idx3.1)
  have h4j := le_four_of_mem (j := idx3.1)
  have h0j := zero_idx_at idx3.1
  have hfv_ev : (fun W3 : JetSpace 0 ![3, 3, 3] ↦ aerialManipulatorFvTilde P (W3 + δ3) i) =ᶠ[𝓝 W3₀]
      fun W3 : JetSpace 0 ![3, 3, 3] ↦
        aerialManipulatorFvTilde P W3 i +
          ![low4Shift Y Y' ⟨0, ⟨1, by decide, by decide⟩⟩,
            low4Shift Y Y' ⟨1, ⟨1, by decide, by decide⟩⟩, 0] i := by
    filter_upwards [(isOpen_aerialManipulatorFlatDom3 P).mem_nhds hW3_mem] with W3 hW3
    rw [fvTilde_add_low4Shift P h hW3]; simp
  have hderiv_eq : fderiv ℝ (fun W3 : JetSpace 0 ![3, 3, 3] ↦ aerialManipulatorFvTilde P W3 i)
      (W3₀ + δ3) =
      fderiv ℝ (fun W3 : JetSpace 0 ![3, 3, 3] ↦ aerialManipulatorFvTilde P W3 i) W3₀ := by
    rw [fderiv_add_right_eq (fun W3 ↦ aerialManipulatorFvTilde P W3 i) W3₀ δ3,
      hfv_ev.fderiv_eq, fderiv_add_const]
  have hw_eq : jetRestrict le_rfl (MultiIndex.le_add_const ![3, 3, 3] one_pos.le)
      (jetRestrict le_rfl three_add_one_le_four (Z + low4Shift Y Y')) = W3₀ + δ3 := rfl
  by_cases hα0 : idx3.2.1 = 0 ∧ (idx3.1 = 0 ∨ idx3.1 = 1)
  · rcases hα0 with ⟨h0_val, hj⟩
    rcases idx3 with ⟨j, ⟨α, h0, h3⟩⟩
    dsimp only at h0_val hj; subst h0_val
    have hz1 := coordJacobian_fvTilde_zero_of_pos0 P (W3₀ + δ3) i hj
    have hz2 := coordJacobian_fvTilde_zero_of_pos0 P W3₀ i hj
    change AdjointSensitivity.coordJacobian (aerialManipulatorFvTilde P)
        (jetRestrict le_rfl (MultiIndex.le_add_const ![3, 3, 3] one_pos.le)
          (jetRestrict le_rfl three_add_one_le_four (Z + low4Shift Y Y'))) i
        ⟨j, ⟨0, h0, h3⟩⟩ * _ =
      AdjointSensitivity.coordJacobian (aerialManipulatorFvTilde P) W3₀ i ⟨j, ⟨0, h0, h3⟩⟩ * _
    rw [hw_eq, hz1, hz2, zero_mul, zero_mul]
  · have hlo4 : (0 : MultiIndex 3) idx3.1 ≤ ((idx3.2.1 + 1 : ℕ) : ℤ) := by
      have := zero_idx_at idx3.1; omega
    have hhi4 : ((idx3.2.1 + 1 : ℕ) : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) idx3.1 :=
      idx4_mem idx3.1 (by have := idx3.2.2.2; have := le_three_of_mem (j := idx3.1); omega)
    have hstep0 : low4Shift Y Y' ⟨idx3.1, ⟨idx3.2.1 + 1, hlo4, hhi4⟩⟩ = 0 := by
      refine low4Shift_zero_of_agree h idx3.1 (idx3.2.1 + 1) hlo4 hhi4 ?_ ?_
      · intro hj0; by_contra hlt; apply hα0; exact ⟨by omega, Or.inl hj0⟩
      · intro hj1; by_contra hlt; apply hα0; exact ⟨by omega, Or.inr hj1⟩
    have hlo3 : ((0 : MultiIndex 3) idx3.1) ≤ ((idx3.2.1 + 1 : ℕ) : ℤ) := by
      have := idx3.2.2.1; omega
    have hhi3 : ((idx3.2.1 + 1 : ℕ) : ℤ) ≤
        ((![3, 3, 3] + MultiIndex.const 3 1 : MultiIndex 3) idx3.1) := by
      have := idx3.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply] at *; omega
    have hstep_eq : jetRestrict le_rfl three_add_one_le_four (Z + low4Shift Y Y')
        ⟨idx3.1, ⟨idx3.2.1 + 1, hlo3, hhi3⟩⟩ =
        jetRestrict le_rfl three_add_one_le_four Z ⟨idx3.1, ⟨idx3.2.1 + 1, hlo3, hhi3⟩⟩ := by
      change (Z + low4Shift Y Y') ⟨idx3.1, ⟨idx3.2.1 + 1, hlo4, hhi4⟩⟩ =
        Z ⟨idx3.1, ⟨idx3.2.1 + 1, hlo4, hhi4⟩⟩
      rw [Pi.add_apply, hstep0, add_zero]
    change AdjointSensitivity.coordJacobian (aerialManipulatorFvTilde P)
        (jetRestrict le_rfl (MultiIndex.le_add_const ![3, 3, 3] one_pos.le)
          (jetRestrict le_rfl three_add_one_le_four (Z + low4Shift Y Y'))) i idx3 *
        jetRestrict le_rfl three_add_one_le_four (Z + low4Shift Y Y')
          ⟨idx3.1, ⟨idx3.2.1 + 1, hlo3, hhi3⟩⟩ =
      AdjointSensitivity.coordJacobian (aerialManipulatorFvTilde P) W3₀ i idx3 *
        jetRestrict le_rfl three_add_one_le_four Z ⟨idx3.1, ⟨idx3.2.1 + 1, hlo3, hhi3⟩⟩
    rw [hw_eq, hstep_eq, AdjointSensitivity.coordJacobian_apply,
      AdjointSensitivity.coordJacobian_apply, hderiv_eq]

private lemma aerialManipulatorMetric_eq_of_23 (P : AerialManipulatorParams)
    {q q' : Fin 4 → ℝ} (hq2 : q' 2 = q 2) (hq3 : q' 3 = q 3) :
    aerialManipulatorMetric P q' = aerialManipulatorMetric P q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aerialManipulatorMetric_def, hq2, hq3]

private lemma coordGrad_metric_zero_of_01 (P : AerialManipulatorParams) (q : Fin 4 → ℝ)
    (r c : Fin 4) {l : Fin 4} (hl : l = 0 ∨ l = 1) :
    AdjointSensitivity.coordGrad (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x r c) q l = 0 := by
  rw [AdjointSensitivity.coordGrad_apply]
  have hdiff : DifferentiableAt ℝ (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x r c) q :=
    ((smooth_aerialManipulatorMetric P r c).differentiableOn (by decide) q
      (Set.mem_univ _)).differentiableAt Filter.univ_mem
  refine hasDerivAt_add_smul hdiff (funext fun t ↦ ?_)
  have hne2 : (2 : Fin 4) ≠ l := by rcases hl with rfl | rfl <;> decide
  have hne3 : (3 : Fin 4) ≠ l := by rcases hl with rfl | rfl <;> decide
  have h2 : (q + t • Pi.single (M := fun _ : Fin 4 ↦ ℝ) l (1 : ℝ)) 2 = q 2 := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne2, smul_zero, add_zero]
  have h3 : (q + t • Pi.single (M := fun _ : Fin 4 ↦ ℝ) l (1 : ℝ)) 3 = q 3 := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne3, smul_zero, add_zero]
  exact congrFun (congrFun (aerialManipulatorMetric_eq_of_23 P h2 h3) r) c

private lemma coordGrad_metric_zero_of_01_01_2 (P : AerialManipulatorParams) (q : Fin 4 → ℝ)
    {r c : Fin 4} (hr : r = 0 ∨ r = 1) (hc : c = 0 ∨ c = 1) :
    AdjointSensitivity.coordGrad (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x r c) q 2 = 0 := by
  rw [AdjointSensitivity.coordGrad_apply]
  have hconst : (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x r c) =
      fun _ ↦ aerialManipulatorMetric P q r c := by
    ext x; rcases hr with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp [aerialManipulatorMetric_def]
  rw [hconst]; simp

private lemma coordGrad_metric_cross_03 (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    AdjointSensitivity.coordGrad (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x 2 0) q 3 =
      AdjointSensitivity.coordGrad (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x 0 3) q 2 := by
  let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
  let a2 := P.mc * P.lc
  let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have h20 : (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x 2 0) = fun x ↦
      a1 * Real.sin (x 2) + a2 * Real.sin (x 3 + x 2) := funext fun _ ↦ rfl
  have h03 : (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x 0 3) = fun x ↦
      a2 * Real.sin (x 3 + x 2) := funext fun _ ↦ rfl
  have hd20 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ a1 * Real.sin (x 2) + a2 * Real.sin (x 3 + x 2))
      (a1 • (Real.cos (q 2) • π 2) + a2 • (Real.cos (q 3 + q 2) • (π 3 + π 2))) q :=
    (((Real.hasDerivAt_sin (q 2)).comp_hasFDerivAt (h₂ := Real.sin) q
      ((π 2).hasFDerivAt (x := q))).const_mul a1).add
      (((Real.hasDerivAt_sin (q 3 + q 2)).comp_hasFDerivAt (h₂ := Real.sin) q
        ((π 3 + π 2).hasFDerivAt (x := q))).const_mul a2)
  have hd03 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ a2 * Real.sin (x 3 + x 2))
      (a2 • (Real.cos (q 3 + q 2) • (π 3 + π 2))) q :=
    ((Real.hasDerivAt_sin (q 3 + q 2)).comp_hasFDerivAt (h₂ := Real.sin) q
      ((π 3 + π 2).hasFDerivAt (x := q))).const_mul a2
  rw [AdjointSensitivity.coordGrad_apply, AdjointSensitivity.coordGrad_apply, h20, h03,
    hd20.fderiv, hd03.fderiv]
  simp [π]

private lemma coordGrad_metric_cross_13 (P : AerialManipulatorParams) (q : Fin 4 → ℝ) :
    AdjointSensitivity.coordGrad (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x 2 1) q 3 =
      AdjointSensitivity.coordGrad (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x 1 3) q 2 := by
  let a1 := P.mg * (P.lg / 2) + P.mc * P.lg
  let a2 := P.mc * P.lc
  let π : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have h21 : (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x 2 1) = fun x ↦
      -a1 * Real.cos (x 2) - a2 * Real.cos (x 3 + x 2) := funext fun _ ↦ rfl
  have h13 : (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x 1 3) = fun x ↦
      -a2 * Real.cos (x 3 + x 2) := funext fun _ ↦ rfl
  have hd21 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ -a1 * Real.cos (x 2) - a2 * Real.cos (x 3 + x 2))
      ((-a1) • ((-Real.sin (q 2)) • π 2) - a2 • ((-Real.sin (q 3 + q 2)) • (π 3 + π 2))) q :=
    (((Real.hasDerivAt_cos (q 2)).comp_hasFDerivAt (h₂ := Real.cos) q
      ((π 2).hasFDerivAt (x := q))).const_mul (-a1)).sub
      (((Real.hasDerivAt_cos (q 3 + q 2)).comp_hasFDerivAt (h₂ := Real.cos) q
        ((π 3 + π 2).hasFDerivAt (x := q))).const_mul a2)
  have hd13 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ -a2 * Real.cos (x 3 + x 2))
      ((-a2) • ((-Real.sin (q 3 + q 2)) • (π 3 + π 2))) q :=
    ((Real.hasDerivAt_cos (q 3 + q 2)).comp_hasFDerivAt (h₂ := Real.cos) q
      ((π 3 + π 2).hasFDerivAt (x := q))).const_mul (-a2)
  rw [AdjointSensitivity.coordGrad_apply, AdjointSensitivity.coordGrad_apply, h21, h13,
    hd21.fderiv, hd13.fderiv]
  simp [π]

private lemma coriolisVec_two_eq_of_23 (P : AerialManipulatorParams)
    {q q' v v' : Fin 4 → ℝ} (hq2 : q' 2 = q 2) (hq3 : q' 3 = q 3)
    (hv2 : v' 2 = v 2) (hv3 : v' 3 = v 3) :
    (aerialManipulatorClassicalMech P).coriolisVec q' v' 2 =
      (aerialManipulatorClassicalMech P).coriolisVec q v 2 := by
  have hgrad_q : ∀ r c l : Fin 4,
      AdjointSensitivity.coordGrad (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x r c) q' l =
        AdjointSensitivity.coordGrad (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x r c) q l := by
    intro r c l
    let δ : Fin 4 → ℝ := ![q' 0 - q 0, q' 1 - q 1, 0, 0]
    have hq_eq : q' = q + δ := by ext m; fin_cases m <;> simp [δ, hq2, hq3]
    have hfn : (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P (x + δ) r c) =
        fun x ↦ aerialManipulatorMetric P x r c := by
      ext x
      have h2 : (x + δ) 2 = x 2 := by simp [δ]
      have h3 : (x + δ) 3 = x 3 := by simp [δ]
      exact congrFun (congrFun (aerialManipulatorMetric_eq_of_23 P h2 h3) r) c
    rw [AdjointSensitivity.coordGrad_apply, AdjointSensitivity.coordGrad_apply, hq_eq,
      fderiv_add_right_eq, hfn]
  have hsymm : ∀ r c : Fin 4,
      (fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x r c) =
        fun x : Fin 4 → ℝ ↦ aerialManipulatorMetric P x c r := fun r c ↦ funext fun x ↦
    congrFun (congrFun (aerialManipulatorMetric_transpose P x) c) r
  have hindep_v : ∀ (q₀ w : Fin 4 → ℝ),
      (aerialManipulatorClassicalMech P).coriolisVec q₀ w 2 =
        (aerialManipulatorClassicalMech P).coriolisVec q₀ ![0, 0, w 2, w 3] 2 := by
    intro q₀ w
    rw [MechanicalLagrangian.coriolisVec_def, MechanicalLagrangian.coriolisVec_def,
      aerialManipulatorClassicalMech_metric]
    simp only [Fin.sum_univ_four, coordGrad_metric_cross_03 P q₀, coordGrad_metric_cross_13 P q₀]
    simp only [coordGrad_metric_zero_of_01 P q₀ _ _ (Or.inl rfl),
      coordGrad_metric_zero_of_01 P q₀ _ _ (Or.inr rfl),
      coordGrad_metric_zero_of_01_01_2 P q₀ (Or.inl rfl) (Or.inl rfl),
      coordGrad_metric_zero_of_01_01_2 P q₀ (Or.inl rfl) (Or.inr rfl),
      coordGrad_metric_zero_of_01_01_2 P q₀ (Or.inr rfl) (Or.inl rfl),
      coordGrad_metric_zero_of_01_01_2 P q₀ (Or.inr rfl) (Or.inr rfl),
      hsymm 2 0, hsymm 2 1, hsymm 3 0, hsymm 3 1, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  rw [hindep_v q' v', hindep_v q v, hv2, hv3, MechanicalLagrangian.coriolisVec_def,
    MechanicalLagrangian.coriolisVec_def, aerialManipulatorClassicalMech_metric]
  simp_rw [hgrad_q]

/-- Structural independence of the flat input parameterization `aerialManipulatorFuTilde P`
from `(y^1_0, y^1_1, y^2_0, y^2_1)` on `aerialManipulatorFlatDom4 P`: whenever two order-4 flat jets
`Y, Y'` agree on `(y^1_{[2,4]}, y^2_{[2,4]}, y^3_{[0,4]})` and `Y ∈ aerialManipulatorFlatDom4 P`,
we have `aerialManipulatorFuTilde P Y = aerialManipulatorFuTilde P Y'`. -/
theorem aerialManipulatorFuTilde_indep (P : AerialManipulatorParams)
    {Y Y' : JetSpace 0 ![4, 4, 4]} (hY : Y ∈ aerialManipulatorFlatDom4 P)
    (h : AgreeHigh4 Y Y') :
    aerialManipulatorFuTilde P Y = aerialManipulatorFuTilde P Y' := by
  symm
  have hY'_eq : Y' = Y + low4Shift Y Y' := (add_low4Shift Y Y').symm
  rw [hY'_eq]
  have h20 := low4Shift_zero_of_agree h 2 0 (by decide) (by decide) (by decide) (by decide)
  have h21 := low4Shift_zero_of_agree h 2 1 (by decide) (by decide) (by decide) (by decide)
  have h22 := low4Shift_zero_of_agree h 2 2 (by decide) (by decide) (by decide) (by decide)
  have hphi := phi_add_low4Shift P h Y
  have hdphi := dphi_add_low4Shift P h Y
  have hddphi := ddphi_add_low4Shift P h Y
  have haVec := aVec_add_low4Shift P h hY
  have hδ2 : IsLow4Shift (jetRestrict le_rfl two_le_four_idx (low4Shift Y Y')) :=
    isLow4Shift_jetRestrict two_le_four_idx (isLow4Shift_low4Shift h)
  have hnum : aerialManipulatorPhiNum P
        (jetRestrict le_rfl two_le_four_idx (Y + low4Shift Y Y')) =
      aerialManipulatorPhiNum P (jetRestrict le_rfl two_le_four_idx Y) :=
    phiNum_add_of_isLow4Shift P hδ2
  have hden : aerialManipulatorPhiDen P
        (jetRestrict le_rfl two_le_four_idx (Y + low4Shift Y Y')) =
      aerialManipulatorPhiDen P (jetRestrict le_rfl two_le_four_idx Y) :=
    phiDen_add_of_isLow4Shift P hδ2
  have hq2 : (Y + low4Shift Y Y') ⟨2, ⟨0, by decide, by decide⟩⟩ =
      Y ⟨2, ⟨0, by decide, by decide⟩⟩ := by rw [Pi.add_apply, h20, add_zero]
  have hv2 : (Y + low4Shift Y Y') ⟨2, ⟨1, by decide, by decide⟩⟩ =
      Y ⟨2, ⟨1, by decide, by decide⟩⟩ := by rw [Pi.add_apply, h21, add_zero]
  have ha2 : (Y + low4Shift Y Y') ⟨2, ⟨2, by decide, by decide⟩⟩ =
      Y ⟨2, ⟨2, by decide, by decide⟩⟩ := by rw [Pi.add_apply, h22, add_zero]
  let q1 : Fin 4 → ℝ := ![aerialManipulatorFqTilde P
      (jetRestrict le_rfl two_le_four_idx (Y + low4Shift Y Y')) 0,
    aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_four_idx (Y + low4Shift Y Y')) 1,
    (Y + low4Shift Y Y') ⟨2, ⟨0, by decide, by decide⟩⟩,
    aerialManipulatorPhi P (jetRestrict le_rfl two_le_four_idx (Y + low4Shift Y Y'))]
  let q0 : Fin 4 → ℝ := ![aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_four_idx Y) 0,
    aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_four_idx Y) 1,
    Y ⟨2, ⟨0, by decide, by decide⟩⟩,
    aerialManipulatorPhi P (jetRestrict le_rfl two_le_four_idx Y)]
  let v1 : Fin 4 → ℝ := ![aerialManipulatorFvTilde P
      (jetRestrict le_rfl three_le_four_idx (Y + low4Shift Y Y')) 0,
    aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_four_idx (Y + low4Shift Y Y')) 1,
    (Y + low4Shift Y Y') ⟨2, ⟨1, by decide, by decide⟩⟩,
    jetTotalDeriv (fun W ↦ ![aerialManipulatorPhi P W])
      (jetRestrict le_rfl idx432 (Y + low4Shift Y Y')) 0]
  let v0 : Fin 4 → ℝ := ![aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_four_idx Y) 0,
    aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_four_idx Y) 1,
    Y ⟨2, ⟨1, by decide, by decide⟩⟩,
    jetTotalDeriv (fun W ↦ ![aerialManipulatorPhi P W]) (jetRestrict le_rfl idx432 Y) 0]
  have hm_eq : aerialManipulatorMetric P q1 = aerialManipulatorMetric P q0 :=
    aerialManipulatorMetric_eq_of_23 P hq2 hphi
  have hcor_eq : (aerialManipulatorClassicalMech P).coriolisVec q1 v1 2 =
      (aerialManipulatorClassicalMech P).coriolisVec q0 v0 2 :=
    coriolisVec_two_eq_of_23 P hq2 hphi hv2 hdphi
  have hgrad_eq : AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q1 2 =
      AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q0 2 := by
    rw [coordGrad_aerialManipulatorPotential, coordGrad_aerialManipulatorPotential]
    change -(P.mg * (P.lg / 2) + P.mc * P.lg) * P.grav * Real.cos (q1 2) -
        P.mc * P.lc * P.grav * Real.cos (q1 3 + q1 2) =
      -(P.mg * (P.lg / 2) + P.mc * P.lg) * P.grav * Real.cos (q0 2) -
        P.mc * P.lc * P.grav * Real.cos (q0 3 + q0 2)
    have hq12 : q1 2 = q0 2 := hq2
    have hq13 : q1 3 = q0 3 := hphi
    rw [hq12, hq13]
  have ha0 : jetTotalDeriv (aerialManipulatorFvTilde P)
      (jetRestrict le_rfl three_add_one_le_four (Y + low4Shift Y Y')) 0 =
      jetTotalDeriv (aerialManipulatorFvTilde P) (jetRestrict le_rfl three_add_one_le_four Y) 0 :=
    congrFun haVec 0
  have ha1 : jetTotalDeriv (aerialManipulatorFvTilde P)
      (jetRestrict le_rfl three_add_one_le_four (Y + low4Shift Y Y')) 1 =
      jetTotalDeriv (aerialManipulatorFvTilde P) (jetRestrict le_rfl three_add_one_le_four Y) 1 :=
    congrFun haVec 1
  have hm20 : aerialManipulatorMetric P q1 2 0 = aerialManipulatorMetric P q0 2 0 :=
    congrFun (congrFun hm_eq 2) 0
  have hm21 : aerialManipulatorMetric P q1 2 1 = aerialManipulatorMetric P q0 2 1 :=
    congrFun (congrFun hm_eq 2) 1
  have hm22 : aerialManipulatorMetric P q1 2 2 = aerialManipulatorMetric P q0 2 2 :=
    congrFun (congrFun hm_eq 2) 2
  have hm23 : aerialManipulatorMetric P q1 2 3 = aerialManipulatorMetric P q0 2 3 :=
    congrFun (congrFun hm_eq 2) 3
  let fS1 : ℝ := P.totalMass * Real.sqrt
    ((aerialManipulatorPhiNum P (jetRestrict le_rfl two_le_four_idx (Y + low4Shift Y Y'))) ^ 2 +
      (aerialManipulatorPhiDen P (jetRestrict le_rfl two_le_four_idx (Y + low4Shift Y Y'))) ^ 2)
  let fS0 : ℝ := P.totalMass * Real.sqrt
    ((aerialManipulatorPhiNum P (jetRestrict le_rfl two_le_four_idx Y)) ^ 2 +
      (aerialManipulatorPhiDen P (jetRestrict le_rfl two_le_four_idx Y)) ^ 2)
  have hfS : fS1 = fS0 := by dsimp only [fS1, fS0]; rw [hnum, hden]
  let fD1 : ℝ := (aerialManipulatorMetric P q1 2 0 *
      jetTotalDeriv (aerialManipulatorFvTilde P)
        (jetRestrict le_rfl three_add_one_le_four (Y + low4Shift Y Y')) 0 +
    aerialManipulatorMetric P q1 2 1 *
      jetTotalDeriv (aerialManipulatorFvTilde P)
        (jetRestrict le_rfl three_add_one_le_four (Y + low4Shift Y Y')) 1 +
    aerialManipulatorMetric P q1 2 2 * (Y + low4Shift Y Y') ⟨2, ⟨2, by decide, by decide⟩⟩ +
    aerialManipulatorMetric P q1 2 3 *
      jetIterTotalDeriv 2 (fun W ↦ ![aerialManipulatorPhi P W])
        (jetRestrict le_rfl idx442 (Y + low4Shift Y Y')) 0 +
    (aerialManipulatorClassicalMech P).coriolisVec q1 v1 2 +
    AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q1 2 +
    P.lg * Real.sin (aerialManipulatorPhi P
      (jetRestrict le_rfl two_le_four_idx (Y + low4Shift Y Y'))) * fS1) / P.lr
  let fD0 : ℝ := (aerialManipulatorMetric P q0 2 0 *
      jetTotalDeriv (aerialManipulatorFvTilde P)
        (jetRestrict le_rfl three_add_one_le_four Y) 0 +
    aerialManipulatorMetric P q0 2 1 *
      jetTotalDeriv (aerialManipulatorFvTilde P)
        (jetRestrict le_rfl three_add_one_le_four Y) 1 +
    aerialManipulatorMetric P q0 2 2 * Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
    aerialManipulatorMetric P q0 2 3 *
      jetIterTotalDeriv 2 (fun W ↦ ![aerialManipulatorPhi P W])
        (jetRestrict le_rfl idx442 Y) 0 +
    (aerialManipulatorClassicalMech P).coriolisVec q0 v0 2 +
    AdjointSensitivity.coordGrad (aerialManipulatorPotential P) q0 2 +
    P.lg * Real.sin (aerialManipulatorPhi P
      (jetRestrict le_rfl two_le_four_idx Y)) * fS0) / P.lr
  have hfD : fD1 = fD0 := by
    dsimp only [fD1, fD0]
    rw [hm20, hm21, hm22, hm23, ha0, ha1, ha2, hddphi, hcor_eq, hgrad_eq, hphi, hfS]
  rw [aerialManipulatorFuTilde_def, aerialManipulatorFuTilde_def]
  dsimp only
  ext i; fin_cases i
  · exact hphi
  · change (fS1 - fD1) / 2 = (fS0 - fD0) / 2; rw [hfS, hfD]
  · change (fS1 + fD1) / 2 = (fS0 + fD0) / 2; rw [hfS, hfD]

end Papers.arxiv_2402_05023
