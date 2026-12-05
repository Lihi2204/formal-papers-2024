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

public import Papers.arxiv_2402_05023.AerialManipulatorGenFlat
public import Papers.arxiv_2402_05023.AerialManipulatorLinearization
public import Papers.arxiv_2402_05023.Theorem5Classification

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 6.1 Case ii) Reduced Linearizing Quasi-Static Feedback for the Aerial Manipulator

This module connects the generalized flatness witness `aerialManipulatorGenSystem P ys` and
Theorem 5 Case ii) (`thm_5_case_ii`, `κ̃₂ = (0, 2, 4)`) with the reduced local IFT chart and
feedback formula `aerialManipulatorKappa2Feedback` under the
repaired non-horizontal equilibrium condition `Real.sin (ys 2) ≠ 0`. It constructs a smooth
`QuasiStaticFeedback 6 3 4` realizing `IsLinearizingFeedback`, proves neighborhood agreement with
the reduced law `aerialManipulatorKappa2FeedbackLaw`, and proves local independence of
`(z_e, v_{z_e})`, `w̃^2_{[3,4]}`, and `w̃^3_{[1,4]}`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.aerialManipulatorKappa2Perm`
* `Papers.arxiv_2402_05023.aerialManipulatorKappa2_isKappaFormII`
* `Papers.arxiv_2402_05023.permSubJac2_aerialManipulatorGenSystem`
* `Papers.arxiv_2402_05023.isUnit_flatJacobianMatrix_aerialManipulatorKappa2`
* `Papers.arxiv_2402_05023.aerialManipulatorKappa2FeedbackLaw`
* `Papers.arxiv_2402_05023.aerialManipulatorKappa2FeedbackLaw_indep`
* `Papers.arxiv_2402_05023.aerialManipulator_kappa2_feedback_base`
* `Papers.arxiv_2402_05023.smooth_aerialManipulatorKappa2FeedbackLaw`
* `Papers.arxiv_2402_05023.aerialManipulator_kappa2_reduced_feedback`

## Source correspondence

Corresponds to `main.tex`, Section 6.1 (lines 489–515):
* Output permutation `y = (y^2, y^3, y^1)`:
  `aerialManipulatorKappa2Perm`, `aerialManipulatorKappa2_isKappaFormII`,
  `permSubJac2_aerialManipulatorGenSystem`.
* Reduced feedback law `ũ = α̃(x_e, θ, v_{x_e}, ω_θ, w̃^1_{[0,4]}, w̃^2_{[0,2]}, w̃^3)`:
  `aerialManipulatorKappa2FeedbackLaw`, `aerialManipulator_kappa2_reduced_feedback`.

## Formalization Notes

* Requires `Real.sin (ys 2) ≠ 0`, omitted at line 499 of `main.tex`; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section CaseIIPermutationAndJacobian

/-- Permutation `0 ↦ 1, 1 ↦ 2, 2 ↦ 0` reordering the flat output `(y^1, y^2, y^3)` to
`((y^2, y^3), y^1)` as in Section 6.1 Case ii). -/
@[expose] def aerialManipulatorKappa2Perm : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

@[simp] lemma aerialManipulatorKappa2Perm_0 : aerialManipulatorKappa2Perm 0 = 1 := rfl
@[simp] lemma aerialManipulatorKappa2Perm_1 : aerialManipulatorKappa2Perm 1 = 2 := rfl
@[simp] lemma aerialManipulatorKappa2Perm_2 : aerialManipulatorKappa2Perm 2 = 0 := rfl

/-- Verification that `κ̃₂ = (0, 2, 4)` has Theorem 5 Case ii) form under
permutation `(y^2, y^3, y^1)` with distinguished index `j₀ = 1` (`y^3`). -/
theorem aerialManipulatorKappa2_isKappaFormII :
    IsKappaFormII 4 1 aerialManipulatorKappa2Perm 1 aerialManipulatorKappa2 := by
  rw [isKappaFormII_iff]
  intro j
  fin_cases j <;> simp

/-- Under `(y^2, y^3, y^1)` and `j₀ = 1`, `permSubJac2 (aerialManipulatorGenSystem P ys)` agrees
exactly with `aerialManipulatorKappa2Matrix P (ys 2)`. -/
theorem permSubJac2_aerialManipulatorGenSystem (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    permSubJac2 (aerialManipulatorGenSystem P ys) aerialManipulatorKappa2Perm 1 =
      aerialManipulatorKappa2Matrix P (ys 2) := by
  ext i j
  rw [permSubJac2_apply]
  fin_cases j
  · have hlt : (0 : ℕ) < 4 - 1 - 1 := by decide
    rw [dite_eq_left hlt]
    change jacFqTilde0 (aerialManipulatorGenSystem P ys) i (aerialManipulatorKappa2Perm 0) = _
    rw [jacFqTilde0_aerialManipulatorGenSystem, aerialManipulatorJac0_apply,
      aerialManipulatorFqTildeEqJac_eq_case4, aerialManipulatorKappa2Matrix_apply]
    fin_cases i <;> simp
  · have hlt : (1 : ℕ) < 4 - 1 - 1 := by decide
    rw [dite_eq_left hlt]
    change jacFqTilde0 (aerialManipulatorGenSystem P ys) i (aerialManipulatorKappa2Perm 1) = _
    rw [jacFqTilde0_aerialManipulatorGenSystem, aerialManipulatorJac0_apply,
      aerialManipulatorFqTildeEqJac_eq_case4, aerialManipulatorKappa2Matrix_apply]
    fin_cases i <;> simp
  · have hnlt : ¬ ((2 : ℕ) < 4 - 1 - 1) := by decide
    rw [dite_eq_right hnlt]
    change jacFqTilde2 (aerialManipulatorGenSystem P ys) i (aerialManipulatorKappa2Perm 1) = _
    rw [jacFqTilde2_aerialManipulatorGenSystem, Matrix.of_apply,
      aerialManipulatorFqTildeEqJac_eq_case4, aerialManipulatorKappa2Matrix_apply]
    fin_cases i <;> simp

/-- Regularity of the `6 × 6` Jacobian `flatJacobianMatrix` of `aerialManipulatorGenFlat P ys`
for `κ̃₂ = (0, 2, 4)` whenever `Real.sin (ys 2) ≠ 0`. -/
theorem isUnit_flatJacobianMatrix_aerialManipulatorKappa2 (P : AerialManipulatorParams)
    {ys : Fin 3 → ℝ} (hsin : Real.sin (ys 2) ≠ 0) :
    IsUnit (flatJacobianMatrix (aerialManipulatorGenFlat P ys)
      aerialManipulatorKappa2_nonneg aerialManipulatorKappa2_weight) := by
  let G := aerialManipulatorGenSystem P ys
  have hκR : aerialManipulatorKappa2 ≤ G.flat.R := by
    rw [aerialManipulatorGenSystem_flat, aerialManipulatorGenFlat_R]
    exact aerialManipulatorKappa2_le_R
  have hweight : MultiIndex.weight aerialManipulatorKappa2 = ((2 * (4 - 1) : ℕ) : ℤ) := by
    rw [aerialManipulatorKappa2_weight]; norm_num
  have hrank : (permSubJac2 G aerialManipulatorKappa2Perm 1).rank = 4 - 1 := by
    rw [permSubJac2_aerialManipulatorGenSystem]
    exact (aerialManipulator_kappa2_rank_of_sin_ne_zero P hsin).1
  exact (prop_4 G.flat aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg hκR hweight).mp
    ((thm_5_case_ii G aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg hκR hweight
      aerialManipulatorKappa2Perm 1 aerialManipulatorKappa2_isKappaFormII).mpr hrank)

end CaseIIPermutationAndJacobian

section ReducedKappa2FeedbackLaw

/-- Index upper bound `(k : ℤ) ≤ MultiIndex.const 3 4 0` for `k : Fin 5`. -/
lemma idx4_le_const4 (k : Fin 5) : (k.1 : ℤ) ≤ MultiIndex.const 3 (4 : ℤ) 0 := by
  have := k.2; simp only [MultiIndex.const_apply]; omega

/-- Index upper bound `(k : ℤ) ≤ MultiIndex.const 3 4 1` for `k : Fin 3`. -/
lemma idx2_le_const4 (k : Fin 3) : (k.1 : ℤ) ≤ MultiIndex.const 3 (4 : ℤ) 1 := by
  have := k.2; simp only [MultiIndex.const_apply]; omega

/-- Reduced Case ii) feedback law `ũ = α̃(x_e, θ, v_{x_e}, ω_θ, w̃^1_{[0,4]}, w̃^2_{[0,2]},
w̃^3)` packaged as a `QuasiStaticFeedback` evaluation map on
`(Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 4)`. -/
noncomputable def aerialManipulatorKappa2FeedbackLaw (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0)
    (x : Fin 6 → ℝ) (W : JetSpace 0 (MultiIndex.const 3 (4 : ℤ))) : Fin 3 → ℝ :=
  aerialManipulatorKappa2Feedback P ys hsin
    ![x 0, x 2, x 3, x 5]
    (fun k ↦ W ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩)
    (fun k ↦ W ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩)
    (W ⟨2, ⟨0, by decide, by decide⟩⟩)

lemma aerialManipulatorKappa2FeedbackLaw_def (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0)
    (x : Fin 6 → ℝ) (W : JetSpace 0 (MultiIndex.const 3 (4 : ℤ))) :
    aerialManipulatorKappa2FeedbackLaw P ys hsin x W =
      aerialManipulatorKappa2Feedback P ys hsin
        ![x 0, x 2, x 3, x 5]
        (fun k ↦ W ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩)
        (fun k ↦ W ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩)
        (W ⟨2, ⟨0, by decide, by decide⟩⟩) := by
  rw [aerialManipulatorKappa2FeedbackLaw]

/-- `aerialManipulatorKappa2FeedbackLaw` is structurally independent of `(x 1, x 4)`
(`z_e, v_{z_e}`), `w̃^2_{[3,4]}`, and `w̃^3_{[1,4]}`. -/
theorem aerialManipulatorKappa2FeedbackLaw_indep (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0)
    {x x' : Fin 6 → ℝ} {W W' : JetSpace 0 (MultiIndex.const 3 (4 : ℤ))}
    (hx0 : x' 0 = x 0) (hx2 : x' 2 = x 2) (hx3 : x' 3 = x 3) (hx5 : x' 5 = x 5)
    (hw1 : ∀ k : Fin 5,
      W' ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩ =
        W ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩)
    (hw2 : ∀ k : Fin 3,
      W' ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩ =
        W ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩)
    (hw3 : W' ⟨2, ⟨0, by decide, by decide⟩⟩ = W ⟨2, ⟨0, by decide, by decide⟩⟩) :
    aerialManipulatorKappa2FeedbackLaw P ys hsin x' W' =
      aerialManipulatorKappa2FeedbackLaw P ys hsin x W := by
  rw [aerialManipulatorKappa2FeedbackLaw_def, aerialManipulatorKappa2FeedbackLaw_def]
  have hq : (![x' 0, x' 2, x' 3, x' 5] : Fin 4 → ℝ) = ![x 0, x 2, x 3, x 5] := by
    ext i; fin_cases i <;> simp [hx0, hx2, hx3, hx5]
  rw [hq, funext hw1, funext hw2, hw3]

private lemma shifted_eqJet_kappa2_0 (ys : Fin 3 → ℝ) (k : Fin 5) :
    jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
        (shiftedSeq aerialManipulatorKappa2 (eqSeq ys))
        ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩ =
      (![ys 0, 0, 0, 0, 0] : Fin 5 → ℝ) k := by
  rw [jetOfSeq_apply (hαA := by simp) (hαB := idx4_le_const4 k), shiftedSeq_apply,
    aerialManipulatorKappa2_apply_0]
  fin_cases k <;> simp

private lemma shifted_eqJet_kappa2_1 (ys : Fin 3 → ℝ) (k : Fin 3) :
    jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
        (shiftedSeq aerialManipulatorKappa2 (eqSeq ys))
        ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩ =
      (![0, 0, 0] : Fin 3 → ℝ) k := by
  rw [jetOfSeq_apply (hαA := by simp) (hαB := idx2_le_const4 k), shiftedSeq_apply,
    aerialManipulatorKappa2_apply_1]
  fin_cases k <;> simp

private lemma shifted_eqJet_kappa2_2 (ys : Fin 3 → ℝ) :
    jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
        (shiftedSeq aerialManipulatorKappa2 (eqSeq ys)) ⟨2, ⟨0, by decide, by decide⟩⟩ = 0 := by
  rw [jetOfSeq_apply (hαA := by simp) (hαB := by decide), shiftedSeq_apply,
    aerialManipulatorKappa2_apply_2]
  simp

/-- At equilibrium `(x₀, W₀)`, `aerialManipulatorKappa2FeedbackLaw` recovers the equilibrium
generalized input `aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys)`. -/
theorem aerialManipulator_kappa2_feedback_base (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    aerialManipulatorKappa2FeedbackLaw P ys hsin
      (aerialManipulatorGenFlat P ys).x₀
      (jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
        (shiftedSeq aerialManipulatorKappa2 (aerialManipulatorGenFlat P ys).ySeq₀)) =
      (aerialManipulatorGenFlat P ys).uSeq₀ 0 := by
  rw [aerialManipulatorKappa2FeedbackLaw_def, aerialManipulatorGenFlat_x₀,
    aerialManipulatorGenFlat_ySeq₀, aerialManipulatorGenFlat_uSeq₀]
  have hq : (![(![ys 0, ys 1 + P.re, ys 2, 0, 0, 0] : Fin 6 → ℝ) 0,
      (![ys 0, ys 1 + P.re, ys 2, 0, 0, 0] : Fin 6 → ℝ) 2,
      (![ys 0, ys 1 + P.re, ys 2, 0, 0, 0] : Fin 6 → ℝ) 3,
      (![ys 0, ys 1 + P.re, ys 2, 0, 0, 0] : Fin 6 → ℝ) 5] : Fin 4 → ℝ) =
      ![ys 0, ys 2, 0, 0] := by
    ext i; fin_cases i <;> rfl
  have hw1 : (fun k : Fin 5 ↦ jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
      (shiftedSeq aerialManipulatorKappa2 (eqSeq ys))
      ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩) = ![ys 0, 0, 0, 0, 0] :=
    funext (shifted_eqJet_kappa2_0 ys)
  have hw2 : (fun k : Fin 3 ↦ jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
      (shiftedSeq aerialManipulatorKappa2 (eqSeq ys))
      ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩) = ![0, 0, 0] :=
    funext (shifted_eqJet_kappa2_1 ys)
  have hw3 := shifted_eqJet_kappa2_2 ys
  rw [hq, hw1, hw2, hw3, aerialManipulatorKappa2Feedback_self]
  rfl

/-- Smoothness (`C^∞`) of the reduced Case ii) feedback law `aerialManipulatorKappa2FeedbackLaw`
at the equilibrium `(x₀, W₀)`. -/
theorem smooth_aerialManipulatorKappa2FeedbackLaw (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (aerialManipulatorKappa2FeedbackLaw P ys hsin))
      ((aerialManipulatorGenFlat P ys).x₀,
        jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
          (shiftedSeq aerialManipulatorKappa2 (aerialManipulatorGenFlat P ys).ySeq₀)) := by
  let chart := aerialManipulatorKappa2RedChart P ys hsin
  let pack : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (4 : ℤ)) → Kappa2RedParamIdx → ℝ :=
    fun p ↦ kappa2RedPackU ![p.1 0, p.1 2, p.1 3, p.1 5]
      (fun k ↦ p.2 ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩)
      (fun k ↦ p.2 ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩)
      (p.2 ⟨2, ⟨0, by decide, by decide⟩⟩)
  have hpack_cd : ContDiff ℝ ∞ pack := by
    rw [contDiff_pi]; intro idx
    rcases idx with i | k | k | u
    · fin_cases i <;>
        exact (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) _).comp contDiff_fst
    · exact (contDiff_apply ℝ (fun _ : JetIdx 0 (MultiIndex.const 3 (4 : ℤ)) ↦ ℝ) _).comp
        contDiff_snd
    · exact (contDiff_apply ℝ (fun _ : JetIdx 0 (MultiIndex.const 3 (4 : ℤ)) ↦ ℝ) _).comp
        contDiff_snd
    · cases u
      exact (contDiff_apply ℝ (fun _ : JetIdx 0 (MultiIndex.const 3 (4 : ℤ)) ↦ ℝ) _).comp
        contDiff_snd
  let p₀ := ((aerialManipulatorGenFlat P ys).x₀,
    jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
      (shiftedSeq aerialManipulatorKappa2 (aerialManipulatorGenFlat P ys).ySeq₀))
  have hpack₀ : pack p₀ = aerialManipulatorKappa2RedEqU ys := by
    ext idx
    rw [aerialManipulatorKappa2RedEqU_def]
    dsimp only [pack, p₀]
    rw [aerialManipulatorGenFlat_x₀, aerialManipulatorGenFlat_ySeq₀]
    rcases idx with i | k | k | u
    · fin_cases i <;> rfl
    · simp only [kappa2RedPackU_inr_inl, shifted_eqJet_kappa2_0]
    · simp only [kappa2RedPackU_inr_inr_inl, shifted_eqJet_kappa2_1]
    · cases u
      simp only [kappa2RedPackU_inr_inr_inr, shifted_eqJet_kappa2_2]
  have hmem_dom : pack p₀ ∈ chart.domain := by
    rw [hpack₀]; exact mem_domain_aerialManipulatorKappa2RedChart P ys hsin
  have hstate_cd : ContDiffAt ℝ ∞ chart.stateMap (pack p₀) :=
    chart.contDiffOn_stateMap.contDiffAt (chart.isOpen_domain.mem_nhds hmem_dom)
  have hcomp_state : ContDiffAt ℝ ∞ (fun p ↦ chart.stateMap (pack p)) p₀ :=
    hstate_cd.comp p₀ hpack_cd.contDiffAt
  have hass_cd : ContDiff ℝ ∞
      (fun q : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦ kappa2RedAssemble4 q.1 q.2) := by
    rw [contDiff_pi]; intro ⟨j, ⟨α, h0, h4⟩⟩
    have h0' : (0 : ℤ) ≤ α := Nat.cast_nonneg α
    fin_cases j
    · have h4' : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) 0 := by simpa using h4
      change ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦
        kappa2RedAssemble4 q.1 q.2 ⟨0, ⟨α, h0', h4'⟩⟩
      have heq : (fun q : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦
          kappa2RedAssemble4 q.1 q.2 ⟨0, ⟨α, h0', h4'⟩⟩) =
          fun q ↦ q.2 (Sum.inr (Sum.inl ⟨α, by change (α : ℤ) ≤ 4 at h4'; omega⟩)) :=
        funext fun q ↦ kappa2RedAssemble4_zero q.1 q.2 α h0' h4'
      rw [heq]
      exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd
    · have h4' : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) 1 := by simpa using h4
      change ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦
        kappa2RedAssemble4 q.1 q.2 ⟨1, ⟨α, h0', h4'⟩⟩
      have heq : (fun q : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦
          kappa2RedAssemble4 q.1 q.2 ⟨1, ⟨α, h0', h4'⟩⟩) =
          fun q ↦ if h2 : 2 ≤ α then
            q.2 (Sum.inr (Sum.inr (Sum.inl ⟨α - 2, by change (α : ℤ) ≤ 4 at h4'; omega⟩)))
          else 0 :=
        funext fun q ↦ kappa2RedAssemble4_one q.1 q.2 α h0' h4'
      rw [heq]
      by_cases h2 : 2 ≤ α <;> simp only [h2, ↓reduceDIte]
      · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd
      · exact contDiff_const
    · have h4' : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) 2 := by simpa using h4
      change ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦
        kappa2RedAssemble4 q.1 q.2 ⟨2, ⟨α, h0', h4'⟩⟩
      have heq : (fun q : (Fin 4 → ℝ) × (Kappa2RedParamIdx → ℝ) ↦
          kappa2RedAssemble4 q.1 q.2 ⟨2, ⟨α, h0', h4'⟩⟩) =
          fun q ↦ if h3 : α ≤ 3 then q.1 ⟨α, by omega⟩
          else q.2 (Sum.inr (Sum.inr (Sum.inr ()))) :=
        funext fun q ↦ kappa2RedAssemble4_two q.1 q.2 α h0' h4'
      rw [heq]
      by_cases h3 : α ≤ 3 <;> simp only [h3, ↓reduceDIte]
      · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_fst
      · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd
  have hass_pt : kappa2RedAssemble4 (chart.stateMap (pack p₀)) (pack p₀) =
      eqJet 0 ![4, 4, 4] ![ys 0, 0, ys 2] := by
    rw [hpack₀]
    change kappa2RedAssemble4
        ((aerialManipulatorKappa2RedChart P ys hsin).stateMap (aerialManipulatorKappa2RedEqU ys))
        (aerialManipulatorKappa2RedEqU ys) = _
    rw [stateMap_aerialManipulatorKappa2RedChart_self P ys hsin]
    exact kappa2RedAssemble4_eqJet ys
  have hfu_cd : ContDiffAt ℝ ∞ (aerialManipulatorFuTilde P)
      (kappa2RedAssemble4 (chart.stateMap (pack p₀)) (pack p₀)) := by
    rw [hass_pt]
    exact (smooth_aerialManipulatorFuTilde P).contDiffAt
      ((isOpen_aerialManipulatorFlatDom4 P).mem_nhds
        (eqJet_mem_aerialManipulatorFlatDom4 P ![ys 0, 0, ys 2]))
  have hres := hfu_cd.comp p₀
    (hass_cd.contDiffAt.comp p₀ (hcomp_state.prodMk hpack_cd.contDiffAt))
  refine hres.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  rw [Function.uncurry_apply_pair, aerialManipulatorKappa2FeedbackLaw_def,
    aerialManipulatorKappa2Feedback_def]
  dsimp only [pack, chart]
  rfl

/-- Section 6.1 Case ii) reduced linearizing quasi-static feedback theorem: around any
equilibrium `ys` satisfying `Real.sin (ys 2) ≠ 0`,
there exists `fb : QuasiStaticFeedback 6 3 4` for `κ̃₂ = (0, 2, 4)` such that:
1. `fb` is a linearizing quasi-static feedback (`IsLinearizingFeedback`) for
   `aerialManipulatorGenDynamics P`;
2. on an open neighborhood `V` of `(x₀, W₀)`, `fb.feedback` coincides identically with the reduced
   law `aerialManipulatorKappa2FeedbackLaw P ys hsin`;
3. on `V`, `fb.feedback` is independent of `(x 1, x 4)` (`z_e, v_{z_e}`), `w̃^2_{[3,4]}`, and
   `w̃^3_{[1,4]}`. -/
theorem aerialManipulator_kappa2_reduced_feedback (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (hsin : Real.sin (ys 2) ≠ 0) :
    let F := aerialManipulatorGenFlat P ys
    let W₀ := jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
      (shiftedSeq aerialManipulatorKappa2 F.ySeq₀)
    ∃ (fb : QuasiStaticFeedback 6 3 4)
      (V : Set ((Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (4 : ℤ)))),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap
        aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg 4 fb ∧
      IsOpen V ∧ (F.x₀, W₀) ∈ V ∧
      (∀ p ∈ V, fb.feedback p.1 p.2 = aerialManipulatorKappa2FeedbackLaw P ys hsin p.1 p.2) ∧
      (∀ p ∈ V, ∀ q ∈ V,
        q.1 0 = p.1 0 → q.1 2 = p.1 2 → q.1 3 = p.1 3 → q.1 5 = p.1 5 →
        (∀ k : Fin 5,
          q.2 ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩ =
            p.2 ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩) →
        (∀ k : Fin 3,
          q.2 ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩ =
            p.2 ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩) →
        q.2 ⟨2, ⟨0, by decide, by decide⟩⟩ = p.2 ⟨2, ⟨0, by decide, by decide⟩⟩ →
        fb.feedback q.1 q.2 = fb.feedback p.1 p.2) := by
  intro F W₀
  have hκR : aerialManipulatorKappa2 ≤ F.R := by
    rw [aerialManipulatorGenFlat_R]; exact aerialManipulatorKappa2_le_R
  have hRM : (F.R - MultiIndex.const 3 1) - aerialManipulatorKappa2 ≤ MultiIndex.const 3 (4 : ℤ) :=
    fun j ↦ by rw [aerialManipulatorGenFlat_R]; fin_cases j <;> decide
  have hSM : (![4, 4, 4] : MultiIndex 3) - aerialManipulatorKappa2 ≤ MultiIndex.const 3 (4 : ℤ) :=
    fun j ↦ by fin_cases j <;> decide
  have hJ := isUnit_flatJacobianMatrix_aerialManipulatorKappa2 P hsin
  obtain ⟨fb, ψ, hlin, hψ₀, hψ_cd, hψ_sol, hfb_eq⟩ :=
    exists_quasiStaticFeedback_of_isUnit_jacobian_bound F aerialManipulatorKappa2
      aerialManipulatorKappa2_nonneg hκR aerialManipulatorKappa2_weight hJ 4 hRM hSM
  have hR4_le : (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 ≤ ![4, 4, 4] := by
    intro j; fin_cases j <;> decide
  let Y_of : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (4 : ℤ)) → JetSpace 0 ![4, 4, 4] :=
    fun p ↦ jetSplice aerialManipulatorKappa2_nonneg ![4, 4, 4]
      (ψ p.1 (jetRestrict le_rfl hRM p.2)) (jetRestrict le_rfl hSM p.2)
  have harg_cont : ContinuousAt
      (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (4 : ℤ)) ↦
        (p.1, jetRestrict le_rfl hRM p.2)) (F.x₀, W₀) :=
    continuousAt_fst.prodMk
      ((contDiff_jetRestrict le_rfl hRM).continuous.continuousAt.comp continuousAt_snd)
  have hY_cont : ContinuousAt Y_of (F.x₀, W₀) := by
    have hψ_cont : ContinuousAt
        (fun p : (Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (4 : ℤ)) ↦
          ψ p.1 (jetRestrict le_rfl hRM p.2)) (F.x₀, W₀) := by
      refine ContinuousAt.comp (g := Function.uncurry ψ) ?_ harg_cont
      dsimp only; rw [jetRestrict_jetOfSeq]; exact hψ_cd.continuousAt
    exact ((contDiff_jetSplice aerialManipulatorKappa2_nonneg
        ![4, 4, 4]).continuous.continuousAt).comp
      (hψ_cont.prodMk
        ((contDiff_jetRestrict le_rfl hSM).continuous.continuousAt.comp continuousAt_snd))
  have hY_at₀ : Y_of (F.x₀, W₀) = eqJet 0 ![4, 4, 4] ys := by
    dsimp only [Y_of, W₀]
    rw [jetRestrict_jetOfSeq, jetRestrict_jetOfSeq, hψ₀, jetSplice_jetOfSeq_shifted,
      aerialManipulatorGenFlat_ySeq₀]
    rfl
  have hred_nhds : ∀ᶠ p in 𝓝 (F.x₀, W₀),
      Y_of p ∈ aerialManipulatorKappa2RedNeighborhood P ys hsin :=
    hY_cont.eventually (by
      rw [hY_at₀]
      exact (isOpen_aerialManipulatorKappa2RedNeighborhood P ys hsin).mem_nhds
        (eqJet_mem_aerialManipulatorKappa2RedNeighborhood P ys hsin))
  have hstate_nhds : ∀ᶠ p in 𝓝 (F.x₀, W₀),
      F.paramState (jetSplice aerialManipulatorKappa2_nonneg (F.R - MultiIndex.const 3 1)
        (ψ p.1 (jetRestrict le_rfl hRM p.2)) (jetRestrict le_rfl hRM p.2)) = p.1 :=
    harg_cont.eventually (by dsimp only [W₀]; rw [jetRestrict_jetOfSeq]; exact hψ_sol)
  have hev_eq : ∀ᶠ p in 𝓝 (F.x₀, W₀),
      fb.feedback p.1 p.2 = aerialManipulatorKappa2FeedbackLaw P ys hsin p.1 p.2 := by
    filter_upwards [hred_nhds, hstate_nhds] with p hp_red hp_state
    have hsp_eq : jetSplice aerialManipulatorKappa2_nonneg (F.R - MultiIndex.const 3 1)
          (ψ p.1 (jetRestrict le_rfl hRM p.2)) (jetRestrict le_rfl hRM p.2) =
        jetRestrict le_rfl hR4_le (Y_of p) := by
      ext ⟨j, ⟨α, h0, hR⟩⟩
      have hR' : (α : ℤ) ≤ ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) j := hR
      have h0' : (0 : ℤ) ≤ α := h0
      have h4' : (α : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) j := hR'.trans (hR4_le j)
      have hLHS := jetSplice_apply aerialManipulatorKappa2_nonneg (F.R - MultiIndex.const 3 1)
        (ψ p.1 (jetRestrict le_rfl hRM p.2)) (jetRestrict le_rfl hRM p.2) j α h0' hR
      have hRHS1 : jetRestrict le_rfl hR4_le (Y_of p) ⟨j, ⟨α, h0', hR'⟩⟩ =
          Y_of p ⟨j, ⟨α, h0', h4'⟩⟩ :=
        jetRestrict_apply (le_refl (0 : MultiIndex 3)) hR4_le (Y_of p) j α h0' hR'
      have hRHS2 := jetSplice_apply aerialManipulatorKappa2_nonneg ![4, 4, 4]
        (ψ p.1 (jetRestrict le_rfl hRM p.2)) (jetRestrict le_rfl hSM p.2) j α h0' h4'
      change jetSplice aerialManipulatorKappa2_nonneg (F.R - MultiIndex.const 3 1)
          (ψ p.1 (jetRestrict le_rfl hRM p.2)) (jetRestrict le_rfl hRM p.2) ⟨j, ⟨α, h0', hR⟩⟩ =
        jetRestrict le_rfl hR4_le (Y_of p) ⟨j, ⟨α, h0', hR'⟩⟩
      rw [hLHS, hRHS1]
      dsimp only [Y_of]
      rw [hRHS2]
      split_ifs with hlt
      · rfl
      · have hge : aerialManipulatorKappa2 j ≤ (α : ℤ) := not_lt.mp hlt
        have hsub1 : ((α - (aerialManipulatorKappa2 j).toNat : ℕ) : ℤ) ≤
            ((F.R - MultiIndex.const 3 1) - aerialManipulatorKappa2) j := by
          change ((α - (aerialManipulatorKappa2 j).toNat : ℕ) : ℤ) ≤
            ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 - aerialManipulatorKappa2) j
          simp only [Pi.sub_apply, MultiIndex.const_apply] at hR' ⊢
          have := aerialManipulatorKappa2_nonneg j
          omega
        have hsub2 : ((α - (aerialManipulatorKappa2 j).toNat : ℕ) : ℤ) ≤
            ((![4, 4, 4] : MultiIndex 3) - aerialManipulatorKappa2) j := by
          simp only [Pi.sub_apply] at hR' ⊢
          have := aerialManipulatorKappa2_nonneg j
          omega
        exact (jetRestrict_apply (le_refl (0 : MultiIndex 3)) hRM p.2 j
          (α - (aerialManipulatorKappa2 j).toNat) (Nat.cast_nonneg _) hsub1).trans
          (jetRestrict_apply (le_refl (0 : MultiIndex 3)) hSM p.2 j
            (α - (aerialManipulatorKappa2 j).toNat) (Nat.cast_nonneg _) hsub2).symm
    rw [hsp_eq] at hp_state
    change aerialManipulatorGenParamState P (jetRestrict le_rfl hR4_le (Y_of p)) = p.1 at hp_state
    rw [aerialManipulatorGenParamState_def] at hp_state
    have hfq0 : aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_four_idx (Y_of p)) 0 =
        p.1 0 := congrFun hp_state 0
    have hfq2 : aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_four_idx (Y_of p)) 2 =
        p.1 2 := congrFun hp_state 2
    have hfv0 : aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_four_idx (Y_of p)) 0 =
        p.1 3 := congrFun hp_state 3
    have hfv2 : aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_four_idx (Y_of p)) 2 =
        p.1 5 := congrFun hp_state 5
    have hq_vec : (![aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_four_idx (Y_of p)) 0,
        aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_four_idx (Y_of p)) 2,
        aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_four_idx (Y_of p)) 0,
        aerialManipulatorFvTilde P (jetRestrict le_rfl three_le_four_idx (Y_of p)) 2] :
        Fin 4 → ℝ) = ![p.1 0, p.1 2, p.1 3, p.1 5] := by
      ext i; fin_cases i <;> simp [hfq0, hfq2, hfv0, hfv2]
    have hw1 : (fun k : Fin 5 ↦ Y_of p ⟨0, ⟨k.1, Int.natCast_nonneg k.1,
        Int.ofNat_le.mpr (Nat.le_of_lt_succ k.2)⟩⟩) =
        fun k : Fin 5 ↦ p.2 ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩ := by
      ext k
      have hge1 : aerialManipulatorKappa2 0 ≤ (k.1 : ℤ) := by
        rw [aerialManipulatorKappa2_apply_0]; exact Int.natCast_nonneg k.1
      have hS1 : (k.1 : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) 0 := by
        simp only [Matrix.cons_val_zero]; exact Int.ofNat_le.mpr (Nat.le_of_lt_succ k.2)
      have hB1 : ((k.1 - (aerialManipulatorKappa2 0).toNat : ℕ) : ℤ) ≤
          ((![4, 4, 4] : MultiIndex 3) - aerialManipulatorKappa2) 0 := by
        change ((k.1 - (aerialManipulatorKappa2 0).toNat : ℕ) : ℤ) ≤
          (![4, 4, 4] : MultiIndex 3) 0 - aerialManipulatorKappa2 0
        rw [aerialManipulatorKappa2_apply_0]
        have : (![4, 4, 4] : MultiIndex 3) 0 = 4 := rfl
        have := k.2; omega
      calc Y_of p ⟨0, ⟨k.1, Int.natCast_nonneg k.1,
            Int.ofNat_le.mpr (Nat.le_of_lt_succ k.2)⟩⟩
          = jetRestrict le_rfl hSM p.2 ⟨0, ⟨k.1 - (aerialManipulatorKappa2 0).toNat,
              Nat.cast_nonneg _, hB1⟩⟩ :=
            jetSplice_apply_ge aerialManipulatorKappa2_nonneg ![4, 4, 4]
              (ψ p.1 (jetRestrict le_rfl hRM p.2)) (jetRestrict le_rfl hSM p.2)
              0 k.1 (Int.natCast_nonneg k.1) hS1 hge1
        _ = p.2 ⟨0, ⟨k.1, Int.natCast_nonneg k.1, idx4_le_const4 k⟩⟩ := by
            rw [jetRestrict_apply (hαA := Nat.cast_nonneg _) (hαB := hB1)]
            exact congrArg p.2 (Sigma.ext rfl (heq_of_eq (JetOrderRange.ext (by
              simp [aerialManipulatorKappa2_apply_0]))))
    have hw2 : (fun k : Fin 3 ↦ Y_of p ⟨1, ⟨k.1 + 2, Int.natCast_nonneg (k.1 + 2),
        Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.le_of_lt_succ k.2) 2)⟩⟩) =
        fun k : Fin 3 ↦ p.2 ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩ := by
      ext k
      have hge2 : aerialManipulatorKappa2 1 ≤ ((k.1 + 2 : ℕ) : ℤ) := by
        rw [aerialManipulatorKappa2_apply_1]; omega
      have hS2 : ((k.1 + 2 : ℕ) : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) 1 := by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; have := k.2; omega
      have hB2 : ((k.1 + 2 - (aerialManipulatorKappa2 1).toNat : ℕ) : ℤ) ≤
          ((![4, 4, 4] : MultiIndex 3) - aerialManipulatorKappa2) 1 := by
        change ((k.1 + 2 - (aerialManipulatorKappa2 1).toNat : ℕ) : ℤ) ≤
          (![4, 4, 4] : MultiIndex 3) 1 - aerialManipulatorKappa2 1
        rw [aerialManipulatorKappa2_apply_1]
        have : (![4, 4, 4] : MultiIndex 3) 1 = 4 := rfl
        have := k.2; omega
      calc Y_of p ⟨1, ⟨k.1 + 2, Int.natCast_nonneg (k.1 + 2),
            Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.le_of_lt_succ k.2) 2)⟩⟩
          = jetRestrict le_rfl hSM p.2 ⟨1, ⟨k.1 + 2 - (aerialManipulatorKappa2 1).toNat,
              Nat.cast_nonneg _, hB2⟩⟩ :=
            jetSplice_apply_ge aerialManipulatorKappa2_nonneg ![4, 4, 4]
              (ψ p.1 (jetRestrict le_rfl hRM p.2)) (jetRestrict le_rfl hSM p.2)
              1 (k.1 + 2) (Int.natCast_nonneg (k.1 + 2)) hS2 hge2
        _ = p.2 ⟨1, ⟨k.1, Int.natCast_nonneg k.1, idx2_le_const4 k⟩⟩ := by
            rw [jetRestrict_apply (hαA := Nat.cast_nonneg _) (hαB := hB2)]
            exact congrArg p.2 (Sigma.ext rfl (heq_of_eq (JetOrderRange.ext (by
              simp [aerialManipulatorKappa2_apply_1]))))
    have hw3 : Y_of p ⟨2, ⟨4, by decide, by decide⟩⟩ = p.2 ⟨2, ⟨0, by decide, by decide⟩⟩ := by
      have hge3 : aerialManipulatorKappa2 2 ≤ (4 : ℤ) := by
        rw [aerialManipulatorKappa2_apply_2]
      have hS3 : (4 : ℤ) ≤ (![4, 4, 4] : MultiIndex 3) 2 := by decide
      have hB3 : ((4 - (aerialManipulatorKappa2 2).toNat : ℕ) : ℤ) ≤
          ((![4, 4, 4] : MultiIndex 3) - aerialManipulatorKappa2) 2 := by
        change ((4 - (aerialManipulatorKappa2 2).toNat : ℕ) : ℤ) ≤
          (![4, 4, 4] : MultiIndex 3) 2 - aerialManipulatorKappa2 2
        rw [aerialManipulatorKappa2_apply_2]; decide
      calc Y_of p ⟨2, ⟨4, by decide, by decide⟩⟩
          = jetRestrict le_rfl hSM p.2 ⟨2, ⟨4 - (aerialManipulatorKappa2 2).toNat,
              Nat.cast_nonneg _, hB3⟩⟩ :=
            jetSplice_apply_ge aerialManipulatorKappa2_nonneg ![4, 4, 4]
              (ψ p.1 (jetRestrict le_rfl hRM p.2)) (jetRestrict le_rfl hSM p.2)
              2 4 (by decide) hS3 hge3
        _ = p.2 ⟨2, ⟨0, by decide, by decide⟩⟩ := by
            rw [jetRestrict_apply (hαA := Nat.cast_nonneg _) (hαB := hB3)]
            exact congrArg p.2 (Sigma.ext rfl (heq_of_eq (JetOrderRange.ext (by
              simp [aerialManipulatorKappa2_apply_2]))))
    have hlaw := aerialManipulatorKappa2Feedback_eq_FuTilde_of_jet P ys hsin hp_red
    dsimp only at hlaw
    rw [hq_vec, hw1, hw2, hw3] at hlaw
    rw [hfb_eq, aerialManipulatorGenFlat_paramInput, aerialManipulatorKappa2FeedbackLaw_def, hlaw]
    rfl
  obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hev_eq
  refine ⟨fb, V, hlin, hV_open, hV_mem, fun p hp ↦ hV_sub hp, fun p hp q hq h0 h2 h3 h5
      hw1 hw2 hw3 ↦ ?_⟩
  rw [hV_sub hq, hV_sub hp]
  exact aerialManipulatorKappa2FeedbackLaw_indep P ys hsin h0 h2 h3 h5 hw1 hw2 hw3

end ReducedKappa2FeedbackLaw

end Papers.arxiv_2402_05023
