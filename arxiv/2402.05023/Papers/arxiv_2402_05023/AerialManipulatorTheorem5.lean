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

public import Papers.arxiv_2402_05023.AerialManipulatorKappa2Feedback

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Theorem 5 Applied to the Planar Aerial Manipulator and Section 7 Conclusions

This module applies Theorem 5 and the Section 6.1 reduced feedback synthesis
to the 3-DOF generalized planar aerial manipulator `aerialManipulatorGenSystem P ys`
(`\label{sec_lag_con}` and Section 6.1 of `arXiv:2402.05023`), together with the general
non-existence remark of Section 7 and public non-vacuity witnesses on `unitAerialManipulatorParams`:

1. **Case i) (`κ̃₁ = (2, 2, 2)`)**: unconditional existence of a smooth linearizing quasi-static
   feedback for every parameter tuple `P` and every equilibrium `ys : Fin 3 → ℝ`.
2. **Case ii) (`κ̃₂ = (0, 2, 4)`)**: sharp linearizability equivalence `↔ Real.sin (ys 2) ≠ 0`,
   together with standard-Lean-axioms disproofs of the unconditional claim at lines 489–501 of
   `main.tex` (horizontal gripper `sin(y^3_s) = 0`, exemplified at
   `ys = 0` and `ys = ![0, 0, Real.pi]`).
3. **Complete multi-index classification**: for any `0 ≤ κ ≤ ![4, 4, 4]` with `#κ = 6`, a
   linearizing quasi-static feedback exists iff `κ = (2, 2, 2)` or
   `(κ = (0, 2, 4) ∧ Real.sin (ys 2) ≠ 0)`, ruling out all other permutations of `(0, 2, 4)`.
4. **Section 7 non-existence remark and non-vacuity**: general criterion when all Case i) /
   Case ii) Jacobian submatrices are singular, and explicit contrasting witnesses on
   `unitAerialManipulatorParams` at `ys = ![0, 0, Real.pi / 2]` and `ys = 0`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.aerialManipulatorKappa1_isKappaFormI`
* `Papers.arxiv_2402_05023.aerialManipulator_kappa1_linearizable`
* `Papers.arxiv_2402_05023.aerialManipulator_yBar_rank`
* `Papers.arxiv_2402_05023.aerialManipulator_kappa2_linearizable_iff`
* `Papers.arxiv_2402_05023.aerialManipulator_kappa2_not_linearizable_of_sin_eq_zero`
* `Papers.arxiv_2402_05023.aerialManipulator_kappa2_counterexample_zero`
* `Papers.arxiv_2402_05023.aerialManipulator_kappa2_counterexample_pi`
* `Papers.arxiv_2402_05023.aerialManipulator_kappa2_unconditional_rank_refutation`
* `Papers.arxiv_2402_05023.aerialManipulator_kappa2_unconditional_linearizability_refutation`
* `Papers.arxiv_2402_05023.aerialManipulator_feasible_kappa_classification`
* `Papers.arxiv_2402_05023.no_linearizing_feedback_of_all_subJac_rank_lt`
* `Papers.arxiv_2402_05023.aerialManipulator_system_nonvacuity`

## Source correspondence

Corresponds to `main.tex`, Section 6.1 (lines 474–515) and
Section 7 (line 518).

## Formalization Notes

* Refutes the unconditional `κ̃₂ = (0, 2, 4)` rank-3 and existence assertion at lines 489–501 of
  `main.tex` whenever `Real.sin (ys 2) = 0`, and provides the sharp
  repaired equivalence `↔ Real.sin (ys 2) ≠ 0`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section AerialManipulatorCaseI

/-- Nonnegativity `0 ≤ κ̃₁` for `κ̃₁ = (2, 2, 2)`. -/
theorem aerialManipulatorKappa1_nonneg : 0 ≤ aerialManipulatorKappa1 := by
  intro j; fin_cases j <;> decide

/-- Verification that `κ̃₁ = (2, 2, 2)` satisfies Theorem 5 Case i) under
the identity permutation `Equiv.refl (Fin 3)`. -/
theorem aerialManipulatorKappa1_isKappaFormI :
    IsKappaFormI 4 1 (Equiv.refl (Fin 3)) aerialManipulatorKappa1 := by
  rw [isKappaFormI_iff]
  intro j
  fin_cases j <;> simp

/-- Under `Equiv.refl (Fin 3)`, `permSubJac0 (aerialManipulatorGenSystem P ys)` equals
`aerialManipulatorJac0 P ys = I₃`. -/
theorem permSubJac0_aerialManipulatorGenSystem (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    permSubJac0 (aerialManipulatorGenSystem P ys) (Equiv.refl (Fin 3)) =
      aerialManipulatorJac0 P ys := by
  ext i j
  rw [permSubJac0_apply]
  change jacFqTilde0 (aerialManipulatorGenSystem P ys) i j = aerialManipulatorJac0 P ys i j
  rw [jacFqTilde0_aerialManipulatorGenSystem]

/-- Case i) rank condition `rank(∂_y F_{q̃}|_{y_s}) = 3 = 4 - 1` holds
unconditionally for all `P` and `ys`. -/
theorem permSubJac0_aerialManipulatorGenSystem_rank (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    (permSubJac0 (aerialManipulatorGenSystem P ys) (Equiv.refl (Fin 3))).rank = 4 - 1 := by
  rw [permSubJac0_aerialManipulatorGenSystem, aerialManipulatorJac0_rank]

/-- Section 6.1 Case i) (`κ̃₁ = (2, 2, 2)`): for every `P : AerialManipulatorParams` and every
equilibrium `ys : Fin 3 → ℝ`, there exists a smooth linearizing quasi-static feedback law. -/
theorem aerialManipulator_kappa1_linearizable (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    let F := aerialManipulatorGenFlat P ys
    ∃ (M : ℕ) (fb : QuasiStaticFeedback (2 * (4 - 1)) (4 - 1) M),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap
        aerialManipulatorKappa1 aerialManipulatorKappa1_nonneg M fb := by
  let G := aerialManipulatorGenSystem P ys
  have hκR : aerialManipulatorKappa1 ≤ G.flat.R := by
    rw [aerialManipulatorGenSystem_flat, aerialManipulatorGenFlat_R]
    exact aerialManipulatorKappa1_le_R
  have hweight : MultiIndex.weight aerialManipulatorKappa1 = ((2 * (4 - 1) : ℕ) : ℤ) := by
    rw [aerialManipulatorKappa1_weight]; norm_num
  exact (thm_5_case_i G aerialManipulatorKappa1 aerialManipulatorKappa1_nonneg hκR hweight
    (Equiv.refl (Fin 3)) aerialManipulatorKappa1_isKappaFormI).mpr
    (permSubJac0_aerialManipulatorGenSystem_rank P ys)

end AerialManipulatorCaseI

section AerialManipulatorCaseII

/-- Under `ȳ = (y^2, y^3)`, `rank(∂_{ȳ} F_{q̃}|_{y_s}) = 2 = p - k - 1` unconditionally. -/
theorem aerialManipulator_yBar_rank (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      jacFqTilde0 (aerialManipulatorGenSystem P ys) i
        (aerialManipulatorKappa2Perm ⟨j.1, by omega⟩)).rank = 4 - 1 - 1 := by
  have heq :
      (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
        jacFqTilde0 (aerialManipulatorGenSystem P ys) i
          (aerialManipulatorKappa2Perm ⟨j.1, by omega⟩)) =
      aerialManipulatorYBarJac P ys := by
    ext i j
    rw [Matrix.of_apply, jacFqTilde0_aerialManipulatorGenSystem, aerialManipulatorJac0_apply,
      aerialManipulatorYBarJac_apply]
    fin_cases j <;> rfl
  rw [heq]
  exact aerialManipulatorYBarJac_rank P ys

/-- Sharp Case ii) (`κ̃₂ = (0, 2, 4)`) linearizability equivalence (repairing lines 489–501 of
`main.tex`): a smooth linearizing quasi-static feedback law for
`κ̃₂ = (0, 2, 4)` exists around `ys` if and only if `Real.sin (ys 2) ≠ 0`. -/
theorem aerialManipulator_kappa2_linearizable_iff (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    let F := aerialManipulatorGenFlat P ys
    (∃ (M : ℕ) (fb : QuasiStaticFeedback 6 3 M),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap
        aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg M fb) ↔
      Real.sin (ys 2) ≠ 0 := by
  let G := aerialManipulatorGenSystem P ys
  have hκR : aerialManipulatorKappa2 ≤ G.flat.R := by
    rw [aerialManipulatorGenSystem_flat, aerialManipulatorGenFlat_R]
    exact aerialManipulatorKappa2_le_R
  have hweight : MultiIndex.weight aerialManipulatorKappa2 = ((2 * (4 - 1) : ℕ) : ℤ) := by
    rw [aerialManipulatorKappa2_weight]; norm_num
  have hiff := thm_5_case_ii G aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg hκR hweight
    aerialManipulatorKappa2Perm 1 aerialManipulatorKappa2_isKappaFormII
  change (∃ (M : ℕ) (fb : QuasiStaticFeedback (2 * (4 - 1)) (4 - 1) M),
      IsLinearizingFeedback G.sys G.flat.x₀ G.flat.uSeq₀ G.flat.ySeq₀
        G.flat.hB_le G.flat.outputMap aerialManipulatorKappa2
        aerialManipulatorKappa2_nonneg M fb) ↔ Real.sin (ys 2) ≠ 0
  rw [hiff, permSubJac2_aerialManipulatorGenSystem]
  constructor
  · intro hrk hsin
    have hsing := aerialManipulator_kappa2_singular_of_sin_eq_zero P hsin
    omega
  · intro hne
    exact (aerialManipulator_kappa2_rank_of_sin_ne_zero P hne).1

/-- Horizontal-gripper non-linearizability theorem: whenever `Real.sin (ys 2) = 0`, no smooth
linearizing quasi-static feedback law exists for `κ̃₂ = (0, 2, 4)` around equilibrium `ys`. -/
theorem aerialManipulator_kappa2_not_linearizable_of_sin_eq_zero (P : AerialManipulatorParams)
    {ys : Fin 3 → ℝ} (hsin : Real.sin (ys 2) = 0) :
    let F := aerialManipulatorGenFlat P ys
    ¬ ∃ (M : ℕ) (fb : QuasiStaticFeedback 6 3 M),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap
        aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg M fb := by
  intro F hex
  exact ((aerialManipulator_kappa2_linearizable_iff P ys).mp hex) hsin

/-- Horizontal-gripper counterexample at `ys = 0` (`y^3_s = 0`): `(x₀, u₀)` is a genuine global
equilibrium solution, the `3 × 3` and `6 × 6` Case ii) Jacobians are rank-deficient, and no
linearizing quasi-static feedback exists for `κ̃₂ = (0, 2, 4)`. -/
theorem aerialManipulator_kappa2_counterexample_zero (P : AerialManipulatorParams) :
    let F := aerialManipulatorGenFlat P 0
    (aerialManipulatorGenDynamics P).IsSolution Set.univ (fun _ ↦ F.x₀) (fun _ ↦ F.uSeq₀ 0) ∧
    (aerialManipulatorKappa2Matrix P 0).rank < 3 ∧
    (aerialManipulatorKappa2StateJac P 0).rank < 6 ∧
    ¬ ∃ (M : ℕ) (fb : QuasiStaticFeedback 6 3 M),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap
        aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg M fb := by
  have hsol : (aerialManipulatorGenDynamics P).IsSolution Set.univ
      (fun _ ↦ (aerialManipulatorGenFlat P 0).x₀)
      (fun _ ↦ (aerialManipulatorGenFlat P 0).uSeq₀ 0) :=
    (aerialManipulatorGenFlat P 0).equilibrium_isSolution
      (aerialManipulatorGenFlat_ySeq₀ P 0)
  have hsing := aerialManipulator_kappa2_singular_at_zero P
  have hnl := aerialManipulator_kappa2_not_linearizable_of_sin_eq_zero P
    (ys := 0) (by simp)
  exact ⟨hsol, hsing.1, hsing.2.1, hnl⟩

/-- Horizontal-gripper counterexample at `ys = ![0, 0, Real.pi]` (`y^3_s = π`): `(x₀, u₀)` is a
genuine global equilibrium solution, the `3 × 3` and `6 × 6` Case ii) Jacobians are
rank-deficient, and no linearizing quasi-static feedback exists for `κ̃₂ = (0, 2, 4)`. -/
theorem aerialManipulator_kappa2_counterexample_pi (P : AerialManipulatorParams) :
    let F := aerialManipulatorGenFlat P ![0, 0, Real.pi]
    (aerialManipulatorGenDynamics P).IsSolution Set.univ (fun _ ↦ F.x₀) (fun _ ↦ F.uSeq₀ 0) ∧
    (aerialManipulatorKappa2Matrix P Real.pi).rank < 3 ∧
    (aerialManipulatorKappa2StateJac P ![0, 0, Real.pi]).rank < 6 ∧
    ¬ ∃ (M : ℕ) (fb : QuasiStaticFeedback 6 3 M),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap
        aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg M fb := by
  have hsol : (aerialManipulatorGenDynamics P).IsSolution Set.univ
      (fun _ ↦ (aerialManipulatorGenFlat P ![0, 0, Real.pi]).x₀)
      (fun _ ↦ (aerialManipulatorGenFlat P ![0, 0, Real.pi]).uSeq₀ 0) :=
    (aerialManipulatorGenFlat P ![0, 0, Real.pi]).equilibrium_isSolution
      (aerialManipulatorGenFlat_ySeq₀ P ![0, 0, Real.pi])
  have hsing := aerialManipulator_kappa2_singular_at_pi P
  have hnl := aerialManipulator_kappa2_not_linearizable_of_sin_eq_zero P
    (ys := ![0, 0, Real.pi]) (by simp)
  exact ⟨hsol, hsing.1, hsing.2.1, hnl⟩

/-- Standard-Lean-axioms disproof of the unconditional rank-3 display at lines 490–500 of
`main.tex` (`arXiv:2402.05023`), witnessed on
`unitAerialManipulatorParams` at `ys = 0`. -/
theorem aerialManipulator_kappa2_unconditional_rank_refutation :
    ¬ ∀ (P : AerialManipulatorParams) (ys : Fin 3 → ℝ),
      (permSubJac2 (aerialManipulatorGenSystem P ys) aerialManipulatorKappa2Perm 1).rank =
        4 - 1 := by
  intro hall
  have h := hall unitAerialManipulatorParams 0
  rw [permSubJac2_aerialManipulatorGenSystem] at h
  have hlt := (aerialManipulator_kappa2_singular_at_zero unitAerialManipulatorParams).1
  have h02 : (0 : Fin 3 → ℝ) 2 = 0 := rfl
  rw [h02] at h
  omega

/-- Standard-Lean-axioms disproof of the unconditional Case ii) feedback existence assertion at
line 501 of `main.tex` (`arXiv:2402.05023`), witnessed on
`unitAerialManipulatorParams` at `ys = 0`. -/
theorem aerialManipulator_kappa2_unconditional_linearizability_refutation :
    ¬ ∀ (P : AerialManipulatorParams) (ys : Fin 3 → ℝ),
      let F := aerialManipulatorGenFlat P ys
      ∃ (M : ℕ) (fb : QuasiStaticFeedback 6 3 M),
        IsLinearizingFeedback (aerialManipulatorGenDynamics P)
          F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap
          aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg M fb := by
  intro hall
  exact (aerialManipulator_kappa2_counterexample_zero unitAerialManipulatorParams).2.2.2
    (hall unitAerialManipulatorParams 0)

end AerialManipulatorCaseII

section CompleteClassificationAndSection7

private lemma permSubJac2_col_exists_nonzero_of_rank_three {p k : ℕ}
    {C : ConfigFlatClassicalLC p} {split : ActuationSplit p (p - 1) k}
    (G : GeneralizedLCSystem C split) (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1))
    (hpk : p - k = 3) (hrk : (permSubJac2 G σ j₀).rank = p - k) (i : Fin (p - k)) :
    ∃ j : Fin (p - k), permSubJac2 G σ j₀ i j ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hsup : Function.support (permSubJac2 G σ j₀).row ⊆ Finset.univ.erase i := by
    intro r hr
    rw [Finset.mem_coe, Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ r⟩
    intro hri
    subst hri
    apply hr
    ext j
    exact hzero j
  have hle := Matrix.rank_le_card_of_support_subset (permSubJac2 G σ j₀)
    (Finset.univ.erase i) hsup
  have hcard : (Finset.univ.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, hpk]
  omega

/-- Complete classification of feasible linearizing multi-indices `0 ≤ κ ≤ ![4, 4, 4]` with
`#κ = 6` for the planar aerial manipulator: `κ` admits a smooth linearizing quasi-static feedback
law around equilibrium `ys` if and only if `κ = (2, 2, 2)` or
`(κ = (0, 2, 4) ∧ Real.sin (ys 2) ≠ 0)`. In particular, the remaining five permutations of
`(0, 2, 4)` (`(0, 4, 2)`, `(2, 0, 4)`, `(4, 0, 2)`, `(2, 4, 0)`, `(4, 2, 0)`) are never
linearizable. -/
theorem aerialManipulator_feasible_kappa_classification (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (κ : MultiIndex 3) (hκ : 0 ≤ κ) (hκR : κ ≤ ![4, 4, 4])
    (hweight : MultiIndex.weight κ = 6) :
    let F := aerialManipulatorGenFlat P ys
    (∃ (M : ℕ) (fb : QuasiStaticFeedback 6 3 M),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap κ hκ M fb) ↔
      κ = aerialManipulatorKappa1 ∨ (κ = aerialManipulatorKappa2 ∧ Real.sin (ys 2) ≠ 0) := by
  intro F
  constructor
  · intro hex
    let G := aerialManipulatorGenSystem P ys
    have hκG : κ ≤ G.flat.R := by
      rw [aerialManipulatorGenSystem_flat, aerialManipulatorGenFlat_R]; exact hκR
    have hwt : MultiIndex.weight κ = ((2 * (4 - 1) : ℕ) : ℤ) := by rw [hweight]; norm_num
    have hnec := thm_5_necessity G κ hκ hκG hwt hex
    rcases hnec with ⟨σ, hI, _⟩ | ⟨σ, j₀, hII, hrk⟩
    · left
      ext r
      have h := (isKappaFormI_iff 4 1 σ κ).mp hI (σ.symm r)
      rw [Equiv.apply_symm_apply] at h
      have hlt : (σ.symm r).1 < 4 - 1 := by have := (σ.symm r).2; omega
      rw [ite_eq_left hlt] at h
      rw [h, aerialManipulatorKappa1_apply]
    · right
      have hrow1 := permSubJac2_col_exists_nonzero_of_rank_three G σ j₀ rfl hrk 1
      have hrow2 := permSubJac2_col_exists_nonzero_of_rank_three G σ j₀ rfl hrk 2
      have hrow0 := permSubJac2_col_exists_nonzero_of_rank_three G σ j₀ rfl hrk 0
      have hjac0 : ∀ i : Fin 3, ∀ r : Fin 3,
          jacFqTilde0 G i r = if i = r then 1 else 0 := fun i r ↦ by
        rw [jacFqTilde0_aerialManipulatorGenSystem, aerialManipulatorJac0_eq_one, Matrix.one_apply]
      have hjac2_1 : ∀ r : Fin 3, jacFqTilde2 G 1 r = 0 := fun r ↦ by
        rw [jacFqTilde2_aerialManipulatorGenSystem, Matrix.of_apply,
          aerialManipulatorFqTildeEqJac_eq_case4, aerialManipulatorFqTildeCase4Matrix_apply]
        simp
      have hjac2_2 : ∀ r : Fin 3, jacFqTilde2 G 2 r = 0 := fun r ↦ by
        rw [jacFqTilde2_aerialManipulatorGenSystem, Matrix.of_apply,
          aerialManipulatorFqTildeEqJac_eq_case4, aerialManipulatorFqTildeCase4Matrix_apply]
        simp
      have hjac2_0 : ∀ r : Fin 3, jacFqTilde2 G 0 r =
          if r = 0 then aerialManipulatorAlpha P (ys 2)
          else if r = 2 then aerialManipulatorBeta P (ys 2) else 0 := fun r ↦ by
        rw [jacFqTilde2_aerialManipulatorGenSystem, Matrix.of_apply,
          aerialManipulatorFqTildeEqJac_eq_case4, aerialManipulatorFqTildeCase4Matrix_apply]
        simp
      obtain ⟨c₁, hc₁⟩ := hrow1
      rw [permSubJac2_apply] at hc₁
      have hc₁_lt : c₁.1 < 2 := by
        by_contra hge
        rw [dite_eq_right hge, hjac2_1] at hc₁
        exact hc₁ rfl
      rw [dite_eq_left hc₁_lt, hjac0] at hc₁
      have hσ1 : σ ⟨c₁.1, by omega⟩ = 1 := by
        by_contra hne
        rw [ite_eq_right (Ne.symm hne)] at hc₁
        exact hc₁ rfl
      obtain ⟨c₂, hc₂⟩ := hrow2
      rw [permSubJac2_apply] at hc₂
      have hc₂_lt : c₂.1 < 2 := by
        by_contra hge
        rw [dite_eq_right hge, hjac2_2] at hc₂
        exact hc₂ rfl
      rw [dite_eq_left hc₂_lt, hjac0] at hc₂
      have hσ2 : σ ⟨c₂.1, by omega⟩ = 2 := by
        by_contra hne
        rw [ite_eq_right (Ne.symm hne)] at hc₂
        exact hc₂ rfl
      have hσ_2 : σ 2 = 0 := by
        have hne1 : (σ 2).1 ≠ (1 : ℕ) := fun h ↦ by
          have hinj := σ.injective ((Fin.ext (by simpa using h) : σ 2 = 1).trans hσ1.symm)
          have hv : (2 : Fin (4 - 1)).1 = c₁.1 := congrArg Fin.val hinj
          change 2 = c₁.1 at hv; omega
        have hne2 : (σ 2).1 ≠ (2 : ℕ) := fun h ↦ by
          have hinj := σ.injective ((Fin.ext (by simpa using h) : σ 2 = 2).trans hσ2.symm)
          have hv : (2 : Fin (4 - 1)).1 = c₂.1 := congrArg Fin.val hinj
          change 2 = c₂.1 at hv; omega
        have hlt3 : (σ 2).1 < 3 := (σ 2).2
        have h0 : (σ 2).1 = 0 := by omega
        exact Fin.ext (by simpa using h0)
      obtain ⟨c₀, hc₀⟩ := hrow0
      rw [permSubJac2_apply] at hc₀
      have hc₀_ge : ¬ c₀.1 < 2 := by
        intro hlt
        rw [dite_eq_left hlt, hjac0] at hc₀
        have hσc0 : σ ⟨c₀.1, by omega⟩ = 0 := by
          by_contra hne
          rw [ite_eq_right (Ne.symm hne)] at hc₀
          exact hc₀ rfl
        have hinj := σ.injective (hσc0.trans hσ_2.symm)
        have hv : c₀.1 = (2 : Fin (4 - 1)).1 := congrArg Fin.val hinj
        change c₀.1 = 2 at hv; omega
      rw [dite_eq_right hc₀_ge, hjac2_0] at hc₀
      have hj₀_ne0 : σ ⟨j₀.1, by have := j₀.2; omega⟩ ≠ 0 := fun h ↦ by
        have hinj := σ.injective (h.trans hσ_2.symm)
        have hv : j₀.1 = (2 : Fin (4 - 1)).1 := congrArg Fin.val hinj
        change j₀.1 = 2 at hv; have := j₀.2; omega
      have hj₀_eq2 : σ ⟨j₀.1, by have := j₀.2; omega⟩ = 2 ∧
          aerialManipulatorBeta P (ys 2) ≠ 0 := by
        rw [ite_eq_right hj₀_ne0] at hc₀
        by_cases h2 : σ ⟨j₀.1, by have := j₀.2; omega⟩ = 2
        · rw [ite_eq_left h2] at hc₀; exact ⟨h2, hc₀⟩
        · rw [ite_eq_right h2] at hc₀; exact absurd rfl hc₀
      have hsin : Real.sin (ys 2) ≠ 0 := by
        rw [ne_eq, ← aerialManipulatorBeta_eq_zero_iff P]; exact hj₀_eq2.2
      have hκ_eq : κ = aerialManipulatorKappa2 := by
        have hII' := (isKappaFormII_iff 4 1 σ j₀ κ).mp hII
        have hj₁_lt : 1 - j₀.1 < 3 := by omega
        have hj₁_ne_j0 : 1 - j₀.1 ≠ j₀.1 := by have := j₀.2; omega
        have hσ_j1 : σ ⟨1 - j₀.1, hj₁_lt⟩ = 1 := by
          have hne2 : (σ ⟨1 - j₀.1, hj₁_lt⟩).1 ≠ (2 : ℕ) := fun h ↦ by
            have hinj := σ.injective
              ((Fin.ext (by simpa using h) : σ ⟨1 - j₀.1, hj₁_lt⟩ = 2).trans hj₀_eq2.1.symm)
            have hv := congrArg Fin.val hinj; dsimp at hv; exact hj₁_ne_j0 hv
          have hne0 : (σ ⟨1 - j₀.1, hj₁_lt⟩).1 ≠ (0 : ℕ) := fun h ↦ by
            have hinj := σ.injective
              ((Fin.ext (by simpa using h) : σ ⟨1 - j₀.1, hj₁_lt⟩ = 0).trans hσ_2.symm)
            have hv : (1 - j₀.1 : ℕ) = (2 : Fin (4 - 1)).1 := congrArg Fin.val hinj
            change 1 - j₀.1 = 2 at hv; omega
          have hlt3 : (σ ⟨1 - j₀.1, hj₁_lt⟩).1 < 3 := (σ ⟨1 - j₀.1, hj₁_lt⟩).2
          have h1 : (σ ⟨1 - j₀.1, hj₁_lt⟩).1 = 1 := by omega
          exact Fin.ext (by simpa using h1)
        ext r
        fin_cases r
        · change κ 0 = aerialManipulatorKappa2 0
          have h0 := hII' 2
          rw [hσ_2] at h0
          rw [h0, ite_eq_right (by change (2 : ℕ) ≠ j₀.1; have := j₀.2; omega),
            ite_eq_right (by change ¬ (2 : ℕ) < 4 - 1 - 1; decide)]; rfl
        · change κ 1 = aerialManipulatorKappa2 1
          have h1 := hII' ⟨1 - j₀.1, hj₁_lt⟩
          rw [hσ_j1] at h1
          rw [h1, ite_eq_right hj₁_ne_j0,
            ite_eq_left (by change 1 - j₀.1 < 4 - 1 - 1; omega)]; rfl
        · change κ 2 = aerialManipulatorKappa2 2
          have h2 := hII' ⟨j₀.1, by have := j₀.2; omega⟩
          rw [hj₀_eq2.1] at h2
          rw [h2, ite_eq_left rfl]; rfl
      exact ⟨hκ_eq, hsin⟩
  · rintro (rfl | ⟨rfl, hsin⟩)
    · exact aerialManipulator_kappa1_linearizable P ys
    · exact (aerialManipulator_kappa2_linearizable_iff P ys).mpr hsin

/-- Section 7 non-existence criterion (line 518 of `main.tex`):
for a general minimally underactuated configuration flat generalized LC system `G`, if every Case i)
and Case ii) Jacobian submatrix has rank strictly less than `p - k`, then NO smooth linearizing
quasi-static feedback law exists for any `0 ≤ κ ≤ R̃` with `#κ = 2(p - k)`. -/
theorem no_linearizing_feedback_of_all_subJac_rank_lt {p k : ℕ}
    {C : ConfigFlatClassicalLC p} {split : ActuationSplit p (p - 1) k}
    (G : GeneralizedLCSystem C split)
    (hI : ∀ σ : Equiv.Perm (Fin (p - 1)), (permSubJac0 G σ).rank < p - k)
    (hII : ∀ (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1)),
      (permSubJac2 G σ j₀).rank < p - k)
    (κ : MultiIndex (p - 1)) (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ)) :
    ¬ ∃ (M : ℕ) (fb : QuasiStaticFeedback (2 * (p - k)) (p - 1) M),
      IsLinearizingFeedback G.sys G.flat.x₀ G.flat.uSeq₀ G.flat.ySeq₀
        G.flat.hB_le G.flat.outputMap κ hκ M fb := by
  intro hex
  rcases thm_5_necessity G κ hκ hκR hweight hex with
    ⟨σ, _, hrk⟩ | ⟨σ, j₀, _, hrk⟩
  · exact (hI σ).ne hrk
  · exact (hII σ j₀).ne hrk

/-- Public non-vacuity theorem on `unitAerialManipulatorParams`:
1. At `ys₁ = ![0, 0, Real.pi / 2]`, `(x₀, u₀)` is a global equilibrium solution, both
   `κ̃₁ = (2, 2, 2)` and `κ̃₂ = (0, 2, 4)` admit smooth linearizing feedback laws (with `κ̃₂`
   realized by the reduced law independent of `(z_e, v_{z_e}, w̃^2_{[3,4]}, w̃^3_{[1,4]})`),
   and `rank(M_{κ̃₂}) = 3`.
2. At `ys₀ = 0`, `(x₀, u₀)` is a global equilibrium solution, `κ̃₁ = (2, 2, 2)` is linearizable,
   whereas `κ̃₂ = (0, 2, 4)` has `rank(M_{κ̃₂}) = 2 < 3` and admits no linearizing feedback. -/
theorem aerialManipulator_system_nonvacuity :
    let P := unitAerialManipulatorParams
    let ys₁ : Fin 3 → ℝ := ![0, 0, Real.pi / 2]
    let F₁ := aerialManipulatorGenFlat P ys₁
    let F₀ := aerialManipulatorGenFlat P 0
    (aerialManipulatorGenDynamics P).IsSolution Set.univ (fun _ ↦ F₁.x₀) (fun _ ↦ F₁.uSeq₀ 0) ∧
    (∃ (M : ℕ) (fb : QuasiStaticFeedback 6 3 M),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F₁.x₀ F₁.uSeq₀ F₁.ySeq₀ F₁.hB_le F₁.outputMap
        aerialManipulatorKappa1 aerialManipulatorKappa1_nonneg M fb) ∧
    (∃ (fb : QuasiStaticFeedback 6 3 4)
        (V : Set ((Fin 6 → ℝ) × JetSpace 0 (MultiIndex.const 3 (4 : ℤ)))),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F₁.x₀ F₁.uSeq₀ F₁.ySeq₀ F₁.hB_le F₁.outputMap
        aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg 4 fb ∧
      IsOpen V ∧ (F₁.x₀, jetOfSeq 0 (MultiIndex.const 3 (4 : ℤ))
        (shiftedSeq aerialManipulatorKappa2 F₁.ySeq₀)) ∈ V) ∧
    (aerialManipulatorKappa2Matrix P (ys₁ 2)).rank = 3 ∧
    (aerialManipulatorGenDynamics P).IsSolution Set.univ (fun _ ↦ F₀.x₀) (fun _ ↦ F₀.uSeq₀ 0) ∧
    (∃ (M : ℕ) (fb : QuasiStaticFeedback 6 3 M),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F₀.x₀ F₀.uSeq₀ F₀.ySeq₀ F₀.hB_le F₀.outputMap
        aerialManipulatorKappa1 aerialManipulatorKappa1_nonneg M fb) ∧
    (aerialManipulatorKappa2Matrix P 0).rank = 2 ∧
    (¬ ∃ (M : ℕ) (fb : QuasiStaticFeedback 6 3 M),
      IsLinearizingFeedback (aerialManipulatorGenDynamics P)
        F₀.x₀ F₀.uSeq₀ F₀.ySeq₀ F₀.hB_le F₀.outputMap
        aerialManipulatorKappa2 aerialManipulatorKappa2_nonneg M fb) := by
  intro P ys₁ F₁ F₀
  have hsin₁ : Real.sin (ys₁ 2) ≠ 0 := by simp [ys₁]
  have hsol₁ := F₁.equilibrium_isSolution (aerialManipulatorGenFlat_ySeq₀ P ys₁)
  have hk1₁ := aerialManipulator_kappa1_linearizable P ys₁
  obtain ⟨fb, V, hlin, hVopen, hVmem, _⟩ :=
    aerialManipulator_kappa2_reduced_feedback P ys₁ hsin₁
  have hrk₁ := (aerialManipulator_kappa2_rank_of_sin_ne_zero P hsin₁).1
  have hce₀ := aerialManipulator_kappa2_counterexample_zero P
  have hk1₀ := aerialManipulator_kappa1_linearizable P 0
  have hrk₀ := (aerialManipulator_kappa2_singular_of_sin_eq_zero P (ys := 0) (by simp)).2.2.1
  exact ⟨hsol₁, hk1₁, ⟨fb, V, hlin, hVopen, hVmem⟩, hrk₁, hce₀.1, hk1₀, hrk₀, hce₀.2.2.2⟩

end CompleteClassificationAndSection7

end Papers.arxiv_2402_05023
