module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01805.GenericExcitations

import PaperLib.Analysis.Convex.MajorizationPolytope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic Spin-Adapted Spectral Polytope Constraints (`r = 2`)

Formalization of Section 4.2, Eqs. (40)–(41), Appendix A.1 (`r = 2`), and Figure 7 of
Liebert–Castillo–Labbé–Maciazek–Schilling (`arXiv:2412.01805v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Generic `r = 2` V-rep (`Sec. 4.2`, Eq. (40))**:
   `genericV2_1`, `genericV2_2`, and `generatingVertices_generic_two` proving that under
   `SatisfiesStability N twoS d 2` the generating vertices are `{v⁽¹⁾, v⁽²⁾}`.
2. **Generic `r = 2` H-rep equivalence (`Sec. 4.2`, Eq. (41), App. A.1)**:
   `SatisfiesGenericR2Constraints` and `generic_r2_vrep_iff_hrep` via the 2-cone normal-cone ray
   decomposition (`f_K + f_J`).
3. **Figure 7 witnesses (`fig7_generic_r2_witnesses`)**:
   `N = d = 4, twoS = 2` (`S = 1`) at `w₁ = ![4/5, 1/5]`, `w₂ = ![7/10, 3/10]`, `w₃ = ![1/2, 1/2]`,
   verifying strict weight-majorization nesting and separating points across `Σ(w₃) ⊂ Σ(w₂) ⊂
   Σ(w₁) ⊂ Σ(w₀)`.

For `r = 1` (`Sec. 4.1`), see `SpinPauliPolytope.lean`; for excitation and ray helpers, see
`GenericExcitations.lean`; for `r = 3` (`Sec. 4.3`), see `GenericR3Constraints.lean`.

## Main declarations

* `Papers.arxiv_2412_01805.genericV2_1`, `Papers.arxiv_2412_01805.genericV2_2`,
  `Papers.arxiv_2412_01805.generatingVertices_generic_two`.
* `Papers.arxiv_2412_01805.SatisfiesGenericR2Constraints`,
  `Papers.arxiv_2412_01805.generic_r2_vrep_iff_hrep`.
* `Papers.arxiv_2412_01805.fig7_generic_r2_witnesses`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 4.2
  (`w-spin-v5quantum.tex:498`, Eqs. (40)–(41)), Appendix A.1 (`w-spin-v5quantum.tex:724`,
  Eqs. (64)–(70)), and Figure 7 (`w-spin-v5quantum.tex:529`, `polytopes_S1.pdf`).

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset Function

section GenericR2

/-- First generating vertex `v⁽¹⁾` for generic `r = 2` (`Eq. (40)`). -/
def genericV2_1 (N twoS d : ℕ) (w : Fin 2 → ℝ) : Fin d → ℝ := fun i ↦
  if i.1 < (N - twoS) / 2 then 2
  else if i.1 = (N + twoS) / 2 - 1 then w 0
  else if i.1 = (N + twoS) / 2 then 1 - w 0
  else if i.1 < (N + twoS) / 2 then 1
  else 0

/-- Definitional expansion of `genericV2_1`. -/
theorem genericV2_1_def (N twoS d : ℕ) (w : Fin 2 → ℝ) :
    genericV2_1 N twoS d w = fun i ↦
      if i.1 < (N - twoS) / 2 then 2
      else if i.1 = (N + twoS) / 2 - 1 then w 0
      else if i.1 = (N + twoS) / 2 then 1 - w 0
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  delta genericV2_1; rfl

/-- Coordinate evaluation of `genericV2_1`. -/
@[simp, grind =]
theorem genericV2_1_apply (N twoS d : ℕ) (w : Fin 2 → ℝ) (i : Fin d) :
    genericV2_1 N twoS d w i =
      if i.1 < (N - twoS) / 2 then 2
      else if i.1 = (N + twoS) / 2 - 1 then w 0
      else if i.1 = (N + twoS) / 2 then 1 - w 0
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  rw [genericV2_1_def]

/-- Second generating vertex `v⁽²⁾` for generic `r = 2` (`Eq. (40)`). -/
def genericV2_2 (N twoS d : ℕ) (w : Fin 2 → ℝ) : Fin d → ℝ := fun i ↦
  if i.1 < (N - twoS) / 2 - 1 then 2
  else if i.1 = (N - twoS) / 2 - 1 then 1 + w 0
  else if i.1 = (N - twoS) / 2 then 2 - w 0
  else if i.1 < (N + twoS) / 2 then 1
  else 0

/-- Definitional expansion of `genericV2_2`. -/
theorem genericV2_2_def (N twoS d : ℕ) (w : Fin 2 → ℝ) :
    genericV2_2 N twoS d w = fun i ↦
      if i.1 < (N - twoS) / 2 - 1 then 2
      else if i.1 = (N - twoS) / 2 - 1 then 1 + w 0
      else if i.1 = (N - twoS) / 2 then 2 - w 0
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  delta genericV2_2; rfl

/-- Coordinate evaluation of `genericV2_2`. -/
@[simp, grind =]
theorem genericV2_2_apply (N twoS d : ℕ) (w : Fin 2 → ℝ) (i : Fin d) :
    genericV2_2 N twoS d w i =
      if i.1 < (N - twoS) / 2 - 1 then 2
      else if i.1 = (N - twoS) / 2 - 1 then 1 + w 0
      else if i.1 = (N - twoS) / 2 then 2 - w 0
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  rw [genericV2_2_def]

/-- Generic `r = 2` spectral polytope hyperplane constraints (`Eq. (41)`). -/
def SatisfiesGenericR2Constraints (N twoS d : ℕ) (w : Fin 2 → ℝ) (lam : Fin d → ℝ) : Prop :=
  SatisfiesSpinPauliConstraints N twoS d lam ∧
    2 * (∑ i : Fin d with i.1 < (N - twoS) / 2, TauCeti.decSort lam i) +
      (∑ j : Fin d with (N - twoS) / 2 ≤ j.1 ∧ j.1 < (N + twoS) / 2, TauCeti.decSort lam j) ≤
        2 * (N : ℝ) - (twoS : ℝ) - 1 + w 0

/-- Definitional expansion of `SatisfiesGenericR2Constraints`. -/
theorem satisfiesGenericR2Constraints_def (N twoS d : ℕ) (w : Fin 2 → ℝ) (lam : Fin d → ℝ) :
    SatisfiesGenericR2Constraints N twoS d w lam ↔
      SatisfiesSpinPauliConstraints N twoS d lam ∧
        2 * (∑ i : Fin d with i.1 < (N - twoS) / 2, TauCeti.decSort lam i) +
          (∑ j : Fin d with (N - twoS) / 2 ≤ j.1 ∧ j.1 < (N + twoS) / 2,
            TauCeti.decSort lam j) ≤
            2 * (N : ℝ) - (twoS : ℝ) - 1 + w 0 := by
  rw [SatisfiesGenericR2Constraints]

private lemma genericV2_1_eq_lineupVertex {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (htwoS : 1 ≤ twoS) {w : Fin 2 → ℝ} (hwsum : w 0 + w 1 = 1) :
    genericV2_1 N twoS d w = lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven (by omega))
          (highestWeightConfig_unpairedCount N twoS d hle heven (by omega)),
        mkSpinState (excA hle heven hd htwoS)
          (by rw [excA_def]; exact hwExc_unpaired ..)] := by
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  ext i
  rw [lineupVertex_apply, Fin.sum_univ_two, genericV2_1_apply]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mkSpinState_cfg, mkSpinState_cfg, highestWeightConfig_occVec_eq, excA_def, hwExc_occVec,
    spinPauliVertex_apply]
  rcases lt_or_ge i.1 ((N - twoS) / 2) with h1 | h1
  · simp only [h1, show i.1 ≠ (N + twoS) / 2 - 1 from by omega,
      show i.1 ≠ (N + twoS) / 2 from by omega, ↓reduceIte]; linarith
  · rcases eq_or_ne i.1 ((N + twoS) / 2 - 1) with h2 | h2
    · rw [h2]; simp only [show ¬ ((N + twoS) / 2 - 1 < (N - twoS) / 2) from by omega,
        show (N + twoS) / 2 - 1 ≠ (N + twoS) / 2 from by omega,
        show (N + twoS) / 2 - 1 < (N + twoS) / 2 from by omega, ↓reduceIte]; linarith
    · rcases eq_or_ne i.1 ((N + twoS) / 2) with h3 | h3
      · rw [h3]; simp only [show ¬ ((N + twoS) / 2 < (N - twoS) / 2) from by omega,
          show (N + twoS) / 2 ≠ (N + twoS) / 2 - 1 from by omega,
          show ¬ ((N + twoS) / 2 < (N + twoS) / 2) from by omega, ↓reduceIte]; linarith
      · rcases lt_or_ge i.1 ((N + twoS) / 2) with h4 | h4
        · simp only [not_lt.mpr h1, h2, h3, h4, ↓reduceIte]; linarith
        · simp only [not_lt.mpr h1, h2, h3, not_lt.mpr h4, ↓reduceIte]; linarith

private lemma genericV2_2_eq_lineupVertex {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (hK : 1 ≤ (N - twoS) / 2) (htwoS : 1 ≤ twoS)
    {w : Fin 2 → ℝ} (hwsum : w 0 + w 1 = 1) :
    genericV2_2 N twoS d w = lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven (by omega))
          (highestWeightConfig_unpairedCount N twoS d hle heven (by omega)),
        mkSpinState (excB hle heven hd hK htwoS)
          (by rw [excB_def]; exact hwExc_unpaired ..)] := by
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  ext i
  rw [lineupVertex_apply, Fin.sum_univ_two, genericV2_2_apply]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mkSpinState_cfg, mkSpinState_cfg, highestWeightConfig_occVec_eq, excB_def, hwExc_occVec,
    spinPauliVertex_apply]
  rcases lt_or_ge i.1 ((N - twoS) / 2 - 1) with h1 | h1
  · simp only [h1, show i.1 < (N - twoS) / 2 from by omega,
      show i.1 ≠ (N - twoS) / 2 - 1 from by omega,
      show i.1 ≠ (N - twoS) / 2 from by omega, ↓reduceIte]; linarith
  · rcases eq_or_ne i.1 ((N - twoS) / 2 - 1) with h3 | h3
    · rw [h3]; simp only [show ¬ ((N - twoS) / 2 - 1 < (N - twoS) / 2 - 1) from by omega,
        show (N - twoS) / 2 - 1 < (N - twoS) / 2 from by omega,
        show (N - twoS) / 2 - 1 ≠ (N - twoS) / 2 from by omega, ↓reduceIte]; linarith
    · rcases eq_or_ne i.1 ((N - twoS) / 2) with h4 | h4
      · rw [h4]; simp only [show ¬ ((N - twoS) / 2 < (N - twoS) / 2 - 1) from by omega,
          show ¬ ((N - twoS) / 2 < (N - twoS) / 2) from by omega,
          show (N - twoS) / 2 ≠ (N - twoS) / 2 - 1 from by omega,
          show (N - twoS) / 2 < (N + twoS) / 2 from by omega, ↓reduceIte]; linarith
      · rcases lt_or_ge i.1 ((N + twoS) / 2) with h5 | h5
        · simp only [not_lt.mpr h1, show ¬ i.1 < (N - twoS) / 2 from by omega, h3, h4, h5,
            ↓reduceIte]; linarith
        · simp only [not_lt.mpr h1, show ¬ i.1 < (N - twoS) / 2 from by omega, h3, h4,
            not_lt.mpr h5, ↓reduceIte]; linarith

private lemma isValidLineup_r2_pair {N twoS d' : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d' + 1) (hK : 1 ≤ (N - twoS) / 2) (htwoS : 1 ≤ twoS) :
    let hw := highestWeightConfig N twoS (d' + 1) hle heven (by omega)
    let s₀ := mkSpinState hw
      (highestWeightConfig_unpairedCount N twoS (d' + 1) hle heven (by omega))
    let sA := mkSpinState (excA hle heven hd htwoS) (by rw [excA_def]; exact hwExc_unpaired ..)
    let sB := mkSpinState (excB hle heven hd hK htwoS) (by rw [excB_def]; exact hwExc_unpaired ..)
    IsValidLineup ![s₀, sA] ∧ IsValidLineup ![s₀, sB] := by
  intro hw s₀ sA sB
  have hs₀_cfg : s₀.1.1 = hw := mkSpinState_cfg _ _
  have hsA_cfg : sA.1.1 = excA hle heven hd htwoS := mkSpinState_cfg _ _
  have hsB_cfg : sB.1.1 = excB hle heven hd hK htwoS := mkSpinState_cfg _ _
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  have hcheck : ∀ (c : Fin d' → ℝ) (hc : ∀ j, 0 < c j)
      (s₁ s₂ : SpinConfigState N twoS (d' + 1)),
      s₁.1.1 = excA hle heven hd htwoS ∨ s₁.1.1 = excB hle heven hd hK htwoS →
      s₂.1.1 = excA hle heven hd htwoS ∨ s₂.1.1 = excB hle heven hd hK htwoS →
      s₁.1.1 ≠ s₂.1.1 →
      (∑ i, dualFromDiff c i * s₂.1.1.occVec i < ∑ i, dualFromDiff c i * s₁.1.1.occVec i) →
      IsValidLineup ![s₀, s₁] := by
    intro c hc s₁ s₂ hs₁ hs₂ hne12 hlt12
    have hstrict := dualFromDiff_strictAnti hc
    have hhw1 : hw < s₁.1.1 := by
      rcases hs₁ with h | h <;> rw [h]
      · rw [excA_def]; exact hwExc_lt ..
      · rw [excB_def]; exact hwExc_lt ..
    have hidx0 : ![s₀, s₁] ⟨0, by decide⟩ = s₀ := rfl
    have hidx1 : ![s₀, s₁] ⟨1, by decide⟩ = s₁ := rfl
    have hinj : Function.Injective ![s₀, s₁] := fun a b hab ↦ by
      have hcfg := congrArg (fun x ↦ x.1.1) hab
      fin_cases a <;> fin_cases b
      · rfl
      · rw [hidx0, hidx1, hs₀_cfg] at hcfg; exact absurd hcfg hhw1.ne
      · rw [hidx0, hidx1, hs₀_cfg] at hcfg; exact absurd hcfg hhw1.ne'
      · rfl
    rw [isValidLineup_def]
    refine ⟨dualFromDiff c, ?_⟩
    rw [isEnforcedBy_def]
    refine ⟨hinj, hstrict.antitone, fun a b hab _ ↦ ?_, fun a s hs hne ↦ ?_⟩
    · fin_cases a <;> fin_cases b
      · exact absurd rfl hab.ne
      · rw [hidx0, hidx1, hs₀_cfg]; exact sum_occVec_mul_lt_of_lt_of_strictAnti hhw1 hstrict
      · exact absurd hab (by decide)
      · exact absurd rfl hab.ne
    · have hne0 : s.1.1 ≠ hw := by
        intro heq; apply hs
        refine ⟨0, spinState_eq_of_occ_eq ?_ ?_⟩
        · dsimp only [Matrix.cons_val_zero]; rw [hs₀_cfg]; exact heq.symm
        · dsimp only [Matrix.cons_val_zero]; rw [hs₀_cfg]
          exact spinMultiplicity_highestWeightConfig_eq_one N twoS (d' + 1) hle heven (by omega)
      have hne1 : s.1.1 ≠ s₁.1.1 := by
        intro heq; apply hs
        refine ⟨1, spinState_eq_of_occ_eq ?_ ?_⟩
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact heq.symm
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [spinMultiplicity_eq_choose_sub s₁.1.2]
          have hu1 : s₁.1.1.unpairedCount = twoS := by
            rcases hs₁ with h | h <;> rw [h]
            · rw [excA_def]; exact hwExc_unpaired ..
            · rw [excB_def]; exact hwExc_unpaired ..
          rw [hu1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hmin := exists_min_exc1_le hle heven hd hK htwoS s.1.2 hne0
      have hs2_lt : ∑ i, dualFromDiff c i * s.1.1.occVec i <
          ∑ i, dualFromDiff c i * s₁.1.1.occVec i := by
        rcases hmin with hA | hB
        · rcases hs₁ with h | h
          · exact sum_occVec_mul_lt_of_lt_of_strictAnti
              (lt_of_le_of_ne (h ▸ hA) (Ne.symm hne1)) hstrict
          · have heq2 : s₂.1.1 = excA hle heven hd htwoS := by
              rcases hs₂ with h2 | h2 <;> [exact h2; exact absurd (h2.trans h.symm) hne12.symm]
            have hle_s := sum_occVec_mul_le_of_le_of_antitone hA hstrict.antitone
            rw [← heq2] at hle_s
            exact hle_s.trans_lt hlt12
        · rcases hs₁ with h | h
          · have heq2 : s₂.1.1 = excB hle heven hd hK htwoS := by
              rcases hs₂ with h2 | h2 <;> [exact absurd (h2.trans h.symm) hne12.symm; exact h2]
            have hle_s := sum_occVec_mul_le_of_le_of_antitone hB hstrict.antitone
            rw [← heq2] at hle_s
            exact hle_s.trans_lt hlt12
          · exact sum_occVec_mul_lt_of_lt_of_strictAnti
              (lt_of_le_of_ne (h ▸ hB) (Ne.symm hne1)) hstrict
      fin_cases a
      · have h0 : ![s₀, s₁] ⟨0, by decide⟩ = s₀ := rfl
        rw [h0, hs₀_cfg]
        exact sum_occVec_mul_lt_of_lt_of_strictAnti
          (lt_of_le_of_ne (highestWeightConfig_le hle heven (by omega) s.1.2) hne0.symm) hstrict
      · exact hs2_lt
  have hneAB : sA.1.1 ≠ sB.1.1 := fun h ↦ by
    have hp := congrArg (fun cfg : OrbitalConfig N (d' + 1) ↦
      TauCeti.prefixSum ((N - twoS) / 2) cfg.occVec) h
    simp only [hsA_cfg, hsB_cfg, excA_def, excB_def, hwExc_prefixSum_occVec] at hp
    have h1 : ¬ ((N + twoS) / 2 - 1 < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ (N + twoS) / 2) := by
      omega
    have h2 : (N - twoS) / 2 - 1 < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ (N - twoS) / 2 := by omega
    simp only [h1, h2, and_self, ↓reduceIte] at hp; linarith
  let c₁ : Fin d' → ℝ := fun j ↦ if j.1 = (N - twoS) / 2 - 1 then 2 else 1
  let c₂ : Fin d' → ℝ := fun j ↦ if j.1 = (N + twoS) / 2 - 1 then 2 else 1
  have hc₁ : ∀ j, 0 < c₁ j := fun j ↦ by dsimp [c₁]; split_ifs <;> norm_num
  have hc₂ : ∀ j, 0 < c₂ j := fun j ↦ by dsimp [c₂]; split_ifs <;> norm_num
  have hdiff₁ : ∑ i, dualFromDiff c₁ i * sB.1.1.occVec i <
      ∑ i, dualFromDiff c₁ i * sA.1.1.occVec i := by
    have hsA := score_sub_hwExc hle heven (by omega) c₁
      ((N + twoS) / 2 - 1) ((N + twoS) / 2) (by omega) (by omega)
      (Or.inl ⟨by omega, by omega, le_rfl⟩)
    have hsB := score_sub_hwExc hle heven (by omega) c₁
      ((N - twoS) / 2 - 1) ((N - twoS) / 2) (by omega) (by omega)
      (Or.inr ⟨by omega, le_rfl, by omega⟩)
    have hFA : (Finset.univ.filter fun j : Fin d' ↦
        (N + twoS) / 2 - 1 ≤ j.1 ∧ j.1 < (N + twoS) / 2) = {⟨(N + twoS) / 2 - 1, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hFB : (Finset.univ.filter fun j : Fin d' ↦
        (N - twoS) / 2 - 1 ≤ j.1 ∧ j.1 < (N - twoS) / 2) = {⟨(N - twoS) / 2 - 1, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hFA, Finset.sum_singleton] at hsA
    rw [hFB, Finset.sum_singleton] at hsB
    have hcA : c₁ ⟨(N + twoS) / 2 - 1, by omega⟩ = 1 := by
      dsimp [c₁]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hcB : c₁ ⟨(N - twoS) / 2 - 1, by omega⟩ = 2 := by
      dsimp [c₁]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hsA_cfg, hsB_cfg, excA_def, excB_def]
    linarith
  have hdiff₂ : ∑ i, dualFromDiff c₂ i * sA.1.1.occVec i <
      ∑ i, dualFromDiff c₂ i * sB.1.1.occVec i := by
    have hsA := score_sub_hwExc hle heven (by omega) c₂
      ((N + twoS) / 2 - 1) ((N + twoS) / 2) (by omega) (by omega)
      (Or.inl ⟨by omega, by omega, le_rfl⟩)
    have hsB := score_sub_hwExc hle heven (by omega) c₂
      ((N - twoS) / 2 - 1) ((N - twoS) / 2) (by omega) (by omega)
      (Or.inr ⟨by omega, le_rfl, by omega⟩)
    have hFA : (Finset.univ.filter fun j : Fin d' ↦
        (N + twoS) / 2 - 1 ≤ j.1 ∧ j.1 < (N + twoS) / 2) = {⟨(N + twoS) / 2 - 1, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hFB : (Finset.univ.filter fun j : Fin d' ↦
        (N - twoS) / 2 - 1 ≤ j.1 ∧ j.1 < (N - twoS) / 2) = {⟨(N - twoS) / 2 - 1, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hFA, Finset.sum_singleton] at hsA
    rw [hFB, Finset.sum_singleton] at hsB
    have hcA : c₂ ⟨(N + twoS) / 2 - 1, by omega⟩ = 2 := by
      dsimp [c₂]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hcB : c₂ ⟨(N - twoS) / 2 - 1, by omega⟩ = 1 := by
      dsimp [c₂]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hsA_cfg, hsB_cfg, excA_def, excB_def]
    linarith
  exact ⟨hcheck c₁ hc₁ sA sB (Or.inl hsA_cfg) (Or.inr hsB_cfg) hneAB hdiff₁,
    hcheck c₂ hc₂ sB sA (Or.inr hsB_cfg) (Or.inl hsA_cfg) hneAB.symm hdiff₂⟩

/-- Under `SatisfiesStability N twoS d 2` and `w 0 + w 1 = 1`, `generatingVertices` for `r = 2`
consists of the two vertices `{genericV2_1, genericV2_2}` (`Eq. (40)`). -/
theorem generatingVertices_generic_two {N twoS d : ℕ} (hstab : SatisfiesStability N twoS d 2)
    {w : Fin 2 → ℝ} (hwsum : w 0 + w 1 = 1) :
    generatingVertices N twoS d 2 w =
      {genericV2_1 N twoS d w, genericV2_2 N twoS d w} := by
  obtain ⟨_, hle, heven, hd, hK, htwoS⟩ := (satisfiesStability_def N twoS d 2).mp hstab
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hd1 : (N + twoS) / 2 + 1 ≤ d' + 1 := by omega
  have hK1 : 1 ≤ (N - twoS) / 2 := by omega
  have h2S1 : 1 ≤ twoS := by omega
  obtain ⟨hl1, hl2⟩ := isValidLineup_r2_pair hle heven hd1 hK1 h2S1
  ext v
  simp only [generatingVertices_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hl0 : (l 0).1.1 = highestWeightConfig N twoS (d' + 1) hle heven (by omega) := by
      by_contra hne
      have hlt : highestWeightConfig N twoS (d' + 1) hle heven (by omega) < (l 0).1.1 :=
        lt_of_le_of_ne (highestWeightConfig_le hle heven (by omega) (l 0).1.2) (Ne.symm hne)
      let s₀ : SpinConfigState N twoS (d' + 1) := mkSpinState
        (highestWeightConfig N twoS (d' + 1) hle heven (by omega))
        (highestWeightConfig_unpairedCount N twoS (d' + 1) hle heven (by omega))
      obtain ⟨a, ha, _⟩ := hl.respects_le (s₁ := s₀) (s₂ := l 0)
        (by dsimp only [s₀]; rw [mkSpinState_cfg]; exact hlt) rfl
      exact (Fin.lt_def.mp ha).not_ge (Nat.zero_le _)
    have hl1_ne : (l 1).1.1 ≠ highestWeightConfig N twoS (d' + 1) hle heven (by omega) := by
      intro heq
      have h10 : l 1 = l 0 := spinState_eq_of_occ_eq (heq.trans hl0.symm) (by
        rw [heq]; exact spinMultiplicity_highestWeightConfig_eq_one ..)
      exact absurd (hl.injective h10) (by decide)
    have hl1_cfg : (l 1).1.1 = excA hle heven hd1 h2S1 ∨
        (l 1).1.1 = excB hle heven hd1 hK1 h2S1 := by
      rcases exists_min_exc1_le hle heven hd1 hK1 h2S1 (l 1).1.2 hl1_ne with hA | hB
      · left; by_contra hne
        have hlt := lt_of_le_of_ne hA (Ne.symm hne)
        let sA : SpinConfigState N twoS (d' + 1) :=
          mkSpinState (excA hle heven hd1 h2S1) (by rw [excA_def]; exact hwExc_unpaired ..)
        obtain ⟨a, ha, haeq⟩ := hl.respects_le (s₁ := sA) (s₂ := l 1)
          (by dsimp only [sA]; rw [mkSpinState_cfg]; exact hlt) rfl
        have ha0 : a = 0 := Fin.ext (by have := Fin.lt_def.mp ha; omega)
        subst ha0
        have hbad : highestWeightConfig N twoS (d' + 1) hle heven (by omega) =
            excA hle heven hd1 h2S1 :=
          hl0.symm.trans ((congrArg (fun x ↦ x.1.1) haeq).trans (mkSpinState_cfg _ _))
        rw [excA_def] at hbad
        exact (hwExc_lt ..).ne hbad
      · right; by_contra hne
        have hlt := lt_of_le_of_ne hB (Ne.symm hne)
        let sB : SpinConfigState N twoS (d' + 1) :=
          mkSpinState (excB hle heven hd1 hK1 h2S1) (by rw [excB_def]; exact hwExc_unpaired ..)
        obtain ⟨a, ha, haeq⟩ := hl.respects_le (s₁ := sB) (s₂ := l 1)
          (by dsimp only [sB]; rw [mkSpinState_cfg]; exact hlt) rfl
        have ha0 : a = 0 := Fin.ext (by have := Fin.lt_def.mp ha; omega)
        subst ha0
        have hbad : highestWeightConfig N twoS (d' + 1) hle heven (by omega) =
            excB hle heven hd1 hK1 h2S1 :=
          hl0.symm.trans ((congrArg (fun x ↦ x.1.1) haeq).trans (mkSpinState_cfg _ _))
        rw [excB_def] at hbad
        exact (hwExc_lt ..).ne hbad
    rcases hl1_cfg with h1 | h1
    · left; rw [genericV2_1_eq_lineupVertex hle heven hd1 h2S1 hwsum]
      ext i; simp only [lineupVertex_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mkSpinState_cfg]; rw [hl0, h1]
    · right; rw [genericV2_2_eq_lineupVertex hle heven hd1 hK1 h2S1 hwsum]
      ext i; simp only [lineupVertex_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mkSpinState_cfg]; rw [hl0, h1]
  · rintro (rfl | rfl)
    · exact ⟨_, hl1, genericV2_1_eq_lineupVertex hle heven hd1 h2S1 hwsum⟩
    · exact ⟨_, hl2, genericV2_2_eq_lineupVertex hle heven hd1 hK1 h2S1 hwsum⟩

private lemma prefixSum_genericV2_1 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (htwoS : 1 ≤ twoS) {w : Fin 2 → ℝ} (hwsum : w 0 + w 1 = 1)
    (m : ℕ) :
    TauCeti.prefixSum m (genericV2_1 N twoS d w) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) -
        (if m = (N + twoS) / 2 then 1 - w 0 else 0) := by
  rw [genericV2_1_eq_lineupVertex hle heven hd htwoS hwsum, prefixSum_lineupVertex,
    Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mkSpinState_cfg, mkSpinState_cfg, highestWeightConfig_occVec_eq, excA_def,
    hwExc_prefixSum_occVec, prefixSum_spinPauliVertex hle (by omega) m]
  have hw1 : w 1 = 1 - w 0 := by linarith
  by_cases hm : m = (N + twoS) / 2
  · rw [hm]; simp only [show (N + twoS) / 2 - 1 < (N + twoS) / 2 ∧
      (N + twoS) / 2 ≤ (N + twoS) / 2 from by omega, and_self, ↓reduceIte, hw1]; ring
  · simp only [hm, show ¬ ((N + twoS) / 2 - 1 < m ∧ m ≤ (N + twoS) / 2) from by omega,
      ↓reduceIte, hw1]; ring

private lemma prefixSum_genericV2_2 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (hK : 1 ≤ (N - twoS) / 2) (htwoS : 1 ≤ twoS)
    {w : Fin 2 → ℝ} (hwsum : w 0 + w 1 = 1) (m : ℕ) :
    TauCeti.prefixSum m (genericV2_2 N twoS d w) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) -
        (if m = (N - twoS) / 2 then 1 - w 0 else 0) := by
  rw [genericV2_2_eq_lineupVertex hle heven hd hK htwoS hwsum, prefixSum_lineupVertex,
    Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mkSpinState_cfg, mkSpinState_cfg, highestWeightConfig_occVec_eq, excB_def,
    hwExc_prefixSum_occVec, prefixSum_spinPauliVertex hle (by omega) m]
  have hw1 : w 1 = 1 - w 0 := by linarith
  by_cases hm : m = (N - twoS) / 2
  · rw [hm]; simp only [show (N - twoS) / 2 - 1 < (N - twoS) / 2 ∧
      (N - twoS) / 2 ≤ (N - twoS) / 2 from by omega, and_self, ↓reduceIte, hw1]; ring
  · simp only [hm, show ¬ ((N - twoS) / 2 - 1 < m ∧ m ≤ (N - twoS) / 2) from by omega,
      ↓reduceIte, hw1]; ring

/-- **Exact `r = 2` V-rep = H-rep (`Sec. 4.2`, `Eq. (41)`, Appendix A.1)**: under
`SatisfiesStability N twoS d 2`, nonnegative antitone `w : Fin 2 → ℝ` with `w 0 + w 1 = 1`,
`lam ∈ spectralPolytopeVRep N twoS d 2 w ↔ SatisfiesGenericR2Constraints N twoS d w lam`. -/
theorem generic_r2_vrep_iff_hrep {N twoS d : ℕ} (hstab : SatisfiesStability N twoS d 2)
    {w : Fin 2 → ℝ} (hw : Antitone w) (hw0 : ∀ J : Fin 2, 0 ≤ w J)
    (hwsum : w 0 + w 1 = 1) {lam : Fin d → ℝ} :
    lam ∈ spectralPolytopeVRep N twoS d 2 w ↔
      SatisfiesGenericR2Constraints N twoS d w lam := by
  obtain ⟨_, hle, heven, hd, hK, htwoS⟩ := (satisfiesStability_def N twoS d 2).mp hstab
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hd1 : (N + twoS) / 2 + 1 ≤ d' + 1 := by omega
  have hK1 : 1 ≤ (N - twoS) / 2 := by omega
  have h2S1 : 1 ≤ twoS := by omega
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  have hN_eq : (N : ℝ) = 2 * (k : ℝ) + (twoS : ℝ) := by
    exact_mod_cast (by omega : N = 2 * k + twoS)
  obtain ⟨hl1, hl2⟩ := isValidLineup_r2_pair hle heven hd1 hK1 h2S1
  let v₁ := genericV2_1 N twoS (d' + 1) w
  let v₂ := genericV2_2 N twoS (d' + 1) w
  have hv₁_anti : Antitone v₁ := by
    rw [show v₁ = _ from genericV2_1_eq_lineupVertex hle heven hd1 h2S1 hwsum]
    exact lineupVertex_antitone hw hw0 hl1
  have hv₂_anti : Antitone v₂ := by
    rw [show v₂ = _ from genericV2_2_eq_lineupVertex hle heven hd1 hK1 h2S1 hwsum]
    exact lineupVertex_antitone hw hw0 hl2
  let V : Finset (Fin (d' + 1) → ℝ) := {v₁, v₂}
  have hV_anti : ∀ v ∈ V, Antitone v := fun v hv ↦ by
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hvrep : spectralPolytopeVRep N twoS (d' + 1) 2 w =
      Convex.permOrbitHull (d' + 1) (V : Set (Fin (d' + 1) → ℝ)) := by
    rw [spectralPolytopeVRep_def, generatingVertices_generic_two hstab hwsum]
    simp [V, v₁, v₂]
  have hsupp_iff : lam ∈ spectralPolytopeVRep N twoS (d' + 1) 2 w ↔
      ∀ η : Fin (d' + 1) → ℝ, Antitone η →
        ∃ v ∈ V, ∑ i, η i * TauCeti.decSort lam i ≤ ∑ i, η i * v i := by
    rw [hvrep, Convex.mem_permOrbitHull_iff_antitone_support hV_anti]
  have hv1_sum : ∑ i, v₁ i = (N : ℝ) := by
    dsimp [v₁]; rw [genericV2_1_eq_lineupVertex hle heven hd1 h2S1 hwsum]
    simp only [lineupVertex_apply, Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum,
      OrbitalConfig.sum_occVec]
    rw [← add_mul, hwsum, one_mul]
  have hv2_sum : ∑ i, v₂ i = (N : ℝ) := by
    dsimp [v₂]; rw [genericV2_2_eq_lineupVertex hle heven hd1 hK1 h2S1 hwsum]
    simp only [lineupVertex_apply, Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum,
      OrbitalConfig.sum_occVec]
    rw [← add_mul, hwsum, one_mul]
  have hR_eval : ∀ v ∈ V,
      TauCeti.prefixSum ((N - twoS) / 2) v + TauCeti.prefixSum ((N + twoS) / 2) v =
        2 * (N : ℝ) - (twoS : ℝ) - 1 + w 0 := fun v hv ↦ by
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · dsimp [v₁]; rw [prefixSum_genericV2_1 hle heven hd1 h2S1 hwsum,
        prefixSum_genericV2_1 hle heven hd1 h2S1 hwsum]
      simp only [show (N - twoS) / 2 ≠ (N + twoS) / 2 from by omega, ↓reduceIte,
        min_self, min_eq_left (by omega : (N - twoS) / 2 ≤ (N + twoS) / 2),
        min_eq_right (by omega : (N - twoS) / 2 ≤ (N + twoS) / 2)]
      push_cast [hK_eq, hJ_eq]; rw [hN_eq]; linarith
    · dsimp [v₂]; rw [prefixSum_genericV2_2 hle heven hd1 hK1 h2S1 hwsum,
        prefixSum_genericV2_2 hle heven hd1 hK1 h2S1 hwsum]
      simp only [show (N + twoS) / 2 ≠ (N - twoS) / 2 from by omega, ↓reduceIte,
        min_self, min_eq_left (by omega : (N - twoS) / 2 ≤ (N + twoS) / 2),
        min_eq_right (by omega : (N - twoS) / 2 ≤ (N + twoS) / 2)]
      push_cast [hK_eq, hJ_eq]; rw [hN_eq]; linarith
  constructor
  · intro hmem
    have hsp := satisfiesSpinPauli_of_mem_spectralPolytopeVRep hle heven (by omega) hw hw0
      (by rw [Fin.sum_univ_two, hwsum]) hmem
    rw [satisfiesGenericR2Constraints_def]
    refine ⟨hsp, ?_⟩
    rw [two_mul_prefixSum_add_Ico_eq (by omega)]
    let jK : Fin (d' + 1) := ⟨(N - twoS) / 2 - 1, by omega⟩
    let jJ : Fin (d' + 1) := ⟨(N + twoS) / 2 - 1, by omega⟩
    let η : Fin (d' + 1) → ℝ :=
      Convex.fundamentalDualVec (d' + 1) jK + Convex.fundamentalDualVec (d' + 1) jJ
    have hη : Antitone η :=
      (Convex.fundamentalDualVec_antitone _ jK).add (Convex.fundamentalDualVec_antitone _ jJ)
    obtain ⟨v, hv, hle_v⟩ := (hsupp_iff.mp hmem) η hη
    have hid : ∀ x : Fin (d' + 1) → ℝ,
        ∑ i, η i * x i =
          TauCeti.prefixSum ((N - twoS) / 2) x + TauCeti.prefixSum ((N + twoS) / 2) x := fun x ↦ by
      simp only [η, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Convex.sum_fundamentalDualVec_mul_eq_prefixSum, jK, jJ]
      rw [show (N - twoS) / 2 - 1 + 1 = (N - twoS) / 2 from by omega,
        show (N + twoS) / 2 - 1 + 1 = (N + twoS) / 2 from by omega]
    rw [hid, hid, hR_eval v hv] at hle_v
    exact hle_v
  · intro hr2
    rw [satisfiesGenericR2Constraints_def] at hr2
    obtain ⟨hsp, hr2_ineq⟩ := hr2
    rw [two_mul_prefixSum_add_Ico_eq (by omega)] at hr2_ineq
    rw [satisfiesSpinPauliConstraints_def] at hsp
    obtain ⟨hbounds, hsum_dec, hpauli⟩ := hsp
    have hP_le : ∀ m : ℕ, TauCeti.prefixSum m (TauCeti.decSort lam) ≤
        ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) := fun m ↦ by
      rcases lt_or_ge m ((N - twoS) / 2) with hmK | hmK
      · rw [min_eq_left hmK.le, min_eq_left (by omega : m ≤ (N + twoS) / 2)]
        have := prefixSum_le_two_mul_of_le_two (fun i ↦ (hbounds i).2) m
        push_cast; linarith
      · rcases le_or_gt m ((N + twoS) / 2) with hmJ | hmJ
        · rw [min_eq_right hmK, min_eq_left hmJ]; push_cast; exact hpauli m hmK hmJ
        · rw [min_eq_right hmK, min_eq_right hmJ.le]
          have hKN : (N - twoS) / 2 + (N + twoS) / 2 = N := by omega
          rw [hKN, ← hsum_dec]
          exact prefixSum_le_sum_of_nonneg (fun i ↦ (hbounds i).1) m
    rw [hsupp_iff]
    intro η hη
    let c : Fin d' → ℝ := fun j ↦ η j.castSucc - η j.succ
    have hc : ∀ j : Fin d', 0 ≤ c j := fun j ↦
      sub_nonneg.mpr (hη (Fin.le_def.mpr (by simp)))
    let P : Fin d' → ℝ := fun j ↦ TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam)
    let jK : Fin d' := ⟨(N - twoS) / 2 - 1, by omega⟩
    let jJ : Fin d' := ⟨(N + twoS) / 2 - 1, by omega⟩
    let bad : Finset (Fin d') := {jK, jJ}
    let rKJ : Fin d' → ℝ := fun j ↦ (if j = jK then 1 else 0) + (if j = jJ then 1 else 0)
    have hKjJ : jK ≠ jJ := fun h ↦ by have := congrArg Fin.val h; dsimp [jK, jJ] at this; omega
    have hrKJ_sum : ∀ X : Fin (d' + 1) → ℝ,
        ∑ j : Fin d', rKJ j * TauCeti.prefixSum (j.1 + 1) X =
          TauCeti.prefixSum ((N - twoS) / 2) X + TauCeti.prefixSum ((N + twoS) / 2) X := fun X ↦ by
      simp only [rKJ, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, jK, jJ]
      rw [show (N - twoS) / 2 - 1 + 1 = (N - twoS) / 2 from by omega,
        show (N + twoS) / 2 - 1 + 1 = (N + twoS) / 2 from by omega]
    by_cases hc_cmp : c jJ ≤ c jK
    · refine ⟨v₁, Finset.mem_insert_self _ _, ?_⟩
      rw [Convex.sum_mul_eq_abel_summation_prefixSum, Convex.sum_mul_eq_abel_summation_prefixSum,
        hsum_dec, hv1_sum]
      refine add_le_add ?_ le_rfl
      let Q : Fin d' → ℝ := fun j ↦ TauCeti.prefixSum (j.1 + 1) v₁
      refine ray_decomp_le (bad := bad)
        (r₁ := fun j ↦ if j = jK then 1 else 0) (r₂ := rKJ)
        (α₁ := c jK - c jJ) (α₂ := c jJ) ?_ (sub_nonneg.mpr hc_cmp) (hc jJ) ?_ ?_ ?_ ?_
      · intro j hj
        have h1 : j.1 + 1 ≠ (N + twoS) / 2 := fun heq ↦ hj (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp [jJ]; omega)))))
        dsimp only [P, Q, v₁]; rw [prefixSum_genericV2_1 hle heven hd1 h2S1 hwsum]
        simp only [h1, ↓reduceIte, sub_zero]; exact hP_le (j.1 + 1)
      · intro j
        by_cases h1 : j = jK <;> by_cases h2 : j = jJ
        · exact absurd (h1.symm.trans h2) hKjJ
        · simp only [rKJ, h1, hKjJ, ↓reduceIte]; dsimp only [c]; linarith
        · simp only [rKJ, h2, hKjJ.symm, ↓reduceIte]; dsimp only [c]; linarith
        · simp only [rKJ, h1, h2, ↓reduceIte]; linarith [hc j]
      · intro j hj
        simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp only [rKJ, ↓reduceIte, hKjJ]; linarith
        · simp only [rKJ, hKjJ.symm, ↓reduceIte]; linarith
      · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change TauCeti.prefixSum (jK.1 + 1) (TauCeti.decSort lam) ≤ TauCeti.prefixSum (jK.1 + 1) v₁
        dsimp only [jK, v₁]; rw [prefixSum_genericV2_1 hle heven hd1 h2S1 hwsum,
          show (N - twoS) / 2 - 1 + 1 = (N - twoS) / 2 from by omega,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
        exact hP_le ((N - twoS) / 2)
      · change ∑ j : Fin d', rKJ j * TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
          ∑ j : Fin d', rKJ j * TauCeti.prefixSum (j.1 + 1) v₁
        rw [hrKJ_sum (TauCeti.decSort lam), hrKJ_sum v₁, hR_eval v₁ (Finset.mem_insert_self _ _)]
        exact hr2_ineq
    · refine ⟨v₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      rw [Convex.sum_mul_eq_abel_summation_prefixSum, Convex.sum_mul_eq_abel_summation_prefixSum,
        hsum_dec, hv2_sum]
      refine add_le_add ?_ le_rfl
      let Q : Fin d' → ℝ := fun j ↦ TauCeti.prefixSum (j.1 + 1) v₂
      refine ray_decomp_le (bad := bad)
        (r₁ := fun j ↦ if j = jJ then 1 else 0) (r₂ := rKJ)
        (α₁ := c jJ - c jK) (α₂ := c jK) ?_ (by linarith) (hc jK) ?_ ?_ ?_ ?_
      · intro j hj
        have h1 : j.1 + 1 ≠ (N - twoS) / 2 := fun heq ↦ hj (Finset.mem_insert.mpr
          (Or.inl (Fin.ext (by dsimp [jK]; omega))))
        dsimp only [P, Q, v₂]; rw [prefixSum_genericV2_2 hle heven hd1 hK1 h2S1 hwsum]
        simp only [h1, ↓reduceIte, sub_zero]; exact hP_le (j.1 + 1)
      · intro j
        by_cases h1 : j = jK <;> by_cases h2 : j = jJ
        · exact absurd (h1.symm.trans h2) hKjJ
        · simp only [rKJ, h1, hKjJ, ↓reduceIte]; dsimp only [c]; linarith
        · simp only [rKJ, h2, hKjJ.symm, ↓reduceIte]; dsimp only [c]; linarith
        · simp only [rKJ, h1, h2, ↓reduceIte]; linarith [hc j]
      · intro j hj
        simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp only [rKJ, ↓reduceIte, hKjJ]; linarith
        · simp only [rKJ, hKjJ.symm, ↓reduceIte]; linarith
      · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change TauCeti.prefixSum (jJ.1 + 1) (TauCeti.decSort lam) ≤ TauCeti.prefixSum (jJ.1 + 1) v₂
        dsimp only [jJ, v₂]; rw [prefixSum_genericV2_2 hle heven hd1 hK1 h2S1 hwsum,
          show (N + twoS) / 2 - 1 + 1 = (N + twoS) / 2 from by omega,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
        exact hP_le ((N + twoS) / 2)
      · change ∑ j : Fin d', rKJ j * TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
          ∑ j : Fin d', rKJ j * TauCeti.prefixSum (j.1 + 1) v₂
        rw [hrKJ_sum (TauCeti.decSort lam), hrKJ_sum v₂,
          hR_eval v₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact hr2_ineq

/-- Concrete Figure 7 (`N = 4, twoS = 2, d = 4`, `S = 1`) witnesses (`polytopes_S1.pdf`): strict
weight-majorization nesting among `w₁ = ![4/5, 1/5]`, `w₂ = ![7/10, 3/10]`, `w₃ = ![1/2, 1/2]`,
nested inclusions `Σ(w₃) ⊆ Σ(w₂) ⊆ Σ(w₁) ⊆ Σ(w₀)`, and separating points. -/
theorem fig7_generic_r2_witnesses :
    let w₁ : Fin 2 → ℝ := ![(4 : ℝ) / 5, 1 / 5]
    let w₂ : Fin 2 → ℝ := ![(7 : ℝ) / 10, 3 / 10]
    let w₃ : Fin 2 → ℝ := ![(1 : ℝ) / 2, 1 / 2]
    TauCeti.MajorizedBy w₃ w₂ ∧ ¬ TauCeti.MajorizedBy w₂ w₃ ∧
      TauCeti.MajorizedBy w₂ w₁ ∧ ¬ TauCeti.MajorizedBy w₁ w₂ ∧
      spectralPolytopeVRep 4 2 4 2 w₃ ⊆ spectralPolytopeVRep 4 2 4 2 w₂ ∧
      spectralPolytopeVRep 4 2 4 2 w₂ ⊆ spectralPolytopeVRep 4 2 4 2 w₁ ∧
      spectralPolytopeVRep 4 2 4 2 w₁ ⊆ spectralPolytopeVRep 4 2 4 1 (![1]) ∧
      (![(2 : ℝ), 1, 1, 0] ∈ spectralPolytopeVRep 4 2 4 1 (![1]) ∧
        ![(2 : ℝ), 1, 1, 0] ∉ spectralPolytopeVRep 4 2 4 2 w₁) ∧
      (![(2 : ℝ), 1, 4 / 5, 1 / 5] ∈ spectralPolytopeVRep 4 2 4 2 w₁ ∧
        ![(2 : ℝ), 1, 4 / 5, 1 / 5] ∉ spectralPolytopeVRep 4 2 4 2 w₂) ∧
      (![(2 : ℝ), 1, 7 / 10, 3 / 10] ∈ spectralPolytopeVRep 4 2 4 2 w₂ ∧
        ![(2 : ℝ), 1, 7 / 10, 3 / 10] ∉ spectralPolytopeVRep 4 2 4 2 w₃) ∧
      ![(2 : ℝ), 1, 1 / 2, 1 / 2] ∈ spectralPolytopeVRep 4 2 4 2 w₃ := by
  intro w₁ w₂ w₃
  have hstab : SatisfiesStability 4 2 4 2 := by
    rw [satisfiesStability_def]
    exact ⟨by decide, by decide, ⟨1, rfl⟩, by decide, by decide, by decide⟩
  have hw_anti : ∀ u : Fin 2 → ℝ, u 1 ≤ u 0 → Antitone u := fun u hu i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact le_rfl | exact hu
  have hw₁_anti : Antitone w₁ := hw_anti w₁ (by norm_num [w₁])
  have hw₂_anti : Antitone w₂ := hw_anti w₂ (by norm_num [w₂])
  have hw₃_anti : Antitone w₃ := hw_anti w₃ (by norm_num [w₃])
  have hw₁_0 : ∀ j : Fin 2, 0 ≤ w₁ j := fun j ↦ by fin_cases j <;> norm_num [w₁]
  have hw₂_0 : ∀ j : Fin 2, 0 ≤ w₂ j := fun j ↦ by fin_cases j <;> norm_num [w₂]
  have hw₃_0 : ∀ j : Fin 2, 0 ≤ w₃ j := fun j ↦ by fin_cases j <;> norm_num [w₃]
  have hw₁_sum : w₁ 0 + w₁ 1 = 1 := by norm_num [w₁]
  have hw₂_sum : w₂ 0 + w₂ 1 = 1 := by norm_num [w₂]
  have hw₃_sum : w₃ 0 + w₃ 1 = 1 := by norm_num [w₃]
  have hmaj_iff : ∀ u v : Fin 2 → ℝ, Antitone u → Antitone v → u 0 + u 1 = 1 →
      v 0 + v 1 = 1 → (TauCeti.MajorizedBy u v ↔ u 0 ≤ v 0) := by
    intro u v hu hv hus hvs
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
      TauCeti.weaklySubmajorizedBy_def, TauCeti.decSort_eq_self_of_antitone hu,
      TauCeti.decSort_eq_self_of_antitone hv]
    constructor
    · intro ⟨hsub, _⟩
      have h1 := hsub 1
      simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_two] at h1
      simpa using h1
    · intro h0
      refine ⟨fun m ↦ ?_, by simp [Fin.sum_univ_two, hus, hvs]⟩
      rcases m with _ | _ | m
      · simp
      · simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_two]
        simpa using h0
      · have heq : ∀ x : Fin 2 → ℝ, TauCeti.prefixSum (m + 2) x = x 0 + x 1 := fun x ↦ by
          rw [TauCeti.prefixSum_of_le (by omega), Fin.sum_univ_two]
        rw [heq u, heq v, hus, hvs]
  have hpt_sp : ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 →
      SatisfiesSpinPauliConstraints 4 2 4 ![(2 : ℝ), 1, a, 1 - a] := by
    intro a ha1 ha2
    have hx_anti : Antitone ![(2 : ℝ), 1, a, 1 - a] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp; linarith)
    rw [satisfiesSpinPauliConstraints_def, TauCeti.decSort_eq_self_of_antitone hx_anti]
    refine ⟨fun i ↦ by fin_cases i <;> dsimp <;> constructor <;> linarith,
      by simp [Fin.sum_univ_four]; ring, fun k hk1 hk3 ↦ ?_⟩
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; norm_num
    · simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; norm_num
    · simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; norm_num; linarith
  have hpt_r2 : ∀ (w : Fin 2 → ℝ), Antitone w → (∀ j, 0 ≤ w j) → w 0 + w 1 = 1 →
      ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 →
        (![(2 : ℝ), 1, a, 1 - a] ∈ spectralPolytopeVRep 4 2 4 2 w ↔ a ≤ w 0) := by
    intro w hw hw0 hws a ha1 ha2
    have hx_anti : Antitone ![(2 : ℝ), 1, a, 1 - a] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp; linarith)
    rw [generic_r2_vrep_iff_hrep hstab hw hw0 hws, satisfiesGenericR2Constraints_def,
      TauCeti.decSort_eq_self_of_antitone hx_anti]
    have hcalc : (2 : ℝ) * (∑ i : Fin 4 with i.1 < (4 - 2) / 2, ![(2 : ℝ), 1, a, 1 - a] i) +
        (∑ j : Fin 4 with (4 - 2) / 2 ≤ j.1 ∧ j.1 < (4 + 2) / 2,
          ![(2 : ℝ), 1, a, 1 - a] j) = 5 + a := by
      simp only [Finset.sum_filter, Fin.sum_univ_four]
      norm_num; ring
    have hrhs : (2 : ℝ) * (4 : ℕ) - (2 : ℕ) - 1 + w 0 = 5 + w 0 := by norm_num
    rw [hcalc, hrhs]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hpt_sp a ha1 ha2, by linarith⟩⟩
  refine ⟨(hmaj_iff w₃ w₂ hw₃_anti hw₂_anti hw₃_sum hw₂_sum).mpr (by norm_num [w₃, w₂]),
    fun h ↦ by
      have := (hmaj_iff w₂ w₃ hw₂_anti hw₃_anti hw₂_sum hw₃_sum).mp h; norm_num [w₂, w₃] at this,
    (hmaj_iff w₂ w₁ hw₂_anti hw₁_anti hw₂_sum hw₁_sum).mpr (by norm_num [w₂, w₁]),
    fun h ↦ by
      have := (hmaj_iff w₁ w₂ hw₁_anti hw₂_anti hw₁_sum hw₂_sum).mp h; norm_num [w₁, w₂] at this,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [generic_r2_vrep_iff_hrep hstab hw₃_anti hw₃_0 hw₃_sum,
      satisfiesGenericR2Constraints_def] at hx
    rw [generic_r2_vrep_iff_hrep hstab hw₂_anti hw₂_0 hw₂_sum, satisfiesGenericR2Constraints_def]
    have hle' : w₃ 0 ≤ w₂ 0 := by norm_num [w₃, w₂]
    exact ⟨hx.1, by linarith [hx.2, hle']⟩
  · rw [generic_r2_vrep_iff_hrep hstab hw₂_anti hw₂_0 hw₂_sum,
      satisfiesGenericR2Constraints_def] at hx
    rw [generic_r2_vrep_iff_hrep hstab hw₁_anti hw₁_0 hw₁_sum, satisfiesGenericR2Constraints_def]
    have hle' : w₂ 0 ≤ w₁ 0 := by norm_num [w₂, w₁]
    exact ⟨hx.1, by linarith [hx.2, hle']⟩
  · rw [generic_r2_vrep_iff_hrep hstab hw₁_anti hw₁_0 hw₁_sum,
      satisfiesGenericR2Constraints_def] at hx
    exact (mem_spectralPolytopeVRep_one_iff_satisfiesSpinPauli
      (by decide) ⟨1, rfl⟩ (by decide)).mpr hx.1
  · rw [mem_spectralPolytopeVRep_one_iff_satisfiesSpinPauli (by decide) ⟨1, rfl⟩ (by decide)]
    simpa using hpt_sp 1 (by norm_num) le_rfl
  · rw [show (![(2 : ℝ), 1, 1, 0] : Fin 4 → ℝ) = ![(2 : ℝ), 1, 1, 1 - 1] from
        (by ext i; fin_cases i <;> norm_num),
      hpt_r2 w₁ hw₁_anti hw₁_0 hw₁_sum 1 (by norm_num) le_rfl]
    norm_num [w₁]
  · rw [show (![(2 : ℝ), 1, 4 / 5, 1 / 5] : Fin 4 → ℝ) =
        ![(2 : ℝ), 1, 4 / 5, 1 - 4 / 5] from (by ext i; fin_cases i <;> norm_num),
      hpt_r2 w₁ hw₁_anti hw₁_0 hw₁_sum (4 / 5) (by norm_num) (by norm_num)]
    norm_num [w₁]
  · rw [show (![(2 : ℝ), 1, 4 / 5, 1 / 5] : Fin 4 → ℝ) =
        ![(2 : ℝ), 1, 4 / 5, 1 - 4 / 5] from (by ext i; fin_cases i <;> norm_num),
      hpt_r2 w₂ hw₂_anti hw₂_0 hw₂_sum (4 / 5) (by norm_num) (by norm_num)]
    norm_num [w₂]
  · rw [show (![(2 : ℝ), 1, 7 / 10, 3 / 10] : Fin 4 → ℝ) =
        ![(2 : ℝ), 1, 7 / 10, 1 - 7 / 10] from (by ext i; fin_cases i <;> norm_num),
      hpt_r2 w₂ hw₂_anti hw₂_0 hw₂_sum (7 / 10) (by norm_num) (by norm_num)]
    norm_num [w₂]
  · rw [show (![(2 : ℝ), 1, 7 / 10, 3 / 10] : Fin 4 → ℝ) =
        ![(2 : ℝ), 1, 7 / 10, 1 - 7 / 10] from (by ext i; fin_cases i <;> norm_num),
      hpt_r2 w₃ hw₃_anti hw₃_0 hw₃_sum (7 / 10) (by norm_num) (by norm_num)]
    norm_num [w₃]
  · rw [show (![(2 : ℝ), 1, 1 / 2, 1 / 2] : Fin 4 → ℝ) =
        ![(2 : ℝ), 1, 1 / 2, 1 - 1 / 2] from (by ext i; fin_cases i <;> norm_num),
      hpt_r2 w₃ hw₃_anti hw₃_0 hw₃_sum (1 / 2) le_rfl (by norm_num)]
    norm_num [w₃]

end GenericR2

end Papers.arxiv_2412_01805
