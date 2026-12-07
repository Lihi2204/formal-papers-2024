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

public import Papers.arxiv_2412_01805.LineupPolytope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Hasse Diagram and Lineup Witnesses (Figures 3–5)

Formalization of the concrete orbital configuration Hasse diagrams and lineup examples in
Sections 3.1–3.2 and Figures 3–5 of Liebert–Castillo–Labbé–Maciazek–Schilling
(`arXiv:2412.01805v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Figure 5 (`N = d = 3, S = 1/2`)**: complete enumeration of all `7` orbital configurations in
   `OrbitalConfig 3 3`, exact multiplicity `2` of `(1, 2, 3)`, `Fintype.card (SpinConfigState 3 1 3)
   = 8`, all Hasse cover edges and incomparabilities, non-extremality of `(1, 1, 1)` at `r = 1`, and
   exact determination of the two `r = 5` lineups `bdLineup1`, `bdLineup2`.
2. **Figure 3 (`N = 7, S = 3/2`)**: spin-validity, multiplicity `1`, and every Hasse edge and
   incomparability among the level-0, level-1, and level-2 configurations in `OrbitalConfig 7 7`.
3. **Figure 4 (`N = 6, S = 0`)**: spin-validity, multiplicity `1`, unique first excitation
   `(1,1,2,2,3,4)`, and all level-2 and level-3 Hasse edges in `OrbitalConfig 6 6`.

## Main declarations

* `Papers.arxiv_2412_01805.card_orbitalConfig_3_3`,
  `Papers.arxiv_2412_01805.spinMultiplicity_cfg123`,
  `Papers.arxiv_2412_01805.card_spinConfigState_3_1_3`.
* `Papers.arxiv_2412_01805.bdLineup1`, `Papers.arxiv_2412_01805.bdLineup2`,
  `Papers.arxiv_2412_01805.generatingVertices_3_1_3_5`: exact `r = 5` lineup enumeration for
  `N = d = 3, S = 1/2`.
* `Papers.arxiv_2412_01805.cfg123_mem_convexHull_bd_pure`: non-extremality of `(1, 2, 3)` at
  `r = 1` (`w-spin-v5quantum.tex:414`).
* `Papers.arxiv_2412_01805.fig3_generic_hasse_witness`: Hasse edges and spin-validity for
  Figure 3 (`N = 7, S = 3/2`).
* `Papers.arxiv_2412_01805.fig4_singlet_hasse_witness`: Hasse edges and spin-validity for
  Figure 4 (`N = 6, S = 0`).

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`):
  - Figure 3 (`w-spin-v5quantum.tex:372`, `spectrum-generic_v3.pdf`, `N = 7, S = 3/2`)
  - Figure 4 (`w-spin-v5quantum.tex:377`, `singlet-spectrum-v2.pdf`, `N = 6, S = 0`)
  - Figure 5 (`w-spin-v5quantum.tex:418`, `BD-spectrum.pdf`, `N = d = 3, S = 1/2`, lines 409–419).

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset

section NonVacuityBD

/-- Configuration `(1, 1, 2)` in `OrbitalConfig 3 3`. -/
def cfg112 : OrbitalConfig 3 3 := ⟨![0, 0, 1], by decide, by decide⟩

/-- Configuration `(1, 1, 3)` in `OrbitalConfig 3 3`. -/
def cfg113 : OrbitalConfig 3 3 := ⟨![0, 0, 2], by decide, by decide⟩

/-- Configuration `(1, 2, 2)` in `OrbitalConfig 3 3`. -/
def cfg122 : OrbitalConfig 3 3 := ⟨![0, 1, 1], by decide, by decide⟩

/-- Configuration `(1, 2, 3)` in `OrbitalConfig 3 3`, with `3` unpaired electrons. -/
def cfg123 : OrbitalConfig 3 3 := ⟨![0, 1, 2], by decide, by decide⟩

/-- Configuration `(1, 3, 3)` in `OrbitalConfig 3 3`. -/
def cfg133 : OrbitalConfig 3 3 := ⟨![0, 2, 2], by decide, by decide⟩

/-- Configuration `(2, 2, 3)` in `OrbitalConfig 3 3`. -/
def cfg223 : OrbitalConfig 3 3 := ⟨![1, 1, 2], by decide, by decide⟩

/-- Configuration `(2, 3, 3)` in `OrbitalConfig 3 3`. -/
def cfg233 : OrbitalConfig 3 3 := ⟨![1, 2, 2], by decide, by decide⟩

private lemma bd_occ_table :
    cfg112.occ = ![2, 1, 0] ∧ cfg113.occ = ![2, 0, 1] ∧ cfg122.occ = ![1, 2, 0] ∧
      cfg123.occ = ![1, 1, 1] ∧ cfg133.occ = ![1, 0, 2] ∧ cfg223.occ = ![0, 2, 1] ∧
      cfg233.occ = ![0, 1, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> decide)

private lemma fin3_tuple_cases : ∀ a b c : Fin 3, a ≤ b → b ≤ c → ¬ (a = b ∧ b = c) →
    (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 2) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 2) := fun a b c h1 h2 h3 ↦ by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma orbitalConfig_3_3_cases (c : OrbitalConfig 3 3) :
    c = cfg112 ∨ c = cfg113 ∨ c = cfg122 ∨ c = cfg123 ∨ c = cfg133 ∨ c = cfg223 ∨ c = cfg233 := by
  have h01 : c.tuple 0 ≤ c.tuple 1 := c.monotone_tuple (by decide)
  have h12 : c.tuple 1 ≤ c.tuple 2 := c.monotone_tuple (by decide)
  have hne : ¬ (c.tuple 0 = c.tuple 1 ∧ c.tuple 1 = c.tuple 2) := by
    rintro ⟨h1, h2⟩
    have hcard := c.card_le_two (c.tuple 0)
    have hall : (Finset.univ.filter fun a : Fin 3 ↦ c.tuple a = c.tuple 0) = Finset.univ := by
      ext a
      fin_cases a <;> simp [h1, h2]
    rw [hall, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hext : ∀ t : Fin 3 → Fin 3, c.tuple 0 = t 0 → c.tuple 1 = t 1 → c.tuple 2 = t 2 →
      c.tuple = t := fun t h0 h1 h2 ↦ funext fun a ↦ by fin_cases a <;> assumption
  rcases fin3_tuple_cases (c.tuple 0) (c.tuple 1) (c.tuple 2) h01 h12 hne with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; exact OrbitalConfig.ext (hext _ h0 h1 h2)
  · right; left; exact OrbitalConfig.ext (hext _ h0 h1 h2)
  · right; right; left; exact OrbitalConfig.ext (hext _ h0 h1 h2)
  · right; right; right; left; exact OrbitalConfig.ext (hext _ h0 h1 h2)
  · right; right; right; right; left; exact OrbitalConfig.ext (hext _ h0 h1 h2)
  · right; right; right; right; right; left; exact OrbitalConfig.ext (hext _ h0 h1 h2)
  · right; right; right; right; right; right; exact OrbitalConfig.ext (hext _ h0 h1 h2)

private def orbitalConfig33EquivFin7 : OrbitalConfig 3 3 ≃ Fin 7 where
  toFun c :=
    if c = cfg112 then 0 else if c = cfg113 then 1 else if c = cfg122 then 2
    else if c = cfg123 then 3 else if c = cfg133 then 4 else if c = cfg223 then 5 else 6
  invFun k := match k with
    | 0 => cfg112 | 1 => cfg113 | 2 => cfg122 | 3 => cfg123
    | 4 => cfg133 | 5 => cfg223 | 6 => cfg233
  left_inv c := by
    rcases orbitalConfig_3_3_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  right_inv k := by fin_cases k <;> decide

/-- `OrbitalConfig 3 3` has exactly `7` configurations. -/
theorem card_orbitalConfig_3_3 : Fintype.card (OrbitalConfig 3 3) = 7 :=
  (Fintype.card_congr orbitalConfig33EquivFin7).trans (Fintype.card_fin 7)

/-- For `N = d = 3` and `S = 1/2` (`twoS = 1`), `cfg123` has multiplicity `2`. -/
@[simp]
theorem spinMultiplicity_cfg123 : spinMultiplicity 1 cfg123 = 2 := by
  have hu : cfg123.unpairedCount = 3 := by decide
  rw [spinMultiplicity_eq_choose_sub (by decide), hu]
  decide

private lemma spinMultiplicity_bd_ones :
    spinMultiplicity 1 cfg112 = 1 ∧ spinMultiplicity 1 cfg113 = 1 ∧
      spinMultiplicity 1 cfg122 = 1 ∧ spinMultiplicity 1 cfg133 = 1 ∧
      spinMultiplicity 1 cfg223 = 1 ∧ spinMultiplicity 1 cfg233 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [spinMultiplicity_eq_choose_sub (by decide)]; decide)

/-- For `N = d = 3` and `S = 1/2`, the total basis dimension `Fintype.card (SpinConfigState 3 1 3)`
equals `8`. -/
theorem card_spinConfigState_3_1_3 : Fintype.card (SpinConfigState 3 1 3) = 8 := by
  have heq : SpinConfigState 3 1 3 ≃ Σ c : OrbitalConfig 3 3, Fin (spinMultiplicity 1 c) :=
    { toFun := fun ⟨⟨c, _⟩, m⟩ ↦ ⟨c, m⟩
      invFun := fun ⟨c, m⟩ ↦ ⟨⟨c, (spinMultiplicity_pos_iff 1 c).mp (Fin.pos m)⟩, m⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma,
    Fintype.sum_equiv orbitalConfig33EquivFin7 _
      (fun k ↦ spinMultiplicity 1 (orbitalConfig33EquivFin7.symm k)) (fun c ↦ by simp),
    Fin.sum_univ_seven]
  have ⟨h1, h2, h3, h4, h5, h6⟩ := spinMultiplicity_bd_ones
  change spinMultiplicity 1 cfg112 + spinMultiplicity 1 cfg113 + spinMultiplicity 1 cfg122 +
      spinMultiplicity 1 cfg123 + spinMultiplicity 1 cfg133 + spinMultiplicity 1 cfg223 +
      spinMultiplicity 1 cfg233 = 8
  rw [h1, h2, h3, spinMultiplicity_cfg123, h4, h5, h6]

/-- Exact Hasse cover relations and incomparabilities of Figure 5 (`N = d = 3, S = 1/2`). -/
theorem bd_hasse_relations :
    cfg112 < cfg113 ∧ cfg112 < cfg122 ∧ cfg113 < cfg123 ∧ cfg122 < cfg123 ∧
      cfg123 < cfg133 ∧ cfg123 < cfg223 ∧ cfg133 < cfg233 ∧ cfg223 < cfg233 ∧
      ¬ (cfg113 ≤ cfg122) ∧ ¬ (cfg122 ≤ cfg113) ∧
      ¬ (cfg133 ≤ cfg223) ∧ ¬ (cfg223 ≤ cfg133) := by
  refine ⟨orbitalConfig_lt_iff.mpr ⟨by decide, ⟨2, by decide⟩⟩,
    orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩,
    orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩,
    orbitalConfig_lt_iff.mpr ⟨by decide, ⟨2, by decide⟩⟩,
    orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩,
    orbitalConfig_lt_iff.mpr ⟨by decide, ⟨0, by decide⟩⟩,
    orbitalConfig_lt_iff.mpr ⟨by decide, ⟨0, by decide⟩⟩,
    orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩,
    fun h ↦ absurd ((orbitalConfig_le_def.mp h) 2) (by decide),
    fun h ↦ absurd ((orbitalConfig_le_def.mp h) 1) (by decide),
    fun h ↦ absurd ((orbitalConfig_le_def.mp h) 1) (by decide),
    fun h ↦ absurd ((orbitalConfig_le_def.mp h) 0) (by decide)⟩

/-- For `N = d = 3, S = 1/2`, the weight `(1, 1, 1)` of `(1, 2, 3)` lies strictly in the
convex hull of `(1, 1, 2)` and `(2, 3, 3)` (`w-spin-v5quantum.tex:414`). -/
theorem cfg123_mem_convexHull_bd_pure :
    cfg123.occVec = (1 / 2 : ℝ) • cfg112.occVec + (1 / 2 : ℝ) • cfg233.occVec := by
  obtain ⟨h1, _, _, h4, _, _, h7⟩ := bd_occ_table
  ext i
  fin_cases i <;> simp [OrbitalConfig.occVec_apply, h1, h4, h7]
  norm_num

/-- The unique `S = 1/2` state with configuration `(1, 1, 2)`. -/
def state112 : SpinConfigState 3 1 3 :=
  ⟨⟨cfg112, by decide⟩, ⟨0, by rw [spinMultiplicity_bd_ones.1]; omega⟩⟩

/-- The unique `S = 1/2` state with configuration `(1, 1, 3)`. -/
def state113 : SpinConfigState 3 1 3 :=
  ⟨⟨cfg113, by decide⟩, ⟨0, by rw [spinMultiplicity_bd_ones.2.1]; omega⟩⟩

/-- The unique `S = 1/2` state with configuration `(1, 2, 2)`. -/
def state122 : SpinConfigState 3 1 3 :=
  ⟨⟨cfg122, by decide⟩, ⟨0, by rw [spinMultiplicity_bd_ones.2.2.1]; omega⟩⟩

/-- First `S = 1/2` state with configuration `(1, 2, 3)` (multiplicity `2`). -/
def state123₀ : SpinConfigState 3 1 3 :=
  ⟨⟨cfg123, by decide⟩, ⟨0, by rw [spinMultiplicity_cfg123]; omega⟩⟩

/-- Second `S = 1/2` state with configuration `(1, 2, 3)` (multiplicity `2`). -/
def state123₁ : SpinConfigState 3 1 3 :=
  ⟨⟨cfg123, by decide⟩, ⟨1, by rw [spinMultiplicity_cfg123]; omega⟩⟩

/-- First `r = 5` lineup for `N = d = 3, S = 1/2`:
`(1,1,2) → (1,1,3) → (1,2,2) → (1,2,3) → (1,2,3)`. -/
def bdLineup1 : Fin 5 → SpinConfigState 3 1 3 :=
  ![state112, state113, state122, state123₀, state123₁]

/-- Second `r = 5` lineup for `N = d = 3, S = 1/2`:
`(1,1,2) → (1,2,2) → (1,1,3) → (1,2,3) → (1,2,3)`. -/
def bdLineup2 : Fin 5 → SpinConfigState 3 1 3 :=
  ![state112, state122, state113, state123₀, state123₁]

private lemma bd_state_cases (s : SpinConfigState 3 1 3) :
    s = state112 ∨ s = state113 ∨ s = state122 ∨ s = state123₀ ∨ s = state123₁ ∨
      s.1.1 = cfg133 ∨ s.1.1 = cfg223 ∨ s.1.1 = cfg233 := by
  rcases s with ⟨⟨c, hc⟩, m⟩
  rcases orbitalConfig_3_3_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left
    have hm : m.1 < 1 := lt_of_lt_of_eq m.2 spinMultiplicity_bd_ones.1
    exact Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr (by
      change m.1 = state112.2.1; have h0 : state112.2.1 = 0 := rfl; omega))
  · right; left
    have hm : m.1 < 1 := lt_of_lt_of_eq m.2 spinMultiplicity_bd_ones.2.1
    exact Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr (by
      change m.1 = state113.2.1; have h0 : state113.2.1 = 0 := rfl; omega))
  · right; right; left
    have hm : m.1 < 1 := lt_of_lt_of_eq m.2 spinMultiplicity_bd_ones.2.2.1
    exact Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr (by
      change m.1 = state122.2.1; have h0 : state122.2.1 = 0 := rfl; omega))
  · have hm : m.1 < 2 := lt_of_lt_of_eq m.2 spinMultiplicity_cfg123
    rcases eq_or_ne m.1 0 with h0 | hne0
    · right; right; right; left
      exact Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr h0)
    · right; right; right; right; left
      exact Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr (by
        change m.1 = state123₁.2.1; have h1 : state123₁.2.1 = 1 := rfl; omega))
  · right; right; right; right; right; left; rfl
  · right; right; right; right; right; right; left; rfl
  · right; right; right; right; right; right; right; rfl

private lemma antitone_fin3 {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone (![a, b, c] : Fin 3 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith)

private lemma bd_five_states_ne :
    state112 ≠ state113 ∧ state112 ≠ state122 ∧ state112 ≠ state123₀ ∧ state112 ≠ state123₁ ∧
      state113 ≠ state122 ∧ state113 ≠ state123₀ ∧ state113 ≠ state123₁ ∧
      state122 ≠ state123₀ ∧ state122 ≠ state123₁ ∧ state123₀ ≠ state123₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h
  · have ht := congrFun (congrArg (fun s : SpinConfigState 3 1 3 ↦ s.1.1.tuple) h) 2
    simp [state112, state113, cfg112, cfg113] at ht
  · have ht := congrFun (congrArg (fun s : SpinConfigState 3 1 3 ↦ s.1.1.tuple) h) 1
    simp [state112, state122, cfg112, cfg122] at ht
  · have ht := congrFun (congrArg (fun s : SpinConfigState 3 1 3 ↦ s.1.1.tuple) h) 1
    simp [state112, state123₀, cfg112, cfg123] at ht
  · have ht := congrFun (congrArg (fun s : SpinConfigState 3 1 3 ↦ s.1.1.tuple) h) 1
    simp [state112, state123₁, cfg112, cfg123] at ht
  · have ht := congrFun (congrArg (fun s : SpinConfigState 3 1 3 ↦ s.1.1.tuple) h) 1
    simp [state113, state122, cfg113, cfg122] at ht
  · have ht := congrFun (congrArg (fun s : SpinConfigState 3 1 3 ↦ s.1.1.tuple) h) 1
    simp [state113, state123₀, cfg113, cfg123] at ht
  · have ht := congrFun (congrArg (fun s : SpinConfigState 3 1 3 ↦ s.1.1.tuple) h) 1
    simp [state113, state123₁, cfg113, cfg123] at ht
  · have ht := congrFun (congrArg (fun s : SpinConfigState 3 1 3 ↦ s.1.1.tuple) h) 2
    simp [state122, state123₀, cfg122, cfg123] at ht
  · have ht := congrFun (congrArg (fun s : SpinConfigState 3 1 3 ↦ s.1.1.tuple) h) 2
    simp [state122, state123₁, cfg122, cfg123] at ht
  · have hm := congrArg (fun s : SpinConfigState 3 1 3 ↦ s.2.1) h
    simp [state123₀, state123₁] at hm

private lemma bd_dot_520 :
    (∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * cfg112.occVec i = 12) ∧
      (∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * cfg113.occVec i = 10) ∧
      (∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * cfg122.occVec i = 9) ∧
      (∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * cfg123.occVec i = 7) ∧
      (∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * cfg133.occVec i = 5) ∧
      (∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * cfg223.occVec i = 4) ∧
      (∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * cfg233.occVec i = 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := bd_occ_table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Fin.sum_univ_three, OrbitalConfig.occVec_apply, h1, h2, h3, h4, h5, h6, h7];
     norm_num)

private lemma bd_dot_430 :
    (∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * cfg112.occVec i = 11) ∧
      (∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * cfg122.occVec i = 10) ∧
      (∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * cfg113.occVec i = 8) ∧
      (∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * cfg123.occVec i = 7) ∧
      (∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * cfg223.occVec i = 6) ∧
      (∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * cfg133.occVec i = 4) ∧
      (∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * cfg233.occVec i = 3) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := bd_occ_table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Fin.sum_univ_three, OrbitalConfig.occVec_apply, h1, h2, h3, h4, h5, h6, h7];
     norm_num)

/-- `bdLineup1` is enforced by `η = ![5, 2, 0]` and is therefore a valid lineup. -/
theorem isEnforcedBy_bdLineup1 : IsEnforcedBy bdLineup1 ![5, 2, 0] := by
  have hne5 := bd_five_states_ne
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := bd_dot_520
  let s1 : SpinConfigState 3 1 3 → ℝ :=
    fun s ↦ ∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * s.1.1.occVec i
  have hline : ∀ a : Fin 5, s1 (bdLineup1 a) = ![12, 10, 9, 7, 7] a := fun a ↦ by
    fin_cases a
    · simpa [s1, bdLineup1, state112] using d1
    · simpa [s1, bdLineup1, state113] using d2
    · simpa [s1, bdLineup1, state122] using d3
    · simpa [s1, bdLineup1, state123₀] using d4
    · simpa [s1, bdLineup1, state123₁] using d4
  rw [isEnforcedBy_def]
  refine ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [bdLineup1],
    antitone_fin3 (by norm_num) (by norm_num),
    fun a b hab hne ↦ by
      change s1 (bdLineup1 b) < s1 (bdLineup1 a)
      rw [hline a, hline b]
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd hab (by decide)
        | exact absurd rfl hne
        | (dsimp; norm_num),
    fun a s hs _ ↦ by
      have hnot : s ≠ state112 ∧ s ≠ state113 ∧ s ≠ state122 ∧ s ≠ state123₀ ∧ s ≠ state123₁ :=
        ⟨fun h ↦ hs ⟨0, h.symm⟩, fun h ↦ hs ⟨1, h.symm⟩, fun h ↦ hs ⟨2, h.symm⟩,
          fun h ↦ hs ⟨3, h.symm⟩, fun h ↦ hs ⟨4, h.symm⟩⟩
      have hge7 : 7 ≤ s1 (bdLineup1 a) := by
        rw [hline a]
        fin_cases a <;> dsimp <;> norm_num
      have hslt : s1 s < 7 := by
        rcases bd_state_cases s with rfl | rfl | rfl | rfl | rfl | hcfg | hcfg | hcfg
        · exact absurd rfl hnot.1
        · exact absurd rfl hnot.2.1
        · exact absurd rfl hnot.2.2.1
        · exact absurd rfl hnot.2.2.2.1
        · exact absurd rfl hnot.2.2.2.2
        · change ∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * s.1.1.occVec i < 7
          rw [hcfg, d5]; norm_num
        · change ∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * s.1.1.occVec i < 7
          rw [hcfg, d6]; norm_num
        · change ∑ i : Fin 3, (![5, 2, 0] : Fin 3 → ℝ) i * s.1.1.occVec i < 7
          rw [hcfg, d7]; norm_num
      exact hslt.trans_le hge7⟩

/-- `bdLineup2` is enforced by `η = ![4, 3, 0]` and is therefore a valid lineup. -/
theorem isEnforcedBy_bdLineup2 : IsEnforcedBy bdLineup2 ![4, 3, 0] := by
  have hne5 := bd_five_states_ne
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := bd_dot_430
  let s2 : SpinConfigState 3 1 3 → ℝ :=
    fun s ↦ ∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * s.1.1.occVec i
  have hline : ∀ a : Fin 5, s2 (bdLineup2 a) = ![11, 10, 8, 7, 7] a := fun a ↦ by
    fin_cases a
    · simpa [s2, bdLineup2, state112] using d1
    · simpa [s2, bdLineup2, state122] using d2
    · simpa [s2, bdLineup2, state113] using d3
    · simpa [s2, bdLineup2, state123₀] using d4
    · simpa [s2, bdLineup2, state123₁] using d4
  rw [isEnforcedBy_def]
  refine ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [bdLineup2],
    antitone_fin3 (by norm_num) (by norm_num),
    fun a b hab hne ↦ by
      change s2 (bdLineup2 b) < s2 (bdLineup2 a)
      rw [hline a, hline b]
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd hab (by decide)
        | exact absurd rfl hne
        | (dsimp; norm_num),
    fun a s hs _ ↦ by
      have hnot : s ≠ state112 ∧ s ≠ state122 ∧ s ≠ state113 ∧ s ≠ state123₀ ∧ s ≠ state123₁ :=
        ⟨fun h ↦ hs ⟨0, h.symm⟩, fun h ↦ hs ⟨1, h.symm⟩, fun h ↦ hs ⟨2, h.symm⟩,
          fun h ↦ hs ⟨3, h.symm⟩, fun h ↦ hs ⟨4, h.symm⟩⟩
      have hge7 : 7 ≤ s2 (bdLineup2 a) := by
        rw [hline a]
        fin_cases a <;> dsimp <;> norm_num
      have hslt : s2 s < 7 := by
        rcases bd_state_cases s with rfl | rfl | rfl | rfl | rfl | hcfg | hcfg | hcfg
        · exact absurd rfl hnot.1
        · exact absurd rfl hnot.2.2.1
        · exact absurd rfl hnot.2.1
        · exact absurd rfl hnot.2.2.2.1
        · exact absurd rfl hnot.2.2.2.2
        · change ∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * s.1.1.occVec i < 7
          rw [hcfg, d6]; norm_num
        · change ∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * s.1.1.occVec i < 7
          rw [hcfg, d5]; norm_num
        · change ∑ i : Fin 3, (![4, 3, 0] : Fin 3 → ℝ) i * s.1.1.occVec i < 7
          rw [hcfg, d7]; norm_num
      exact hslt.trans_le hge7⟩

/-- `bdLineup1` is a valid `r = 5` lineup. -/
theorem isValidLineup_bdLineup1 : IsValidLineup bdLineup1 :=
  (isValidLineup_def bdLineup1).mpr ⟨_, isEnforcedBy_bdLineup1⟩

/-- `bdLineup2` is a valid `r = 5` lineup. -/
theorem isValidLineup_bdLineup2 : IsValidLineup bdLineup2 :=
  (isValidLineup_def bdLineup2).mpr ⟨_, isEnforcedBy_bdLineup2⟩

/-- For `N = d = 3, S = 1/2, r = 5`, `generatingVertices 3 1 3 5 w` consists precisely of the
two vertices generated by `bdLineup1` and `bdLineup2`. -/
theorem generatingVertices_3_1_3_5 (w : Fin 5 → ℝ) :
    generatingVertices 3 1 3 5 w = {lineupVertex w bdLineup1, lineupVertex w bdLineup2} := by
  ext v
  rw [generatingVertices_def]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hne12', hne13', hne14', hne15', hne23', hne24', hne25', hne34', hne35', hne45'⟩ :=
      bd_five_states_ne
    have hno_hi : ∀ b : Fin 5,
        (l b).1.1 ≠ cfg133 ∧ (l b).1.1 ≠ cfg223 ∧ (l b).1.1 ≠ cfg233 := fun b ↦ by
      have hsub : ∀ {c}, cfg123 < c → (l b).1.1 = c → False := fun {c} hlt hb ↦ by
        obtain ⟨a0, ha0, h0⟩ := hl.respects_le (s₁ := state123₀)
          (show state123₀.1.1 < (l b).1.1 by rw [hb]; exact hlt) rfl
        obtain ⟨a1, ha1, h1⟩ := hl.respects_le (s₁ := state123₁)
          (show state123₁.1.1 < (l b).1.1 by rw [hb]; exact hlt) rfl
        obtain ⟨a2, ha2, h2⟩ := hl.respects_le (s₁ := state113)
          (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩) h0
        obtain ⟨a3, ha3, h3⟩ := hl.respects_le (s₁ := state122)
          (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨2, by decide⟩⟩) h0
        obtain ⟨a4, ha4, h4⟩ := hl.respects_le (s₁ := state112)
          (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨2, by decide⟩⟩) h2
        let S : Finset (Fin 5) := {a0, a1, a2, a3, a4}
        have hinj : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧
            a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals intro heq; have hc := congrArg l heq
          · exact hne45' (h0.symm.trans (hc.trans h1))
          · exact hne24' (h2.symm.trans (hc.symm.trans h0))
          · exact hne34' (h3.symm.trans (hc.symm.trans h0))
          · exact hne14' (h4.symm.trans (hc.symm.trans h0))
          · exact hne25' (h2.symm.trans (hc.symm.trans h1))
          · exact hne35' (h3.symm.trans (hc.symm.trans h1))
          · exact hne15' (h4.symm.trans (hc.symm.trans h1))
          · exact hne23' (h2.symm.trans (hc.trans h3))
          · exact hne12' (h4.symm.trans (hc.symm.trans h2))
          · exact hne13' (h4.symm.trans (hc.symm.trans h3))
        have hScard : S.card = 5 := by
          simp only [S]
          rw [Finset.card_insert_of_notMem (by simp [hinj]),
            Finset.card_insert_of_notMem (by simp [hinj]),
            Finset.card_insert_of_notMem (by simp [hinj]),
            Finset.card_insert_of_notMem (by simp [hinj]), Finset.card_singleton]
        have hSsub : S ⊆ Finset.Iio b := fun x hx ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_Iio.mpr (by omega)
        have := (Finset.card_le_card hSsub).trans_eq (Fin.card_Iio b)
        omega
      exact ⟨fun h ↦ hsub (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩) h,
        fun h ↦ hsub (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨0, by decide⟩⟩) h,
        fun h ↦ hsub (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨0, by decide⟩⟩) h⟩
    have hmem5 : ∀ b : Fin 5,
        l b = state112 ∨ l b = state113 ∨ l b = state122 ∨ l b = state123₀ ∨ l b = state123₁ := by
      intro b
      have ⟨hA, hB, hC⟩ := hno_hi b
      rcases bd_state_cases (l b) with h | h | h | h | h | h | h | h <;> simp_all
    have hbij : Set.range l = {state112, state113, state122, state123₀, state123₁} := by
      have hsub : Finset.univ.image l ⊆
          ({state112, state113, state122, state123₀, state123₁} : Finset _) := fun s hs ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
        simpa using hmem5 b
      have hcard5 : (Finset.univ.image l).card = 5 := by
        rw [Finset.card_image_of_injective _ hl.injective, Finset.card_fin]
      have hcardT : ({state112, state113, state122, state123₀, state123₁} :
          Finset (SpinConfigState 3 1 3)).card ≤ 5 :=
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
            (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <| Finset.card_insert_le _ _
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      ext s
      have hs := Finset.ext_iff.mp heq s
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] using hs
    have hpre : ∀ s ∈ ({state112, state113, state122, state123₀, state123₁} :
        Set (SpinConfigState 3 1 3)), ∃ b, l b = s := fun s hs ↦ by rw [← hbij] at hs; exact hs
    obtain ⟨b112, hb112⟩ := hpre state112 (by simp)
    obtain ⟨b113, hb113⟩ := hpre state113 (by simp)
    obtain ⟨b122, hb122⟩ := hpre state122 (by simp)
    obtain ⟨b1230, hb1230⟩ := hpre state123₀ (by simp)
    obtain ⟨b1231, hb1231⟩ := hpre state123₁ (by simp)
    have hlt_01 : b112 < b113 := by
      obtain ⟨a, ha, hla⟩ := hl.respects_le (s₁ := state112)
        (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨2, by decide⟩⟩) hb113
      rwa [hl.injective (hla.trans hb112.symm)] at ha
    have hlt_02 : b112 < b122 := by
      obtain ⟨a, ha, hla⟩ := hl.respects_le (s₁ := state112)
        (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩) hb122
      rwa [hl.injective (hla.trans hb112.symm)] at ha
    have hlt_13 : b113 < b1230 := by
      obtain ⟨a, ha, hla⟩ := hl.respects_le (s₁ := state113)
        (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩) hb1230
      rwa [hl.injective (hla.trans hb113.symm)] at ha
    have hlt_23 : b122 < b1230 := by
      obtain ⟨a, ha, hla⟩ := hl.respects_le (s₁ := state122)
        (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨2, by decide⟩⟩) hb1230
      rwa [hl.injective (hla.trans hb122.symm)] at ha
    have hlt_14 : b113 < b1231 := by
      obtain ⟨a, ha, hla⟩ := hl.respects_le (s₁ := state113)
        (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩) hb1231
      rwa [hl.injective (hla.trans hb113.symm)] at ha
    have hlt_24 : b122 < b1231 := by
      obtain ⟨a, ha, hla⟩ := hl.respects_le (s₁ := state122)
        (orbitalConfig_lt_iff.mpr ⟨by decide, ⟨2, by decide⟩⟩) hb1231
      rwa [hl.injective (hla.trans hb122.symm)] at ha
    have hne12 : b113 ≠ b122 := fun h ↦ hne23' (hb113.symm.trans (congrArg l h |>.trans hb122))
    have hne34 : b1230 ≠ b1231 := fun h ↦ hne45' (hb1230.symm.trans (congrArg l h |>.trans hb1231))
    have hb112_eq : b112 = 0 := by omega
    subst hb112_eq
    have hb_pair12 : (b113 = 1 ∧ b122 = 2) ∨ (b113 = 2 ∧ b122 = 1) := by omega
    have hb_pair34 : (b1230 = 3 ∧ b1231 = 4) ∨ (b1230 = 4 ∧ b1231 = 3) := by omega
    have hbd1 : bdLineup1 0 = state112 ∧ bdLineup1 1 = state113 ∧ bdLineup1 2 = state122 ∧
        bdLineup1 3 = state123₀ ∧ bdLineup1 4 = state123₁ := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hbd2 : bdLineup2 0 = state112 ∧ bdLineup2 1 = state122 ∧ bdLineup2 2 = state113 ∧
        bdLineup2 3 = state123₀ ∧ bdLineup2 4 = state123₁ := ⟨rfl, rfl, rfl, rfl, rfl⟩
    rcases hb_pair12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hb_pair34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; ext i
      simp only [lineupVertex_apply, Fin.sum_univ_five, hbd1]
      rw [hb112, hb113, hb122, hb1230, hb1231]
    · left; ext i
      simp only [lineupVertex_apply, Fin.sum_univ_five, hbd1]
      rw [hb112, hb113, hb122, hb1230, hb1231]
      have hs : state123₁.1.1.occVec i = state123₀.1.1.occVec i := rfl
      rw [hs]
    · right; ext i
      simp only [lineupVertex_apply, Fin.sum_univ_five, hbd2]
      rw [hb112, hb122, hb113, hb1230, hb1231]
    · right; ext i
      simp only [lineupVertex_apply, Fin.sum_univ_five, hbd2]
      rw [hb112, hb122, hb113, hb1230, hb1231]
      have hs : state123₁.1.1.occVec i = state123₀.1.1.occVec i := rfl
      rw [hs]
  · rintro (rfl | rfl)
    · exact ⟨bdLineup1, isValidLineup_bdLineup1, rfl⟩
    · exact ⟨bdLineup2, isValidLineup_bdLineup2, rfl⟩

end NonVacuityBD

section HasseFigures

/-- Figure 3 (`N = 7, S = 3/2`, `d = 7`) Hasse diagram witness: spin-validity, multiplicity `1`,
and all directed Hasse cover edges and level-1 incomparability from `spectrum-generic_v3.pdf`. -/
theorem fig3_generic_hasse_witness :
    let c0 : OrbitalConfig 7 7 := ⟨![0, 0, 1, 1, 2, 3, 4], by decide, by decide⟩
    let c1a : OrbitalConfig 7 7 := ⟨![0, 0, 1, 2, 2, 3, 4], by decide, by decide⟩
    let c1b : OrbitalConfig 7 7 := ⟨![0, 0, 1, 1, 2, 3, 5], by decide, by decide⟩
    let c2a : OrbitalConfig 7 7 := ⟨![0, 1, 1, 2, 2, 3, 4], by decide, by decide⟩
    let c2b : OrbitalConfig 7 7 := ⟨![0, 0, 1, 2, 3, 3, 4], by decide, by decide⟩
    let c2c : OrbitalConfig 7 7 := ⟨![0, 0, 1, 2, 2, 3, 5], by decide, by decide⟩
    let c2d : OrbitalConfig 7 7 := ⟨![0, 0, 1, 1, 2, 4, 5], by decide, by decide⟩
    let c2e : OrbitalConfig 7 7 := ⟨![0, 0, 1, 1, 2, 3, 6], by decide, by decide⟩
    (c0 = highestWeightConfig 7 3 7 (by decide) (by decide) (by decide)) ∧
      (c0.IsSpinValid 3 ∧ c1a.IsSpinValid 3 ∧ c1b.IsSpinValid 3 ∧
        c2a.IsSpinValid 3 ∧ c2b.IsSpinValid 3 ∧ c2c.IsSpinValid 3 ∧
        c2d.IsSpinValid 3 ∧ c2e.IsSpinValid 3) ∧
      (spinMultiplicity 3 c0 = 1 ∧ spinMultiplicity 3 c1a = 1 ∧ spinMultiplicity 3 c1b = 1) ∧
      (c0 < c1a ∧ c0 < c1b ∧ c1a < c2a ∧ c1a < c2b ∧ c1a < c2c ∧
        c1b < c2c ∧ c1b < c2d ∧ c1b < c2e) ∧
      (¬ (c1a ≤ c1b) ∧ ¬ (c1b ≤ c1a)) := by
  intro c0 c1a c1b c2a c2b c2c c2d c2e
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩, ⟨?_, ?_, ?_⟩, ?_,
    ⟨fun h ↦ absurd ((orbitalConfig_le_def.mp h) 3) (by decide),
     fun h ↦ absurd ((orbitalConfig_le_def.mp h) 6) (by decide)⟩⟩
  · apply OrbitalConfig.occ_injective
    ext i
    rw [highestWeightConfig_occ]
    fin_cases i <;> decide
  · rw [spinMultiplicity_eq_choose_sub (by decide)]; decide
  · rw [spinMultiplicity_eq_choose_sub (by decide)]; decide
  · rw [spinMultiplicity_eq_choose_sub (by decide)]; decide
  · refine ⟨orbitalConfig_lt_iff.mpr ⟨by decide, ⟨3, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨6, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨4, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨6, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨3, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨5, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨6, by decide⟩⟩⟩

/-- Figure 4 (`N = 6, S = 0`, `d = 6`) Hasse diagram witness: unique ground/first-excited chain,
all level-2 and level-3 spin-valid singlet configurations, and every directed Hasse edge from
`singlet-spectrum-v2.pdf`. -/
theorem fig4_singlet_hasse_witness :
    let c0 : OrbitalConfig 6 6 := ⟨![0, 0, 1, 1, 2, 2], by decide, by decide⟩
    let c1 : OrbitalConfig 6 6 := ⟨![0, 0, 1, 1, 2, 3], by decide, by decide⟩
    let c2a : OrbitalConfig 6 6 := ⟨![0, 0, 1, 1, 2, 4], by decide, by decide⟩
    let c2b : OrbitalConfig 6 6 := ⟨![0, 0, 1, 1, 3, 3], by decide, by decide⟩
    let c2c : OrbitalConfig 6 6 := ⟨![0, 0, 1, 2, 2, 3], by decide, by decide⟩
    let c3a : OrbitalConfig 6 6 := ⟨![0, 0, 1, 1, 2, 5], by decide, by decide⟩
    let c3b : OrbitalConfig 6 6 := ⟨![0, 0, 1, 1, 3, 4], by decide, by decide⟩
    let c3c : OrbitalConfig 6 6 := ⟨![0, 0, 1, 2, 3, 3], by decide, by decide⟩
    let c3d : OrbitalConfig 6 6 := ⟨![0, 0, 1, 2, 2, 4], by decide, by decide⟩
    let c3e : OrbitalConfig 6 6 := ⟨![0, 1, 1, 2, 2, 3], by decide, by decide⟩
    (c0 = highestWeightConfig 6 0 6 (by decide) (by decide) (by decide)) ∧
      (c0.IsSpinValid 0 ∧ c1.IsSpinValid 0 ∧ c2a.IsSpinValid 0 ∧ c2b.IsSpinValid 0 ∧
        c2c.IsSpinValid 0 ∧ c3a.IsSpinValid 0 ∧ c3b.IsSpinValid 0 ∧ c3c.IsSpinValid 0 ∧
        c3d.IsSpinValid 0 ∧ c3e.IsSpinValid 0) ∧
      (c0 < c1 ∧ c1 < c2a ∧ c1 < c2b ∧ c1 < c2c ∧
        c2a < c3a ∧ c2a < c3b ∧ c2a < c3d ∧
        c2b < c3b ∧ c2b < c3c ∧
        c2c < c3c ∧ c2c < c3d ∧ c2c < c3e) ∧
      (¬ (c2a ≤ c2b) ∧ ¬ (c2b ≤ c2a) ∧ ¬ (c2b ≤ c2c) ∧ ¬ (c2c ≤ c2b)) := by
  intro c0 c1 c2a c2b c2c c3a c3b c3c c3d c3e
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩, ?_,
    ⟨fun h ↦ absurd ((orbitalConfig_le_def.mp h) 5) (by decide),
     fun h ↦ absurd ((orbitalConfig_le_def.mp h) 4) (by decide),
     fun h ↦ absurd ((orbitalConfig_le_def.mp h) 4) (by decide),
     fun h ↦ absurd ((orbitalConfig_le_def.mp h) 3) (by decide)⟩⟩
  · apply OrbitalConfig.occ_injective
    ext i
    rw [highestWeightConfig_occ]
    fin_cases i <;> decide
  · refine ⟨orbitalConfig_lt_iff.mpr ⟨by decide, ⟨5, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨5, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨4, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨3, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨5, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨4, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨3, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨5, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨3, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨4, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨5, by decide⟩⟩,
      orbitalConfig_lt_iff.mpr ⟨by decide, ⟨1, by decide⟩⟩⟩

end HasseFigures

end Papers.arxiv_2412_01805
