module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angus Gaudry, Vicky Mak-Hau, "A Rapid
   Algorithm for Beam Illumination Patterns and Hopping Time Plan", arXiv:2408.09068,
   https://arxiv.org/abs/2408.09068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09068.LPRelaxation
public import Papers.arxiv_2408_09068.SymmetryMerging
public import Papers.arxiv_2408_09068.Instance1
public import Papers.arxiv_2408_09068.Instance2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Main Integration Theorems for Beam Hopping Time Plans

Top-level integration theorems and intended-domain non-vacuity checks under standard Lean axioms
for the satellite beam-hopping optimization models and greedy power-of-two heuristic of Gaudry and
Mak-Hau (`arXiv:2408.09068v1`, `ijcai22.tex`), unifying
`Papers.arxiv_2408_09068.Defs`, `Papers.arxiv_2408_09068.Form3Defs`,
`Papers.arxiv_2408_09068.FormulationBridges`, `Papers.arxiv_2408_09068.LPRelaxation`,
`Papers.arxiv_2408_09068.SymmetryMerging`, `Papers.arxiv_2408_09068.DP2`,
`Papers.arxiv_2408_09068.DP2Splitting`, `Papers.arxiv_2408_09068.Instance1`, and
`Papers.arxiv_2408_09068.Instance2`.

## Main declarations

- **Propositions 1 and 2 witnesses on `INS1` and `INS2`**:
  `Papers.arxiv_2408_09068.ins1_prop1_of_card_ge_two`,
  `Papers.arxiv_2408_09068.ins1_joint_prop1_witness`,
  `Papers.arxiv_2408_09068.ins1_prop2_of_card_ge_two`,
  `Papers.arxiv_2408_09068.ins1_joint_prop2_witness`,
  `Papers.arxiv_2408_09068.ins2_prop1_and_prop2_of_card_ge_two`,
  `Papers.arxiv_2408_09068.ins2_joint_prop1_and_prop2_witness`.
- **Symmetry-eliminated and merged Setting-3 schedules on `INS1` and `INS2`**:
  `Papers.arxiv_2408_09068.ins1_dp2_setting3_monotone_dwell`,
  `Papers.arxiv_2408_09068.ins2_dp2_setting3_monotone_dwell`,
  `Papers.arxiv_2408_09068.ins1_dp2_setting3_merged_fourteen`.
- **Formulations 1–3 bridges on concrete benchmark solutions**:
  `Papers.arxiv_2408_09068.ins1_five_pattern_form2_to_form1`,
  `Papers.arxiv_2408_09068.ins2_six_pattern_form2_to_form1`,
  `Papers.arxiv_2408_09068.ins1_eight_pattern_setting3_form1`,
  `Papers.arxiv_2408_09068.ins1_dp2_setting3_form1`,
  `Papers.arxiv_2408_09068.ins2_dp2_setting3_form1`.
- **End-to-end DP2 pipeline for 3-colorable interference graphs**:
  `Papers.arxiv_2408_09068.dp2_form3_monotoneDwell_of_three_colorable`,
  `Papers.arxiv_2408_09068.dp2_isForm1Feasible_of_three_colorable`,
  `Papers.arxiv_2408_09068.dp2_full_pipeline_of_three_colorable`,
  `Papers.arxiv_2408_09068.dp2_lp_sandwich_of_three_colorable`.

## Source correspondence

Anchored to `ijcai22.tex` (Sections 3–5 and Appendix A):

- Proposition 1 (`\label{Model2}`, lines 379–408) on `INS1` and `INS2` (lines 673–726):
  `ins1_prop1_of_card_ge_two`, `ins1_joint_prop1_witness`,
  `ins2_prop1_and_prop2_of_card_ge_two`, `ins2_joint_prop1_and_prop2_witness`.
- Proposition 2 (`\label{Model3}`, lines 468–495) on `INS1` and `INS2` (lines 673–726):
  `ins1_prop2_of_card_ge_two`, `ins1_joint_prop2_witness`,
  `ins2_prop1_and_prop2_of_card_ge_two`, `ins2_joint_prop1_and_prop2_witness`.
- Method 2 post-optimization scaling (`\label{Model1}`, lines 365–378) and
  Formulation 2-to-3 embedding on Table 1 optimal and DP2 schedules (`\label{T:mathmodels}`,
  lines 571, 577, 579): `ins1_five_pattern_form2_to_form1`, `ins2_six_pattern_form2_to_form1`,
  `ins1_eight_pattern_setting3_form1`, `ins1_dp2_setting3_form1`, `ins2_dp2_setting3_form1`,
  `dp2_isForm1Feasible_of_three_colorable`.
- Symmetry elimination (`\label{M2:symmetryElimination}`, lines 501–505), duplicate-pattern
  merging (lines 498, 545), and Setting 3 DP2 schedules (`\label{Sec:DP2}`,
  lines 508–586): `ins1_dp2_setting3_monotone_dwell`, `ins2_dp2_setting3_monotone_dwell`,
  `ins1_dp2_setting3_merged_fourteen`, `dp2_form3_monotoneDwell_of_three_colorable`,
  `dp2_full_pipeline_of_three_colorable`, `dp2_lp_sandwich_of_three_colorable`.

## Formalization Notes

See `Papers.arxiv_2408_09068.Errata` and `README.md#formalization-notes` for the statement
discrepancies in `ijcai22.tex` (Proposition 1's weight set,
Formulation 3's natural-integrality remark, the unstated 3-colorability hypothesis and `j = 1..K`
range in Section 4, and numerical discrepancies on `INS1` and `INS2`).
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Intended-domain LP relaxation witnesses -/

section LPJointWitnesses

private lemma ins1Demands_le_56 (b : Fin 10) : (ins1Demands b : ℝ) ≤ (56 : ℝ) := by
  have hle : ins1Demands b ≤ dp2MaxDemand ins1Demands := le_dp2MaxDemand ins1Demands b
  rw [ins1_dp2MaxDemand] at hle
  exact_mod_cast hle

private lemma ins1Demands_exists_eq_56 : ∃ b : Fin 10, (ins1Demands b : ℝ) = (56 : ℝ) := by
  refine ⟨1, ?_⟩
  rw [ins1Demands_apply]
  norm_num

private lemma ins2Demands_le_156 (b : Fin 15) : (ins2Demands b : ℝ) ≤ (156 : ℝ) := by
  have hle : ins2Demands b ≤ dp2MaxDemand ins2Demands := le_dp2MaxDemand ins2Demands b
  rw [ins2_dp2MaxDemand] at hle
  exact_mod_cast hle

private lemma ins2Demands_exists_eq_156 : ∃ b : Fin 15, (ins2Demands b : ℝ) = (156 : ℝ) := by
  refine ⟨5, ?_⟩
  rw [ins2Demands_apply]
  norm_num

/-- For any finite pattern index set `P` with `2 ≤ Fintype.card P`, the 10-beam benchmark instance
`ins1Graph` and `ins1Demands` over `sharpWeightSet 56` achieves minimum LP objective value `1` in
`form2LPValues`, realizing both `IsLeast ... 1` and `sInf ... = 1`. -/
theorem ins1_prop1_of_card_ge_two {P : Type*} [Fintype P] (hP : 2 ≤ Fintype.card P) :
    IsLeast (form2LPValues P ins1Graph (sharpWeightSet 56) (fun b ↦ (ins1Demands b : ℝ))) 1 ∧
      sInf (form2LPValues P ins1Graph (sharpWeightSet 56) (fun b ↦ (ins1Demands b : ℝ))) = 1 :=
  ⟨form2_lp_opt_isLeast_one_sharpWeightSet ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56
      hP (fun b ↦ Nat.cast_nonneg _) (by decide) ins1Demands_le_56 ins1Demands_exists_eq_56,
    form2_lp_opt_sInf_eq_one_sharpWeightSet ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56
      hP (fun b ↦ Nat.cast_nonneg _) (by decide) ins1Demands_le_56 ins1Demands_exists_eq_56⟩

/-- Joint intended-domain non-vacuity witness on `P = Fin 10` confirming that `1` is the least
objective value and infimum of `form2LPValues` for `ins1Graph` and `ins1Demands` over
`sharpWeightSet 56`. -/
theorem ins1_joint_prop1_witness :
    IsLeast (form2LPValues (Fin 10) ins1Graph (sharpWeightSet 56)
      (fun b ↦ (ins1Demands b : ℝ))) 1 ∧
    sInf (form2LPValues (Fin 10) ins1Graph (sharpWeightSet 56)
      (fun b ↦ (ins1Demands b : ℝ))) = 1 :=
  ins1_prop1_of_card_ge_two (P := Fin 10) (by decide)

/-- For any finite pattern index set `P` with `2 ≤ Fintype.card P`, the 10-beam benchmark instance
`ins1Graph` and `ins1Demands` with Big-M bound `56` achieves minimum LP objective value `1` in
`form3LPValues`, realizing both `IsLeast ... 1` and `sInf ... = 1`. -/
theorem ins1_prop2_of_card_ge_two {P : Type*} [Fintype P] (hP : 2 ≤ Fintype.card P) :
    IsLeast (form3LPValues P ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56) 1 ∧
      sInf (form3LPValues P ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56) = 1 := by
  have hpos : ∃ b : Fin 10, (0 : ℝ) < (ins1Demands b : ℝ) := by
    obtain ⟨b, hb⟩ := ins1Demands_exists_eq_56
    exact ⟨b, by rw [hb]; exact Nat.cast_pos.mpr (by decide)⟩
  exact ⟨form3_lp_opt_isLeast_one ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56
      hP (fun b ↦ Nat.cast_nonneg _) hpos ins1Demands_le_56,
    form3_lp_opt_sInf_eq_one ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56
      hP (fun b ↦ Nat.cast_nonneg _) hpos ins1Demands_le_56⟩

/-- Joint intended-domain non-vacuity witness on `P = Fin 10` confirming that `1` is the least
objective value and infimum of `form3LPValues` for `ins1Graph` and `ins1Demands` with Big-M bound
`56`. -/
theorem ins1_joint_prop2_witness :
    IsLeast (form3LPValues (Fin 10) ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56) 1 ∧
      sInf (form3LPValues (Fin 10) ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56) = 1 :=
  ins1_prop2_of_card_ge_two (P := Fin 10) (by decide)

/-- For any finite pattern index set `P` with `2 ≤ Fintype.card P`, the 15-beam benchmark instance
`ins2Graph` and `ins2Demands` (maximum demand `156`) realizes minimum LP objective value `1` and
infimum `1` in both `form2LPValues` and `form3LPValues`. -/
theorem ins2_prop1_and_prop2_of_card_ge_two {P : Type*} [Fintype P] (hP : 2 ≤ Fintype.card P) :
    IsLeast (form2LPValues P ins2Graph (sharpWeightSet 156) (fun b ↦ (ins2Demands b : ℝ))) 1 ∧
    sInf (form2LPValues P ins2Graph (sharpWeightSet 156) (fun b ↦ (ins2Demands b : ℝ))) = 1 ∧
    IsLeast (form3LPValues P ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156) 1 ∧
    sInf (form3LPValues P ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156) = 1 := by
  have hpos : ∃ b : Fin 15, (0 : ℝ) < (ins2Demands b : ℝ) := by
    obtain ⟨b, hb⟩ := ins2Demands_exists_eq_156
    exact ⟨b, by rw [hb]; exact Nat.cast_pos.mpr (by decide)⟩
  exact ⟨form2_lp_opt_isLeast_one_sharpWeightSet ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156
      hP (fun b ↦ Nat.cast_nonneg _) (by decide) ins2Demands_le_156 ins2Demands_exists_eq_156,
    form2_lp_opt_sInf_eq_one_sharpWeightSet ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156
      hP (fun b ↦ Nat.cast_nonneg _) (by decide) ins2Demands_le_156 ins2Demands_exists_eq_156,
    form3_lp_opt_isLeast_one ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156
      hP (fun b ↦ Nat.cast_nonneg _) hpos ins2Demands_le_156,
    form3_lp_opt_sInf_eq_one ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156
      hP (fun b ↦ Nat.cast_nonneg _) hpos ins2Demands_le_156⟩

/-- Joint intended-domain non-vacuity witness on `P = Fin 15` confirming minimum LP objective
value `1` and infimum `1` in both `form2LPValues` and `form3LPValues` for `ins2Graph` and
`ins2Demands`. -/
theorem ins2_joint_prop1_and_prop2_witness :
    IsLeast (form2LPValues (Fin 15) ins2Graph (sharpWeightSet 156)
      (fun b ↦ (ins2Demands b : ℝ))) 1 ∧
    sInf (form2LPValues (Fin 15) ins2Graph (sharpWeightSet 156)
      (fun b ↦ (ins2Demands b : ℝ))) = 1 ∧
    IsLeast (form3LPValues (Fin 15) ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156) 1 ∧
    sInf (form3LPValues (Fin 15) ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156) = 1 :=
  ins2_prop1_and_prop2_of_card_ge_two (P := Fin 15) (by decide)

end LPJointWitnesses

/-! ### 2. Symmetry-eliminated, merged, and load-scaled schedules on benchmark instances -/

section InstanceIntegrations

/-- Concrete `15`-pattern interference-free cardinality-bounded (`Nmax = 3`) flexible-length
super-frame MILP feasible schedule (`IsForm3Feasible`) on `ins1Graph` and `ins1Demands` satisfying
monotone dwell-time ordering (`IsMonotoneDwell`). -/
theorem ins1_dp2_setting3_monotone_dwell :
    ∃ (z : Fin 15 → ℝ) (y : Fin 15 → Fin 10 → ℝ) (T : Fin 15 → ℝ) (x : Fin 15 → Fin 10 → ℝ),
      IsForm3Feasible ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56 3 z y T x ∧
      flexSFObj z = 15 ∧
      IsMonotoneDwell T := by
  obtain ⟨z, y, T, x, hfeas, hobj⟩ := ins1_dp2_setting3_feasible
  obtain ⟨σ, hfeas', hobj', hmono⟩ := hfeas.exists_perm_isMonotoneDwell
  exact ⟨z ∘ σ, y ∘ σ, T ∘ σ, x ∘ σ, hfeas', hobj'.trans hobj, hmono⟩

/-- Concrete `25`-pattern interference-free cardinality-bounded (`Nmax = 4`) flexible-length
super-frame MILP feasible schedule (`IsForm3Feasible`) on `ins2Graph` and `ins2Demands` satisfying
monotone dwell-time ordering (`IsMonotoneDwell`). -/
theorem ins2_dp2_setting3_monotone_dwell :
    ∃ (z : Fin 25 → ℝ) (y : Fin 25 → Fin 15 → ℝ) (T : Fin 25 → ℝ) (x : Fin 25 → Fin 15 → ℝ),
      IsForm3Feasible ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156 4 z y T x ∧
      flexSFObj z = 25 ∧
      IsMonotoneDwell T := by
  obtain ⟨z, y, T, x, hfeas, hobj⟩ := ins2_dp2_setting3_feasible
  obtain ⟨σ, hfeas', hobj', hmono⟩ := hfeas.exists_perm_isMonotoneDwell
  exact ⟨z ∘ σ, y ∘ σ, T ∘ σ, x ∘ σ, hfeas', hobj'.trans hobj, hmono⟩

private lemma cardSplit_singleton_eq {B : Type*} (b₀ : B) {Nmax : ℕ} (hNmax : 0 < Nmax)
    (r : Fin ((({b₀} : Finset B).card + Nmax - 1) / Nmax)) :
    cardSplit ({b₀} : Finset B) Nmax r = {b₀} := by
  classical
  have h1 : ({b₀} : Finset B).card + Nmax - 1 = Nmax := by rw [Finset.card_singleton]; omega
  have hcard : (({b₀} : Finset B).card + Nmax - 1) / Nmax = 1 := by rw [h1, Nat.div_self hNmax]
  have hb_union : b₀ ∈ Finset.univ.biUnion (cardSplit ({b₀} : Finset B) Nmax) := by
    rw [biUnion_cardSplit ({b₀} : Finset B) hNmax]; exact Finset.mem_singleton_self b₀
  obtain ⟨r', _, hbr'⟩ := Finset.mem_biUnion.mp hb_union
  have hr' : r'.1 < 1 := lt_of_lt_of_eq r'.isLt hcard
  have hr : r.1 < 1 := lt_of_lt_of_eq r.isLt hcard
  have hr_eq : r' = r := Fin.ext (by omega)
  rw [hr_eq] at hbr'
  exact Finset.Subset.antisymm (cardSplit_subset ({b₀} : Finset B) r)
    (Finset.singleton_subset_iff.mpr hbr')

private lemma cardSplit_eq_singleton_of_eq {B : Type*} {S : Finset B} {b₀ : B} {Nmax : ℕ}
    (hS : S = {b₀}) (hNmax : 0 < Nmax) (r : Fin ((S.card + Nmax - 1) / Nmax)) :
    cardSplit S Nmax r = {b₀} := by
  subst hS; exact cardSplit_singleton_eq b₀ hNmax r

private def ins1DP2LayerColor (p : Fin 15) : ℕ × Fin 3 :=
  match p.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (1, 0) | 3 => (1, 1) | 4 => (1, 2)
  | 5 => (2, 0) | 6 => (2, 1) | 7 => (2, 2) | 8 => (3, 0) | 9 => (3, 1)
  | 10 => (3, 2) | 11 => (4, 0) | 12 => (4, 1) | 13 => (4, 2) | _ => (5, 1)

private def ins1DP2Weights (p : Fin 15) : ℕ := 2 ^ (ins1DP2LayerColor p).1

private def ins1DP2Mask (p : Fin 15) (b : Fin 10) : Bool :=
  (ins1Demands b).testBit (ins1DP2LayerColor p).1 &&
    decide (ins1Coloring b = (ins1DP2LayerColor p).2)

/-- Under `ins1Coloring` and simultaneous-beam limit `Nmax = 3` on `ins1Demands`, binary layers
`2` (dwell weight `4`) and `4` (dwell weight `16`) at color `0` both illuminate the singleton beam
`{0}`; merging these duplicate active patterns in the `15`-pattern power-of-two schedule via
`IsForm3Feasible.mergePatterns` yields a feasible `Fin 15` schedule on `ins1Graph` with
active-pattern objective `flexSFObj z = 14` and monotone dwell times. -/
theorem ins1_dp2_setting3_merged_fourteen :
    colorSplit ins1Coloring (dp2LayerSet ins1Demands 2) 0 = {0} ∧
    colorSplit ins1Coloring (dp2LayerSet ins1Demands 4) 0 = {0} ∧
    (∀ r, cardSplit (colorSplit ins1Coloring (dp2LayerSet ins1Demands 2) 0) 3 r = {0}) ∧
    (∀ r, cardSplit (colorSplit ins1Coloring (dp2LayerSet ins1Demands 4) 0) 3 r = {0}) ∧
    ∃ (z : Fin 15 → ℝ) (y : Fin 15 → Fin 10 → ℝ) (T : Fin 15 → ℝ) (x : Fin 15 → Fin 10 → ℝ),
      IsForm3Feasible ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56 3 z y T x ∧
      flexSFObj z = 14 ∧
      IsMonotoneDwell T := by
  have hmem2 : 2 ∈ dp2ActiveBits ins1Demands := by rw [ins1_dp2ActiveBits]; decide
  have hmem4 : 4 ∈ dp2ActiveBits ins1Demands := by rw [ins1_dp2ActiveBits]; decide
  have hcs2 : colorSplit ins1Coloring (dp2LayerSet ins1Demands 2) 0 = {0} := by
    rw [colorSplit_dp2LayerSet_eq_filter ins1Demands ins1Coloring ⟨2, hmem2⟩ 0]
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ins1Demands_apply, ins1Coloring_apply]
    revert b; decide
  have hcs4 : colorSplit ins1Coloring (dp2LayerSet ins1Demands 4) 0 = {0} := by
    rw [colorSplit_dp2LayerSet_eq_filter ins1Demands ins1Coloring ⟨4, hmem4⟩ 0]
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ins1Demands_apply, ins1Coloring_apply]
    revert b; decide
  refine ⟨hcs2, hcs4,
    fun r ↦ cardSplit_eq_singleton_of_eq hcs2 (by decide) r,
    fun r ↦ cardSplit_eq_singleton_of_eq hcs4 (by decide) r, ?_⟩
  have hw_le : ∀ p : Fin 15, ins1DP2Weights p ≤ 56 := by
    dsimp only [ins1DP2Weights, ins1DP2LayerColor]; decide
  have hsum : ∀ b : Fin 10,
      ∑ p : Fin 15, (if ins1DP2Mask p b then ins1DP2Weights p else 0) = ins1Demands b := by
    simp only [ins1DP2Mask, ins1DP2Weights, ins1DP2LayerColor, ins1Demands_apply,
      ins1Coloring_apply]
    decide
  have hadj : ∀ (p : Fin 15) (b b' : Fin 10),
      ins1Graph.Adj b b' → ¬ (ins1DP2Mask p b = true ∧ ins1DP2Mask p b' = true) := by
    simp only [ins1Graph_adj, ins1AdjBool_def, ins1DP2Mask, ins1DP2LayerColor, ins1Demands_apply,
      ins1Coloring_apply]
    decide
  have hcard : ∀ p : Fin 15,
      (Finset.univ.filter (fun b : Fin 10 ↦ ins1DP2Mask p b = true)).card ≤ 3 := by
    simp only [ins1DP2Mask, ins1DP2LayerColor, ins1Demands_apply, ins1Coloring_apply]
    decide
  obtain ⟨hfeas15, hobj15⟩ := isForm3Feasible_explicit_of_patterns
    ins1Graph ins1Demands 56 3 ins1DP2Weights ins1DP2Mask hw_le hsum hadj hcard
  have hmask5 : ∀ b : Fin 10, ins1DP2Mask 5 b = true ↔ b ∈ ({0} : Finset (Fin 10)) := fun b ↦ by
    rw [← hcs2, colorSplit_dp2LayerSet_eq_filter ins1Demands ins1Coloring ⟨2, hmem2⟩ 0,
      Finset.mem_filter]
    dsimp only [ins1DP2Mask, ins1DP2LayerColor]; simp
  have hmask11 : ∀ b : Fin 10, ins1DP2Mask 11 b = true ↔ b ∈ ({0} : Finset (Fin 10)) := fun b ↦ by
    rw [← hcs4, colorSplit_dp2LayerSet_eq_filter ins1Demands ins1Coloring ⟨4, hmem4⟩ 0,
      Finset.mem_filter]
    dsimp only [ins1DP2Mask, ins1DP2LayerColor]; simp
  have hy_eq : ∀ b : Fin 10,
      (if ins1DP2Mask 5 b = true then (1 : ℝ) else 0) =
        (if ins1DP2Mask 11 b = true then (1 : ℝ) else 0) := fun b ↦ by
    have hiff : ins1DP2Mask 5 b = true ↔ ins1DP2Mask 11 b = true :=
      (hmask5 b).trans (hmask11 b).symm
    by_cases hb : ins1DP2Mask 5 b = true
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hb hnot,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (hiff.mp hb) hnot]
    · rw [ite_eq_right_iff.mpr fun h5 ↦ absurd h5 hb,
        ite_eq_right_iff.mpr fun h11 ↦ absurd (hiff.mpr h11) hb]
  obtain ⟨z₁, y₁, T₁, x₁, hfeas14, hobj14⟩ :=
    hfeas15.mergePatterns (p₁ := 5) (p₂ := 11) (by decide) rfl rfl hy_eq ins1Demands_le_56
  obtain ⟨σ, hfeas14', hobj14', hmono⟩ := hfeas14.exists_perm_isMonotoneDwell
  refine ⟨z₁ ∘ σ, y₁ ∘ σ, T₁ ∘ σ, x₁ ∘ σ, hfeas14', ?_, hmono⟩
  rw [hobj14', hobj14, hobj15]
  norm_num

/-- The unconstrained `5`-pattern linearized fixed-length super-frame schedule on `ins1Demands`
(`G = ⊥`) satisfies the power-normalized nonlinear demand equations under load-scaled weight
rescaling and lifts to an unbounded-cardinality flexible-length super-frame MILP solution with
objective `5`. -/
theorem ins1_five_pattern_form2_to_form1 :
    ∃ (z : Fin 5 → ℕ → ℝ) (y : Fin 5 → ℕ → Fin 10 → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph (Fin 10)) (sharpWeightSet 56)
        (fun b ↦ (ins1Demands b : ℝ)) z y ∧
      fixedSFObj (sharpWeightSet 56) z = 5 ∧
      (∀ b : Fin 10, ∑ p : Fin 5,
        (∑ h' ∈ sharpWeightSet 56,
          (h' : ℝ) * patternLoad (sharpWeightSet 56) y p * y p h' b) /
          (∑ b'' : Fin 10, ∑ h' ∈ sharpWeightSet 56, y p h' b'') =
        (ins1Demands b : ℝ)) ∧
      ∃ (z' : Fin 5 → ℝ) (y' : Fin 5 → Fin 10 → ℝ) (T' : Fin 5 → ℝ) (x' : Fin 5 → Fin 10 → ℝ),
        IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 10))
          (fun b ↦ (ins1Demands b : ℝ)) 56 z' y' T' x' ∧
        flexSFObj z' = 5 := by
  obtain ⟨z, y, hfeas, hobj⟩ := ins1_five_pattern_form2
  have hM : ∀ h' ∈ sharpWeightSet 56, (h' : ℝ) ≤ (56 : ℝ) := fun h' hh' ↦ by
    exact_mod_cast ((mem_sharpWeightSet_iff 56 h').mp hh').2
  obtain ⟨z', y', T', x', hfeas3, hobj3⟩ :=
    hfeas.to_isForm3UnboundedCardFeasible (M := (56 : ℝ)) (Nat.cast_nonneg 56) hM
  refine ⟨z, y, hfeas, hobj, form2_method2_satisfies_form1_demand hfeas,
    z', y', T', x', hfeas3, hobj3.trans hobj⟩

/-- The unconstrained `6`-pattern linearized fixed-length super-frame schedule on `ins2Demands`
(`G = ⊥`) satisfies the power-normalized nonlinear demand equations under load-scaled weight
rescaling and lifts to an unbounded-cardinality flexible-length super-frame MILP solution with
objective `6`. -/
theorem ins2_six_pattern_form2_to_form1 :
    ∃ (z : Fin 6 → ℕ → ℝ) (y : Fin 6 → ℕ → Fin 15 → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph (Fin 15)) (sharpWeightSet 156)
        (fun b ↦ (ins2Demands b : ℝ)) z y ∧
      fixedSFObj (sharpWeightSet 156) z = 6 ∧
      (∀ b : Fin 15, ∑ p : Fin 6,
        (∑ h' ∈ sharpWeightSet 156,
          (h' : ℝ) * patternLoad (sharpWeightSet 156) y p * y p h' b) /
          (∑ b'' : Fin 15, ∑ h' ∈ sharpWeightSet 156, y p h' b'') =
        (ins2Demands b : ℝ)) ∧
      ∃ (z' : Fin 6 → ℝ) (y' : Fin 6 → Fin 15 → ℝ) (T' : Fin 6 → ℝ) (x' : Fin 6 → Fin 15 → ℝ),
        IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 15))
          (fun b ↦ (ins2Demands b : ℝ)) 156 z' y' T' x' ∧
        flexSFObj z' = 6 := by
  obtain ⟨z, y, hfeas, hobj⟩ := ins2_six_pattern_form2
  have hM : ∀ h' ∈ sharpWeightSet 156, (h' : ℝ) ≤ (156 : ℝ) := fun h' hh' ↦ by
    exact_mod_cast ((mem_sharpWeightSet_iff 156 h').mp hh').2
  obtain ⟨z', y', T', x', hfeas3, hobj3⟩ :=
    hfeas.to_isForm3UnboundedCardFeasible (M := (156 : ℝ)) (Nat.cast_nonneg 156) hM
  refine ⟨z, y, hfeas, hobj, form2_method2_satisfies_form1_demand hfeas,
    z', y', T', x', hfeas3, hobj3.trans hobj⟩

/-- Applying load-scaled weight rescaling (`IsForm2CardFeasible.to_isForm1Feasible`) to the
`8`-pattern interference-free cardinality-bounded schedule on `ins1Graph` and `ins1Demands`
(`Nmax = 3`) produces a feasible fixed-length super-frame nonlinear binary integer program schedule
(`IsForm1Feasible`) over `sharpWeightSet (3 * 56)` with
`fixedSFObj (sharpWeightSet (3 * 56)) z ≤ 8`. -/
theorem ins1_eight_pattern_setting3_form1 :
    ∃ (z : Fin 8 → ℕ → ℝ) (y : Fin 8 → ℕ → Fin 10 → ℝ),
      IsForm1Feasible ins1Graph (sharpWeightSet (3 * 56))
        (fun b ↦ (ins1Demands b : ℝ)) 3 z y ∧
      fixedSFObj (sharpWeightSet (3 * 56)) z ≤ 8 := by
  obtain ⟨z₂, y₂, hfeas2, hobj2⟩ := ins1_eight_pattern_setting3_form2
  obtain ⟨z₁, y₁, hfeas1, hle, _⟩ := hfeas2.to_isForm1Feasible (M := 56)
    (fun _ hh ↦ ((mem_sharpWeightSet_iff 56 _).mp hh).1)
    (fun _ hh ↦ ((mem_sharpWeightSet_iff 56 _).mp hh).2)
  exact ⟨z₁, y₁, hfeas1, hle.trans_eq hobj2⟩

/-- Concrete interference-free cardinality-bounded (`Nmax = 3`) fixed-length super-frame nonlinear
binary integer program schedule (`IsForm1Feasible`) on `ins1Graph` over `sharpWeightSet (3 * 56)`,
obtained via power-of-two decomposition and load-scaled weight rescaling on at most `15` active
patterns. -/
theorem ins1_dp2_setting3_form1 :
    ∃ (z : Fin 15 → ℕ → ℝ) (y : Fin 15 → ℕ → Fin 10 → ℝ),
      IsForm1Feasible ins1Graph (sharpWeightSet (3 * 56))
        (fun b ↦ (ins1Demands b : ℝ)) 3 z y ∧
      fixedSFObj (sharpWeightSet (3 * 56)) z ≤ 15 := by
  obtain ⟨z₂, y₂, hfeas2, hobj2⟩ := ins1_dp2_setting3_form2
  obtain ⟨z₁, y₁, hfeas1, hle, _⟩ := hfeas2.to_isForm1Feasible (M := 56)
    (fun _ hh ↦ ((mem_sharpWeightSet_iff 56 _).mp hh).1)
    (fun _ hh ↦ ((mem_sharpWeightSet_iff 56 _).mp hh).2)
  exact ⟨z₁, y₁, hfeas1, hle.trans_eq hobj2⟩

/-- Concrete interference-free cardinality-bounded (`Nmax = 4`) fixed-length super-frame nonlinear
binary integer program schedule (`IsForm1Feasible`) on `ins2Graph` over
`sharpWeightSet (4 * 156)`, obtained via power-of-two decomposition and load-scaled weight
rescaling on at most `25` active patterns. -/
theorem ins2_dp2_setting3_form1 :
    ∃ (z : Fin 25 → ℕ → ℝ) (y : Fin 25 → ℕ → Fin 15 → ℝ),
      IsForm1Feasible ins2Graph (sharpWeightSet (4 * 156))
        (fun b ↦ (ins2Demands b : ℝ)) 4 z y ∧
      fixedSFObj (sharpWeightSet (4 * 156)) z ≤ 25 := by
  classical
  let P := Σ (j : {j // j ∈ dp2ActiveBits ins2Demands}) (i : Fin 3),
    Fin (((colorSplit ins2Coloring (dp2LayerSet ins2Demands j.1) i).card + 4 - 1) / 4)
  let layerCount : ℕ → ℕ := fun j ↦
    ∑ i : Fin 3, (((Finset.univ.filter (fun b : Fin 15 ↦
      (ins2Demands b).testBit j = true ∧ ins2Coloring b = i)).card + 4 - 1) / 4)
  have hcard : Fintype.card P = 25 := by
    rw [card_dp2SplitPatterns_eq ins2Demands ins2Coloring ins2_dp2ActiveBits]
    change ∑ j : Fin 8, layerCount j.1 = 25
    have hlo : layerCount 0 + layerCount 1 + layerCount 2 + layerCount 3 = 14 := by
      simp only [layerCount, ins2Demands_apply, ins2Coloring_apply]; decide
    have hhi : layerCount 4 + layerCount 5 + layerCount 6 + layerCount 7 = 11 := by
      simp only [layerCount, ins2Demands_apply, ins2Coloring_apply]; decide
    rw [Fin.sum_univ_eight]
    change layerCount 0 + layerCount 1 + layerCount 2 + layerCount 3 +
      layerCount 4 + layerCount 5 + layerCount 6 + layerCount 7 = 25
    omega
  obtain ⟨z₂, y₂, hfeas2, hobj2, _⟩ :=
    dp2_isForm2CardFeasible_of_coloring ins2Demands ins2Coloring (Nmax := 4) (by decide)
  rw [ins2_dp2MaxDemand] at hfeas2 hobj2
  obtain ⟨z₁, y₁, hfeas1, hle, _⟩ := hfeas2.to_isForm1Feasible (M := 156)
    (fun _ hh ↦ ((mem_sharpWeightSet_iff 156 _).mp hh).1)
    (fun _ hh ↦ ((mem_sharpWeightSet_iff 156 _).mp hh).2)
  let e : P ≃ Fin 25 := (Fintype.equivFin P).trans (finCongr hcard)
  obtain ⟨hfeas1', heq⟩ := isForm1Feasible_of_equiv hfeas1 e
  refine ⟨_, _, hfeas1', ?_⟩
  rw [heq]
  refine hle.trans ?_
  rw [hobj2, hcard]
  norm_num

end InstanceIntegrations

/-! ### 3. End-to-end greedy power-of-two pipeline for 3-colorable interference graphs -/

section FullPipeline

/-- For any `3`-colorable interference graph `G` and simultaneous-beam limit `0 < Nmax`, greedy
power-of-two color-and-cardinality splitting followed by dwell-time sorting yields a
flexible-length super-frame MILP feasible schedule on `Fin m` satisfying `IsMonotoneDwell`, with
`m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax)`. -/
theorem dp2_form3_monotoneDwell_of_three_colorable {B : Type*} [Fintype B]
    {G : SimpleGraph B} {Nmax : ℕ} (D : B → ℕ) (hG : G.Colorable 3) (hNmax : 0 < Nmax) :
    ∃ (m : ℕ) (z : Fin m → ℝ) (y : Fin m → B → ℝ) (T : Fin m → ℝ) (x : Fin m → B → ℝ),
      IsForm3Feasible G (fun b ↦ (D b : ℝ)) (dp2MaxDemand D : ℝ) Nmax z y T x ∧
      flexSFObj z = (m : ℝ) ∧
      IsMonotoneDwell T ∧
      m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax) := by
  obtain ⟨m, z, y, T, x, hfeas, hobj, hm⟩ := dp2_isForm3Feasible_of_three_colorable D hG hNmax
  obtain ⟨σ, hfeas', hobj', hmono⟩ := hfeas.exists_perm_isMonotoneDwell
  exact ⟨m, z ∘ σ, y ∘ σ, T ∘ σ, x ∘ σ, hfeas', hobj'.trans hobj, hmono, hm⟩

/-- For any `3`-colorable interference graph `G` and simultaneous-beam limit `0 < Nmax`, greedy
power-of-two decomposition combined with load-scaled weight rescaling yields a full fixed-length
super-frame nonlinear binary integer program feasible schedule (`IsForm1Feasible`) over
`sharpWeightSet (Nmax * dp2MaxDemand D)` on `Fin m` with
`fixedSFObj ... z ≤ m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax)`. -/
theorem dp2_isForm1Feasible_of_three_colorable {B : Type*} [Fintype B]
    {G : SimpleGraph B} {Nmax : ℕ} (D : B → ℕ) (hG : G.Colorable 3) (hNmax : 0 < Nmax) :
    ∃ (m : ℕ) (z : Fin m → ℕ → ℝ) (y : Fin m → ℕ → B → ℝ),
      IsForm1Feasible G (sharpWeightSet (Nmax * dp2MaxDemand D))
        (fun b ↦ (D b : ℝ)) Nmax z y ∧
      fixedSFObj (sharpWeightSet (Nmax * dp2MaxDemand D)) z ≤ (m : ℝ) ∧
      m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax) := by
  obtain ⟨m, z₂, y₂, hfeas2, hobj2, hm⟩ := dp2_isForm2CardFeasible_of_three_colorable D hG hNmax
  obtain ⟨z₁, y₁, hfeas1, hle, _⟩ := hfeas2.to_isForm1Feasible (M := dp2MaxDemand D)
    (fun _ hh ↦ ((mem_sharpWeightSet_iff (dp2MaxDemand D) _).mp hh).1)
    (fun _ hh ↦ ((mem_sharpWeightSet_iff (dp2MaxDemand D) _).mp hh).2)
  exact ⟨m, z₁, y₁, hfeas1, hle.trans_eq hobj2, hm⟩

/-- End-to-end greedy power-of-two decomposition guarantee for any `3`-colorable interference
graph `G` and simultaneous-beam limit `0 < Nmax`: binary layer weights reconstruct every beam
demand `D b`, and a common pattern count
`m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax)` admits both a cardinality-constrained
linearized fixed-length schedule satisfying power-normalized nonlinear demand and a
cardinality-constrained flexible-length schedule ordered by `IsMonotoneDwell`, each with objective
`m`. -/
theorem dp2_full_pipeline_of_three_colorable {B : Type*} [Fintype B]
    {G : SimpleGraph B} {Nmax : ℕ} (D : B → ℕ) (hG : G.Colorable 3) (hNmax : 0 < Nmax) :
    (∀ b, ∑ j ∈ Finset.range (dp2NumBits D), dp2Weight j * dp2Pattern D j b = D b) ∧
    ∃ m : ℕ,
      m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax) ∧
      (∃ (z₂ : Fin m → ℕ → ℝ) (y₂ : Fin m → ℕ → B → ℝ),
        IsForm2CardFeasible G (sharpWeightSet (dp2MaxDemand D))
          (fun b ↦ (D b : ℝ)) Nmax z₂ y₂ ∧
        fixedSFObj (sharpWeightSet (dp2MaxDemand D)) z₂ = (m : ℝ) ∧
        ∀ b, ∑ p : Fin m,
          (∑ h' ∈ sharpWeightSet (dp2MaxDemand D),
            (h' : ℝ) * patternLoad (sharpWeightSet (dp2MaxDemand D)) y₂ p * y₂ p h' b) /
            (∑ b'' : B, ∑ h' ∈ sharpWeightSet (dp2MaxDemand D), y₂ p h' b'') = (D b : ℝ)) ∧
      (∃ (z₃ : Fin m → ℝ) (y₃ : Fin m → B → ℝ) (T₃ : Fin m → ℝ) (x₃ : Fin m → B → ℝ),
        IsForm3Feasible G (fun b ↦ (D b : ℝ)) (dp2MaxDemand D : ℝ) Nmax z₃ y₃ T₃ x₃ ∧
        flexSFObj z₃ = (m : ℝ) ∧
        IsMonotoneDwell T₃) := by
  refine ⟨fun b ↦ sum_dp2Weight_mul_dp2Pattern D b, ?_⟩
  obtain ⟨m, z₂, y₂, hfeas2, hobj2, hm⟩ := dp2_isForm2CardFeasible_of_three_colorable D hG hNmax
  have hM : ∀ h' ∈ sharpWeightSet (dp2MaxDemand D), (h' : ℝ) ≤ (dp2MaxDemand D : ℝ) :=
    fun h' hh' ↦ by exact_mod_cast ((mem_sharpWeightSet_iff (dp2MaxDemand D) h').mp hh').2
  obtain ⟨z₃', y₃', T₃', x₃', hfeas3', hobj3'⟩ :=
    hfeas2.to_isForm3Feasible (M := (dp2MaxDemand D : ℝ)) (Nat.cast_nonneg _) hM
  obtain ⟨σ, hfeas3, hobj3, hmono⟩ := hfeas3'.exists_perm_isMonotoneDwell
  exact ⟨m, hm,
    ⟨z₂, y₂, hfeas2, hobj2, form2_method2_satisfies_form1_demand hfeas2.isForm2Feasible⟩,
    ⟨z₃' ∘ σ, y₃' ∘ σ, T₃' ∘ σ, x₃' ∘ σ, hfeas3, (hobj3.trans hobj3').trans hobj2, hmono⟩⟩

/-- Whenever at least one beam has strictly positive demand (`∃ b, 0 < D b`), any `3`-colorable
interference graph `G` and simultaneous-beam limit `0 < Nmax` admit a greedy power-of-two pattern
count `m` sandwiched between the LP relaxation lower bound `1` and the color-and-cardinality
splitting upper bound `dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax)`. -/
theorem dp2_lp_sandwich_of_three_colorable {B : Type*} [Fintype B]
    {G : SimpleGraph B} {Nmax : ℕ} (D : B → ℕ) (hG : G.Colorable 3) (hNmax : 0 < Nmax)
    (hD_pos : ∃ b, 0 < D b) :
    ∃ m : ℕ,
      1 ≤ m ∧
      m ≤ dp2NumBits D * 3 * ((Fintype.card B + Nmax - 1) / Nmax) ∧
      (∃ (z₂ : Fin m → ℕ → ℝ) (y₂ : Fin m → ℕ → B → ℝ),
        IsForm2CardFeasible G (sharpWeightSet (dp2MaxDemand D))
          (fun b ↦ (D b : ℝ)) Nmax z₂ y₂ ∧
        fixedSFObj (sharpWeightSet (dp2MaxDemand D)) z₂ = (m : ℝ)) ∧
      (∃ (z₃ : Fin m → ℝ) (y₃ : Fin m → B → ℝ) (T₃ : Fin m → ℝ) (x₃ : Fin m → B → ℝ),
        IsForm3Feasible G (fun b ↦ (D b : ℝ)) (dp2MaxDemand D : ℝ) Nmax z₃ y₃ T₃ x₃ ∧
        flexSFObj z₃ = (m : ℝ) ∧
        IsMonotoneDwell T₃) := by
  obtain ⟨_, m, hm, ⟨z₂, y₂, hfeas2, hobj2, _⟩, ⟨z₃, y₃, T₃, x₃, hfeas3, hobj3, hmono⟩⟩ :=
    dp2_full_pipeline_of_three_colorable D hG hNmax
  obtain ⟨b₀, hb₀⟩ := hD_pos
  have h1 : (1 : ℝ) ≤ (m : ℝ) := by
    rw [← hobj3]
    exact form3_lp_ge_one ⟨b₀, Nat.cast_pos.mpr hb₀⟩ hfeas3.isForm3LPFeasible
  exact ⟨m, by exact_mod_cast h1, hm, ⟨z₂, y₂, hfeas2, hobj2⟩,
    ⟨z₃, y₃, T₃, x₃, hfeas3, hobj3, hmono⟩⟩

end FullPipeline

end Papers.arxiv_2408_09068
