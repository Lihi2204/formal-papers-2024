module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerold Jäger, Marcel Turkensteen,
   "Extending the definition of set tolerances", arXiv:2402.14542,
   https://arxiv.org/abs/2402.14542. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14542.BasicProperties
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Examples from Sections 3, 4.2, and 5

This module formalizes the four benchmark CMP instances in Section 3 of
Gerold Jäger and Marcel Turkensteen, *"Extending the definition of set tolerances"*
(`arXiv:2402.14542`), together with the exact tolerance evaluations used in
Section 4.2 and Theorem 1(b):

- **Example 1** (`examp0`, `main.tex:532-542`): 4-element CSP with unique optimal solution.
- **Example 2** (`examp1`, `main.tex:545-558`): 5-element CSP with two optimal solutions,
  used in Section 4.2 and Theorem 1(b)(A) (`u'(v) = u'(w) = 0`, `u'({v, w}) = 2`, while the
  quantifier-swapped eq. (2) variant yields `⊤`).
- **Example 3** (`examp2`, `main.tex:559-570`): 5-element CPP with two optimal solutions,
  used in Theorem 1(b)(B) (`u'(v) = u'(w) = 0`, `u'({v, w}) = 5`).
- **Example 4** (`examp3`, `main.tex:574-585`): 4-element CBP with two optimal solutions,
  used in Section 4.2 (`y ∉ LTE`, `l'(y) = 0`, while the extended old lower tolerance is `4`).

## Main definitions

- `Papers.arxiv_2402_14542.examp0`, `examp1`, `examp2`, `examp3`.

## Main results

- `Papers.arxiv_2402_14542.examp1_extSingleUpperTol_v`, `examp1_extSingleUpperTol_w`,
  `examp1_extRegSetUpperTol_vw`, `examp1_altRegSetUpperTol_vw`, `examp1_optVal_addSingle_eq`.
- `Papers.arxiv_2402_14542.examp2_extSingleUpperTol_v`, `examp2_extSingleUpperTol_w`,
  `examp2_extRegSetUpperTol_vw`.
- `Papers.arxiv_2402_14542.examp3_y_not_mem_lte`, `examp3_newSingleLowerTol_y`,
  `examp3_singleLowerTol_y`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2402_14542

/-! ### Example 1 (`examp0`, `main.tex:532-542`) -/

/-- Element cost function for Example 1 (`examp0`): `w=0 ↦ 3, x=1 ↦ 5, y=2 ↦ 4, z=3 ↦ 6`. -/
def examp0Cost : Fin 4 → ℝ
  | 0 => 3
  | 1 => 5
  | 2 => 4
  | 3 => 6

/-- **Example 1** (`examp0`, `main.tex:532-542`): CSP with `ℰ = {w, x, y, z}` (`Fin 4`),
costs `(3, 5, 4, 6)`, and feasible family `D = {{w, x}, {y, z}}`. -/
def examp0 : CMP (Fin 4) where
  feasible := {{0, 1}, {2, 3}}
  feasible_nonempty := ⟨{0, 1}, by simp⟩
  mem_nonempty := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> exact Finset.insert_nonempty _ _
  cost := examp0Cost
  objType := .sum
  cost_pos_of_product := by intro h; cases h

/-- Example 1 has objective type `sum`. -/
lemma examp0_objType : examp0.objType = .sum := by unfold examp0; rfl

/-- Objective value of `S₁ = {w, x}` in Example 1 is `8`. -/
theorem examp0_objVal_S1 : examp0.objVal {0, 1} = 8 := by
  rw [examp0.objVal_sum rfl]
  simp [examp0, examp0Cost]
  norm_num

/-- Objective value of `S₂ = {y, z}` in Example 1 is `10`. -/
theorem examp0_objVal_S2 : examp0.objVal {2, 3} = 10 := by
  rw [examp0.objVal_sum rfl]
  simp [examp0, examp0Cost]
  norm_num

/-- Optimal objective value of Example 1 is `8`. -/
theorem examp0_optVal : examp0.optVal = 8 := by
  refine le_antisymm ?_ ?_
  · exact examp0_objVal_S1 ▸ examp0.optVal_le (by simp [examp0])
  · rw [examp0.le_optVal_iff]
    intro S hS
    simp only [examp0, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · rw [examp0_objVal_S1]
    · rw [examp0_objVal_S2]; norm_num

/-- Exact optimal solutions of Example 1: only `S₁ = {w, x}` is optimal. -/
theorem examp0_isOptimal_iff {S : Finset (Fin 4)} :
    examp0.IsOptimal S ↔ S = {0, 1} := by
  rw [examp0.isOptimal_iff, examp0_optVal]
  constructor
  · rintro ⟨hS, hval⟩
    simp only [examp0, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · rfl
    · rw [examp0_objVal_S2] at hval; norm_num at hval
  · rintro rfl
    exact ⟨by simp [examp0], examp0_objVal_S1⟩

/-- In Example 1, `y = 2 ∉ UTE`. -/
theorem examp0_y_not_mem_ute : (2 : Fin 4) ∉ examp0.ute := by
  rw [examp0.mem_ute_iff]
  rintro ⟨S, hopt, hy⟩
  rw [examp0_isOptimal_iff] at hopt
  subst hopt
  simp at hy

/-! ### Example 2 (`examp1`, `main.tex:545-558`) -/

/-- Element cost function for Example 2 (`examp1`):
`v=0 ↦ 2, w=1 ↦ 3, x=2 ↦ 5, y=3 ↦ 4, z=4 ↦ 8`. -/
def examp1Cost : Fin 5 → ℝ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 4
  | 4 => 8

/-- **Example 2** (`examp1`, `main.tex:545-558`): CSP with `ℰ = {v, w, x, y, z}` (`Fin 5`),
costs `(2, 3, 5, 4, 8)`, and feasible family `D = {{v, x}, {w, y}, {z}}`. -/
def examp1 : CMP (Fin 5) where
  feasible := {{0, 2}, {1, 3}, {4}}
  feasible_nonempty := ⟨{0, 2}, by simp⟩
  mem_nonempty := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact Finset.insert_nonempty _ _
    · exact Finset.insert_nonempty _ _
    · exact Finset.singleton_nonempty _
  cost := examp1Cost
  objType := .sum
  cost_pos_of_product := by intro h; cases h

/-- Example 2 has objective type `sum`. -/
lemma examp1_objType : examp1.objType = .sum := by unfold examp1; rfl

/-- Objective value of `S₁ = {v, x}` in Example 2 is `7`. -/
theorem examp1_objVal_S1 : examp1.objVal {0, 2} = 7 := by
  rw [examp1.objVal_sum rfl]
  simp [examp1, examp1Cost]
  norm_num

/-- Objective value of `S₂ = {w, y}` in Example 2 is `7`. -/
theorem examp1_objVal_S2 : examp1.objVal {1, 3} = 7 := by
  rw [examp1.objVal_sum rfl]
  simp [examp1, examp1Cost]
  norm_num

/-- Objective value of `S₃ = {z}` in Example 2 is `8`. -/
theorem examp1_objVal_S3 : examp1.objVal {4} = 8 := by
  rw [examp1.objVal_sum rfl]
  simp [examp1, examp1Cost]

/-- Optimal objective value of Example 2 is `7`. -/
theorem examp1_optVal : examp1.optVal = 7 := by
  refine le_antisymm ?_ ?_
  · exact examp1_objVal_S1 ▸ examp1.optVal_le (by simp [examp1])
  · rw [examp1.le_optVal_iff]
    intro S hS
    simp only [examp1, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · rw [examp1_objVal_S1]
    · rw [examp1_objVal_S2]
    · rw [examp1_objVal_S3]; norm_num

/-- Exact optimal solutions of Example 2: `S₁ = {v, x}` and `S₂ = {w, y}`. -/
theorem examp1_isOptimal_iff {S : Finset (Fin 5)} :
    examp1.IsOptimal S ↔ S = {0, 2} ∨ S = {1, 3} := by
  rw [examp1.isOptimal_iff, examp1_optVal]
  constructor
  · rintro ⟨hS, hval⟩
    simp only [examp1, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [examp1_objVal_S3] at hval; norm_num at hval
  · rintro (rfl | rfl)
    · exact ⟨by simp [examp1], examp1_objVal_S1⟩
    · exact ⟨by simp [examp1], examp1_objVal_S2⟩

/-- In Example 2, `u'(v) = 0` (`main.tex:694, 834`). -/
theorem examp1_extSingleUpperTol_v : examp1.extSingleUpperTol 0 = 0 := by
  refine le_antisymm ?_ bot_le
  refine examp1.extSingleUpperTol_le (fun a ha hopt ↦ ?_)
  have h1 := (CMP.isOptimal_iff_forall_le _ |>.1
    (hopt {0, 2} (examp1_isOptimal_iff.2 (Or.inl rfl)))).2 {1, 3} (by simp [examp1])
  rw [examp1.addSingle_objVal_sum_of_mem rfl ha (by simp), examp1_objVal_S1,
    examp1.addSingle_objVal_of_not_mem ha (by simp), examp1_objVal_S2] at h1
  have ha0 : a = 0 := by linarith
  simp [ha0]

/-- In Example 2, `u'(w) = 0` (`main.tex:694, 834`). -/
theorem examp1_extSingleUpperTol_w : examp1.extSingleUpperTol 1 = 0 := by
  refine le_antisymm ?_ bot_le
  refine examp1.extSingleUpperTol_le (fun a ha hopt ↦ ?_)
  have h1 := (CMP.isOptimal_iff_forall_le _ |>.1
    (hopt {1, 3} (examp1_isOptimal_iff.2 (Or.inr rfl)))).2 {0, 2} (by simp [examp1])
  rw [examp1.addSingle_objVal_sum_of_mem rfl ha (by simp), examp1_objVal_S2,
    examp1.addSingle_objVal_of_not_mem ha (by simp), examp1_objVal_S1] at h1
  have ha0 : a = 0 := by linarith
  simp [ha0]

/-- In Example 2, `u'({v, w}) = 2` (`main.tex:835-837`). -/
theorem examp1_extRegSetUpperTol_vw :
    examp1.extRegSetUpperTol {0, 1} = 2 := by
  refine le_antisymm ?_ ?_
  · refine examp1.extRegSetUpperTol_le (fun v hv hopt ↦ ?_)
    have hv2 : v 2 = 0 := hv.eq_zero_of_not_mem (by decide)
    have hv3 : v 3 = 0 := hv.eq_zero_of_not_mem (by decide)
    have hv4 : v 4 = 0 := hv.eq_zero_of_not_mem (by decide)
    have hS1_S3 := (CMP.isOptimal_iff_forall_le _ |>.1
      (hopt {0, 2} (examp1_isOptimal_iff.2 (Or.inl rfl)))).2 {4} (by simp [examp1])
    have hS2_S3 := (CMP.isOptimal_iff_forall_le _ |>.1
      (hopt {1, 3} (examp1_isOptimal_iff.2 (Or.inr rfl)))).2 {4} (by simp [examp1])
    rw [examp1.addPerturb_objVal_sum rfl hv, examp1.addPerturb_objVal_sum rfl hv,
      examp1_objVal_S1, examp1_objVal_S3] at hS1_S3
    rw [examp1.addPerturb_objVal_sum rfl hv, examp1.addPerturb_objVal_sum rfl hv,
      examp1_objVal_S2, examp1_objVal_S3] at hS2_S3
    simp only [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 5) ≠ 3), Finset.sum_singleton,
      hv2, hv3, hv4, add_zero] at hS1_S3 hS2_S3
    have hsum : ∑ e ∈ ({0, 1} : Finset (Fin 5)), v e = v 0 + v 1 :=
      Finset.sum_pair (by decide)
    rw [hsum]
    have hle : v 0 + v 1 ≤ 2 := by linarith
    exact le_trans (ENNReal.ofReal_le_ofReal hle) (by norm_num)
  · let v : Fin 5 → ℝ := fun i ↦ if i = 0 ∨ i = 1 then 1 else 0
    have hv : IsUpperPerturb ({0, 1} : Finset (Fin 5)) v := by
      refine IsUpperPerturb.mk' (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, hi.1, hi.2]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp [v, hi]
    have hsum : ∑ e ∈ ({0, 1} : Finset (Fin 5)), v e = 2 := by
      rw [Finset.sum_pair (by decide)]
      norm_num [v]
    have hle := examp1.le_extRegSetUpperTol hv (fun S hS ↦ ?_)
    · rw [hsum] at hle
      simpa using hle
    · rw [CMP.isOptimal_iff_forall_le]
      refine ⟨by simp [hS.mem], fun T hT ↦ ?_⟩
      have hTP : T ∈ examp1.feasible := by simpa only [CMP.addPerturb_feasible] using hT
      rw [examp1_isOptimal_iff] at hS
      simp only [examp1, Finset.mem_insert, Finset.mem_singleton] at hTP
      rw [examp1.addPerturb_objVal_sum rfl hv, examp1.addPerturb_objVal_sum rfl hv]
      rcases hS with rfl | rfl <;> rcases hTP with rfl | rfl | rfl
      · exact le_rfl
      · rw [examp1_objVal_S1, examp1_objVal_S2]
        simp [v]
      · rw [examp1_objVal_S1, examp1_objVal_S3]
        simp [v]
        norm_num
      · rw [examp1_objVal_S2, examp1_objVal_S1]
        simp [v]
      · exact le_rfl
      · rw [examp1_objVal_S2, examp1_objVal_S3]
        simp [v]
        norm_num

/-- Witness for Section 2.4 eq. (2) quantifier order: on Example 2 with `E = {v, w} ∉ UTS`,
the literal `∀ S* ∈ D*, ∃ v` reading `altRegSetUpperTol` yields `⊤`, whereas the intended
`∃ v, ∀ S* ∈ D*` reading `extRegSetUpperTol` yields `2` (`main.tex:364-378, 835-837`). -/
theorem examp1_altRegSetUpperTol_vw :
    examp1.altRegSetUpperTol {0, 1} = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt (fun r hr ↦ ?_)
  set M : ℝ := max 0 (r.toReal + 1)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hlt : r < ENNReal.ofReal M := by
    have hfin : r ≠ ⊤ := ne_top_of_lt hr
    rw [← ENNReal.ofReal_toReal hfin]
    have hpos : 0 < M := lt_of_lt_of_le (by linarith [ENNReal.toReal_nonneg (a := r)])
      (le_max_right _ _)
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  refine lt_of_lt_of_le hlt (examp1.le_altRegSetUpperTol hM0 (fun S hS ↦ ?_))
  rw [examp1_isOptimal_iff] at hS
  rcases hS with rfl | rfl
  · refine ⟨singlePerturb 1 M, isUpperPerturb_mono (by decide : ({1} : Finset (Fin 5)) ⊆ {0, 1})
      (isUpperPerturb_singlePerturb 1 hM0), ?_, ?_⟩
    · rw [Finset.sum_pair (by decide)]
      simp [singlePerturb_ne (by decide : (0 : Fin 5) ≠ 1)]
    · rw [CMP.isOptimal_iff_forall_le]
      refine ⟨by simp [examp1], fun T hT ↦ ?_⟩
      have hTP : T ∈ examp1.feasible := by simpa only [CMP.addPerturb_feasible] using hT
      have hS1 : (examp1.addPerturb (isUpperPerturb_mono
          (by decide : ({1} : Finset (Fin 5)) ⊆ {0, 1})
          (isUpperPerturb_singlePerturb 1 hM0))).objVal {0, 2} = 7 := by
        rw [examp1.addPerturb_objVal_sum rfl, examp1_objVal_S1, Finset.sum_pair (by decide)]
        simp [singlePerturb_ne (by decide : (0 : Fin 5) ≠ 1),
          singlePerturb_ne (by decide : (2 : Fin 5) ≠ 1)]
      rw [hS1, ← examp1_optVal]
      exact le_trans (examp1.optVal_le hTP) (examp1.objVal_le_addPerturb _ T)
  · refine ⟨singlePerturb 0 M, isUpperPerturb_mono (by decide : ({0} : Finset (Fin 5)) ⊆ {0, 1})
      (isUpperPerturb_singlePerturb 0 hM0), ?_, ?_⟩
    · rw [Finset.sum_pair (by decide)]
      simp [singlePerturb_ne (by decide : (1 : Fin 5) ≠ 0)]
    · rw [CMP.isOptimal_iff_forall_le]
      refine ⟨by simp [examp1], fun T hT ↦ ?_⟩
      have hTP : T ∈ examp1.feasible := by simpa only [CMP.addPerturb_feasible] using hT
      have hS2 : (examp1.addPerturb (isUpperPerturb_mono
          (by decide : ({0} : Finset (Fin 5)) ⊆ {0, 1})
          (isUpperPerturb_singlePerturb 0 hM0))).objVal {1, 3} = 7 := by
        rw [examp1.addPerturb_objVal_sum rfl, examp1_objVal_S2, Finset.sum_pair (by decide)]
        simp [singlePerturb_ne (by decide : (1 : Fin 5) ≠ 0),
          singlePerturb_ne (by decide : (3 : Fin 5) ≠ 0)]
      rw [hS2, ← examp1_optVal]
      exact le_trans (examp1.optVal_le hTP) (examp1.objVal_le_addPerturb _ T)

/-- Section 4.2 motivation (`main.tex:694-698`): in Example 2, increasing the cost of *any*
element `e : Fin 5` by any `a ≥ 0` leaves the optimal objective value unchanged (`= 7`),
showing that an objective-value-based upper tolerance would be `∞` for every element. -/
theorem examp1_optVal_addSingle_eq (e : Fin 5) {a : ℝ} (ha : 0 ≤ a) :
    (examp1.addSingle e ha).optVal = examp1.optVal := by
  refine le_antisymm ?_ ?_
  · fin_cases e
    · calc (examp1.addSingle 0 ha).optVal
          ≤ (examp1.addSingle 0 ha).objVal {1, 3} :=
            (examp1.addSingle 0 ha).optVal_le (by simp [examp1])
        _ = examp1.objVal {1, 3} := examp1.addSingle_objVal_of_not_mem ha (by decide)
        _ = examp1.optVal := by rw [examp1_objVal_S2, examp1_optVal]
    · calc (examp1.addSingle 1 ha).optVal
          ≤ (examp1.addSingle 1 ha).objVal {0, 2} :=
            (examp1.addSingle 1 ha).optVal_le (by simp [examp1])
        _ = examp1.objVal {0, 2} := examp1.addSingle_objVal_of_not_mem ha (by decide)
        _ = examp1.optVal := by rw [examp1_objVal_S1, examp1_optVal]
    · calc (examp1.addSingle 2 ha).optVal
          ≤ (examp1.addSingle 2 ha).objVal {1, 3} :=
            (examp1.addSingle 2 ha).optVal_le (by simp [examp1])
        _ = examp1.objVal {1, 3} := examp1.addSingle_objVal_of_not_mem ha (by decide)
        _ = examp1.optVal := by rw [examp1_objVal_S2, examp1_optVal]
    · calc (examp1.addSingle 3 ha).optVal
          ≤ (examp1.addSingle 3 ha).objVal {0, 2} :=
            (examp1.addSingle 3 ha).optVal_le (by simp [examp1])
        _ = examp1.objVal {0, 2} := examp1.addSingle_objVal_of_not_mem ha (by decide)
        _ = examp1.optVal := by rw [examp1_objVal_S1, examp1_optVal]
    · calc (examp1.addSingle 4 ha).optVal
          ≤ (examp1.addSingle 4 ha).objVal {0, 2} :=
            (examp1.addSingle 4 ha).optVal_le (by simp [examp1])
        _ = examp1.objVal {0, 2} := examp1.addSingle_objVal_of_not_mem ha (by decide)
        _ = examp1.optVal := by rw [examp1_objVal_S1, examp1_optVal]
  · rw [CMP.le_optVal_iff]
    intro S hS
    have hSP : S ∈ examp1.feasible := by simpa only [CMP.addSingle_feasible] using hS
    exact le_trans (examp1.optVal_le hSP) (examp1.objVal_le_addSingle e ha S)

/-! ### Example 3 (`examp2`, `main.tex:559-570`) -/

/-- Element cost function for Example 3 (`examp2`):
`v=0 ↦ 2, w=1 ↦ 3, x=2 ↦ 6, y=3 ↦ 4, z=4 ↦ 24`. -/
def examp2Cost : Fin 5 → ℝ
  | 0 => 2
  | 1 => 3
  | 2 => 6
  | 3 => 4
  | 4 => 24

/-- **Example 3** (`examp2`, `main.tex:559-570`): CPP with `ℰ = {v, w, x, y, z}` (`Fin 5`),
positive costs `(2, 3, 6, 4, 24)`, and feasible family `D = {{v, x}, {w, y}, {z}}`. -/
def examp2 : CMP (Fin 5) where
  feasible := {{0, 2}, {1, 3}, {4}}
  feasible_nonempty := ⟨{0, 2}, by simp⟩
  mem_nonempty := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact Finset.insert_nonempty _ _
    · exact Finset.insert_nonempty _ _
    · exact Finset.singleton_nonempty _
  cost := examp2Cost
  objType := .product
  cost_pos_of_product := by
    intro _ e
    fin_cases e <;> norm_num [examp2Cost]

/-- Example 3 has objective type `product`. -/
lemma examp2_objType : examp2.objType = .product := by unfold examp2; rfl

/-- Objective value of `S₁ = {v, x}` in Example 3 is `12`. -/
theorem examp2_objVal_S1 : examp2.objVal {0, 2} = 12 := by
  rw [examp2.objVal_product rfl]
  simp [examp2, examp2Cost]
  norm_num

/-- Objective value of `S₂ = {w, y}` in Example 3 is `12`. -/
theorem examp2_objVal_S2 : examp2.objVal {1, 3} = 12 := by
  rw [examp2.objVal_product rfl]
  simp [examp2, examp2Cost]
  norm_num

/-- Objective value of `S₃ = {z}` in Example 3 is `24`. -/
theorem examp2_objVal_S3 : examp2.objVal {4} = 24 := by
  rw [examp2.objVal_product rfl]
  simp [examp2, examp2Cost]

/-- Optimal objective value of Example 3 is `12`. -/
theorem examp2_optVal : examp2.optVal = 12 := by
  refine le_antisymm ?_ ?_
  · exact examp2_objVal_S1 ▸ examp2.optVal_le (by simp [examp2])
  · rw [examp2.le_optVal_iff]
    intro S hS
    simp only [examp2, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · rw [examp2_objVal_S1]
    · rw [examp2_objVal_S2]
    · rw [examp2_objVal_S3]; norm_num

/-- Exact optimal solutions of Example 3: `S₁ = {v, x}` and `S₂ = {w, y}`. -/
theorem examp2_isOptimal_iff {S : Finset (Fin 5)} :
    examp2.IsOptimal S ↔ S = {0, 2} ∨ S = {1, 3} := by
  rw [examp2.isOptimal_iff, examp2_optVal]
  constructor
  · rintro ⟨hS, hval⟩
    simp only [examp2, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [examp2_objVal_S3] at hval; norm_num at hval
  · rintro (rfl | rfl)
    · exact ⟨by simp [examp2], examp2_objVal_S1⟩
    · exact ⟨by simp [examp2], examp2_objVal_S2⟩

/-- In Example 3, `z = 4 ∉ UTE`. -/
theorem examp2_z_not_mem_ute : (4 : Fin 5) ∉ examp2.ute := by
  rw [examp2.mem_ute_iff]
  rintro ⟨S, hopt, hz⟩
  rw [examp2_isOptimal_iff] at hopt
  rcases hopt with rfl | rfl <;> simp at hz

/-- In Example 3, `u'(v) = 0` (`main.tex:844`). -/
theorem examp2_extSingleUpperTol_v : examp2.extSingleUpperTol 0 = 0 := by
  refine le_antisymm ?_ bot_le
  refine examp2.extSingleUpperTol_le (fun a ha hopt ↦ ?_)
  have h1 := (CMP.isOptimal_iff_forall_le _ |>.1
    (hopt {0, 2} (examp2_isOptimal_iff.2 (Or.inl rfl)))).2 {1, 3} (by simp [examp2])
  rw [examp2.addSingle_objVal_product_of_mem rfl ha (by simp), examp2_objVal_S1,
    examp2.addSingle_objVal_of_not_mem ha (by simp), examp2_objVal_S2] at h1
  have hc0 : examp2.cost 0 = 2 := rfl
  rw [hc0] at h1
  have ha0 : a = 0 := by linarith
  simp [ha0]

/-- In Example 3, `u'(w) = 0` (`main.tex:844`). -/
theorem examp2_extSingleUpperTol_w : examp2.extSingleUpperTol 1 = 0 := by
  refine le_antisymm ?_ bot_le
  refine examp2.extSingleUpperTol_le (fun a ha hopt ↦ ?_)
  have h1 := (CMP.isOptimal_iff_forall_le _ |>.1
    (hopt {1, 3} (examp2_isOptimal_iff.2 (Or.inr rfl)))).2 {0, 2} (by simp [examp2])
  rw [examp2.addSingle_objVal_product_of_mem rfl ha (by simp), examp2_objVal_S2,
    examp2.addSingle_objVal_of_not_mem ha (by simp), examp2_objVal_S1] at h1
  have hc1 : examp2.cost 1 = 3 := rfl
  rw [hc1] at h1
  have ha0 : a = 0 := by linarith
  simp [ha0]

/-- In Example 3, `u'({v, w}) = 5` (`main.tex:845-849`). -/
theorem examp2_extRegSetUpperTol_vw :
    examp2.extRegSetUpperTol {0, 1} = 5 := by
  refine le_antisymm ?_ ?_
  · refine examp2.extRegSetUpperTol_le (fun v hv hopt ↦ ?_)
    have hv2 : v 2 = 0 := hv.eq_zero_of_not_mem (by decide)
    have hv3 : v 3 = 0 := hv.eq_zero_of_not_mem (by decide)
    have hv4 : v 4 = 0 := hv.eq_zero_of_not_mem (by decide)
    have hS1_S3 := (CMP.isOptimal_iff_forall_le _ |>.1
      (hopt {0, 2} (examp2_isOptimal_iff.2 (Or.inl rfl)))).2 {4} (by simp [examp2])
    have hS2_S3 := (CMP.isOptimal_iff_forall_le _ |>.1
      (hopt {1, 3} (examp2_isOptimal_iff.2 (Or.inr rfl)))).2 {4} (by simp [examp2])
    rw [examp2.addPerturb_objVal_product rfl hv, examp2.addPerturb_objVal_product rfl hv,
      examp2_objVal_S1, examp2_objVal_S3] at hS1_S3
    rw [examp2.addPerturb_objVal_product rfl hv, examp2.addPerturb_objVal_product rfl hv,
      examp2_objVal_S2, examp2_objVal_S3] at hS2_S3
    simp only [Finset.prod_pair (by decide : (0 : Fin 5) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 5) ≠ 3), Finset.prod_singleton,
      hv2, hv3, hv4, add_zero] at hS1_S3 hS2_S3
    have hc : examp2.cost 0 = 2 ∧ examp2.cost 1 = 3 ∧ examp2.cost 2 = 6 ∧
        examp2.cost 3 = 4 ∧ examp2.cost 4 = 24 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hc.1, hc.2.2.1, hc.2.2.2.2] at hS1_S3
    rw [hc.2.1, hc.2.2.2.1, hc.2.2.2.2] at hS2_S3
    have hsum : ∑ e ∈ ({0, 1} : Finset (Fin 5)), v e = v 0 + v 1 :=
      Finset.sum_pair (by decide)
    rw [hsum]
    have hle : v 0 + v 1 ≤ 5 := by linarith
    exact le_trans (ENNReal.ofReal_le_ofReal hle) (by norm_num)
  · let v : Fin 5 → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 0
    have hv : IsUpperPerturb ({0, 1} : Finset (Fin 5)) v := by
      refine IsUpperPerturb.mk' (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, hi.1, hi.2]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> norm_num [v]
    have hsum : ∑ e ∈ ({0, 1} : Finset (Fin 5)), v e = 5 := by
      rw [Finset.sum_pair (by decide)]
      norm_num [v]
    have hle := examp2.le_extRegSetUpperTol hv (fun S hS ↦ ?_)
    · rw [hsum] at hle
      simpa using hle
    · rw [CMP.isOptimal_iff_forall_le]
      refine ⟨by simp [hS.mem], fun T hT ↦ ?_⟩
      have hTP : T ∈ examp2.feasible := by simpa only [CMP.addPerturb_feasible] using hT
      rw [examp2_isOptimal_iff] at hS
      simp only [examp2, Finset.mem_insert, Finset.mem_singleton] at hTP
      rw [CMP.objVal_product _ (by simp [examp2]), CMP.objVal_product _ (by simp [examp2])]
      rcases hS with rfl | rfl <;> rcases hTP with rfl | rfl | rfl <;>
        simp [CMP.addPerturb_cost, examp2, examp2Cost, v] <;> norm_num

/-! ### Example 4 (`examp3`, `main.tex:574-585`) -/

/-- Element cost function for Example 4 (`examp3`): `w=0 ↦ 2, x=1 ↦ 3, y=2 ↦ 7, z=3 ↦ 8`. -/
def examp3Cost : Fin 4 → ℝ
  | 0 => 2
  | 1 => 3
  | 2 => 7
  | 3 => 8

/-- **Example 4** (`examp3`, `main.tex:574-585`): CBP with `ℰ = {w, x, y, z}` (`Fin 4`),
costs `(2, 3, 7, 8)`, and feasible family `D = {{w, y}, {x, y}, {z}}`. -/
def examp3 : CMP (Fin 4) where
  feasible := {{0, 2}, {1, 2}, {3}}
  feasible_nonempty := ⟨{0, 2}, by simp⟩
  mem_nonempty := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact Finset.insert_nonempty _ _
    · exact Finset.insert_nonempty _ _
    · exact Finset.singleton_nonempty _
  cost := examp3Cost
  objType := .bottleneck
  cost_pos_of_product := by intro h; cases h

/-- Example 4 has objective type `bottleneck`. -/
lemma examp3_objType : examp3.objType = .bottleneck := by unfold examp3; rfl

/-- Objective value of `S₁ = {w, y}` in Example 4 is `7`. -/
theorem examp3_objVal_S1 : examp3.objVal {0, 2} = 7 := by
  rw [examp3.objVal_bottleneck rfl (by simp)]
  simp [examp3, examp3Cost]
  norm_num

/-- Objective value of `S₂ = {x, y}` in Example 4 is `7`. -/
theorem examp3_objVal_S2 : examp3.objVal {1, 2} = 7 := by
  rw [examp3.objVal_bottleneck rfl (by simp)]
  simp [examp3, examp3Cost]
  norm_num

/-- Objective value of `S₃ = {z}` in Example 4 is `8`. -/
theorem examp3_objVal_S3 : examp3.objVal {3} = 8 := by
  rw [examp3.objVal_bottleneck rfl (by simp)]
  simp [examp3, examp3Cost]

/-- Optimal objective value of Example 4 is `7`. -/
theorem examp3_optVal : examp3.optVal = 7 := by
  refine le_antisymm ?_ ?_
  · exact examp3_objVal_S1 ▸ examp3.optVal_le (by simp [examp3])
  · rw [examp3.le_optVal_iff]
    intro S hS
    simp only [examp3, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · rw [examp3_objVal_S1]
    · rw [examp3_objVal_S2]
    · rw [examp3_objVal_S3]; norm_num

/-- Exact optimal solutions of Example 4: `S₁ = {w, y}` and `S₂ = {x, y}`. -/
theorem examp3_isOptimal_iff {S : Finset (Fin 4)} :
    examp3.IsOptimal S ↔ S = {0, 2} ∨ S = {1, 2} := by
  rw [examp3.isOptimal_iff, examp3_optVal]
  constructor
  · rintro ⟨hS, hval⟩
    simp only [examp3, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [examp3_objVal_S3] at hval; norm_num at hval
  · rintro (rfl | rfl)
    · exact ⟨by simp [examp3], examp3_objVal_S1⟩
    · exact ⟨by simp [examp3], examp3_objVal_S2⟩

/-- In Example 4, `z = 3 ∉ UTE`. -/
theorem examp3_z_not_mem_ute : (3 : Fin 4) ∉ examp3.ute := by
  rw [examp3.mem_ute_iff]
  rintro ⟨S, hopt, hz⟩
  rw [examp3_isOptimal_iff] at hopt
  rcases hopt with rfl | rfl <;> simp at hz

/-- In Example 4, `y = 2 ∉ LTE` (it belongs to both optimal solutions `S₁` and `S₂`). -/
theorem examp3_y_not_mem_lte : (2 : Fin 4) ∉ examp3.lte := by
  rw [examp3.mem_lte_iff]
  rintro ⟨S, hopt, hy⟩
  rw [examp3_isOptimal_iff] at hopt
  rcases hopt with rfl | rfl <;> simp at hy

/-- Section 4.2 (`main.tex:719-723`): in Example 4, the new single lower tolerance of `y = 2`
is `0`. -/
theorem examp3_newSingleLowerTol_y : examp3.newSingleLowerTol 2 = 0 := by
  refine le_antisymm ?_ bot_le
  refine examp3.newSingleLowerTol_le (fun a ha hlt heq ↦ ?_)
  have hS1 : (examp3.subSingle 2 ha hlt).optVal ≤ (examp3.subSingle 2 ha hlt).objVal {0, 2} :=
    (examp3.subSingle 2 ha hlt).optVal_le (by simp [examp3])
  rw [heq, examp3_optVal, CMP.objVal_bottleneck _ (by simp [examp3]) (by simp)] at hS1
  have hmax : ({0, 2} : Finset (Fin 4)).sup' (by simp) (examp3.subSingle 2 ha hlt).cost =
      max 2 (7 - a) := by
    have hsup : ({0, 2} : Finset (Fin 4)).sup' (Finset.insert_nonempty 0 {2})
        (examp3.subSingle 2 ha hlt).cost =
        (examp3.subSingle 2 ha hlt).cost 0 ⊔ (examp3.subSingle 2 ha hlt).cost 2 := by
      simp [Finset.sup'_insert]
    rw [hsup]
    simp [CMP.subSingle_cost, singlePerturb_ne (by decide : (0 : Fin 4) ≠ 2), examp3, examp3Cost]
  rw [hmax] at hS1
  have ha0 : a = 0 := by
    rcases le_max_iff.1 hS1 with h2 | h7 <;> linarith
  simp [ha0]

/-- Section 4.2 (`main.tex:721-723`): in Example 4, the extended old single lower tolerance
`l_𝒫(y)` of `y = 2` equals `4` (since both `S₁ = {w, y}` and `S₂ = {x, y}` stay tied as optimal
for `0 ≤ a ≤ 4`, whereas for `a > 4`, `S₂` has cost `3 > max 2 (7 - a)` and loses optimality). -/
theorem examp3_singleLowerTol_y : examp3.singleLowerTol 2 = 4 := by
  refine le_antisymm ?_ ?_
  · refine examp3.singleLowerTol_le (fun a ha hlt hopt ↦ ?_)
    have h1 := (CMP.isOptimal_iff_forall_le _ |>.1
      (hopt {1, 2} (examp3_isOptimal_iff.2 (Or.inr rfl)))).2 {0, 2} (by simp [examp3])
    rw [CMP.objVal_bottleneck _ (by simp [examp3]) (by simp),
      CMP.objVal_bottleneck _ (by simp [examp3]) (by simp)] at h1
    have h12 : ({1, 2} : Finset (Fin 4)).sup' (by simp) (examp3.subSingle 2 ha hlt).cost =
        max 3 (7 - a) := by
      have hsup : ({1, 2} : Finset (Fin 4)).sup' (Finset.insert_nonempty 1 {2})
          (examp3.subSingle 2 ha hlt).cost =
          (examp3.subSingle 2 ha hlt).cost 1 ⊔ (examp3.subSingle 2 ha hlt).cost 2 := by
        simp [Finset.sup'_insert]
      rw [hsup]
      simp [CMP.subSingle_cost, singlePerturb_ne (by decide : (1 : Fin 4) ≠ 2), examp3, examp3Cost]
    have h02 : ({0, 2} : Finset (Fin 4)).sup' (by simp) (examp3.subSingle 2 ha hlt).cost =
        max 2 (7 - a) := by
      have hsup : ({0, 2} : Finset (Fin 4)).sup' (Finset.insert_nonempty 0 {2})
          (examp3.subSingle 2 ha hlt).cost =
          (examp3.subSingle 2 ha hlt).cost 0 ⊔ (examp3.subSingle 2 ha hlt).cost 2 := by
        simp [Finset.sup'_insert]
      rw [hsup]
      simp [CMP.subSingle_cost, singlePerturb_ne (by decide : (0 : Fin 4) ≠ 2), examp3, examp3Cost]
    rw [h12, h02] at h1
    have hle : a ≤ 4 := by
      have h3 : 3 ≤ max 2 (7 - a) := le_trans (le_max_left _ _) h1
      rcases le_max_iff.1 h3 with h2 | h7 <;> linarith
    exact le_trans (ENNReal.ofReal_le_ofReal hle) (by norm_num)
  · have ha : (0 : ℝ) ≤ 4 := by norm_num
    have hlt : examp3.objType = .product → (4 : ℝ) < examp3.cost 2 := by intro h; cases h
    have hle := examp3.le_singleLowerTol ha hlt (fun S hS ↦ ?_)
    · simpa using hle
    · rw [CMP.isOptimal_iff_forall_le]
      refine ⟨by simp [hS.mem], fun T hT ↦ ?_⟩
      have hTP : T ∈ examp3.feasible := by simpa only [CMP.subSingle_feasible] using hT
      rw [examp3_isOptimal_iff] at hS
      simp only [examp3, Finset.mem_insert, Finset.mem_singleton] at hTP
      rw [CMP.objVal_bottleneck _ (by simp [examp3]) (examp3.mem_nonempty S _),
        CMP.objVal_bottleneck _ (by simp [examp3]) (examp3.mem_nonempty T _)]
      · rcases hS with rfl | rfl <;> rcases hTP with rfl | rfl | rfl <;>
          simp [CMP.subSingle_cost, examp3, examp3Cost,
            singlePerturb_ne (by decide : (0 : Fin 4) ≠ 2),
            singlePerturb_ne (by decide : (1 : Fin 4) ≠ 2),
            singlePerturb_ne (by decide : (3 : Fin 4) ≠ 2)] <;> norm_num
      · rcases hTP with rfl | rfl | rfl <;> simp [examp3]
      · rcases hS with rfl | rfl <;> simp [examp3]

end Papers.arxiv_2402_14542
