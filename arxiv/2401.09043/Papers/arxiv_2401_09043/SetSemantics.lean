module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxi Li, Zhongzhi Wang, "On propositional
   logic semirings", arXiv:2401.09043, https://arxiv.org/abs/2401.09043v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09043.SemiringAlgebra
public import Papers.arxiv_2401_09043.FiniteFree
public import Papers.arxiv_2401_09043.CountableFree
public import Papers.arxiv_2401_09043.Deduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Bitwise

/-!
# Propositional Logic Semirings: Set-Theoretic Semantics

Set-theoretic semantics for propositional logic semirings from Section 4
(`main.tex`, lines 339–378) of Li and Wang, *On propositional
logic semirings* (`arXiv:2401.09043v1`), proved under standard Lean axioms.

## Main declarations
* `infAtomSet`, `infAtomComplSet`, `mem_infAtomSet_iff_exists_sum`,
  `mem_infAtomComplSet_iff_exists_sum`: infinite bitsets `A_i, A_i^c ⊆ ℕ`.
* `BoolSetExpr`, `BoolSetExpr.evalFin`, `BoolSetExpr.evalInf`,
  `mem_evalFin_mod_iff_mem_evalInf`, `boolSetExpr_evalFin_subset_iff_evalInf`: Boolean set
  expressions and finite-vs-infinite inclusion (`Proposition \ref{ktoinfinite}`).
* `stageSet`, `evalInfBoolSet`, `infSet`, `infSet_ofStage`, `stageSet_transNM`: stage and
  infinite interpretations `A_α^{(N)}` and `A_α`.
* `LiteralSign`, `stageSet_sum_prod_literal`, `infSet_ofStage_sum_prod_literal`,
  `exists_eq_sum_prod_literal`: explicit sum-of-products formulas `⋃_i ⋂_j A_j^{i_j}`.
* `deduces_fin_ofStage_tfae`, `deduces_fin_ofStage_iff_stageSet`,
  `deduces_fin_ofStage_iff_infSet`, `deduces_finset_iff_infSet`: main equivalence theorem
  (`Theorem \ref{mainresult}`).
* `deduces_indexed_iff_exists_finset_infSet`, `deduces_iff_exists_finset_infSet`,
  `infSet_iInter_subset_of_deduces_indexed`, `infSet_iInter_subset_of_deduces`: infinite-premise
  corollaries (`Corollaries \ref{iffofinfinite}` & `\ref{infiniteinclude}`).
* `iInter_infAtomSet_eq_empty`, `nonempty_biInter_infAtomSet`,
  `remark_converse_infiniteinclude_false`: `Remark` counterexample.

## Source correspondence
* Line 339 (`A_i`, `A_i^c`): `infAtomSet`, `infAtomComplSet`, `mem_infAtomSet_iff_exists_sum`,
  `mem_infAtomComplSet_iff_exists_sum`.
* `Proposition \ref{ktoinfinite}` (lines 341–356): `BoolSetExpr`,
  `boolSetExpr_evalFin_subset_iff_evalInf`.
* Lines 358–360 (`A_α^{(N)}`, `A_α`): `stageSet`, `evalInfBoolSet`, `infSet`, `infSet_ofStage`,
  `stageSet_sum_prod_literal`, `infSet_ofStage_sum_prod_literal`.
* `Theorem \ref{mainresult}` (lines 361–367): `deduces_fin_ofStage_tfae`,
  `deduces_fin_ofStage_iff_stageSet`, `deduces_fin_ofStage_iff_infSet`,
  `deduces_finset_iff_infSet`.
* `Corollaries \ref{iffofinfinite}` & `\ref{infiniteinclude}` (lines 369–375):
  `deduces_indexed_iff_exists_finset_infSet`, `infSet_iInter_subset_of_deduces_indexed`.
* `Remark` (lines 376–378): `remark_converse_infiniteinclude_false`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2401_09043

/-! ### Infinite characteristic bitsets `A_i` and `A_i^c` (`main.tex`, line 339) -/

section InfAtomSets

/-- The `i`-th infinite positive characteristic set `A_i ⊆ ℕ` (`bit_{i-1}(x) = 1`). -/
@[expose] def infAtomSet (i : ℕ+) : Set ℕ := {x : ℕ | x.testBit (i.1 - 1) = true}
theorem infAtomSet_def (i : ℕ+) : infAtomSet i = {x : ℕ | x.testBit (i.1 - 1) = true} := rfl
@[simp] theorem mem_infAtomSet {i : ℕ+} {x : ℕ} :
    x ∈ infAtomSet i ↔ x.testBit (i.1 - 1) = true := Iff.rfl

/-- The `i`-th infinite negative characteristic set `A_i^c ⊆ ℕ` (`bit_{i-1}(x) = 0`). -/
@[expose] def infAtomComplSet (i : ℕ+) : Set ℕ := {x : ℕ | x.testBit (i.1 - 1) = false}
theorem infAtomComplSet_def (i : ℕ+) :
    infAtomComplSet i = {x : ℕ | x.testBit (i.1 - 1) = false} := rfl
@[simp] theorem mem_infAtomComplSet {i : ℕ+} {x : ℕ} :
    x ∈ infAtomComplSet i ↔ x.testBit (i.1 - 1) = false := Iff.rfl

theorem infAtomComplSet_eq_compl (i : ℕ+) : infAtomComplSet i = (infAtomSet i)ᶜ := by
  ext x; cases h : x.testBit (i.1 - 1) <;> simp [h]

theorem infAtomSet_inter_infAtomComplSet (i : ℕ+) : infAtomSet i ∩ infAtomComplSet i = ∅ := by
  ext x; simp

theorem infAtomSet_union_infAtomComplSet (i : ℕ+) :
    infAtomSet i ∪ infAtomComplSet i = Set.univ := by
  ext x; cases h : x.testBit (i.1 - 1) <;> simp [h]

theorem mem_atomSet_iff_mem_infAtomSet (N : ℕ) (i : Fin N) (x : ℕ) :
    ⟨x % 2 ^ N, Nat.mod_lt x (Nat.two_pow_pos N)⟩ ∈ atomSet N i ↔
      x ∈ infAtomSet ⟨i.1 + 1, Nat.succ_pos i.1⟩ := by
  rw [mem_atomSet, mem_infAtomSet (i := ⟨i.1 + 1, Nat.succ_pos i.1⟩),
    Fin.val_mk, Nat.testBit_mod_two_pow]; simp [i.isLt]

theorem mem_atomComplSet_iff_mem_infAtomComplSet (N : ℕ) (i : Fin N) (x : ℕ) :
    ⟨x % 2 ^ N, Nat.mod_lt x (Nat.two_pow_pos N)⟩ ∈ atomComplSet N i ↔
      x ∈ infAtomComplSet ⟨i.1 + 1, Nat.succ_pos i.1⟩ := by
  rw [mem_atomComplSet, mem_infAtomComplSet (i := ⟨i.1 + 1, Nat.succ_pos i.1⟩),
    Fin.val_mk, Nat.testBit_mod_two_pow]; simp [i.isLt]

private theorem sum_range_two_pow_lt (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Nat.pow_succ']; omega

private theorem eq_sum_range_testBit (k : ℕ) :
    ∀ x : ℕ, x < 2 ^ k → x = ∑ j ∈ Finset.range k, (if x.testBit j then 1 else 0) * 2 ^ j := by
  induction k with
  | zero => intro x hx; have hx0 : x = 0 := Nat.lt_one_iff.mp hx; subst hx0; simp
  | succ k ih =>
    intro x hx
    have hrec := ih (x / 2) (by rw [Nat.pow_succ'] at hx; omega)
    have hbit0 : (if x.testBit 0 then 1 else 0) * 2 ^ 0 = x % 2 := by
      rw [Nat.testBit_zero, pow_zero, mul_one]
      by_cases hm : x % 2 = 1
      · simp [hm]
      · simp [show x % 2 = 0 by omega]
    have hstep :
        ∑ j ∈ Finset.range k, (if x.testBit (j + 1) then 1 else 0) * 2 ^ (j + 1) =
          2 * ∑ j ∈ Finset.range k, (if (x / 2).testBit j then 1 else 0) * 2 ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.testBit_succ, Nat.pow_succ', mul_left_comm]
    calc x = 2 * (x / 2) + x % 2 := by omega
      _ = ∑ j ∈ Finset.range k, (if x.testBit (j + 1) then 1 else 0) * 2 ^ (j + 1) +
            (if x.testBit 0 then 1 else 0) * 2 ^ 0 := by rw [hstep, ← hrec, hbit0]
      _ = ∑ j ∈ Finset.range (k + 1), (if x.testBit j then 1 else 0) * 2 ^ j :=
          (Finset.sum_range_succ' (fun j ↦ (if x.testBit j then 1 else 0) * 2 ^ j) k).symm

private theorem testBit_sum_two_pow (s : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ j ∈ s, c j < 2)
    (m : ℕ) :
    (∑ j ∈ s, c j * 2 ^ j).testBit m = (decide (m ∈ s) && decide (c m = 1)) := by
  classical
  let s₁ := s.filter (· < m); let s₂ := s.filter (m < ·); let s₃ := s.filter (· = m)
  have hs_split : s = s₁ ∪ (s₃ ∪ s₂) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, s₁, s₂, s₃]
    by_cases hj : j ∈ s
    · simp only [hj, true_and, true_iff]; omega
    · simp [hj]
  have hd₁ : Disjoint s₁ (s₃ ∪ s₂) := Finset.disjoint_left.mpr fun j h₁ h₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_union, s₁, s₂, s₃] at h₁ h₂; omega
  have hd₂ : Disjoint s₃ s₂ := Finset.disjoint_left.mpr fun j h₃ h₂ ↦ by
    simp only [Finset.mem_filter, s₂, s₃] at h₃ h₂; omega
  have hs₁_lt : ∑ j ∈ s₁, c j * 2 ^ j < 2 ^ m := by
    have h₁ : ∑ j ∈ s₁, c j * 2 ^ j ≤ ∑ j ∈ s₁, 2 ^ j := Finset.sum_le_sum fun j hj ↦ by
      simpa using Nat.mul_le_mul_right (2 ^ j)
        (Nat.lt_succ_iff.mp (hc j (Finset.mem_filter.mp hj).1))
    exact lt_of_le_of_lt (le_trans h₁ (Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)) (sum_range_two_pow_lt m)
  obtain ⟨Q, hQ⟩ : 2 ^ (m + 1) ∣ ∑ j ∈ s₂, c j * 2 ^ j :=
    Finset.dvd_sum fun j hj ↦
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Finset.mem_filter.mp hj).2) _
  let coeff := if m ∈ s then c m else 0
  have hs₃_eq : ∑ j ∈ s₃, c j * 2 ^ j = coeff * 2 ^ m := by
    by_cases hm : m ∈ s
    · have : s₃ = {m} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton, s₃]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hm, h⟩⟩
      rw [this, Finset.sum_singleton]; simp [coeff, hm]
    · have : s₃ = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, s₃]
        rintro hj rfl; exact hm hj
      rw [this, Finset.sum_empty]; simp [coeff, hm]
  have hS_eq : ∑ j ∈ s, c j * 2 ^ j = ∑ j ∈ s₁, c j * 2 ^ j + 2 ^ m * (coeff + 2 * Q) := by
    calc ∑ j ∈ s, c j * 2 ^ j
        = ∑ j ∈ s₁, c j * 2 ^ j + (∑ j ∈ s₃, c j * 2 ^ j + ∑ j ∈ s₂, c j * 2 ^ j) := by
          conv_lhs => rw [hs_split, Finset.sum_union hd₁, Finset.sum_union hd₂]
      _ = ∑ j ∈ s₁, c j * 2 ^ j + (2 ^ m * coeff + 2 ^ m * (2 * Q)) := by
          rw [hs₃_eq, hQ, mul_comm coeff (2 ^ m), Nat.pow_succ, mul_assoc]
      _ = ∑ j ∈ s₁, c j * 2 ^ j + 2 ^ m * (coeff + 2 * Q) := by rw [← mul_add]
  have hdiv : (∑ j ∈ s, c j * 2 ^ j) / 2 ^ m = coeff + 2 * Q := by
    rw [hS_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hs₁_lt, zero_add]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  by_cases hm : m ∈ s
  · have hcm : c m < 2 := hc m hm
    have hcoeff : coeff = c m := ite_eq_left_iff.mpr fun h ↦ absurd hm h
    rw [hcoeff, show (c m + 2 * Q) % 2 = c m by omega]; simp [hm]
  · have hcoeff : coeff = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hm
    rw [hcoeff, show (0 + 2 * Q) % 2 = 0 by omega]; simp [hm]

private theorem testBit_eq_iff_exists_sum (i : ℕ+) (b : Bool) (x : ℕ) :
    x.testBit (i.1 - 1) = b ↔
      ∃ (k : ℕ+) (l : ℕ+ → Fin 2),
        x = (if b then 2 ^ (i.1 - 1) else 0) +
          ∑ j ∈ (Finset.Icc 1 k.1).erase i.1,
            (if h : 0 < j then (l ⟨j, h⟩).1 else 0) * 2 ^ (j - 1) := by
  constructor
  · intro hx
    let k : ℕ+ := max i ⟨x + 1, Nat.succ_pos x⟩
    have hx_lt : x < 2 ^ k.1 :=
      lt_of_lt_of_le (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega)
        (by omega : x ≤ x + 1))) (Nat.pow_le_pow_right (by omega) (le_max_right i.1 (x + 1)))
    let l : ℕ+ → Fin 2 := fun j ↦ ⟨if x.testBit (j.1 - 1) then 1 else 0, by split_ifs <;> omega⟩
    refine ⟨k, l, ?_⟩
    have hsum_full :
        ∑ j ∈ Finset.Icc 1 k.1, (if h : 0 < j then (l ⟨j, h⟩).1 else 0) * 2 ^ (j - 1) = x := by
      calc ∑ j ∈ Finset.Icc 1 k.1, (if h : 0 < j then (l ⟨j, h⟩).1 else 0) * 2 ^ (j - 1)
          = ∑ j ∈ Finset.Icc 1 k.1, (if x.testBit (j - 1) then 1 else 0) * 2 ^ (j - 1) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
            have hdite : (if h : 0 < j then (l ⟨j, h⟩).1 else 0) = (l ⟨j, hjpos⟩).1 := by
              simp [hjpos]
            rw [hdite]
        _ = ∑ m ∈ Finset.range k.1, (if x.testBit m then 1 else 0) * 2 ^ m := by
            refine Finset.sum_bij (fun j _ ↦ j - 1)
              (fun j hj ↦ Finset.mem_range.mpr (by
                rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩; omega))
              (fun j₁ h₁ j₂ h₂ heq ↦ by
                have ha := (Finset.mem_Icc.mp h₁).1; have hb := (Finset.mem_Icc.mp h₂).1; omega)
              (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega,
                Nat.succ_le_of_lt (Finset.mem_range.mp hm)⟩, by omega⟩)
              (fun _ _ ↦ rfl)
        _ = x := (eq_sum_range_testBit k.1 x hx_lt).symm
    have hi_mem : i.1 ∈ Finset.Icc 1 k.1 := Finset.mem_Icc.mpr ⟨i.pos, le_max_left i.1 (x + 1)⟩
    have hi_term : (if h : 0 < i.1 then (l ⟨i.1, h⟩).1 else 0) * 2 ^ (i.1 - 1) =
        if b then 2 ^ (i.1 - 1) else 0 := by
      have hipos : 0 < i.1 := i.2
      have hdite : (if h : 0 < i.1 then (l ⟨i.1, h⟩).1 else 0) = (l ⟨i.1, hipos⟩).1 := by
        simp [hipos]
      rw [hdite]; change (if x.testBit (i.1 - 1) then 1 else 0) * 2 ^ (i.1 - 1) = _
      cases hb : b <;> simp [hx, hb]
    rw [← hsum_full, ← Finset.add_sum_erase (Finset.Icc 1 k.1) _ hi_mem, hi_term]
  · rintro ⟨k, l, rfl⟩
    let s : Finset ℕ := ((Finset.Icc 1 k.1).erase i.1).image (· - 1)
    let c : ℕ → ℕ := fun m ↦ (l ⟨m + 1, Nat.succ_pos m⟩).1
    have hsum_eq :
        ∑ j ∈ (Finset.Icc 1 k.1).erase i.1,
            (if h : 0 < j then (l ⟨j, h⟩).1 else 0) * 2 ^ (j - 1) = ∑ m ∈ s, c m * 2 ^ m := by
      calc ∑ j ∈ (Finset.Icc 1 k.1).erase i.1,
              (if h : 0 < j then (l ⟨j, h⟩).1 else 0) * 2 ^ (j - 1)
          = ∑ j ∈ (Finset.Icc 1 k.1).erase i.1, c (j - 1) * 2 ^ (j - 1) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj1 : 0 < j := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
            have hdite : (if h : 0 < j then (l ⟨j, h⟩).1 else 0) = (l ⟨j, hj1⟩).1 := by
              simp [hj1]
            have hsub : (⟨j - 1 + 1, Nat.succ_pos (j - 1)⟩ : ℕ+) = ⟨j, hj1⟩ := by
              ext; exact Nat.sub_add_cancel hj1
            rw [hdite]; simp [c, hsub]
        _ = ∑ m ∈ s, c m * 2 ^ m := by
            refine (Finset.sum_image (f := fun m ↦ c m * 2 ^ m) (g := fun j ↦ j - 1)
              fun a ha b hb heq ↦ ?_).symm
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase ha)).1
            have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hb)).1
            dsimp only at heq; omega
    have hnot_mem : i.1 - 1 ∉ s := by
      intro hm; rw [Finset.mem_image] at hm; rcases hm with ⟨j, hj, hjeq⟩
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
      have hne : j ≠ i.1 := Finset.ne_of_mem_erase hj; have hi1 : 1 ≤ i.1 := i.pos; omega
    have hbit0 : (∑ m ∈ s, c m * 2 ^ m).testBit (i.1 - 1) = false := by
      rw [testBit_sum_two_pow s c (fun m _ ↦ (l ⟨m + 1, Nat.succ_pos m⟩).2)]; simp [hnot_mem]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; rw [hsum_eq]; exact hbit0
    · simp only [↓reduceIte]; rw [hsum_eq, Nat.testBit_two_pow_add_eq, hbit0]; rfl

/-- Explicit finite-sum characterization of `A_i` matching `main.tex`, line 339. -/
theorem mem_infAtomSet_iff_exists_sum (i : ℕ+) (x : ℕ) :
    x ∈ infAtomSet i ↔
      ∃ (k : ℕ+) (l : ℕ+ → Fin 2),
        x = 2 ^ (i.1 - 1) +
          ∑ j ∈ (Finset.Icc 1 k.1).erase i.1,
            (if h : 0 < j then (l ⟨j, h⟩).1 else 0) * 2 ^ (j - 1) := by
  simpa using testBit_eq_iff_exists_sum i true x

/-- Explicit finite-sum characterization of `A_i^c` matching `main.tex`, line 339. -/
theorem mem_infAtomComplSet_iff_exists_sum (i : ℕ+) (x : ℕ) :
    x ∈ infAtomComplSet i ↔
      ∃ (k : ℕ+) (l : ℕ+ → Fin 2),
        x = ∑ j ∈ (Finset.Icc 1 k.1).erase i.1,
          (if h : 0 < j then (l ⟨j, h⟩).1 else 0) * 2 ^ (j - 1) := by
  simpa using testBit_eq_iff_exists_sum i false x

end InfAtomSets

/-! ### Boolean set expressions and `Proposition \ref{ktoinfinite}` (`main.tex`, lines 341–356) -/

section BoolSetExprSec

/-- Boolean set expression built from atomic characteristic sets `A_i, A_i^c` (`i < k`) and
`∩`, `∪` (`main.tex`, lines 341–350). -/
inductive BoolSetExpr (k : ℕ) where
  | pos (i : Fin k) : BoolSetExpr k
  | neg (i : Fin k) : BoolSetExpr k
  | inter (e₁ e₂ : BoolSetExpr k) : BoolSetExpr k
  | union (e₁ e₂ : BoolSetExpr k) : BoolSetExpr k

namespace BoolSetExpr
/-- Finite stage evaluation `e.evalFin ⊆ Fin (2^k)` (`main.tex`, line 343). -/
@[expose] def evalFin (k : ℕ) : BoolSetExpr k → Finset (Fin (2 ^ k))
  | .pos i => atomSet k i
  | .neg i => atomComplSet k i
  | .inter e₁ e₂ => e₁.evalFin ∩ e₂.evalFin
  | .union e₁ e₂ => e₁.evalFin ∪ e₂.evalFin

@[simp] theorem evalFin_pos {k : ℕ} (i : Fin k) : (pos i).evalFin = atomSet k i := rfl
@[simp] theorem evalFin_neg {k : ℕ} (i : Fin k) : (neg i).evalFin = atomComplSet k i := rfl
@[simp] theorem evalFin_inter {k : ℕ} (e₁ e₂ : BoolSetExpr k) :
    (e₁.inter e₂).evalFin = e₁.evalFin ∩ e₂.evalFin := rfl
@[simp] theorem evalFin_union {k : ℕ} (e₁ e₂ : BoolSetExpr k) :
    (e₁.union e₂).evalFin = e₁.evalFin ∪ e₂.evalFin := rfl

/-- Infinite evaluation `e.evalInf ⊆ ℕ` (`main.tex`, line 349). -/
@[expose] def evalInf {k : ℕ} : BoolSetExpr k → Set ℕ
  | .pos i => infAtomSet ⟨i.1 + 1, Nat.succ_pos i.1⟩
  | .neg i => infAtomComplSet ⟨i.1 + 1, Nat.succ_pos i.1⟩
  | .inter e₁ e₂ => e₁.evalInf ∩ e₂.evalInf
  | .union e₁ e₂ => e₁.evalInf ∪ e₂.evalInf

@[simp] theorem evalInf_pos {k : ℕ} (i : Fin k) :
    (pos i).evalInf = infAtomSet ⟨i.1 + 1, Nat.succ_pos i.1⟩ := rfl
@[simp] theorem evalInf_neg {k : ℕ} (i : Fin k) :
    (neg i).evalInf = infAtomComplSet ⟨i.1 + 1, Nat.succ_pos i.1⟩ := rfl
@[simp] theorem evalInf_inter {k : ℕ} (e₁ e₂ : BoolSetExpr k) :
    (e₁.inter e₂).evalInf = e₁.evalInf ∩ e₂.evalInf := rfl
@[simp] theorem evalInf_union {k : ℕ} (e₁ e₂ : BoolSetExpr k) :
    (e₁.union e₂).evalInf = e₁.evalInf ∪ e₂.evalInf := rfl
end BoolSetExpr

/-- Modulo-`2^k` equivalence: `(x % 2^k) ∈ e.evalFin ↔ x ∈ e.evalInf` (`main.tex`, l. 351). -/
theorem mem_evalFin_mod_iff_mem_evalInf {k : ℕ} (e : BoolSetExpr k) (x : ℕ) :
    ⟨x % 2 ^ k, Nat.mod_lt x (Nat.two_pow_pos k)⟩ ∈ e.evalFin ↔ x ∈ e.evalInf := by
  induction e with
  | pos i => simpa only [BoolSetExpr.evalFin_pos, BoolSetExpr.evalInf_pos] using
      mem_atomSet_iff_mem_infAtomSet k i x
  | neg i => simpa only [BoolSetExpr.evalFin_neg, BoolSetExpr.evalInf_neg] using
      mem_atomComplSet_iff_mem_infAtomComplSet k i x
  | inter e₁ e₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | union e₁ e₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- **Proposition 4.5** (`Proposition \ref{ktoinfinite}`, `main.tex`, lines 341–356):
`f.evalFin ⊆ g.evalFin ↔ f.evalInf ⊆ g.evalInf`. -/
theorem boolSetExpr_evalFin_subset_iff_evalInf {k : ℕ} (f g : BoolSetExpr k) :
    f.evalFin ⊆ g.evalFin ↔ f.evalInf ⊆ g.evalInf := by
  constructor
  · intro hsub x hx
    exact (mem_evalFin_mod_iff_mem_evalInf g x).mp
      (hsub ((mem_evalFin_mod_iff_mem_evalInf f x).mpr hx))
  · intro hsub r hr
    have hmod : ⟨r.1 % 2 ^ k, Nat.mod_lt r.1 (Nat.two_pow_pos k)⟩ = r :=
      Fin.ext (Nat.mod_eq_of_lt r.isLt)
    have hfin := (mem_evalFin_mod_iff_mem_evalInf g r.1).mpr
      (hsub ((mem_evalFin_mod_iff_mem_evalInf f r.1).mp (hmod.symm ▸ hr)))
    rwa [hmod] at hfin

end BoolSetExprSec

/-! ### Stage and infinite set interpretations `A_α^{(N)}` and `A_α` (`main.tex`, l. 358–360) -/

section SetSemantics

/-- Stage-`N` characteristic set `A_α^{(N)} ⊆ Fin (2^N)` (`main.tex`, line 358). -/
@[expose] noncomputable def stageSet (N : ℕ+) (α : FiniteLogicSemiring N) :
    Finset (Fin (2 ^ (N : ℕ))) := (evalBoolSet N α).val

theorem stageSet_def (N : ℕ+) (α : FiniteLogicSemiring N) :
    stageSet N α = (evalBoolSet N α).val := rfl
@[simp] theorem stageSet_zero (N : ℕ+) : stageSet N 0 = ∅ := by
  rw [stageSet_def, map_zero, BoolSemiring.val_zero]; rfl
@[simp] theorem stageSet_one (N : ℕ+) : stageSet N 1 = Finset.univ := by
  rw [stageSet_def, map_one, BoolSemiring.val_one]; rfl
@[simp] theorem stageSet_add (N : ℕ+) (α β : FiniteLogicSemiring N) :
    stageSet N (α + β) = stageSet N α ∪ stageSet N β := by
  rw [stageSet_def, map_add, BoolSemiring.val_add]; rfl
@[simp] theorem stageSet_mul (N : ℕ+) (α β : FiniteLogicSemiring N) :
    stageSet N (α * β) = stageSet N α ∩ stageSet N β := by
  rw [stageSet_def, map_mul, BoolSemiring.val_mul]; rfl
@[simp] theorem stageSet_varX (N : ℕ+) (i : Fin N) : stageSet N (varX N i) = atomSet N i := by
  rw [stageSet_def, evalBoolSet_varX]
@[simp] theorem stageSet_varXc (N : ℕ+) (i : Fin N) :
    stageSet N (varXc N i) = atomComplSet N i := by rw [stageSet_def, evalBoolSet_varXc]
@[simp] theorem stageSet_minterm (N : ℕ+) (k : Fin (2 ^ (N : ℕ))) :
    stageSet N (minterm N k) = {k} := by rw [stageSet_def, evalBoolSet_minterm]
theorem stageSet_sum_minterm (N : ℕ+) (D : Finset (Fin (2 ^ (N : ℕ)))) :
    stageSet N (∑ k ∈ D, minterm N k) = D := by rw [stageSet_def, evalBoolSet_sum_minterm]

/-- Semiring homomorphism `LogicSemiring →+* BoolSemiring (Set ℕ)` sending `x_i ↦ A_i`. -/
@[expose] noncomputable def evalInfBoolSet : LogicSemiring →+* BoolSemiring (Set ℕ) :=
  LogicSemiring.lift fun i : ℕ+ ↦ ⟨infAtomSet i⟩

@[simp] theorem evalInfBoolSet_genPos (i : ℕ+) : evalInfBoolSet (genPos i) = ⟨infAtomSet i⟩ :=
  LogicSemiring.lift_genPos _ i
@[simp] theorem evalInfBoolSet_genNeg (i : ℕ+) :
    evalInfBoolSet (genNeg i) = ⟨infAtomComplSet i⟩ := by
  rw [evalInfBoolSet, LogicSemiring.lift_genNeg]
  apply BoolSemiring.ext; rw [BoolSemiring.val_compl, infAtomComplSet_eq_compl]

/-- Infinite characteristic set `A_Λ ⊆ ℕ` associated to `Λ : LogicSemiring`
(`main.tex`, line 359). -/
@[expose] noncomputable def infSet (Λ : LogicSemiring) : Set ℕ := (evalInfBoolSet Λ).val

theorem infSet_def (Λ : LogicSemiring) : infSet Λ = (evalInfBoolSet Λ).val := rfl
@[simp] theorem infSet_zero : infSet 0 = ∅ := by
  rw [infSet_def, map_zero, BoolSemiring.val_zero]; rfl
@[simp] theorem infSet_one : infSet 1 = Set.univ := by
  rw [infSet_def, map_one, BoolSemiring.val_one]; rfl
@[simp] theorem infSet_add (Λ₁ Λ₂ : LogicSemiring) :
    infSet (Λ₁ + Λ₂) = infSet Λ₁ ∪ infSet Λ₂ := by
  rw [infSet_def, map_add, BoolSemiring.val_add]; rfl
@[simp] theorem infSet_mul (Λ₁ Λ₂ : LogicSemiring) :
    infSet (Λ₁ * Λ₂) = infSet Λ₁ ∩ infSet Λ₂ := by
  rw [infSet_def, map_mul, BoolSemiring.val_mul]; rfl
@[simp] theorem infSet_compl (Λ : LogicSemiring) : infSet (compl Λ) = (infSet Λ)ᶜ := by
  have heq : evalInfBoolSet (compl Λ) = compl (evalInfBoolSet Λ) :=
    eq_compl_of_mul_eq_zero_of_add_eq_one (s := evalInfBoolSet Λ) (t := evalInfBoolSet (compl Λ))
      (by rw [← map_mul, mul_compl_self, map_zero]) (by rw [← map_add, add_compl_self, map_one])
  rw [infSet_def, heq, BoolSemiring.val_compl, infSet_def]
@[simp] theorem infSet_genPos (i : ℕ+) : infSet (genPos i) = infAtomSet i := by
  rw [infSet_def, evalInfBoolSet_genPos]
@[simp] theorem infSet_genNeg (i : ℕ+) : infSet (genNeg i) = infAtomComplSet i := by
  rw [infSet_def, evalInfBoolSet_genNeg]
theorem infSet_imply (Λ₁ Λ₂ : LogicSemiring) :
    infSet (imply Λ₁ Λ₂) = (infSet Λ₁)ᶜ ∪ infSet Λ₂ := by rw [imply_def, infSet_add, infSet_compl]

/-- Modulo-`2^N` bridge: `x ∈ infSet (ofStage N α) ↔ (x % 2^N) ∈ stageSet N α`. -/
theorem infSet_ofStage (N : ℕ+) (α : FiniteLogicSemiring N) (x : ℕ) :
    x ∈ infSet (ofStage N α) ↔
      ⟨x % 2 ^ (N : ℕ), Nat.mod_lt x (Nat.two_pow_pos N)⟩ ∈ stageSet N α := by
  have : IsIdempComplement (FiniteLogicSemiring N) := FiniteLogicSemiring.isIdempComplement N.pos
  let liftMod : BoolSet (Fin (2 ^ (N : ℕ))) →+* BoolSemiring (Set ℕ) :=
    { toFun := fun D ↦ ⟨{y : ℕ | ⟨y % 2 ^ (N : ℕ), Nat.mod_lt y (Nat.two_pow_pos N)⟩ ∈ D.val}⟩
      map_zero' := BoolSemiring.ext (by ext y; simp)
      map_one' := BoolSemiring.ext (by ext y; simp)
      map_add' := fun D₁ D₂ ↦ BoolSemiring.ext (by ext y; simp)
      map_mul' := fun D₁ D₂ ↦ BoolSemiring.ext (by ext y; simp) }
  have hhom : evalInfBoolSet.comp (ofStage N) = liftMod.comp (evalBoolSet N) := by
    refine FiniteLogicSemiring.hom_ext fun j ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, ofStage_varX, evalBoolSet_varX]
    refine (evalInfBoolSet_genPos ⟨j.1 + 1, Nat.succ_pos j.1⟩).trans ?_
    apply BoolSemiring.ext; ext y; exact (mem_atomSet_iff_mem_infAtomSet N j y).symm
  exact iff_of_eq (congrArg (fun b : BoolSemiring (Set ℕ) ↦ x ∈ b.val)
    (DFunLike.congr_fun hhom α))

theorem mem_stageSet_transNM {N M : ℕ+} (h : N ≤ M) (α : FiniteLogicSemiring N)
    (k : Fin (2 ^ (M : ℕ))) :
    k ∈ stageSet M (transNM h α) ↔
      ⟨k.1 % 2 ^ (N : ℕ), Nat.mod_lt k.1 (Nat.two_pow_pos N)⟩ ∈ stageSet N α := by
  have hmod : ⟨k.1 % 2 ^ (M : ℕ), Nat.mod_lt k.1 (Nat.two_pow_pos M)⟩ = k :=
    Fin.ext (Nat.mod_eq_of_lt k.isLt)
  conv_lhs => rw [← hmod, ← infSet_ofStage M (transNM h α) k.1, ofStage_transNM h α]
  exact infSet_ofStage N α k.1

@[simp] theorem stageSet_transNM {N M : ℕ+} (h : N ≤ M) (α : FiniteLogicSemiring N) :
    stageSet M (transNM h α) =
      Finset.univ.filter fun k : Fin (2 ^ (M : ℕ)) ↦
        ⟨k.1 % 2 ^ (N : ℕ), Nat.mod_lt k.1 (Nat.two_pow_pos N)⟩ ∈ stageSet N α := by
  ext k; simp [mem_stageSet_transNM]

theorem stageSet_subset_iff_infSet_subset (N : ℕ+) (α β : FiniteLogicSemiring N) :
    stageSet N α ⊆ stageSet N β ↔ infSet (ofStage N α) ⊆ infSet (ofStage N β) := by
  constructor
  · intro h x hx; rw [infSet_ofStage] at hx ⊢; exact h hx
  · intro h k hk
    have hmod : ⟨k.1 % 2 ^ (N : ℕ), Nat.mod_lt k.1 (Nat.two_pow_pos N)⟩ = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    have hfin := (infSet_ofStage N β k.1).mp (h ((infSet_ofStage N α k.1).mpr (hmod.symm ▸ hk)))
    rwa [hmod] at hfin

/-- Ternary literal exponent `h ∈ {0, 1, c}` (`one`, `pos`, `neg`) in `U_i = ∏_j x_j^{i_j}`. -/
inductive LiteralSign where | one | pos | neg deriving DecidableEq

namespace LiteralSign
/-- Stage-`N` literal factor `1`, `x_j`, or `x_j^c` (`main.tex`, line 358). -/
@[expose] noncomputable def evalStage (N : ℕ+) (j : Fin N) :
    LiteralSign → FiniteLogicSemiring N
  | .one => 1 | .pos => varX N j | .neg => varXc N j
@[simp] theorem evalStage_one (N : ℕ+) (j : Fin N) : evalStage N j .one = 1 := rfl
@[simp] theorem evalStage_pos (N : ℕ+) (j : Fin N) : evalStage N j .pos = varX N j := rfl
@[simp] theorem evalStage_neg (N : ℕ+) (j : Fin N) : evalStage N j .neg = varXc N j := rfl

/-- Stage-`N` literal set `Finset.univ`, `A_j^{(N)}`, or `A_j^{c(N)}` (`main.tex`, line 358). -/
@[expose] def evalStageSet (N : ℕ+) (j : Fin N) :
    LiteralSign → Finset (Fin (2 ^ (N : ℕ)))
  | .one => Finset.univ | .pos => atomSet N j | .neg => atomComplSet N j
@[simp] theorem evalStageSet_one (N : ℕ+) (j : Fin N) :
    evalStageSet N j .one = Finset.univ := rfl
@[simp] theorem evalStageSet_pos (N : ℕ+) (j : Fin N) :
    evalStageSet N j .pos = atomSet N j := rfl
@[simp] theorem evalStageSet_neg (N : ℕ+) (j : Fin N) :
    evalStageSet N j .neg = atomComplSet N j := rfl

/-- Infinite literal set `Set.univ`, `A_j`, or `A_j^c` (`main.tex`, line 359). -/
@[expose] def evalInfSet (j : ℕ+) : LiteralSign → Set ℕ
  | .one => Set.univ | .pos => infAtomSet j | .neg => infAtomComplSet j
@[simp] theorem evalInfSet_one (j : ℕ+) : evalInfSet j .one = Set.univ := rfl
@[simp] theorem evalInfSet_pos (j : ℕ+) : evalInfSet j .pos = infAtomSet j := rfl
@[simp] theorem evalInfSet_neg (j : ℕ+) : evalInfSet j .neg = infAtomComplSet j := rfl
end LiteralSign

@[simp] private theorem stageSet_evalStage (N : ℕ+) (j : Fin N) (h : LiteralSign) :
    stageSet N (h.evalStage N j) = h.evalStageSet N j := by cases h <;> simp

private theorem mem_stageSet_prod_literal (N : ℕ+) (v : Fin N → LiteralSign)
    (k : Fin (2 ^ (N : ℕ))) :
    k ∈ stageSet N (∏ j : Fin N, (v j).evalStage N j) ↔
      ∀ j : Fin N, k ∈ (v j).evalStageSet N j := by
  have hmem : ∀ s : Finset (Fin N),
      k ∈ stageSet N (∏ j ∈ s, (v j).evalStage N j) ↔
        ∀ j ∈ s, k ∈ (v j).evalStageSet N j := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, stageSet_mul, Finset.mem_inter, stageSet_evalStage, ih]; simp
  simpa using hmem Finset.univ

private theorem mem_stageSet_sum_prod_literal (N : ℕ+) {ι : Type*} (s : Finset ι)
    (u : ι → Fin N → LiteralSign) (k : Fin (2 ^ (N : ℕ))) :
    k ∈ stageSet N (∑ i ∈ s, ∏ j : Fin N, (u i j).evalStage N j) ↔
      ∃ i ∈ s, ∀ j : Fin N, k ∈ (u i j).evalStageSet N j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, stageSet_add, Finset.mem_union, mem_stageSet_prod_literal, ih]; simp

/-- Explicit sum-of-products formula for `A_α^{(N)}` (`main.tex`, line 358). -/
theorem stageSet_sum_prod_literal (N : ℕ+) {ι : Type*} (s : Finset ι)
    (u : ι → Fin N → LiteralSign) :
    stageSet N (∑ i ∈ s, ∏ j : Fin N, (u i j).evalStage N j) =
      s.biUnion fun i ↦ Finset.univ.inf fun j : Fin N ↦ (u i j).evalStageSet N j := by
  classical
  ext k; rw [mem_stageSet_sum_prod_literal, Finset.mem_biUnion]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have hinf : ∀ (T : Finset (Fin N)) (f : Fin N → Finset (Fin (2 ^ (N : ℕ)))),
      k ∈ T.inf f ↔ ∀ j ∈ T, k ∈ f j := by
    intro T f; induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.inf_insert]; change k ∈ f a ∩ T.inf f ↔ _; rw [Finset.mem_inter, ih]; simp
  simpa using (hinf Finset.univ fun j ↦ (u i j).evalStageSet N j).symm

/-- `Set`-coercion form of `stageSet_sum_prod_literal`. -/
theorem stageSet_sum_prod_literal_coe (N : ℕ+) {ι : Type*} (s : Finset ι)
    (u : ι → Fin N → LiteralSign) :
    (stageSet N (∑ i ∈ s, ∏ j : Fin N, (u i j).evalStage N j) : Set (Fin (2 ^ (N : ℕ)))) =
      ⋃ i ∈ s, ⋂ j : Fin N, ((u i j).evalStageSet N j : Set (Fin (2 ^ (N : ℕ)))) := by
  ext k; simp [mem_stageSet_sum_prod_literal]

/-- Explicit sum-of-products formula for `A_α` (`main.tex`, line 359). -/
theorem infSet_ofStage_sum_prod_literal (N : ℕ+) {ι : Type*} (s : Finset ι)
    (u : ι → Fin N → LiteralSign) :
    infSet (ofStage N (∑ i ∈ s, ∏ j : Fin N, (u i j).evalStage N j)) =
      ⋃ i ∈ s, ⋂ j : Fin N, (u i j).evalInfSet ⟨j.1 + 1, Nat.succ_pos j.1⟩ := by
  ext x; rw [infSet_ofStage, mem_stageSet_sum_prod_literal]
  simp only [Set.mem_iUnion, Set.mem_iInter, exists_prop]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  cases u i j
  · rw [LiteralSign.evalStageSet_one, LiteralSign.evalInfSet_one ⟨j.1 + 1, Nat.succ_pos j.1⟩]
    simp
  · rw [LiteralSign.evalStageSet_pos, LiteralSign.evalInfSet_pos ⟨j.1 + 1, Nat.succ_pos j.1⟩]
    exact mem_atomSet_iff_mem_infAtomSet N j x
  · rw [LiteralSign.evalStageSet_neg, LiteralSign.evalInfSet_neg ⟨j.1 + 1, Nat.succ_pos j.1⟩]
    exact mem_atomComplSet_iff_mem_infAtomComplSet N j x

/-- Sum-of-products representation for `α : FiniteLogicSemiring N` (`main.tex`, line 358). -/
theorem exists_eq_sum_prod_literal (N : ℕ+) (α : FiniteLogicSemiring N) :
    ∃ (m : ℕ) (u : Fin m → Fin N → LiteralSign),
      α = ∑ i : Fin m, ∏ j : Fin N, (u i j).evalStage N j := by
  classical
  let D := stageSet N α; let e : Fin D.card ≃ D := (Finset.equivFin D).symm
  refine ⟨D.card, fun i j ↦ if (e i).1.1.testBit j.1 then .pos else .neg, ?_⟩
  calc α = ∑ k ∈ D, minterm N k := eq_sum_minterm_evalBoolSet N.pos α
    _ = ∑ k : D, minterm N k.1 := (Finset.sum_coe_sort D (minterm N)).symm
    _ = ∑ i : Fin D.card, minterm N (e i).1 := (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∑ i : Fin D.card, ∏ j : Fin N,
          ((if (e i).1.1.testBit j.1 then LiteralSign.pos else .neg).evalStage N j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [minterm_eq_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases h : (e i).1.1.testBit j.1 <;> simp [h]

end SetSemantics

/-! ### Main Theorem, Infinite Corollaries, and Remark (`main.tex`, lines 361–378) -/

section MainResults

private theorem fold_max_ge_base {I : Type*} (T : Finset I) (M₀ : ℕ+) (N : I → ℕ+) :
    M₀ ≤ T.fold max M₀ N := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)

private theorem fold_max_ge_mem {I : Type*} (T : Finset I) (M₀ : ℕ+) (N : I → ℕ+)
    {i : I} (hi : i ∈ T) : N i ≤ T.fold max M₀ N := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | @insert a T ha ih =>
    rw [Finset.fold_insert ha]; rcases Finset.mem_insert.mp hi with rfl | hiT
    · exact le_max_left _ _
    · exact le_trans (ih hiT) (le_max_right _ _)

private theorem deduces_fin_ofStage_iff_stageSet_at (n : ℕ) (N : Fin n → ℕ+)
    (α : ∀ i : Fin n, FiniteLogicSemiring (N i)) (M₀ : ℕ+) (β : FiniteLogicSemiring M₀)
    (M : ℕ+) (hM₀ : M₀ ≤ M) (hN : ∀ i : Fin n, N i ≤ M) :
    Deduces (Set.range fun i ↦ ofStage (N i) (α i)) (ofStage M₀ β) ↔
      (⋂ i : Fin n, (stageSet M (transNM (hN i) (α i)) : Set (Fin (2 ^ (M : ℕ))))) ⊆
        stageSet M (transNM hM₀ β) := by
  let B : Fin n → Finset (Fin (2 ^ (M : ℕ))) := fun i ↦ stageSet M (transNM (hN i) (α i))
  let C : Finset (Fin (2 ^ (M : ℕ))) := stageSet M (transNM hM₀ β)
  have hα : ∀ i : Fin n, ofStage (N i) (α i) = ofStage M (∑ j ∈ B i, minterm M j) := fun i ↦ by
    rw [← ofStage_transNM (hN i), eq_sum_minterm_evalBoolSet M.pos (transNM (hN i) (α i))]
    rfl
  have hβ : ofStage M₀ β = ofStage M (∑ j ∈ C, minterm M j) := by
    rw [← ofStage_transNM hM₀, eq_sum_minterm_evalBoolSet M.pos (transNM hM₀ β)]
    rfl
  have hrange : (Set.range fun i : Fin n ↦ ofStage (N i) (α i)) =
      Set.range fun i : Fin n ↦ ofStage M (∑ j ∈ B i, minterm M j) := by ext x; simp [hα]
  rw [hrange, hβ]; exact deduces_finset_ofStage_sum_minterm_iff M n B C

private theorem stageSet_iInter_subset_iff_infSet_iInter_subset (n : ℕ) (N : Fin n → ℕ+)
    (α : ∀ i : Fin n, FiniteLogicSemiring (N i)) (M₀ : ℕ+) (β : FiniteLogicSemiring M₀)
    (M : ℕ+) (hM₀ : M₀ ≤ M) (hN : ∀ i : Fin n, N i ≤ M) :
    (⋂ i : Fin n, (stageSet M (transNM (hN i) (α i)) : Set (Fin (2 ^ (M : ℕ))))) ⊆
        stageSet M (transNM hM₀ β) ↔
      (⋂ i : Fin n, infSet (ofStage (N i) (α i))) ⊆ infSet (ofStage M₀ β) := by
  constructor
  · intro h x hx; rw [Set.mem_iInter] at hx
    have hx' : ⟨x % 2 ^ (M : ℕ), Nat.mod_lt x (Nat.two_pow_pos M)⟩ ∈
        ⋂ i : Fin n, (stageSet M (transNM (hN i) (α i)) : Set (Fin (2 ^ (M : ℕ)))) := by
      rw [Set.mem_iInter]; intro i; have hi := hx i
      rwa [← ofStage_transNM (hN i) (α i), infSet_ofStage] at hi
    rw [← ofStage_transNM hM₀ β, infSet_ofStage]; exact h hx'
  · intro h r hr; rw [Set.mem_iInter] at hr
    have hmod : ⟨r.1 % 2 ^ (M : ℕ), Nat.mod_lt r.1 (Nat.two_pow_pos M)⟩ = r :=
      Fin.ext (Nat.mod_eq_of_lt r.isLt)
    have hr' : r.1 ∈ ⋂ i : Fin n, infSet (ofStage (N i) (α i)) := by
      rw [Set.mem_iInter]; intro i
      rw [← ofStage_transNM (hN i) (α i), infSet_ofStage, hmod]; exact hr i
    have hinf := h hr'; rwa [← ofStage_transNM hM₀ β, infSet_ofStage, hmod] at hinf

/-- **Theorem 4.1** (`Theorem \ref{mainresult}`, `main.tex`, lines 361–367):
three-way equivalence between finite-premise deduction, stage-`M` inclusion, and infinite
characteristic-set inclusion. -/
theorem deduces_fin_ofStage_tfae (n : ℕ) (N : Fin n → ℕ+)
    (α : ∀ i : Fin n, FiniteLogicSemiring (N i)) (M₀ : ℕ+) (β : FiniteLogicSemiring M₀) :
    List.TFAE
      [ Deduces (Set.range fun i ↦ ofStage (N i) (α i)) (ofStage M₀ β)
      , ∃ (M : ℕ+) (hM₀ : M₀ ≤ M) (hN : ∀ i : Fin n, N i ≤ M),
          (⋂ i : Fin n, (stageSet M (transNM (hN i) (α i)) : Set (Fin (2 ^ (M : ℕ))))) ⊆
            stageSet M (transNM hM₀ β)
      , (⋂ i : Fin n, infSet (ofStage (N i) (α i))) ⊆ infSet (ofStage M₀ β) ] := by
  let M : ℕ+ := Finset.univ.fold max M₀ N
  have hM₀ : M₀ ≤ M := fold_max_ge_base Finset.univ M₀ N
  have hN : ∀ i : Fin n, N i ≤ M := fun i ↦ fold_max_ge_mem Finset.univ M₀ N (Finset.mem_univ i)
  tfae_have 1 → 2 := fun hd ↦
    ⟨M, hM₀, hN, (deduces_fin_ofStage_iff_stageSet_at n N α M₀ β M hM₀ hN).mp hd⟩
  tfae_have 2 → 3 := by
    rintro ⟨M', hM₀', hN', hsub⟩
    exact (stageSet_iInter_subset_iff_infSet_iInter_subset n N α M₀ β M' hM₀' hN').mp hsub
  tfae_have 3 → 1 := fun hsub ↦
    (deduces_fin_ofStage_iff_stageSet_at n N α M₀ β M hM₀ hN).mpr
      ((stageSet_iInter_subset_iff_infSet_iInter_subset n N α M₀ β M hM₀ hN).mpr hsub)
  tfae_finish

/-- Stage-set characterization part of `Theorem \ref{mainresult}` (`main.tex`, lines 361–367). -/
theorem deduces_fin_ofStage_iff_stageSet (n : ℕ) (N : Fin n → ℕ+)
    (α : ∀ i : Fin n, FiniteLogicSemiring (N i)) (M₀ : ℕ+) (β : FiniteLogicSemiring M₀) :
    Deduces (Set.range fun i ↦ ofStage (N i) (α i)) (ofStage M₀ β) ↔
      ∃ (M : ℕ+) (hM₀ : M₀ ≤ M) (hN : ∀ i : Fin n, N i ≤ M),
        (⋂ i : Fin n, (stageSet M (transNM (hN i) (α i)) : Set (Fin (2 ^ (M : ℕ))))) ⊆
          stageSet M (transNM hM₀ β) :=
  (deduces_fin_ofStage_tfae n N α M₀ β).out 1 2

/-- Infinite-set characterization part of `Theorem \ref{mainresult}` (`main.tex`, l. 361–367). -/
theorem deduces_fin_ofStage_iff_infSet (n : ℕ) (N : Fin n → ℕ+)
    (α : ∀ i : Fin n, FiniteLogicSemiring (N i)) (M₀ : ℕ+) (β : FiniteLogicSemiring M₀) :
    Deduces (Set.range fun i ↦ ofStage (N i) (α i)) (ofStage M₀ β) ↔
      (⋂ i : Fin n, infSet (ofStage (N i) (α i))) ⊆ infSet (ofStage M₀ β) :=
  (deduces_fin_ofStage_tfae n N α M₀ β).out 1 3

/-- Finite-set version of `Theorem \ref{mainresult}` for arbitrary `Γ : Finset LogicSemiring`. -/
theorem deduces_finset_iff_infSet (Γ : Finset LogicSemiring) (Λ : LogicSemiring) :
    Deduces (Γ : Set LogicSemiring) Λ ↔ (⋂ α ∈ Γ, infSet α) ⊆ infSet Λ := by
  classical
  let e : Fin Γ.card ≃ Γ := (Finset.equivFin Γ).symm
  let N : Fin Γ.card → ℕ+ := fun i ↦ Classical.choose (exists_eq_ofStage (e i).1)
  let α : ∀ i : Fin Γ.card, FiniteLogicSemiring (N i) := fun i ↦
    Classical.choose (Classical.choose_spec (exists_eq_ofStage (e i).1))
  have hα : ∀ i : Fin Γ.card, ofStage (N i) (α i) = (e i).1 := fun i ↦
    Classical.choose_spec (Classical.choose_spec (exists_eq_ofStage (e i).1))
  obtain ⟨M₀, β, hβ⟩ := exists_eq_ofStage Λ
  have hrange :
      (Set.range fun i : Fin Γ.card ↦ ofStage (N i) (α i)) = (Γ : Set LogicSemiring) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hα i ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by rw [hα]; simp⟩⟩
  have hinter : (⋂ i : Fin Γ.card, infSet (ofStage (N i) (α i))) = ⋂ γ ∈ Γ, infSet γ := by
    ext x; simp only [Set.mem_iInter, hα]
    exact ⟨fun hx γ hγ ↦ by simpa using hx (e.symm ⟨γ, hγ⟩), fun hx i ↦ hx (e i).1 (e i).2⟩
  rw [← hrange, ← hβ, deduces_fin_ofStage_iff_infSet, hinter, hβ]

/-- **Corollary 4.3** (`Corollary \ref{iffofinfinite}`, l. 369–371), subset form. -/
theorem deduces_iff_exists_finset_infSet (Γ : Set LogicSemiring) (Λ : LogicSemiring) :
    Deduces Γ Λ ↔ ∃ s : Finset LogicSemiring, (s : Set LogicSemiring) ⊆ Γ ∧
      (⋂ α ∈ s, infSet α) ⊆ infSet Λ := by
  rw [deduces_iff_exists_finset]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ deduces_finset_iff_infSet s Λ

/-- **Corollary 4.3** (`Corollary \ref{iffofinfinite}`, l. 369–371), indexed form. -/
theorem deduces_indexed_iff_exists_finset_infSet {I : Type*} (N : I → ℕ+)
    (α : ∀ i : I, FiniteLogicSemiring (N i)) (M : ℕ+) (β : FiniteLogicSemiring M) :
    Deduces (Set.range fun i ↦ ofStage (N i) (α i)) (ofStage M β) ↔
      ∃ J : Finset I, (⋂ i ∈ J, infSet (ofStage (N i) (α i))) ⊆ infSet (ofStage M β) := by
  classical
  rw [deduces_iff_exists_finset_infSet]
  constructor
  · rintro ⟨s, hs, hsub⟩
    have hchoose : ∀ x : s, ∃ i : I, ofStage (N i) (α i) = x.1 := fun x ↦ hs x.2
    let J : Finset I := Finset.univ.image fun x : s ↦ Classical.choose (hchoose x)
    refine ⟨J, fun x hx ↦ hsub ?_⟩
    simp only [Set.mem_iInter] at hx ⊢; intro γ hγ
    let i := Classical.choose (hchoose ⟨γ, hγ⟩)
    have hiJ : i ∈ J := Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_univ _, rfl⟩
    have hi_eq : ofStage (N i) (α i) = γ := Classical.choose_spec (hchoose ⟨γ, hγ⟩)
    rw [← hi_eq]; exact hx i hiJ
  · rintro ⟨J, hsub⟩
    refine ⟨J.image fun i ↦ ofStage (N i) (α i), ?_, fun x hx ↦ hsub ?_⟩
    · intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    · simp only [Set.mem_iInter] at hx ⊢
      intro i hiJ; exact hx (ofStage (N i) (α i)) (Finset.mem_image_of_mem _ hiJ)

/-- **Corollary 4.4** (`Corollary \ref{infiniteinclude}`, `main.tex`, lines 372–375), indexed. -/
theorem infSet_iInter_subset_of_deduces_indexed {I : Type*} (N : I → ℕ+)
    (α : ∀ i : I, FiniteLogicSemiring (N i)) (M : ℕ+) (β : FiniteLogicSemiring M)
    (h : Deduces (Set.range fun i ↦ ofStage (N i) (α i)) (ofStage M β)) :
    (⋂ i : I, infSet (ofStage (N i) (α i))) ⊆ infSet (ofStage M β) := by
  obtain ⟨J, hsub⟩ := (deduces_indexed_iff_exists_finset_infSet N α M β).mp h
  exact fun x hx ↦ hsub (Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp hx i)

/-- **Corollary 4.4** (`Corollary \ref{infiniteinclude}`, `main.tex`, lines 372–375), subset. -/
theorem infSet_iInter_subset_of_deduces (Γ : Set LogicSemiring) (Λ : LogicSemiring)
    (h : Deduces Γ Λ) : (⋂ α ∈ Γ, infSet α) ⊆ infSet Λ := by
  obtain ⟨s, hs, hsub⟩ := (deduces_iff_exists_finset_infSet Γ Λ).mp h
  exact fun x hx ↦ hsub (Set.mem_iInter₂.mpr fun α hα ↦ Set.mem_iInter₂.mp hx α (hs hα))

/-- The intersection `⋂ i, A_i` is empty (`main.tex`, line 377). -/
theorem iInter_infAtomSet_eq_empty : (⋂ i : ℕ+, infAtomSet i) = ∅ := by
  ext x
  simp only [Set.mem_iInter, mem_infAtomSet, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨⟨x + 1, Nat.succ_pos x⟩, ?_⟩
  simp only [Nat.add_sub_cancel]; rw [Nat.testBit_eq_false_of_lt Nat.lt_two_pow_self]; decide

/-- Every finite intersection `⋂_{i ∈ J} A_i` is nonempty (`main.tex`, line 377). -/
theorem nonempty_biInter_infAtomSet (J : Finset ℕ+) : (⋂ i ∈ J, infAtomSet i).Nonempty := by
  refine ⟨∑ i ∈ J, 2 ^ (i.1 - 1), ?_⟩
  simp only [Set.mem_iInter, mem_infAtomSet]; intro j hj
  let s : Finset ℕ := J.image fun i : ℕ+ ↦ i.1 - 1
  have hsum : ∑ i ∈ J, 2 ^ (i.1 - 1) = ∑ m ∈ s, 1 * 2 ^ m := by
    rw [Finset.sum_image (f := fun m ↦ 1 * 2 ^ m) (g := fun i : ℕ+ ↦ i.1 - 1)
      fun a _ b _ hab ↦ Subtype.ext (by
        rw [← Nat.sub_add_cancel a.2, ← Nat.sub_add_cancel b.2]; exact congrArg (· + 1) hab)]
    simp only [one_mul]
  have hj_mem : j.1 - 1 ∈ s := Finset.mem_image_of_mem _ hj
  rw [hsum, testBit_sum_two_pow s (fun _ ↦ 1) (fun _ _ ↦ by omega)]; simp [hj_mem]

/-- **Remark** (`main.tex`, lines 376–378): the converse of `Corollary \ref{infiniteinclude}` is
false for `Λ i = genPos i` and `β = genPos 1 * genNeg 1`. -/
theorem remark_converse_infiniteinclude_false :
    let Λ : ℕ+ → LogicSemiring := genPos
    let β : LogicSemiring := genPos 1 * genNeg 1
    ((⋂ i : ℕ+, infSet (Λ i)) ⊆ infSet β) ∧
      (∀ J : Finset ℕ+, (⋂ i ∈ J, infSet (Λ i)).Nonempty) ∧
      ¬ Deduces (Set.range Λ) β := by
  dsimp only
  have hinter_empty : (⋂ i : ℕ+, infSet (genPos i)) = ∅ := by
    simpa only [infSet_genPos] using iInter_infAtomSet_eq_empty
  have hβ_empty : infSet (genPos 1 * genNeg 1) = ∅ := by rw [genPos_mul_genNeg, infSet_zero]
  refine ⟨by rw [hinter_empty, hβ_empty], fun J ↦ by simpa using nonempty_biInter_infAtomSet J,
    fun hded ↦ ?_⟩
  obtain ⟨s, hs, hsub⟩ := (deduces_iff_exists_finset_infSet _ _).mp hded
  have hchoose : ∀ x : s, ∃ i : ℕ+, genPos i = x.1 := fun x ↦ hs x.2
  let J : Finset ℕ+ := Finset.univ.image fun x : s ↦ Classical.choose (hchoose x)
  obtain ⟨w, hw⟩ := nonempty_biInter_infAtomSet J
  simp only [Set.mem_iInter, mem_infAtomSet] at hw
  have hw_s : w ∈ ⋂ α ∈ s, infSet α := by
    rw [Set.mem_iInter₂]; intro α hα
    let i := Classical.choose (hchoose ⟨α, hα⟩)
    have hiJ : i ∈ J := Finset.mem_image.mpr ⟨⟨α, hα⟩, Finset.mem_univ _, rfl⟩
    have hi_eq : genPos i = α := Classical.choose_spec (hchoose ⟨α, hα⟩)
    rw [← hi_eq, infSet_genPos, mem_infAtomSet]; exact hw i hiJ
  have hwβ := hsub hw_s; rw [hβ_empty] at hwβ; exact hwβ

end MainResults

end Papers.arxiv_2401_09043
