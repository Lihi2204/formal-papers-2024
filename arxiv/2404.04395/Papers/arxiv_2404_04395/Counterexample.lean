module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng He, Matan Kotler-Berkowitz, Harry
   Liuson, Zeyu Nie, "A Critique of Du's "A Polynomial-Time Algorithm for 3-SAT",
   arXiv:2404.04395, https://arxiv.org/abs/2404.04395. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2404_04395.Algorithm1
import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Finite.Basic

/-!
# Section 4 Counterexample and Infinite Family of Misclassified 3-SAT Instances

This module formalizes Section 4 (`main.tex:163-196`) and Section 5 (`main.tex:213-215`) of
*"A Critique of Du's 'A Polynomial-Time Algorithm for 3-SAT'"* (`arXiv:2404.04395`), proving both:

1. **The General Section 4 Counterexample Schema** (`main.tex:164-193`): for any checking tree
   $T = [s \lor t \lor \bar{c}] + C_1 \dots C_n + [\bar{s} \lor \bar{t} \lor r]$ satisfying the
   assumptions of Section 4, the destroyed checking tree $D(T, \{c, \alpha\})$ is genuinely
   satisfiable and $(c, \alpha)$ is not a contradiction pair, yet $(\alpha, \bar{s})$ and
   $(\alpha, \bar{t})$ are non-contradiction pairs whose Step 3 useful-unit intersections strip
   both $s$ and $t$ from $\alpha$'s useful units (under both simultaneous and arbitrary sequential
   pair schedules), causing Step 7 to delete $\alpha$ and falsely declare $D(T, \{c, \alpha\})$
   unsatisfiable.
2. **The Infinite Family of Satisfiable 3-SAT Counterexamples** (`main.tex:95, 99, 195, 214`): an
   explicit injective sequence `counterexampleCNF : ℕ → CNF ℕ` of satisfiable 3-CNF formulas (with
   joint non-vacuity of all Section 4 hypotheses for every `n : ℕ`) on which `duStepDecide`
   incorrectly outputs `false`, proving `{φ ∈ ThreeSAT | duStepDecide φ = false}.Infinite` and
   refuting `duStepDecide` as a valid `3-SAT` decider.

## Main definitions

* `Papers.arxiv_2404_04395.section4Tree`: the parameterized checking tree
  $(s \lor t \lor \bar{c}) \land C_1 \land \dots \land C_n \land (\bar{s} \lor \bar{t} \lor r)$
  (`main.tex:166-172`).
* `Papers.arxiv_2404_04395.counterexampleMid`, `Papers.arxiv_2404_04395.counterexampleTree`,
  `Papers.arxiv_2404_04395.counterexampleCNF`: explicit infinite family of 3-uniform 3-SAT
  instances instantiating Section 4 (`main.tex:195`).

## Main results

* `Papers.arxiv_2404_04395.section4_destroyed_shape`: deleting $\bar{c}$ and $\bar{\alpha}$
  transforms `section4Tree` into $[s, t] :: D(\mathrm{mid}, \{c, \alpha\}) ++ [\bar{s}, \bar{t}, r]$
  (`main.tex:180-187`).
* `Papers.arxiv_2404_04395.section4_usefulUnits_exact`: when `mid` contributes only 3-unit
  layers in $D(T, \{c, \alpha\})$, $U_{\bar{s}} = \{t\}$ and $U_{\bar{t}} = \{s\}$ (`main.tex:189`).
* `Papers.arxiv_2404_04395.section4_alg1_falsely_rejects_destroyedTree`: Algorithm 1 (both
  simultaneous and under every complete sequential Step 3 schedule) deletes $\alpha$ in Step 7 and
  falsely concludes $D(T, \{c, \alpha\})$ has no solutions (`main.tex:189-192`).
* `Papers.arxiv_2404_04395.section4_contradiction_pairs_block_added_clause`: adding
  $a \lor b \lor c$ causes all three pairs $(a, \alpha), (b, \alpha), (c, \alpha)$ to be marked as
  contradiction pairs even though $T ++ [[a, b, c]]$ is satisfiable (`main.tex:173-193`).
* `Papers.arxiv_2404_04395.counterexampleCNF_mem_threeSAT`,
  `Papers.arxiv_2404_04395.duStepDecide_counterexampleCNF_eq_false`,
  `Papers.arxiv_2404_04395.infinite_satisfiable_threeSAT_rejected`,
  `Papers.arxiv_2404_04395.duStepDecide_not_decides_threeSAT`: Du's algorithm fails on an
  infinite family of satisfiable 3-SAT instances (`main.tex:95, 99, 195, 214`).
-/

public section

namespace Papers.arxiv_2404_04395

open Cslib.Logic.PL Cslib.Complexity

/-! ### Part 1: General Section 4 Counterexample Schema (`main.tex:164-193`) -/

section GeneralSchema

variable {V : Type*}

/-- The checking tree of Section 4 (`main.tex:166-172`): first layer `s ∨ t ∨ c̄`, arbitrary middle
clauses `mid = [C₁, ..., Cₙ]`, and final layer `s̄ ∨ t̄ ∨ r`. -/
def section4Tree (s t c r : Literal V) (mid : List (Clause V)) : CheckingTree V :=
  [[s, t, Std.Sat.Literal.negate c]] ++ mid ++ [[Std.Sat.Literal.negate s,
    Std.Sat.Literal.negate t, r]]

/-- `section4Tree` is in 3-CNF form whenever `mid` is in 3-CNF form. -/
theorem isThreeCNF_section4Tree {s t c r : Literal V} {mid : List (Clause V)}
    (hmid : IsThreeCNF mid) : IsThreeCNF (section4Tree s t c r mid) := by
  simp only [section4Tree, isThreeCNF_append, isThreeCNF_cons, isThreeCNF_nil, List.length_cons,
    List.length_nil, Nat.reduceAdd, le_refl, and_true, true_and]
  exact hmid

/-- Under the Section 4 assumptions that all long paths contain `c, α` and some long path exists,
`(c, α)` is **not** a contradiction pair of `T`, `D(T, {c, α})` is satisfiable, and
`T ++ [[a, b, c]]` is satisfiable (`main.tex:176-193`). -/
theorem section4_satisfiable_and_not_contraPair [DecidableEq V] {T : CheckingTree V}
    {a b c α : Literal V} (hex : ∃ P, IsLongPath T P)
    (hall : ∀ P, IsLongPath T P → c ∈ P ∧ α ∈ P) :
    ¬ IsContradictionPair T c α ∧
      (destroyTree T {c, α}).Satisfiable ∧
      (T ++ [[a, b, c]]).Satisfiable := by
  obtain ⟨P, hP⟩ := hex
  obtain ⟨hcP, hαP⟩ := hall P hP
  refine ⟨(not_isContradictionPair_iff T c α).mpr ⟨P, hP, hcP, hαP⟩, ?_, ?_⟩
  · rw [← exists_isLongPath_iff_satisfiable]
    refine ⟨P, hP.to_destroyTree fun u hu => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hP.2.negate_notMem hcP
    · exact hP.2.negate_notMem hαP
  · rw [← exists_isLongPath_iff_satisfiable]
    refine ⟨P ++ [c], ⟨List.rel_append hP.1 (.cons (by simp) .nil), ?_⟩⟩
    intro u hu v hv
    have hu' : u ∈ P := by
      rcases List.mem_append.mp hu with h | h
      · exact h
      · exact (List.mem_singleton.mp h) ▸ hcP
    have hv' : v ∈ P := by
      rcases List.mem_append.mp hv with h | h
      · exact h
      · exact (List.mem_singleton.mp h) ▸ hcP
    exact hP.2 u hu' v hv'

/-- From `¬ IsContradictionPair T s t̄`, `¬ IsContradictionPair T t s̄`, and `∀ P, IsLongPath T P →
c ∈ P ∧ α ∈ P`, neither `(α, s̄)` nor `(α, t̄)` is a contradiction pair of `T`, and `s, t, s̄, t̄`
are automatically distinct from `{c̄, ᾱ}` (`main.tex:189`). -/
theorem section4_non_contradiction_and_distinct {T : CheckingTree V} {s t c α : Literal V}
    (hall : ∀ P, IsLongPath T P → c ∈ P ∧ α ∈ P)
    (hs_nt : ¬ IsContradictionPair T s (Std.Sat.Literal.negate t))
    (ht_ns : ¬ IsContradictionPair T t (Std.Sat.Literal.negate s)) :
    ¬ IsContradictionPair T α (Std.Sat.Literal.negate s) ∧
      ¬ IsContradictionPair T α (Std.Sat.Literal.negate t) ∧
      Std.Sat.Literal.negate s ∉ ({c, α} : Set (Literal V)) ∧
      Std.Sat.Literal.negate t ∉ ({c, α} : Set (Literal V)) ∧
      s ∉ ({c, α} : Set (Literal V)) ∧
      t ∉ ({c, α} : Set (Literal V)) ∧
      s ≠ t := by
  obtain ⟨P₁, hP₁, hs₁, hnt₁⟩ := (not_isContradictionPair_iff T s _).mp hs_nt
  obtain ⟨P₂, hP₂, ht₂, hns₂⟩ := (not_isContradictionPair_iff T t _).mp ht_ns
  obtain ⟨hc₁, hα₁⟩ := hall P₁ hP₁
  obtain ⟨hc₂, hα₂⟩ := hall P₂ hP₂
  refine ⟨(not_isContradictionPair_iff T α _).mpr ⟨P₂, hP₂, hα₂, hns₂⟩,
    (not_isContradictionPair_iff T α _).mpr ⟨P₁, hP₁, hα₁, hnt₁⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (heq | heq)
    · exact hP₁.2 s hs₁ c hc₁ (by rw [← heq, negate_negate])
    · exact hP₁.2 s hs₁ α hα₁ (by rw [← heq, negate_negate])
  · rintro (heq | heq)
    · exact hP₂.2 t ht₂ c hc₂ (by rw [← heq, negate_negate])
    · exact hP₂.2 t ht₂ α hα₂ (by rw [← heq, negate_negate])
  · rintro (rfl | rfl)
    · exact hP₂.2 (Std.Sat.Literal.negate s) hns₂ s hc₂ rfl
    · exact hP₂.2 (Std.Sat.Literal.negate s) hns₂ s hα₂ rfl
  · rintro (rfl | rfl)
    · exact hP₁.2 (Std.Sat.Literal.negate t) hnt₁ t hc₁ rfl
    · exact hP₁.2 (Std.Sat.Literal.negate t) hnt₁ t hα₁ rfl
  · rintro rfl
    exact hP₁.2.negate_notMem hs₁ hnt₁

/-- **Shape of the destroyed checking tree** (`main.tex:180-187`): deleting `c̄` and `ᾱ` from
`section4Tree s t c r mid` produces `[[s, t]] ++ destroyTree mid {c, α} ++ [[s̄, t̄, r]]`. -/
theorem section4_destroyed_shape [DecidableEq V] {s t c r α : Literal V} {mid : List (Clause V)}
    (hall : ∀ P, IsLongPath (section4Tree s t c r mid) P → c ∈ P ∧ α ∈ P)
    (hs_nt : ¬ IsContradictionPair (section4Tree s t c r mid) s (Std.Sat.Literal.negate t))
    (ht_ns : ¬ IsContradictionPair (section4Tree s t c r mid) t (Std.Sat.Literal.negate s))
    (hr_ne : r ≠ Std.Sat.Literal.negate c ∧ r ≠ Std.Sat.Literal.negate α) :
    destroyTree (section4Tree s t c r mid) {c, α} =
      [[s, t]] ++ destroyTree mid {c, α} ++
        [[Std.Sat.Literal.negate s, Std.Sat.Literal.negate t, r]] := by
  obtain ⟨-, -, hns_not, hnt_not, hs_not, ht_not, -⟩ :=
    section4_non_contradiction_and_distinct hall hs_nt ht_ns
  have hns : Std.Sat.Literal.negate s ∉ ({c, α} : Finset (Literal V)) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hns_not
  have hnt : Std.Sat.Literal.negate t ∉ ({c, α} : Finset (Literal V)) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hnt_not
  have hs : Std.Sat.Literal.negate (Std.Sat.Literal.negate s) ∉ ({c, α} : Finset (Literal V)) := by
    rw [negate_negate]
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hs_not
  have ht : Std.Sat.Literal.negate (Std.Sat.Literal.negate t) ∉ ({c, α} : Finset (Literal V)) := by
    rw [negate_negate]
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using ht_not
  have hnc : Std.Sat.Literal.negate (Std.Sat.Literal.negate c) ∈ ({c, α} : Finset (Literal V)) := by
    rw [negate_negate]
    exact Finset.mem_insert_self c {α}
  have hnr : Std.Sat.Literal.negate r ∉ ({c, α} : Finset (Literal V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hr_ne.1 (by rw [← h, negate_negate]),
      fun h => hr_ne.2 (by rw [← h, negate_negate])⟩
  simp only [section4Tree, destroyTree_append, destroyTree_cons, destroyTree_nil,
    destroyClause_cons, destroyClause_nil, hns, hnt, hs, ht, hnc, hnr, not_false_eq_true,
    not_true_eq_false, ↓reduceIte]

/-- Exact useful units on `[[s, t]]` (`main.tex:189`): when `layers12 D = [[s, t]]` (with
`s ≠ t`), `t` is `s̄`'s only useful unit and `s` is `t̄`'s only useful unit. -/
theorem section4_usefulUnits_exact [DecidableEq V] {s t : Literal V} (hst : s ≠ t) :
    usefulUnits [[s, t]] (Std.Sat.Literal.negate s) = {t} ∧
      usefulUnits [[s, t]] (Std.Sat.Literal.negate t) = {s} := by
  have hl2 : IsKCNF 2 ([[s, t]] : CheckingTree V) := by
    simp only [isKCNF_cons, isKCNF_nil, List.length_cons, List.length_nil, Nat.reduceAdd, le_refl,
      and_true]
  have hts_cons : IsLiteralConsistent [Std.Sat.Literal.negate s, t] := by
    rw [isLiteralConsistent_cons_iff, isLiteralConsistent_cons_iff]
    refine ⟨?_, ⟨by simp, isLiteralConsistent_nil⟩⟩
    rw [negate_negate, List.mem_singleton]
    exact hst
  have hst_cons : IsLiteralConsistent [Std.Sat.Literal.negate t, s] := by
    rw [isLiteralConsistent_cons_iff, isLiteralConsistent_cons_iff]
    refine ⟨?_, ⟨by simp, isLiteralConsistent_nil⟩⟩
    rw [negate_negate, List.mem_singleton]
    exact hst.symm
  constructor
  · ext u
    rw [mem_usefulUnits_iff_satisfiable hl2, Finset.mem_singleton]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl, σ, _, hns, hu⟩
      · rw [Literal.eval_negate, hu] at hns
        cases hns
      · rfl
    · intro hu
      subst u
      obtain ⟨σ, hσ⟩ := hts_cons.exists_assignment
      have hnsσ := hσ _ List.mem_cons_self
      have htσ := hσ t (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      refine ⟨Or.inr rfl, σ, ?_, (Literal.eval_eq_true_iff σ _).mpr hnsσ,
        (Literal.eval_eq_true_iff σ t).mpr htσ⟩
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Bool.or_eq_true, Literal.eval_eq_true_iff]
      exact Or.inr htσ
  · ext u
    rw [mem_usefulUnits_iff_satisfiable hl2, Finset.mem_singleton]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl, σ, _, hnt, hu⟩
      · rfl
      · rw [Literal.eval_negate, hu] at hnt
        cases hnt
    · intro hu
      subst u
      obtain ⟨σ, hσ⟩ := hst_cons.exists_assignment
      have hntσ := hσ _ List.mem_cons_self
      have hsσ := hσ s (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      refine ⟨Or.inl rfl, σ, ?_, (Literal.eval_eq_true_iff σ _).mpr hntσ,
        (Literal.eval_eq_true_iff σ s).mpr hsσ⟩
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Bool.or_eq_true, Literal.eval_eq_true_iff]
      exact Or.inl hsσ

/-- **Main Section 4 Counterexample Theorem** (`main.tex:164-192`): under the assumptions of
Section 4, `D(T, {c, α})` is satisfiable and `(c, α)` is not a contradiction pair of `T`, yet
Step 3 removes both `s` and `t` from `α`'s useful units so that Step 7 deletes `α` and Algorithm 1
falsely rejects `D(T, {c, α})` (both under simultaneous Step 3 and under every complete sequential
Step 3 pair schedule). -/
theorem section4_alg1_falsely_rejects_destroyedTree [DecidableEq V]
    {s t c r α : Literal V} {mid : List (Clause V)}
    (hall : ∀ P, IsLongPath (section4Tree s t c r mid) P → c ∈ P ∧ α ∈ P)
    (hs_nt : ¬ IsContradictionPair (section4Tree s t c r mid) s (Std.Sat.Literal.negate t))
    (ht_ns : ¬ IsContradictionPair (section4Tree s t c r mid) t (Std.Sat.Literal.negate s))
    (hr_ne : r ≠ Std.Sat.Literal.negate c ∧ r ≠ Std.Sat.Literal.negate α)
    (hα_l3 : ∀ cl ∈ destroyTree mid {c, α}, α ∈ cl → cl.length = 3)
    (hα_ne_r : α ≠ r) :
    let T := section4Tree s t c r mid
    let D := destroyTree T {c, α}
    ¬ IsContradictionPair T c α ∧
      D.Satisfiable ∧
      HasZeroUsefulUnitLayer (layers12 D) (alg1Step3 T D α) ∧
      ¬ alg1AcceptsDestroyed T {c, α} ∧
      ∀ sched : List (Literal V × Literal V),
        (∀ x y, AreStep3Compatible T D x y → (x, y) ∈ sched ∨ (y, x) ∈ sched) →
          ¬ (alg1PruneWith D (alg1Step3Seq (usefulUnits (layers12 D)) sched)).Satisfiable := by
  intro T D
  obtain ⟨P₁, hP₁, hs₁, hnt₁⟩ := (not_isContradictionPair_iff T s _).mp hs_nt
  obtain ⟨hnc_cα, hDsat, -⟩ :=
    section4_satisfiable_and_not_contraPair (a := c) (b := c) ⟨P₁, hP₁⟩ hall
  obtain ⟨hnc_αns, hnc_αnt, -, -, hs_not, ht_not, -⟩ :=
    section4_non_contradiction_and_distinct hall hs_nt ht_ns
  have hDshape : D = [[s, t]] ++ destroyTree mid {c, α} ++
      [[Std.Sat.Literal.negate s, Std.Sat.Literal.negate t, r]] :=
    section4_destroyed_shape hall hs_nt ht_ns hr_ne
  -- Step 1: `[s, t]` belongs to `layers12 D`, while `[s̄, t̄, r]` is the final layer of `layers3
  -- D`.
  have hst_mem_l2 : [s, t] ∈ layers12 D := by
    rw [mem_layers12_iff, hDshape]
    exact ⟨by simp, by simp, by simp⟩
  have hl3_shape : layers3 D =
      layers3 (destroyTree mid {c, α}) ++
        [[Std.Sat.Literal.negate s, Std.Sat.Literal.negate t, r]] := by
    rw [hDshape, layers3_append, layers3_append,
      layers3_cons_of_ne [s, t] [] (by simp), layers3_nil, List.nil_append,
      layers3_cons_of_eq _ [] (by simp), layers3_nil]
  -- Step 2: Every occurrence of `α` in `D` lies in `layers3 (destroyTree mid {c, α})`, which is
  -- at an index strictly smaller than the final index `(layers3 (destroyTree mid {c, α})).length`
  -- of `[s̄, t̄, r]` in `layers3 D`.
  have hα_not_first : α ∉ ([s, t] : Clause V) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hs_not (Or.inr h.symm), fun h => ht_not (Or.inr h.symm)⟩
  have hα_not_last : α ∉ ([Std.Sat.Literal.negate s, Std.Sat.Literal.negate t, r] : Clause V) := by
    obtain ⟨-, hα₁⟩ := hall P₁ hP₁
    obtain ⟨P₂, hP₂, ht₂, -⟩ := (not_isContradictionPair_iff T t _).mp ht_ns
    obtain ⟨-, hα₂⟩ := hall P₂ hP₂
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hP₁.2 α hα₁ s hs₁ h, fun h => hP₂.2 α hα₂ t ht₂ h, hα_ne_r⟩
  -- Step 3: If `α` occurs in any clause of `D`, then `AreStep3Compatible T D α s̄` and
  -- `AreStep3Compatible T D α t̄` hold, so neither `s` nor `t` is in `alg1Step3 T D α`.
  have hzero_of_α_mem : (∃ cl ∈ destroyTree mid {c, α}, α ∈ cl) →
      HasZeroUsefulUnitLayer (layers12 D) (alg1Step3 T D α) := by
    rintro ⟨cl, hcl_mid, hα_cl⟩
    have hcl_l3 : cl ∈ layers3 (destroyTree mid {c, α}) :=
      (mem_layers3_iff _ cl).mpr ⟨hcl_mid, hα_l3 cl hcl_mid hα_cl⟩
    obtain ⟨i, hi_mid, rfl⟩ := List.getElem_of_mem hcl_l3
    let j := (layers3 (destroyTree mid {c, α})).length
    have hi_D : i < (layers3 D).length := by
      rw [hl3_shape, List.length_append, List.length_singleton]
      omega
    have hj_D : j < (layers3 D).length := by
      rw [hl3_shape, List.length_append, List.length_singleton]
      omega
    have hget_i : (layers3 D)[i] = (layers3 (destroyTree mid {c, α}))[i] := by
      simp only [hl3_shape, List.getElem_append_left hi_mid]
    have hget_j : (layers3 D)[j] = [Std.Sat.Literal.negate s, Std.Sat.Literal.negate t, r] := by
      simp only [j, hl3_shape, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_singleton]
    have hcomp_ns : AreStep3Compatible T D α (Std.Sat.Literal.negate s) :=
      ⟨i, j, hi_D, hj_D, by omega, hget_i ▸ hα_cl, hget_j ▸ by simp, hnc_αns⟩
    have hcomp_nt : AreStep3Compatible T D α (Std.Sat.Literal.negate t) :=
      ⟨i, j, hi_D, hj_D, by omega, hget_i ▸ hα_cl, hget_j ▸ by simp, hnc_αnt⟩
    refine ⟨[s, t], hst_mem_l2, fun u hu hmem => ?_⟩
    have hl2_two : IsKCNF 2 (layers12 D) := isTwoCNF_layers12 D
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · have hs_in := ((mem_alg1Step3_iff T D α u).mp hmem).2 _ hcomp_ns
      have hs_not_in : u ∉ usefulUnits (layers12 D) (Std.Sat.Literal.negate u) := by
        have h := negate_notMem_usefulUnits hl2_two (Std.Sat.Literal.negate u)
        rwa [negate_negate] at h
      exact hs_not_in hs_in
    · have ht_in := ((mem_alg1Step3_iff T D α u).mp hmem).2 _ hcomp_nt
      have ht_not_in : u ∉ usefulUnits (layers12 D) (Std.Sat.Literal.negate u) := by
        have h := negate_notMem_usefulUnits hl2_two (Std.Sat.Literal.negate u)
        rwa [negate_negate] at h
      exact ht_not_in ht_in
  -- Obtain a witness clause in `destroyTree mid {c, α}` containing `α` from `D.Satisfiable`.
  obtain ⟨P₀, hP₀⟩ := (exists_isLongPath_iff_satisfiable D).mpr hDsat
  have hα_P₀ : α ∈ P₀ := (hall P₀ hP₀.of_destroyTree).2
  have hex_α_mid : ∃ cl ∈ destroyTree mid {c, α}, α ∈ cl := by
    have hflat := hP₀.mem_flatten hα_P₀
    rw [hDshape] at hflat
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hflat
    rcases hflat with (hfirst | hmid) | hlast
    · exact absurd hfirst hα_not_first
    · exact List.mem_flatten.mp hmid
    · exact absurd hlast hα_not_last
  have hzero : HasZeroUsefulUnitLayer (layers12 D) (alg1Step3 T D α) :=
    hzero_of_α_mem hex_α_mid
  -- Step 4: Show `alg1Prune T D` has no long paths because `α` is absent from every layer of
  -- `alg1Prune T D`, contradicting `hall`.
  have hprune_unsat : ¬ alg1AcceptsDestroyed T {c, α} := by
    rw [alg1AcceptsDestroyed_iff, ← exists_isLongPath_iff_satisfiable]
    rintro ⟨P, hP⟩
    have hP_D : IsLongPath D P := hP.of_alg1PruneWith
    have hαP : α ∈ P := (hall P hP_D.of_destroyTree).2
    have hα_only_3 : ∀ cl ∈ D, α ∈ cl → cl.length = 3 := by
      intro cl hclD hαcl
      rw [hDshape] at hclD
      simp only [List.mem_append, List.mem_singleton] at hclD
      rcases hclD with (rfl | hcl_mid) | rfl
      · exact absurd hαcl hα_not_first
      · exact hα_l3 cl hcl_mid hαcl
      · exact absurd hαcl hα_not_last
    exact not_mem_flatten_alg1Prune_of_zero hzero hα_only_3 (hP.mem_flatten hαP)
  refine ⟨hnc_cα, hDsat, hzero, hprune_unsat, fun sched hcover hsat_seq => ?_⟩
  exact hprune_unsat ((alg1AcceptsDestroyed_iff T {c, α}).mpr
    (satisfiable_alg1PruneWith_mono (alg1Step3Seq_subset_alg1Step3 hcover) hsat_seq))

/-- **Clause-addition failure on $a \lor b \lor c$** (`main.tex:173-193`): when $(a, \alpha)$ and
$(b, \alpha)$ are contradiction pairs of $T$ and Algorithm 1 falsely marks $(c, \alpha)$ as a
contradiction pair, any candidate contradiction-pair set `R` containing `contradictionPairSet T`
and pairs rejected by Algorithm 1 marks `(v, α)` for **all** `v ∈ [a, b, c]`, blocking every long
path of the satisfiable extension `T ++ [[a, b, c]]`. -/
theorem section4_contradiction_pairs_block_added_clause [DecidableEq V]
    {s t c r a b α : Literal V} {mid : List (Clause V)}
    (haα : IsContradictionPair (section4Tree s t c r mid) a α)
    (hbα : IsContradictionPair (section4Tree s t c r mid) b α)
    (hall : ∀ P, IsLongPath (section4Tree s t c r mid) P → c ∈ P ∧ α ∈ P)
    (hs_nt : ¬ IsContradictionPair (section4Tree s t c r mid) s (Std.Sat.Literal.negate t))
    (ht_ns : ¬ IsContradictionPair (section4Tree s t c r mid) t (Std.Sat.Literal.negate s))
    (hr_ne : r ≠ Std.Sat.Literal.negate c ∧ r ≠ Std.Sat.Literal.negate α)
    (hα_l3 : ∀ cl ∈ destroyTree mid {c, α}, α ∈ cl → cl.length = 3)
    (hα_ne_r : α ≠ r)
    {R : Set (Sym2 (Literal V))}
    (hR_base : contradictionPairSet (section4Tree s t c r mid) ⊆ R)
    (hR_alg1 : ∀ x y, ¬ alg1AcceptsDestroyed (section4Tree s t c r mid) {x, y} → s(x, y) ∈ R) :
    let T := section4Tree s t c r mid
    (T ++ [[a, b, c]]).Satisfiable ∧
      (∀ v ∈ ([a, b, c] : Clause V), s(v, α) ∈ R) ∧
      (∀ P', IsLongPath (T ++ [[a, b, c]]) P' → ∃ u ∈ P', ∃ w ∈ P', s(u, w) ∈ R) := by
  intro T
  obtain ⟨P₁, hP₁, -, -⟩ := (not_isContradictionPair_iff T s _).mp hs_nt
  obtain ⟨-, -, hText_sat⟩ :=
    section4_satisfiable_and_not_contraPair (a := a) (b := b) ⟨P₁, hP₁⟩ hall
  obtain ⟨-, -, -, hreject_cα, -⟩ :=
    section4_alg1_falsely_rejects_destroyedTree hall hs_nt ht_ns hr_ne hα_l3 hα_ne_r
  have hall_v : ∀ v ∈ ([a, b, c] : Clause V), s(v, α) ∈ R := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | hv | hv <;> subst v
    · exact hR_base ((mem_contradictionPairSet T a α).mpr haα)
    · exact hR_base ((mem_contradictionPairSet T b α).mpr hbα)
    · exact hR_alg1 c α hreject_cα
  refine ⟨hText_sat, hall_v, fun P' hP' => ?_⟩
  obtain ⟨P, v, rfl, hP, hvc⟩ := hP'.of_append_singleton
  have hαP : α ∈ P := (hall P hP).2
  exact ⟨v, List.mem_append_right P (List.mem_singleton.mpr rfl),
    α, List.mem_append_left [v] hαP, hall_v v hvc⟩

end GeneralSchema

/-! ### Part 2: Explicit Unconditional Infinite Family of Satisfiable 3-SAT Counterexamples
(`main.tex:95, 99, 195, 214`) -/

section InfiniteFamily

/-- Fixed positive literals used in the concrete infinite 3-SAT counterexample family. -/
def litS : Literal ℕ := (0, true)

/-- Literal `t` on variable `1`. -/
def litT : Literal ℕ := (1, true)

/-- Literal `c` on variable `2`. -/
def litC : Literal ℕ := (2, true)

/-- Literal `r` on variable `3`. -/
def litR : Literal ℕ := (3, true)

/-- Literal `α` on variable `4`. -/
def litAlpha : Literal ℕ := (4, true)

/-- Companion forced literal `β` on variable `5` (whose negation `β̄` never occurs in the tree). -/
def litBeta : Literal ℕ := (5, true)

/-- Literal `a` (`p`) on variable `6`, forced `false` across all satisfying assignments. -/
def litA : Literal ℕ := (6, true)

/-- Literal `b` (`q`) on variable `7`, forced `false` across all satisfying assignments. -/
def litB : Literal ℕ := (7, true)

/-- Four 3-literal clauses `(x̄ ∨ ±y ∨ ±z)` on variables `(x, 8, 9)` forcing `x = false` in every
satisfying assignment while keeping exact clause width `3`. -/
def forceFalseGadget (x : ℕ) : List (Clause ℕ) :=
  [[(x, false), (8, true), (9, true)],
   [(x, false), (8, true), (9, false)],
   [(x, false), (8, false), (9, true)],
   [(x, false), (8, false), (9, false)]]

/-- Every long path of a checking tree containing `forceFalseGadget x` must contain `(x, false)`. -/
private theorem neg_mem_of_forceFalseGadget {T : CheckingTree ℕ} {P : List (Literal ℕ)} {x : ℕ}
    (hP : IsLongPath T P) (hsub : ∀ cl ∈ forceFalseGadget x, cl ∈ T) :
    (x, false) ∈ P := by
  by_contra hnx
  obtain ⟨u₁, hu₁, hu₁P⟩ :=
    hP.exists_mem_of_mem (hsub [(x, false), (8, true), (9, true)] (by simp [forceFalseGadget]))
  obtain ⟨u₂, hu₂, hu₂P⟩ :=
    hP.exists_mem_of_mem (hsub [(x, false), (8, true), (9, false)] (by simp [forceFalseGadget]))
  obtain ⟨u₃, hu₃, hu₃P⟩ :=
    hP.exists_mem_of_mem (hsub [(x, false), (8, false), (9, true)] (by simp [forceFalseGadget]))
  obtain ⟨u₄, hu₄, hu₄P⟩ :=
    hP.exists_mem_of_mem (hsub [(x, false), (8, false), (9, false)] (by simp [forceFalseGadget]))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu₁ hu₂ hu₃ hu₄
  have hy_true : (8, true) ∈ P := by
    rcases hu₁ with rfl | rfl | rfl
    · exact absurd hu₁P hnx
    · exact hu₁P
    · rcases hu₂ with rfl | rfl | rfl
      · exact absurd hu₂P hnx
      · exact hu₂P
      · exact absurd hu₂P (hP.2.negate_notMem hu₁P)
  have hz_true : (9, true) ∈ P := by
    rcases hu₃ with rfl | rfl | rfl
    · exact absurd hu₃P hnx
    · exact absurd hu₃P (hP.2.negate_notMem hy_true)
    · exact hu₃P
  rcases hu₄ with rfl | rfl | rfl
  · exact hnx hu₄P
  · exact hP.2.negate_notMem hy_true hu₄P
  · exact hP.2.negate_notMem hz_true hu₄P

/-- Deleting `(x, false)` from `forceFalseGadget x` leaves four unsatisfiable 2-clauses on
variables `8` and `9`. -/
private theorem not_satisfiable_destroy_forceFalseGadget {S : Finset (Literal ℕ)} {x : ℕ}
    (hx : (x, true) ∈ S) (h8t : (8, true) ∉ S) (h8f : (8, false) ∉ S)
    (h9t : (9, true) ∉ S) (h9f : (9, false) ∉ S) :
    ¬ (destroyTree (forceFalseGadget x) S).Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hcl_eval : ∀ (b8 b9 : Bool),
      [(x, false), (8, b8), (9, b9)] ∈ forceFalseGadget x →
      Std.Sat.Literal.negate (8, b8) ∉ S →
      Std.Sat.Literal.negate (9, b9) ∉ S →
      Clause.eval σ [(8, b8), (9, b9)] = true := by
    intro b8 b9 hmem hb8 hb9
    have hc : destroyClause S [(x, false), (8, b8), (9, b9)] ∈
        destroyTree (forceFalseGadget x) S :=
      List.mem_map.mpr ⟨_, hmem, rfl⟩
    have hnx : Std.Sat.Literal.negate (x, false) ∈ S := by
      simpa only [Std.Sat.Literal.negate, Bool.not_false] using hx
    have heq : destroyClause S [(x, false), (8, b8), (9, b9)] = [(8, b8), (9, b9)] := by
      simp only [destroyClause_cons, destroyClause_nil, hnx, hb8, hb9, not_false_eq_true,
        not_true_eq_false, ↓reduceIte]
    exact heq ▸ (CNF.eval_eq_true_iff σ _).mp hσ _ hc
  have h1 := hcl_eval true true (by simp [forceFalseGadget])
    (by simpa [Std.Sat.Literal.negate] using h8f) (by simpa [Std.Sat.Literal.negate] using h9f)
  have h2 := hcl_eval true false (by simp [forceFalseGadget])
    (by simpa [Std.Sat.Literal.negate] using h8f) (by simpa [Std.Sat.Literal.negate] using h9t)
  have h3 := hcl_eval false true (by simp [forceFalseGadget])
    (by simpa [Std.Sat.Literal.negate] using h8t) (by simpa [Std.Sat.Literal.negate] using h9f)
  have h4 := hcl_eval false false (by simp [forceFalseGadget])
    (by simpa [Std.Sat.Literal.negate] using h8t) (by simpa [Std.Sat.Literal.negate] using h9t)
  simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk] at h1 h2 h3 h4
  cases hσ8 : σ 8 <;> cases hσ9 : σ 9 <;> simp_all

/-- Middle clauses $C_1, \dots, C_m$ of the `n`-th counterexample checking tree (`main.tex:195`). -/
def counterexampleMid (n : ℕ) : CheckingTree ℕ :=
  forceFalseGadget 6 ++ forceFalseGadget 7 ++
    [[litC, litA, litB], [litAlpha, litA, litB], [litBeta, litA, litB]] ++
    (List.range n).map fun k => [(10 + k, true), litA, litB]

/-- The `n`-th counterexample checking tree `T_n` (`main.tex:166-172, 195`). -/
def counterexampleTree (n : ℕ) : CheckingTree ℕ :=
  section4Tree litS litT litC litR (counterexampleMid n)

/-- The `n`-th satisfiable 3-CNF counterexample formula `T_n ++ [[a, b, c]]` (`main.tex:173, 195`).
-/
def counterexampleCNF (n : ℕ) : CNF ℕ :=
  counterexampleTree n ++ [[litA, litB, litC]]

/-- Every clause of `counterexampleMid n` has exact width `3`. -/
theorem length_eq_three_of_mem_counterexampleMid (n : ℕ) {cl : Clause ℕ}
    (hcl : cl ∈ counterexampleMid n) : cl.length = 3 := by
  simp only [counterexampleMid, forceFalseGadget, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hcl
  rcases hcl with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
    ⟨k, -, rfl⟩ <;> rfl

/-- Neither `c̄`, `ᾱ`, nor `β̄` occurs in any clause of `counterexampleMid n`. -/
theorem destroyTree_counterexampleMid_subset (n : ℕ) {S : Finset (Literal ℕ)}
    (hS : S ⊆ {litC, litAlpha, litBeta}) :
    destroyTree (counterexampleMid n) S = counterexampleMid n := by
  suffices ∀ cl ∈ counterexampleMid n, destroyClause S cl = cl by
    exact (List.map_congr_left this).trans (List.map_id _)
  intro cl hcl
  have hkeep : ∀ m ∈ cl, Std.Sat.Literal.negate m ∉ S := by
    intro m hm hmS
    have hm3 := hS hmS
    simp only [Finset.mem_insert, Finset.mem_singleton, litC, litAlpha, litBeta] at hm3
    simp only [counterexampleMid, forceFalseGadget, litC, litA, litB, litAlpha, litBeta,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hcl
    rcases hcl with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      ⟨k, -, rfl⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl | rfl <;>
      simp only [Std.Sat.Literal.negate, Bool.not_true, Bool.not_false, Prod.mk.injEq,
        reduceCtorEq, and_false, and_true, or_false] at hm3 <;>
      omega
  exact destroyClause_eq_self_of_forall_notMem hkeep

/-- Explicit satisfying truth assignment `σ₁` (`sVal = true`) and `σ₂` (`sVal = false`)
(`main.tex:189`). -/
private def assignST (sVal : Bool) (v : ℕ) : Bool :=
  if v = 0 then sVal
  else if v = 1 then !sVal
  else decide (v = 2 ∨ v = 4 ∨ v = 5 ∨ 10 ≤ v)

/-- `assignST sVal` satisfies `counterexampleTree n`. -/
private theorem eval_counterexampleTree_assignST (n : ℕ) (sVal : Bool) :
    (counterexampleTree n).eval (assignST sVal) = true := by
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  simp only [counterexampleTree, section4Tree, counterexampleMid, forceFalseGadget, litS, litT,
    litC, litR, litAlpha, litBeta, litA, litB, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, List.mem_range] at hcl
  rcases hcl with ((rfl | (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
      (rfl | rfl | rfl)) | ⟨k, -, rfl⟩) | rfl)
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · cases sVal <;> decide
  · rw [Clause.eval_eq_true_iff]
    refine ⟨(10 + k, true), List.mem_cons_self, ?_⟩
    simp only [assignST]
    split_ifs with h0 h1
    · omega
    · omega
    · simp only [decide_eq_true_eq]
      exact Or.inr (Or.inr (Or.inr (by omega)))
  · cases sVal <;> decide

/-- Constructive long path of `counterexampleTree n` realizing `(s, t̄)` (`sVal = true`) or
`(t, s̄)` (`sVal = false`). -/
private theorem exists_longPath_counterexampleTree_pair (n : ℕ) :
    (∃ P, IsLongPath (counterexampleTree n) P ∧
      litS ∈ P ∧ Std.Sat.Literal.negate litT ∈ P) ∧
    (∃ P, IsLongPath (counterexampleTree n) P ∧
      litT ∈ P ∧ Std.Sat.Literal.negate litS ∈ P) := by
  have hmid : ∀ sVal : Bool, ∃ Pmid,
      List.Forall₂ (· ∈ ·) Pmid (counterexampleMid n) ∧
        ∀ u ∈ Pmid, assignST sVal u.1 = u.2 := by
    intro sVal
    have heval : (counterexampleMid n).eval (assignST sVal) = true := by
      have hall := eval_counterexampleTree_assignST n sVal
      simp only [counterexampleTree, section4Tree, CNF.eval_append, Bool.and_eq_true] at hall
      exact hall.1.2
    have hbuild : ∀ cs : CheckingTree ℕ, cs.eval (assignST sVal) = true →
        ∃ P, List.Forall₂ (· ∈ ·) P cs ∧ ∀ u ∈ P, assignST sVal u.1 = u.2 := by
      intro cs hcs
      induction cs with
      | nil => exact ⟨[], .nil, by simp⟩
      | cons c rest ih =>
        rw [CNF.eval_cons, Bool.and_eq_true] at hcs
        obtain ⟨u, huc, hu⟩ := (Clause.eval_eq_true_iff _ c).mp hcs.1
        obtain ⟨P', hfor', hP'⟩ := ih hcs.2
        refine ⟨u :: P', .cons huc hfor', fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hu
        · exact hP' w hw'
    exact hbuild (counterexampleMid n) heval
  constructor
  · obtain ⟨Pmid, hfor, hσ⟩ := hmid true
    let P := [litS] ++ Pmid ++ [Std.Sat.Literal.negate litT]
    have hforP : List.Forall₂ (· ∈ ·) P (counterexampleTree n) :=
      List.rel_append (List.rel_append (.cons (by simp) .nil) hfor)
        (.cons (by simp) .nil)
    have hconsP : IsLiteralConsistent P := by
      refine isLiteralConsistent_of_eval (σ := assignST true) fun u hu => ?_
      simp only [P, List.mem_append, List.mem_singleton] at hu
      rcases hu with (rfl | hum) | rfl
      · rfl
      · exact hσ u hum
      · rfl
    exact ⟨P, ⟨hforP, hconsP⟩, by simp [P], by simp [P]⟩
  · obtain ⟨Pmid, hfor, hσ⟩ := hmid false
    let P := [litT] ++ Pmid ++ [Std.Sat.Literal.negate litS]
    have hforP : List.Forall₂ (· ∈ ·) P (counterexampleTree n) :=
      List.rel_append (List.rel_append (.cons (by simp) .nil) hfor)
        (.cons (by simp) .nil)
    have hconsP : IsLiteralConsistent P := by
      refine isLiteralConsistent_of_eval (σ := assignST false) fun u hu => ?_
      simp only [P, List.mem_append, List.mem_singleton] at hu
      rcases hu with (rfl | hum) | rfl
      · rfl
      · exact hσ u hum
      · rfl
    exact ⟨P, ⟨hforP, hconsP⟩, by simp [P], by simp [P]⟩

/-- Every long path of `counterexampleTree n` contains `(6, false)`, `(7, false)`, `c`, `α`, and
`β`. -/
theorem forall_isLongPath_counterexampleTree (n : ℕ) {P : List (Literal ℕ)}
    (hP : IsLongPath (counterexampleTree n) P) :
    (6, false) ∈ P ∧ (7, false) ∈ P ∧ litC ∈ P ∧ litAlpha ∈ P ∧ litBeta ∈ P := by
  have h6 : (6, false) ∈ P := by
    refine neg_mem_of_forceFalseGadget hP fun cl hcl => ?_
    simp only [counterexampleTree, section4Tree, counterexampleMid, List.mem_append]
    exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hcl))))
  have h7 : (7, false) ∈ P := by
    refine neg_mem_of_forceFalseGadget hP fun cl hcl => ?_
    simp only [counterexampleTree, section4Tree, counterexampleMid, List.mem_append]
    exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hcl))))
  have hpick : ∀ x : Literal ℕ, [x, litA, litB] ∈ counterexampleTree n → x ∈ P := by
    intro x hx
    obtain ⟨u, hux, huP⟩ := hP.exists_mem_of_mem hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hux
    rcases hux with rfl | rfl | rfl
    · exact huP
    · exact absurd h6 (hP.2.negate_notMem huP)
    · exact absurd h7 (hP.2.negate_notMem huP)
  refine ⟨h6, h7, hpick litC ?_, hpick litAlpha ?_, hpick litBeta ?_⟩ <;>
    simp [counterexampleTree, section4Tree, counterexampleMid]

/-- **Joint Non-Vacuity Theorem**: for every `n : ℕ`, `counterexampleTree n` simultaneously
satisfies every standing and structural hypothesis of the Section 4 counterexample schema. -/
theorem counterexampleTree_satisfies_section4_hypotheses (n : ℕ) :
    IsThreeCNF (counterexampleMid n) ∧
      IsContradictionPair (counterexampleTree n) litA litAlpha ∧
      IsContradictionPair (counterexampleTree n) litB litAlpha ∧
      (∀ P, IsLongPath (counterexampleTree n) P → litC ∈ P ∧ litAlpha ∈ P) ∧
      ¬ IsContradictionPair (counterexampleTree n) litS (Std.Sat.Literal.negate litT) ∧
      ¬ IsContradictionPair (counterexampleTree n) litT (Std.Sat.Literal.negate litS) ∧
      (litR ≠ Std.Sat.Literal.negate litC ∧ litR ≠ Std.Sat.Literal.negate litAlpha) ∧
      (∀ cl ∈ destroyTree (counterexampleMid n) {litC, litAlpha},
        litAlpha ∈ cl → cl.length = 3) ∧
      litAlpha ≠ litR := by
  obtain ⟨hP_st, hP_ts⟩ := exists_longPath_counterexampleTree_pair n
  refine ⟨fun cl hcl => (length_eq_three_of_mem_counterexampleMid n hcl).le, ?_, ?_, ?_,
    (not_isContradictionPair_iff _ _ _).mpr hP_st,
    (not_isContradictionPair_iff _ _ _).mpr hP_ts, ⟨by decide, by decide⟩, ?_, by decide⟩
  · rw [isContradictionPair_iff_isIndirectContradictionPair]
    rintro ⟨P, hP, ha, -⟩
    have h6 := (forall_isLongPath_counterexampleTree n hP).1
    exact hP.2.negate_notMem ha h6
  · rw [isContradictionPair_iff_isIndirectContradictionPair]
    rintro ⟨P, hP, hb, -⟩
    have h7 := (forall_isLongPath_counterexampleTree n hP).2.1
    exact hP.2.negate_notMem hb h7
  · intro P hP
    have hall := forall_isLongPath_counterexampleTree n hP
    exact ⟨hall.2.2.1, hall.2.2.2.1⟩
  · intro cl hcl _
    rw [destroyTree_counterexampleMid_subset n (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))] at hcl
    exact length_eq_three_of_mem_counterexampleMid n hcl

/-- Every `counterexampleCNF n` is a genuine satisfiable 3-SAT instance
(`counterexampleCNF n ∈ ThreeSAT`). -/
theorem counterexampleCNF_mem_threeSAT (n : ℕ) : counterexampleCNF n ∈ ThreeSAT := by
  obtain ⟨hmid3, -, -, hall, hs_nt, -, -, -, -⟩ :=
    counterexampleTree_satisfies_section4_hypotheses n
  obtain ⟨P₁, hP₁, -, -⟩ := (not_isContradictionPair_iff _ _ _).mp hs_nt
  obtain ⟨-, -, hsat⟩ :=
    section4_satisfiable_and_not_contraPair (a := litA) (b := litB) ⟨P₁, hP₁⟩ hall
  refine ⟨?_, hsat⟩
  change IsThreeCNF (counterexampleCNF n)
  rw [counterexampleCNF, isThreeCNF_append]
  refine ⟨isThreeCNF_section4Tree hmid3, ?_⟩
  simp only [isThreeCNF_cons, isThreeCNF_nil, List.length_cons, List.length_nil]
  decide

/-- For every `n : ℕ`, Du's extension test `duAcceptsExtension` rejects `(counterexampleTree n)`
with final clause `[litA, litB, litC]`. -/
theorem not_duAcceptsExtension_counterexampleTree (n : ℕ) :
    ¬ duAcceptsExtension (counterexampleTree n) [litA, litB, litC] := by
  let T := counterexampleTree n
  obtain ⟨-, -, -, hall, hs_nt, ht_ns, hr_ne, hα_l3, hα_ne_r⟩ :=
    counterexampleTree_satisfies_section4_hypotheses n
  rw [duAcceptsExtension_iff, not_not]
  -- Consider the two layers `[litAlpha, litA, litB]` and `[litBeta, litA, litB]` in
  -- `T ++ [[litA, litB, litC]]`.
  have hc₁ : [litAlpha, litA, litB] ∈ T ++ [[litA, litB, litC]] := by
    simp [T, counterexampleTree, section4Tree, counterexampleMid]
  have hc₂ : [litBeta, litA, litB] ∈ T ++ [[litA, litB, litC]] := by
    simp [T, counterexampleTree, section4Tree, counterexampleMid]
  refine ⟨[litAlpha, litA, litB], hc₁, [litBeta, litA, litB], hc₂, fun u hu w hw => ?_⟩
  -- Any pair containing `litA` or `litB` is already a genuine contradiction pair of `T`.
  have hno_A : ∀ z, IsContradictionPair T litA z ∧ IsContradictionPair T z litA := by
    intro z
    have h : IsContradictionPair T litA z := by
      rw [isContradictionPair_iff_isIndirectContradictionPair]
      rintro ⟨P, hP, ha, -⟩
      exact hP.2.negate_notMem ha (forall_isLongPath_counterexampleTree n hP).1
    exact ⟨h, (isContradictionPair_comm T litA z).mp h⟩
  have hno_B : ∀ z, IsContradictionPair T litB z ∧ IsContradictionPair T z litB := by
    intro z
    have h : IsContradictionPair T litB z := by
      rw [isContradictionPair_iff_isIndirectContradictionPair]
      rintro ⟨P, hP, hb, -⟩
      exact hP.2.negate_notMem hb (forall_isLongPath_counterexampleTree n hP).2.1
    exact ⟨h, (isContradictionPair_comm T litB z).mp h⟩
  rw [duMarksContraPair_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hw
  rcases hu with rfl | rfl | rfl
  · rcases hw with rfl | rfl | rfl
    · -- Key pair `(litAlpha, litBeta)`: check all `v ∈ [litA, litB, litC]`!
      refine Or.inr fun v hv => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · -- `v = litA`: `destroyTree T {litAlpha, litBeta, litA}` is genuinely unsatisfiable.
        intro hacc
        have hsatD := satisfiable_destroyTree_of_alg1AcceptsDestroyed hacc
        refine not_satisfiable_destroy_forceFalseGadget (x := 6)
          (S := {litAlpha, litBeta, litA}) (by simp [litA]) (by decide) (by decide)
          (by decide) (by decide) ?_
        obtain ⟨σ, hσ⟩ := hsatD
        refine ⟨σ, (CNF.eval_eq_true_iff σ _).mpr fun d hd =>
          (CNF.eval_eq_true_iff σ _).mp hσ d ?_⟩
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hd
        refine List.mem_map.mpr ⟨cl, ?_, rfl⟩
        simp only [counterexampleTree, section4Tree, counterexampleMid, List.mem_append]
        exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hcl))))
      · -- `v = litB`: `destroyTree T {litAlpha, litBeta, litB}` is genuinely unsatisfiable.
        intro hacc
        have hsatD := satisfiable_destroyTree_of_alg1AcceptsDestroyed hacc
        refine not_satisfiable_destroy_forceFalseGadget (x := 7)
          (S := {litAlpha, litBeta, litB}) (by simp [litB]) (by decide) (by decide)
          (by decide) (by decide) ?_
        obtain ⟨σ, hσ⟩ := hsatD
        refine ⟨σ, (CNF.eval_eq_true_iff σ _).mpr fun d hd =>
          (CNF.eval_eq_true_iff σ _).mp hσ d ?_⟩
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hd
        refine List.mem_map.mpr ⟨cl, ?_, rfl⟩
        simp only [counterexampleTree, section4Tree, counterexampleMid, List.mem_append]
        exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hcl))))
      · -- `v = litC`: since `β̄` never occurs in `T`,
        -- `destroyTree T {litAlpha, litBeta, litC} = destroyTree T {litC, litAlpha}`!
        have hDeq : destroyTree T {litAlpha, litBeta, litC} = destroyTree T {litC, litAlpha} := by
          have hmid_eq1 : destroyTree (counterexampleMid n) {litAlpha, litBeta, litC} =
              counterexampleMid n :=
            destroyTree_counterexampleMid_subset n (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl rfl)
          have hmid_eq2 : destroyTree (counterexampleMid n) {litC, litAlpha} =
              counterexampleMid n :=
            destroyTree_counterexampleMid_subset n (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl))
          have hfirst :
              destroyTree [[litS, litT, Std.Sat.Literal.negate litC]] {litAlpha, litBeta, litC} =
                destroyTree [[litS, litT, Std.Sat.Literal.negate litC]] {litC, litAlpha} := by
            decide
          have hlast :
              destroyTree [[Std.Sat.Literal.negate litS, Std.Sat.Literal.negate litT, litR]]
                  {litAlpha, litBeta, litC} =
                destroyTree [[Std.Sat.Literal.negate litS, Std.Sat.Literal.negate litT, litR]]
                  {litC, litAlpha} := by
            decide
          dsimp only [T, counterexampleTree, section4Tree]
          rw [destroyTree_append, destroyTree_append, destroyTree_append, destroyTree_append,
            hmid_eq1, hmid_eq2, hfirst, hlast]
        obtain ⟨-, -, -, hrej, -⟩ :=
          section4_alg1_falsely_rejects_destroyedTree hall hs_nt ht_ns hr_ne hα_l3 hα_ne_r
        rw [alg1AcceptsDestroyed_iff] at hrej ⊢
        rwa [hDeq]
    · exact Or.inl (hno_A litAlpha).2
    · exact Or.inl (hno_B litAlpha).2
  · exact Or.inl (hno_A w).1
  · exact Or.inl (hno_B w).1

/-- Executable `duStepDecide` outputs `false` on `counterexampleCNF n` for every `n : ℕ`. -/
theorem duStepDecide_counterexampleCNF_eq_false (n : ℕ) :
    duStepDecide (counterexampleCNF n) = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  rw [counterexampleCNF, duStepDecide_append_singleton_eq_true_iff] at htrue
  exact not_duAcceptsExtension_counterexampleTree n htrue.2

/-- The sequence `counterexampleCNF : ℕ → CNF ℕ` is injective (`(counterexampleCNF n).length =
14 + n`). -/
theorem counterexampleCNF_injective : Function.Injective counterexampleCNF := by
  intro m n hmn
  have hlen := congrArg List.length hmn
  simp only [counterexampleCNF, counterexampleTree, section4Tree, counterexampleMid,
    forceFalseGadget, List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range] at hlen
  omega

/-- **Infinite Family of Misclassified Satisfiable 3-SAT Instances** (`main.tex:95, 195`):
the set of satisfiable 3-CNF formulas on which `duStepDecide` outputs `false` is infinite. -/
theorem infinite_satisfiable_threeSAT_rejected :
    {φ : CNF ℕ | φ ∈ ThreeSAT ∧ duStepDecide φ = false}.Infinite := by
  refine (Set.infinite_range_of_injective counterexampleCNF_injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨counterexampleCNF_mem_threeSAT n, duStepDecide_counterexampleCNF_eq_false n⟩

/-- **Refutation of Correctness (`main.tex:99, 214`)**: `duStepDecide` does not decide `ThreeSAT`.
-/
theorem duStepDecide_not_decides_threeSAT :
    ¬ ∀ φ : CNF ℕ, (φ ∈ ThreeSAT ↔ duStepDecide φ = true) := by
  intro hdec
  have hmem := (hdec (counterexampleCNF 0)).mp (counterexampleCNF_mem_threeSAT 0)
  rw [duStepDecide_counterexampleCNF_eq_false 0] at hmem
  cases hmem

end InfiniteFamily

end Papers.arxiv_2404_04395
