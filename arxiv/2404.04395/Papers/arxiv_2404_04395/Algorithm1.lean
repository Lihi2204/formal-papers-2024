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

public import CslibFrontier.Computability.Complexity.Problems.TwoSAT
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
public import Papers.arxiv_2404_04395.Defs
import Mathlib.Data.List.Forall2

/-!
# Du's Algorithm 1: Useful Units, Step 3 Intersection, and Step 7 Deletion

This module formalizes Subsection 3.2 (`main.tex:153-162`) and the algorithmic pruning/decision
steps referenced in Section 3.1 and Section 4 (`main.tex:147-152, 189-191`) of
*"A Critique of Du's 'A Polynomial-Time Algorithm for 3-SAT'"* (`arXiv:2404.04395`).

## Main definitions

* `Papers.arxiv_2404_04395.layers12`, `Papers.arxiv_2404_04395.layers3`: the 1-or-2-literal
  sub-formula $\ell_2$ and 3-literal sub-formula $\ell_3$ of a destroyed checking tree
  (`main.tex:154-155`).
* `Papers.arxiv_2404_04395.usefulUnits`: computable finite set $U_x$ of literals in $\ell_2$
  belonging to a satisfying assignment of $\ell_2$ consistent with $x$, implemented via
  `Cslib.Complexity.TwoSAT.solve` (`main.tex:156`).
* `Papers.arxiv_2404_04395.AreStep3Compatible`, `Papers.arxiv_2404_04395.alg1Step3`,
  `Papers.arxiv_2404_04395.alg1Step3Seq`: simultaneous and sequential Step 3 intersection
  updates across non-contradicting pairs in distinct 3-unit layers (`main.tex:158-161`).
* `Papers.arxiv_2404_04395.HasZeroUsefulUnitLayer`, `Papers.arxiv_2404_04395.alg1PruneWith`,
  `Papers.arxiv_2404_04395.alg1Prune`, `Papers.arxiv_2404_04395.alg1AcceptsDestroyed`:
  Step 7 deletion of units in $\ell_3$ having zero useful units in some $\ell_2$ layer, and the
  resulting satisfiability decision (`main.tex:190-191`).
* `Papers.arxiv_2404_04395.longPaths`, `Papers.arxiv_2404_04395.isContradictionPairBool`,
  `Papers.arxiv_2404_04395.duMarksContraPair`, `Papers.arxiv_2404_04395.duAcceptsExtension`,
  `Papers.arxiv_2404_04395.duStepDecide`: executable layer-extension contradiction-pair update
  and 3-SAT decision step (`main.tex:147-152`).

## Main results

* `Papers.arxiv_2404_04395.twoSAT_mem_P`,
  `Papers.arxiv_2404_04395.mem_usefulUnits_iff_twoSAT`: $\mathrm{2\text{-}SAT} \in \mathrm{P}$,
  and $u \in U_x$ reduces directly to `TwoSAT` (`main.tex:156`).
* `Papers.arxiv_2404_04395.mem_usefulUnits_iff_satisfiable`,
  `Papers.arxiv_2404_04395.mem_usefulUnits_iff_isLongPath`: equivalence of the executable
  `TwoSAT.solve` definition of $U_x$ with both Boolean and long-path partial assignments
  (`main.tex:156`).
* `Papers.arxiv_2404_04395.alg1Step3Seq_subset_alg1Step3`: every sequential execution order of
  Step 3 that visits all compatible pairs produces useful-unit sets contained in `alg1Step3`, so
  Step 7 deletions hold independently of pair iteration order (`main.tex:160-161`).
-/

public section

namespace Papers.arxiv_2404_04395

open Cslib.Logic.PL Cslib.Complexity

/-! ### Layers $\ell_2$ and $\ell_3$ (`main.tex:154-155`) -/

section Layers

variable {V : Type*}

/-- $\ell_2$: the clauses of a destroyed checking tree `D` having `1` or `2` literals
(`main.tex:154`). -/
def layers12 (D : CheckingTree V) : CheckingTree V :=
  D.filter fun c => decide (1 ≤ c.length ∧ c.length ≤ 2)

/-- Membership in `layers12 D` (`main.tex:154`). -/
theorem mem_layers12_iff (D : CheckingTree V) (c : Clause V) :
    c ∈ layers12 D ↔ c ∈ D ∧ 1 ≤ c.length ∧ c.length ≤ 2 := by
  simp only [layers12, List.mem_filter, decide_eq_true_eq]

/-- Every clause in `layers12 D` has width at most `2` (`2-CNF`). -/
theorem isTwoCNF_layers12 (D : CheckingTree V) : IsKCNF 2 (layers12 D) := by
  intro c hc
  exact ((mem_layers12_iff D c).mp hc).2.2

/-- When every clause of `T` initially has 3 literals, `layers12 (destroyTree T S)` consists
precisely of the 1-or-2-literal clauses created by deleting at least one literal (`main.tex:154`).
-/
theorem mem_layers12_destroyTree_iff_deleted [DecidableEq V] {T : CheckingTree V}
    (h3 : ∀ c ∈ T, c.length = 3) (S : Finset (Literal V)) (c' : Clause V) :
    c' ∈ layers12 (destroyTree T S) ↔
      ∃ c ∈ T, c' = destroyClause S c ∧ 1 ≤ c'.length ∧ c'.length < c.length := by
  rw [mem_layers12_iff]
  constructor
  · rintro ⟨hcD, h1, h2⟩
    obtain ⟨c, hcT, rfl⟩ := List.mem_map.mp hcD
    refine ⟨c, hcT, rfl, h1, ?_⟩
    rw [h3 c hcT]
    omega
  · rintro ⟨c, hcT, rfl, h1, hlt⟩
    refine ⟨List.mem_map.mpr ⟨c, hcT, rfl⟩, h1, ?_⟩
    rw [h3 c hcT] at hlt
    omega

/-- $\ell_3$: the clauses of a destroyed checking tree `D` having `3` literals (`main.tex:155`). -/
def layers3 (D : CheckingTree V) : CheckingTree V :=
  D.filter fun c => decide (c.length = 3)

/-- Membership in `layers3 D` (`main.tex:155`). -/
theorem mem_layers3_iff (D : CheckingTree V) (c : Clause V) :
    c ∈ layers3 D ↔ c ∈ D ∧ c.length = 3 := by
  simp only [layers3, List.mem_filter, decide_eq_true_eq]

/-- `layers3` of the empty checking tree is empty. -/
@[simp]
theorem layers3_nil : layers3 ([] : CheckingTree V) = [] := by
  simp only [layers3, List.filter_nil]

/-- `layers3` distributes over `append`. -/
theorem layers3_append (D₁ D₂ : CheckingTree V) :
    layers3 (D₁ ++ D₂) = layers3 D₁ ++ layers3 D₂ := by
  simp only [layers3, List.filter_append]

/-- `layers3` drops a head clause whose length is not `3`. -/
theorem layers3_cons_of_ne (c : Clause V) (D : CheckingTree V) (hc : c.length ≠ 3) :
    layers3 (c :: D) = layers3 D := by
  simp only [layers3, List.filter_cons, decide_eq_true_eq, hc, ↓reduceIte]

/-- `layers3` keeps a head clause of length `3`. -/
theorem layers3_cons_of_eq (c : Clause V) (D : CheckingTree V) (hc : c.length = 3) :
    layers3 (c :: D) = c :: layers3 D := by
  simp only [layers3, List.filter_cons, decide_eq_true_eq, hc, ↓reduceIte]

end Layers

/-! ### Useful Units $U_x$ and 2-SAT Decidability (`main.tex:156`) -/

/-- `2-SAT ∈ P` under `encCNF`, recalled from `Cslib.Complexity.TwoSAT.mem_P` (`main.tex:156`). -/
theorem twoSAT_mem_P : Cslib.Complexity.TwoSAT ∈ P encCNF :=
  Cslib.Complexity.TwoSAT.mem_P

section UsefulUnits

variable {V : Type*} [DecidableEq V]

/-- Executable computation of the **useful units** $U_x$ of a literal `x` with respect to $\ell_2$:
the finite set of literals `u` occurring in $\ell_2$ for which `[[x], [u]] ++ l2` is satisfiable,
decided via `Cslib.Complexity.TwoSAT.solve` (`main.tex:156`). -/
def usefulUnits (l2 : CheckingTree V) (x : Literal V) : Finset (Literal V) :=
  l2.flatten.toFinset.filter fun u => Cslib.Complexity.TwoSAT.solve ([[x], [u]] ++ l2)

/-- Semantic characterization of `usefulUnits l2 x` when `l2` is a 2-CNF formula (`IsKCNF 2 l2`):
`u ∈ usefulUnits l2 x` iff `u` occurs in `l2` and some satisfying assignment `σ` of `l2` makes
both `x` and `u` evaluate to `true` (`main.tex:156`). -/
theorem mem_usefulUnits_iff_satisfiable {l2 : CheckingTree V} (hl2 : IsKCNF 2 l2)
    (x u : Literal V) :
    u ∈ usefulUnits l2 x ↔
      u ∈ l2.flatten ∧
        ∃ σ : V → Bool, l2.eval σ = true ∧ Literal.eval σ x = true ∧ Literal.eval σ u = true := by
  simp only [usefulUnits, Finset.mem_filter, List.mem_toFinset,
    Cslib.Complexity.TwoSAT.solve_eq_true_iff]
  have hwidth : ∀ c ∈ ([[x], [u]] ++ l2 : CNF V), c.length ≤ 2 := by
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl) | hcl2
    · simp
    · simp
    · exact hl2 c hcl2
  refine and_congr_right fun _ => ?_
  rw [iff_true_intro hwidth, true_and]
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Bool.or_false, Bool.and_true, Bool.and_eq_true] at hσ
    exact ⟨σ, hσ.2, hσ.1.1, hσ.1.2⟩
  · rintro ⟨σ, hl2σ, hxσ, huσ⟩
    refine ⟨σ, ?_⟩
    simp only [CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Bool.or_false, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨hxσ, huσ⟩, hl2σ⟩

/-- Equivalence of `usefulUnits` with the long-path partial-assignment formulation: `u` belongs to
`usefulUnits l2 x` iff `u` occurs in `l2` and `l2` admits a long path `P` containing `u` and
consistent with `x` (`x̄ ∉ P`). -/
theorem mem_usefulUnits_iff_isLongPath {l2 : CheckingTree V} (hl2 : IsKCNF 2 l2)
    (x u : Literal V) :
    u ∈ usefulUnits l2 x ↔
      u ∈ l2.flatten ∧ ∃ P, IsLongPath l2 P ∧ u ∈ P ∧ Std.Sat.Literal.negate x ∉ P := by
  rw [mem_usefulUnits_iff_satisfiable hl2]
  refine and_congr_right fun huflat => ?_
  constructor
  · rintro ⟨σ, hl2σ, hxσ, huσ⟩
    rw [Literal.eval_eq_true_iff] at hxσ huσ
    obtain ⟨c₀, hc₀, huc₀⟩ := List.mem_flatten.mp huflat
    have hex : ∀ c ∈ l2, ∃ w ∈ c, σ w.1 = w.2 ∧ (u ∈ c → w = u) := by
      intro c hc
      by_cases huc : u ∈ c
      · exact ⟨u, huc, huσ, fun _ => rfl⟩
      · obtain ⟨w, hwc, hwσ⟩ :=
          (Clause.eval_eq_true_iff σ c).mp ((CNF.eval_eq_true_iff σ l2).mp hl2σ c hc)
        exact ⟨w, hwc, hwσ, fun h => absurd h huc⟩
    have hbuild : ∀ cs : CheckingTree V, (∀ c ∈ cs, c ∈ l2) →
        ∃ P : List (Literal V), List.Forall₂ (· ∈ ·) P cs ∧
          (∀ w ∈ P, σ w.1 = w.2) ∧ (∀ c ∈ cs, u ∈ c → u ∈ P) := by
      intro cs hcs
      induction cs with
      | nil => exact ⟨[], .nil, by simp, by simp⟩
      | cons c rest ih =>
        obtain ⟨w, hwc, hwσ, hwu⟩ := hex c (hcs c List.mem_cons_self)
        obtain ⟨P', hfor', hP'σ, hP'u⟩ := ih fun d hd => hcs d (List.mem_cons_of_mem c hd)
        refine ⟨w :: P', .cons hwc hfor', ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hwσ
          · exact hP'σ z hz'
        · intro d hd hud
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hwu hud ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem w (hP'u d hd' hud)
    obtain ⟨P, hfor, hPσ, hPu⟩ := hbuild l2 fun _ h => h
    refine ⟨P, ⟨hfor, isLiteralConsistent_of_eval hPσ⟩, hPu c₀ hc₀ huc₀, fun hneg => ?_⟩
    have hnegσ := hPσ (Std.Sat.Literal.negate x) hneg
    rcases x with ⟨v, _ | _⟩ <;> simp_all [Std.Sat.Literal.negate]
  · rintro ⟨P, hP, huP, hxnot⟩
    have hcons : IsLiteralConsistent (x :: P) :=
      (isLiteralConsistent_cons_iff x P).mpr ⟨hxnot, hP.2⟩
    obtain ⟨σ, hσ⟩ := hcons.exists_assignment
    refine ⟨σ, (CNF.eval_eq_true_iff σ l2).mpr fun c hc => ?_,
      (Literal.eval_eq_true_iff σ x).mpr (hσ x List.mem_cons_self),
      (Literal.eval_eq_true_iff σ u).mpr (hσ u (List.mem_cons_of_mem x huP))⟩
    obtain ⟨w, hwc, hwP⟩ := hP.exists_mem_of_mem hc
    exact (Clause.eval_eq_true_iff σ c).mpr ⟨w, hwc, hσ w (List.mem_cons_of_mem x hwP)⟩

/-- Direct connection to `Cslib.Complexity.TwoSAT` on `ℕ`-indexed variables (`main.tex:156`). -/
theorem mem_usefulUnits_iff_twoSAT (l2 : CheckingTree ℕ) (x u : Literal ℕ) :
    u ∈ usefulUnits l2 x ↔ u ∈ l2.flatten ∧ ([[x], [u]] ++ l2) ∈ Cslib.Complexity.TwoSAT := by
  simp only [usefulUnits, Finset.mem_filter, List.mem_toFinset,
    Cslib.Complexity.TwoSAT.solve_eq_true_iff_mem]

/-- A literal's negation `x̄` can never belong to `usefulUnits l2 x` when `IsKCNF 2 l2`. -/
theorem negate_notMem_usefulUnits {l2 : CheckingTree V} (hl2 : IsKCNF 2 l2) (x : Literal V) :
    Std.Sat.Literal.negate x ∉ usefulUnits l2 x := by
  rw [mem_usefulUnits_iff_satisfiable hl2]
  rintro ⟨-, σ, -, hx, hnx⟩
  rw [Literal.eval_negate, hx] at hnx
  cases hnx

end UsefulUnits

/-! ### Executable Long Paths and Contradiction-Pair Checks -/

section ExecutablePaths

variable {V : Type*} [DecidableEq V]

/-- Computable enumeration of all long paths of a checking tree `T`. -/
def longPaths : CheckingTree V → List (List (Literal V))
  | [] => [[]]
  | c :: rest =>
    (longPaths rest).flatMap fun P =>
      (c.filter fun u => P.all fun v => decide (u ≠ Std.Sat.Literal.negate v)).map (· :: P)

/-- `longPaths T` enumerates the exact set of long paths `IsLongPath T P`. -/
theorem mem_longPaths_iff (T : CheckingTree V) (P : List (Literal V)) :
    P ∈ longPaths T ↔ IsLongPath T P := by
  induction T generalizing P with
  | nil =>
    simp only [longPaths, List.mem_singleton, isLongPath_nil_iff]
  | cons c rest ih =>
    simp only [longPaths, List.mem_flatMap, List.mem_map, List.mem_filter, List.all_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨P', hP'mem, u, ⟨huc, hune⟩, rfl⟩
      have hP' := (ih P').mp hP'mem
      have hnot : Std.Sat.Literal.negate u ∉ P' := fun hneg =>
        hune (Std.Sat.Literal.negate u) hneg (by rw [negate_negate])
      exact ⟨.cons huc hP'.1, (isLiteralConsistent_cons_iff u P').mpr ⟨hnot, hP'.2⟩⟩
    · rintro ⟨hfor, hcons⟩
      obtain ⟨u, P', huc, hfor', rfl⟩ := List.forall₂_cons_right_iff.mp hfor
      obtain ⟨hnot, hcons'⟩ := (isLiteralConsistent_cons_iff u P').mp hcons
      refine ⟨P', (ih P').mpr ⟨hfor', hcons'⟩, u, ⟨huc, fun v hv huv => ?_⟩, rfl⟩
      exact hnot (huv ▸ by simpa only [negate_negate] using hv)

/-- Executable Boolean satisfiability check via `longPaths`. -/
def hasLongPathBool (T : CheckingTree V) : Bool :=
  !(longPaths T).isEmpty

/-- `hasLongPathBool T = true` iff `T` is satisfiable. -/
theorem hasLongPathBool_eq_true_iff (T : CheckingTree V) :
    hasLongPathBool T = true ↔ T.Satisfiable := by
  rw [← exists_isLongPath_iff_satisfiable]
  simp only [hasLongPathBool, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
    mem_longPaths_iff]

/-- Executable Boolean test for `IsContradictionPair T a b`. -/
def isContradictionPairBool (T : CheckingTree V) (a b : Literal V) : Bool :=
  !(longPaths T).any fun P => decide (a ∈ P ∧ b ∈ P)

/-- `isContradictionPairBool T a b = true` iff `IsContradictionPair T a b`. -/
theorem isContradictionPairBool_eq_true_iff (T : CheckingTree V) (a b : Literal V) :
    isContradictionPairBool T a b = true ↔ IsContradictionPair T a b := by
  rw [← not_iff_not, Bool.not_eq_true, not_isContradictionPair_iff]
  simp only [isContradictionPairBool, Bool.not_eq_false', List.any_eq_true, decide_eq_true_eq,
    mem_longPaths_iff]

end ExecutablePaths

/-! ### Step 3 Intersection and Step 7 Deletion (`main.tex:158-162, 189-191`) -/

section Step3AndStep7

variable {V : Type*}

/-- Two units `x, y` are Step-3-compatible in `(T, D)` when they belong to distinct 3-unit layers
of `layers3 D` and are not a contradiction pair of `T` (`main.tex:160-161`). -/
@[expose]
def AreStep3Compatible (T D : CheckingTree V) (x y : Literal V) : Prop :=
  ∃ (i j : ℕ) (hi : i < (layers3 D).length) (hj : j < (layers3 D).length),
    i ≠ j ∧ x ∈ (layers3 D)[i] ∧ y ∈ (layers3 D)[j] ∧ ¬ IsContradictionPair T x y

/-- Symmetry of `AreStep3Compatible`. -/
theorem areStep3Compatible_comm (T D : CheckingTree V) (x y : Literal V) :
    AreStep3Compatible T D x y ↔ AreStep3Compatible T D y x := by
  constructor <;> rintro ⟨i, j, hi, hj, hne, hx, hy, hnc⟩
  · exact ⟨j, i, hj, hi, hne.symm, hy, hx, fun h => hnc ((isContradictionPair_comm T y x).mp h)⟩
  · exact ⟨j, i, hj, hi, hne.symm, hy, hx, fun h => hnc ((isContradictionPair_comm T x y).mp h)⟩

section ExecutableAlg1

variable [DecidableEq V]

/-- Executable Boolean test for `AreStep3Compatible T D x y`. -/
def areStep3CompatibleBool (T D : CheckingTree V) (x y : Literal V) : Bool :=
  let l3 := layers3 D
  (List.range l3.length).any fun i =>
    (List.range l3.length).any fun j =>
      decide (i ≠ j) &&
        match l3[i]?, l3[j]? with
        | some ci, some cj => decide (x ∈ ci ∧ y ∈ cj) && !isContradictionPairBool T x y
        | _, _ => false

/-- Correctness of `areStep3CompatibleBool`. -/
theorem areStep3CompatibleBool_eq_true_iff (T D : CheckingTree V) (x y : Literal V) :
    areStep3CompatibleBool T D x y = true ↔ AreStep3Compatible T D x y := by
  simp only [areStep3CompatibleBool, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, hj, hne, hmatch⟩
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hmatch
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, isContradictionPairBool_eq_true_iff] at hmatch
    exact ⟨i, j, hi, hj, hne, hmatch.1.1, hmatch.1.2, hmatch.2⟩
  · rintro ⟨i, j, hi, hj, hne, hx, hy, hnc⟩
    refine ⟨i, hi, j, hj, hne, ?_⟩
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, isContradictionPairBool_eq_true_iff]
    exact ⟨⟨hx, hy⟩, hnc⟩

/-- **Step 3 of Algorithm 1** (simultaneous pass, `main.tex:160-161`): for every unit `x`,
intersect `usefulUnits (layers12 D) x` with `usefulUnits (layers12 D) y` across all units `y`
in `(layers3 D).flatten` satisfying `AreStep3Compatible T D x y`. -/
def alg1Step3 (T D : CheckingTree V) (x : Literal V) : Finset (Literal V) :=
  (usefulUnits (layers12 D) x).filter fun u =>
    (layers3 D).flatten.all fun y =>
      !areStep3CompatibleBool T D x y || decide (u ∈ usefulUnits (layers12 D) y)

/-- Characterization of `alg1Step3 T D x` (`main.tex:160-161`). -/
theorem mem_alg1Step3_iff (T D : CheckingTree V) (x u : Literal V) :
    u ∈ alg1Step3 T D x ↔
      u ∈ usefulUnits (layers12 D) x ∧
        ∀ y, AreStep3Compatible T D x y → u ∈ usefulUnits (layers12 D) y := by
  simp only [alg1Step3, Finset.mem_filter, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hall y hxy
    have ⟨_, j, _, hj, _, _, hy, _⟩ := hxy
    have hyflat : y ∈ (layers3 D).flatten :=
      List.mem_flatten.mpr ⟨(layers3 D)[j], List.getElem_mem hj, hy⟩
    rcases hall y hyflat with hfalse | hmem
    · exact absurd ((areStep3CompatibleBool_eq_true_iff T D x y).mpr hxy) (by simp [hfalse])
    · exact hmem
  · intro hall y _
    by_cases hxy : areStep3CompatibleBool T D x y = true
    · exact Or.inr (hall y ((areStep3CompatibleBool_eq_true_iff T D x y).mp hxy))
    · exact Or.inl (Bool.eq_false_iff.mpr hxy)

/-- Single pairwise intersection update for sequential executions of Step 3 (`main.tex:161`). -/
def alg1Step3Update (U : Literal V → Finset (Literal V)) (p : Literal V × Literal V) :
    Literal V → Finset (Literal V) :=
  fun z => if z = p.1 ∨ z = p.2 then U p.1 ∩ U p.2 else U z

/-- Sequential execution of Step 3 along an arbitrary schedule `sched` of unit pairs
(`main.tex:161`). -/
def alg1Step3Seq (U₀ : Literal V → Finset (Literal V))
    (sched : List (Literal V × Literal V)) : Literal V → Finset (Literal V) :=
  sched.foldl alg1Step3Update U₀

/-- One Step 3 intersection update never enlarges any unit's useful-unit set. -/
theorem alg1Step3Update_subset (U : Literal V → Finset (Literal V))
    (p : Literal V × Literal V) (z : Literal V) :
    alg1Step3Update U p z ⊆ U z := by
  simp only [alg1Step3Update]
  split_ifs with h
  · rcases h with rfl | rfl
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_right
  · exact Finset.Subset.refl _

/-- Sequential Step 3 updates are monotone decreasing across any schedule `sched`. -/
theorem alg1Step3Seq_subset_init (U₀ : Literal V → Finset (Literal V))
    (sched : List (Literal V × Literal V)) (z : Literal V) :
    alg1Step3Seq U₀ sched z ⊆ U₀ z := by
  induction sched generalizing U₀ with
  | nil => exact Finset.Subset.refl _
  | cons p rest ih =>
    exact (ih (alg1Step3Update U₀ p)).trans (alg1Step3Update_subset U₀ p z)

/-- **Schedule-order upper bound for Step 3**: for any pair schedule `sched` that visits every
compatible pair `(x, y)` (in either orientation), the final sequential useful-unit set
`alg1Step3Seq (usefulUnits (layers12 D)) sched x` is contained in `alg1Step3 T D x`. -/
theorem alg1Step3Seq_subset_alg1Step3 {T D : CheckingTree V}
    {sched : List (Literal V × Literal V)}
    (hcover : ∀ x y, AreStep3Compatible T D x y → (x, y) ∈ sched ∨ (y, x) ∈ sched)
    (x : Literal V) :
    alg1Step3Seq (usefulUnits (layers12 D)) sched x ⊆ alg1Step3 T D x := by
  have hpair : ∀ (U₀ : Literal V → Finset (Literal V)) (s : List (Literal V × Literal V))
      (a b : Literal V), ((a, b) ∈ s ∨ (b, a) ∈ s) →
      alg1Step3Seq U₀ s a ⊆ U₀ b := by
    intro U₀ s a b hmem
    induction s generalizing U₀ with
    | nil => simp at hmem
    | cons p rest ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with (rfl | hrest) | (rfl | hrest)
      · refine (alg1Step3Seq_subset_init _ rest a).trans ?_
        simp only [alg1Step3Update, true_or, ↓reduceIte]
        exact Finset.inter_subset_right
      · exact (ih (alg1Step3Update U₀ p) (Or.inl hrest)).trans (alg1Step3Update_subset U₀ p b)
      · refine (alg1Step3Seq_subset_init _ rest a).trans ?_
        simp only [alg1Step3Update, or_true, ↓reduceIte]
        exact Finset.inter_subset_left
      · exact (ih (alg1Step3Update U₀ p) (Or.inr hrest)).trans (alg1Step3Update_subset U₀ p b)
  intro u hu
  rw [mem_alg1Step3_iff]
  exact ⟨alg1Step3Seq_subset_init _ sched x hu,
    fun y hxy => hpair _ sched x y (hcover x y hxy) hu⟩

/-- **Step 7 deletion condition** (`main.tex:190`): a unit's useful-unit set `Ux` has a layer in
`l2` with zero useful units when some clause `c ∈ l2` is disjoint from `Ux`. -/
@[expose]
def HasZeroUsefulUnitLayer (l2 : CheckingTree V) (Ux : Finset (Literal V)) : Prop :=
  ∃ c ∈ l2, ∀ u ∈ c, u ∉ Ux

/-- Executable Boolean test for `HasZeroUsefulUnitLayer`. -/
def hasZeroUsefulUnitLayerBool (l2 : CheckingTree V) (Ux : Finset (Literal V)) : Bool :=
  l2.any fun c => c.all fun u => !decide (u ∈ Ux)

/-- Correctness of `hasZeroUsefulUnitLayerBool`. -/
theorem hasZeroUsefulUnitLayerBool_eq_true_iff (l2 : CheckingTree V) (Ux : Finset (Literal V)) :
    hasZeroUsefulUnitLayerBool l2 Ux = true ↔ HasZeroUsefulUnitLayer l2 Ux := by
  simp only [hasZeroUsefulUnitLayerBool, HasZeroUsefulUnitLayer, List.any_eq_true,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]

/-- **Step 7 pruning of `D`** with respect to useful-unit assignment `U` (`main.tex:190`): in
every 3-unit layer `c ∈ D`, delete each literal `x` that has a layer in `layers12 D` with zero
useful units. -/
def alg1PruneWith (D : CheckingTree V) (U : Literal V → Finset (Literal V)) : CheckingTree V :=
  let l2 := layers12 D
  D.map fun c =>
    if c.length = 3 then
      c.filter fun x => !hasZeroUsefulUnitLayerBool l2 (U x)
    else
      c

/-- **Algorithm 1 pruned checking tree** using `alg1Step3 T D` (`main.tex:154-161, 190`). -/
@[expose]
def alg1Prune (T D : CheckingTree V) : CheckingTree V :=
  alg1PruneWith D (alg1Step3 T D)

/-- Every clause of `alg1PruneWith D U` comes from filtering a 3-unit clause of `D` or keeping a
non-3-unit clause of `D`. -/
theorem mem_alg1PruneWith_iff (D : CheckingTree V) (U : Literal V → Finset (Literal V))
    (cl' : Clause V) :
    cl' ∈ alg1PruneWith D U ↔
      ∃ cl ∈ D,
        cl' = if cl.length = 3 then
          cl.filter fun x => !hasZeroUsefulUnitLayerBool (layers12 D) (U x)
        else cl := by
  simp only [alg1PruneWith, List.mem_map, eq_comm]

/-- If `x` has a zero-useful-unit layer in `layers12 D` under `alg1Step3 T D x` and only occurs
in 3-unit clauses of `D`, then `x` does not occur anywhere in `alg1Prune T D`. -/
theorem not_mem_flatten_alg1Prune_of_zero {T D : CheckingTree V} {x : Literal V}
    (hzero : HasZeroUsefulUnitLayer (layers12 D) (alg1Step3 T D x))
    (h3 : ∀ cl ∈ D, x ∈ cl → cl.length = 3) :
    x ∉ (alg1Prune T D).flatten := by
  intro hflat
  obtain ⟨cl', hcl', hx'⟩ := List.mem_flatten.mp hflat
  rw [alg1Prune, mem_alg1PruneWith_iff] at hcl'
  obtain ⟨cl, hclD, rfl⟩ := hcl'
  have hxcl : x ∈ cl := by
    by_cases hc3 : cl.length = 3
    · simp only [hc3, ↓reduceIte, List.mem_filter] at hx'
      exact hx'.1
    · simpa only [hc3, ↓reduceIte] using hx'
  have hlen3 : cl.length = 3 := h3 cl hclD hxcl
  simp only [hlen3, ↓reduceIte, List.mem_filter, Bool.not_eq_true',
    ← Bool.not_eq_true, hasZeroUsefulUnitLayerBool_eq_true_iff] at hx'
  exact hx'.2 hzero

/-- Every long path of `alg1PruneWith D U` is also a long path of `D`. -/
theorem IsLongPath.of_alg1PruneWith {D : CheckingTree V} {U : Literal V → Finset (Literal V)}
    {P : List (Literal V)} (h : IsLongPath (alg1PruneWith D U) P) : IsLongPath D P := by
  let f : Clause V → Clause V := fun c =>
    if c.length = 3 then
      c.filter fun x => !hasZeroUsefulUnitLayerBool (layers12 D) (U x)
    else c
  have hsub : ∀ cs : CheckingTree V,
      List.Forall₂ (fun c₁ c₂ => ∀ u ∈ c₁, u ∈ c₂) (cs.map f) cs := by
    intro cs
    induction cs with
    | nil => exact .nil
    | cons c rest ih =>
      refine .cons (fun u hu => ?_) ih
      by_cases hc3 : c.length = 3
      · simp only [f, hc3, ↓reduceIte, List.mem_filter] at hu
        exact hu.1
      · simpa only [f, hc3, ↓reduceIte] using hu
  exact h.mono_clauses (hsub D)

/-- Monotonicity of Step 7 pruning: shrinking useful-unit sets `U₁ ≤ U₂` deletes at least as many
units, so satisfiability of `alg1PruneWith D U₁` implies satisfiability of `alg1PruneWith D U₂`. -/
theorem satisfiable_alg1PruneWith_mono {D : CheckingTree V}
    {U₁ U₂ : Literal V → Finset (Literal V)} (hle : ∀ x, U₁ x ⊆ U₂ x)
    (hsat : (alg1PruneWith D U₁).Satisfiable) : (alg1PruneWith D U₂).Satisfiable := by
  rw [← exists_isLongPath_iff_satisfiable] at hsat ⊢
  obtain ⟨P, hP⟩ := hsat
  refine ⟨P, hP.mono_clauses ?_⟩
  have hsub_clause : ∀ c : Clause V,
      ∀ x ∈ (if c.length = 3 then
          c.filter (fun x => !hasZeroUsefulUnitLayerBool (layers12 D) (U₁ x)) else c),
        x ∈ (if c.length = 3 then
          c.filter (fun x => !hasZeroUsefulUnitLayerBool (layers12 D) (U₂ x)) else c) := by
    intro c x hx
    by_cases hc3 : c.length = 3
    · simp only [hc3, ↓reduceIte, List.mem_filter, Bool.not_eq_true',
        ← Bool.not_eq_true, hasZeroUsefulUnitLayerBool_eq_true_iff] at hx ⊢
      refine ⟨hx.1, fun ⟨d, hd, hzero⟩ => hx.2 ⟨d, hd, fun u hud hu₁ => hzero u hud (hle x hu₁)⟩⟩
    · simpa only [hc3, ↓reduceIte] using hx
  have hgen : ∀ cs : CheckingTree V,
      List.Forall₂ (fun c₁ c₂ => ∀ u ∈ c₁, u ∈ c₂)
        (cs.map fun c => if c.length = 3 then
          c.filter (fun x => !hasZeroUsefulUnitLayerBool (layers12 D) (U₁ x)) else c)
        (cs.map fun c => if c.length = 3 then
          c.filter (fun x => !hasZeroUsefulUnitLayerBool (layers12 D) (U₂ x)) else c) := by
    intro cs
    induction cs with
    | nil => exact .nil
    | cons c rest ih => exact .cons (hsub_clause c) ih
  exact hgen D

/-- Algorithm 1 accepts the destroyed checking tree `D(T, S)` when `alg1Prune T (destroyTree T S)`
remains satisfiable (`main.tex:149-152, 190-191`). -/
def alg1AcceptsDestroyed (T : CheckingTree V) (S : Finset (Literal V)) : Prop :=
  (alg1Prune T (destroyTree T S)).Satisfiable

/-- Characterization of `alg1AcceptsDestroyed`. -/
theorem alg1AcceptsDestroyed_iff (T : CheckingTree V) (S : Finset (Literal V)) :
    alg1AcceptsDestroyed T S ↔ (alg1Prune T (destroyTree T S)).Satisfiable :=
  Iff.rfl

/-- If `alg1AcceptsDestroyed T S` holds, then `destroyTree T S` is satisfiable. -/
theorem satisfiable_destroyTree_of_alg1AcceptsDestroyed {T : CheckingTree V}
    {S : Finset (Literal V)} (h : alg1AcceptsDestroyed T S) : (destroyTree T S).Satisfiable := by
  rw [alg1AcceptsDestroyed_iff, ← exists_isLongPath_iff_satisfiable] at h
  obtain ⟨P, hP⟩ := h
  exact (exists_isLongPath_iff_satisfiable _).mp ⟨P, hP.of_alg1PruneWith⟩

/-- Executable Boolean version of `alg1AcceptsDestroyed`. -/
def alg1AcceptsDestroyedBool (T : CheckingTree V) (S : Finset (Literal V)) : Bool :=
  hasLongPathBool (alg1Prune T (destroyTree T S))

/-- Correctness of `alg1AcceptsDestroyedBool`. -/
theorem alg1AcceptsDestroyedBool_eq_true_iff (T : CheckingTree V) (S : Finset (Literal V)) :
    alg1AcceptsDestroyedBool T S = true ↔ alg1AcceptsDestroyed T S :=
  hasLongPathBool_eq_true_iff _

/-- Du's layer-addition contradiction-pair test (`main.tex:147`): when extending `T` by a new
clause `cNext`, `(x, y)` is marked as a contradiction pair if it was already a contradiction pair
of `T` or if Algorithm 1 rejects `D(T, {x, y, v})` for every `v ∈ cNext`. -/
def duMarksContraPair (T : CheckingTree V) (cNext : Clause V) (x y : Literal V) : Prop :=
  IsContradictionPair T x y ∨ ∀ v ∈ cNext, ¬ alg1AcceptsDestroyed T {x, y, v}

/-- Characterization of `duMarksContraPair`. -/
theorem duMarksContraPair_iff (T : CheckingTree V) (cNext : Clause V) (x y : Literal V) :
    duMarksContraPair T cNext x y ↔
      IsContradictionPair T x y ∨ ∀ v ∈ cNext, ¬ alg1AcceptsDestroyed T {x, y, v} :=
  Iff.rfl

/-- Executable Boolean version of `duMarksContraPair`. -/
def duMarksContraPairBool (T : CheckingTree V) (cNext : Clause V) (x y : Literal V) : Bool :=
  isContradictionPairBool T x y || cNext.all fun v => !alg1AcceptsDestroyedBool T {x, y, v}

/-- Correctness of `duMarksContraPairBool`. -/
theorem duMarksContraPairBool_eq_true_iff (T : CheckingTree V) (cNext : Clause V)
    (x y : Literal V) :
    duMarksContraPairBool T cNext x y = true ↔ duMarksContraPair T cNext x y := by
  simp only [duMarksContraPairBool, duMarksContraPair, Bool.or_eq_true,
    isContradictionPairBool_eq_true_iff, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, alg1AcceptsDestroyedBool_eq_true_iff]

/-- Du's satisfiability test after adding layer `cNext` (`main.tex:147-152`): accepts iff no pair
of layers in `T ++ [cNext]` has all unit pairs marked as contradiction pairs. -/
def duAcceptsExtension (T : CheckingTree V) (cNext : Clause V) : Prop :=
  ¬ ∃ c₁ ∈ T ++ [cNext], ∃ c₂ ∈ T ++ [cNext], ∀ u ∈ c₁, ∀ w ∈ c₂, duMarksContraPair T cNext u w

/-- Characterization of `duAcceptsExtension`. -/
theorem duAcceptsExtension_iff (T : CheckingTree V) (cNext : Clause V) :
    duAcceptsExtension T cNext ↔
      ¬ ∃ c₁ ∈ T ++ [cNext], ∃ c₂ ∈ T ++ [cNext],
        ∀ u ∈ c₁, ∀ w ∈ c₂, duMarksContraPair T cNext u w :=
  Iff.rfl

/-- Executable Boolean version of `duAcceptsExtension`. -/
def duAcceptsExtensionBool (T : CheckingTree V) (cNext : Clause V) : Bool :=
  !((T ++ [cNext]).any fun c₁ =>
    (T ++ [cNext]).any fun c₂ =>
      c₁.all fun u => c₂.all fun w => duMarksContraPairBool T cNext u w)

/-- Correctness of `duAcceptsExtensionBool`. -/
theorem duAcceptsExtensionBool_eq_true_iff (T : CheckingTree V) (cNext : Clause V) :
    duAcceptsExtensionBool T cNext = true ↔ duAcceptsExtension T cNext := by
  rw [← not_iff_not, Bool.not_eq_true, duAcceptsExtension, not_not]
  simp only [duAcceptsExtensionBool, Bool.not_eq_false', List.any_eq_true, List.all_eq_true,
    duMarksContraPairBool_eq_true_iff]

/-- Executable 3-SAT candidate decider applying Du's Algorithm-1 layer-extension test to the final
clause of a 3-CNF formula (`main.tex:147-152, 214`). -/
def duStepDecide (φ : CNF ℕ) : Bool :=
  (φ.all fun c => decide (c.length ≤ 3)) &&
    match φ.dropLast, φ.getLast? with
    | _, none => true
    | T, some cLast => duAcceptsExtensionBool T cLast

/-- Evaluating `duStepDecide` on `T ++ [cLast]`: `duStepDecide (T ++ [cLast]) = true` iff
`IsThreeCNF (T ++ [cLast])` and `duAcceptsExtension T cLast`. -/
theorem duStepDecide_append_singleton_eq_true_iff (T : CheckingTree ℕ) (cLast : Clause ℕ) :
    duStepDecide (T ++ [cLast]) = true ↔
      IsThreeCNF (T ++ [cLast]) ∧ duAcceptsExtension T cLast := by
  have hdrop : ∀ cs : CheckingTree ℕ, (cs ++ [cLast]).dropLast = cs := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      rw [List.cons_append]
      cases h : rest ++ [cLast] with
      | nil => simp at h
      | cons d ds =>
        dsimp only [List.dropLast]
        rw [← h, ih]
  have hlast : (T ++ [cLast]).getLast? = some cLast := by simp
  simp only [duStepDecide, hdrop T, hlast, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, isThreeCNF_iff, duAcceptsExtensionBool_eq_true_iff]

end ExecutableAlg1

end Step3AndStep7

end Papers.arxiv_2404_04395
