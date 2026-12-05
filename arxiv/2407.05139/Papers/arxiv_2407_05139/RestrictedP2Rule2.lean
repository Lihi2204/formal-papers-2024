module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Kaviani, Masoud Seddighin,
   AmirMohammad Shahrezaei, "Almost Envy-free Allocation of Indivisible Goods: A Tale of Two
   Valuations", arXiv:2407.05139, https://arxiv.org/abs/2407.05139. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05139.RestrictedP2Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 7 (`sec:8`) Update Rule 2: Literal Counterexample and Repaired Lemma `\label{lem:U82}`

This module formalizes Update Rule 2 (`main.tex:746-756`) of Kaviani, Seddighin, and Shahrezaei
(`arXiv:2407.05139`):

* `nextOnPath`, `shiftAlongPath`: backward bundle shifting along a simple path.
* `rule2_literal_counterexample`: compiling counterexample proving that the literal statement of
  Update Rule 2 (`main.tex:747-751`) — fixing an arbitrary `i` with
  `virtualValue i < v(pool[i, j])` and choosing `j` minimizing `virtualValue j` — fails
  Lemma `\label{lem:U82}` even on a unique basic feasible allocation (strictly decreasing
  `virtualValue`, violating Property `\ref{prop43}`, and creating strong envy).
* `Rule2Applicable`, `exists_rule2_ordered_pair`, and **Lemma `\label{lem:U82}` (repaired)**
  (`rule2_preserves_invariants`): choosing `(i, j)` with `virtualValueOn i ≤ virtualValueOn j`
  (equivalently minimizing `virtualValueOn i`) preserves the exact applicability predicate of
  Rule 2 and establishes all invariants (`Property42`, `Property43`, strict increase of
  `pqraxPotential`, and non-decreasing virtual values for all remaining agents).
-/

public section

namespace Papers.arxiv_2407_05139

open Cslib.GameTheory.FairDivision.Indivisible

section Rule2

variable {n m : ℕ}

/-- Next vertex after `u` on a simple path `p` (returns `none` if `u` is last or absent). -/
def nextOnPath {α : Type*} [DecidableEq α] : List α → α → Option α
  | [], _ => none
  | [_], _ => none
  | a :: b :: rest, u => if u = a then some b else nextOnPath (b :: rest) u

theorem nextOnPath_eq_some_iff {α : Type*} [DecidableEq α] :
    ∀ {p : List α}, p.Nodup → ∀ {u v : α},
      nextOnPath p u = some v ↔ ∃ p₁ p₂ : List α, p = p₁ ++ u :: v :: p₂
  | [], _, u, v => by simp [nextOnPath]
  | [a], _, u, v => by
    simp only [nextOnPath, reduceCtorEq, false_iff, not_exists]
    intro p₁ p₂ hEq
    have hlen := congrArg List.length hEq
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    omega
  | a :: b :: rest, hnd, u, v => by
    rw [List.nodup_cons] at hnd
    unfold nextOnPath
    by_cases hua : u = a
    · subst hua
      rw [ite_eq_left rfl]
      constructor
      · intro h
        exact ⟨[], rest, by simp [Option.some.inj h]⟩
      · rintro ⟨p₁, p₂, hEq⟩
        cases p₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hEq
          exact congrArg some hEq.2.1
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          have huIn : u ∈ b :: rest := by
            rw [hEq.2]
            simp
          exact absurd huIn hnd.1
    · rw [ite_eq_right hua, nextOnPath_eq_some_iff hnd.2]
      constructor
      · rintro ⟨p₁, p₂, hEq⟩
        exact ⟨a :: p₁, p₂, by simp [hEq]⟩
      · rintro ⟨p₁, p₂, hEq⟩
        cases p₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hEq
          exact absurd hEq.1.symm hua
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          exact ⟨xs, p₂, hEq.2⟩

theorem nextOnPath_none_of_not_mem {α : Type*} [DecidableEq α] :
    ∀ {p : List α} {u : α}, u ∉ p → nextOnPath p u = none
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, u, hu => by
    simp only [List.mem_cons, not_or] at hu
    simp only [nextOnPath, ite_eq_right hu.1]
    exact nextOnPath_none_of_not_mem (by simp [hu.2])

theorem nextOnPath_getLast {α : Type*} [DecidableEq α] :
    ∀ {p : List α} (hp : p ≠ []), p.Nodup → nextOnPath p (p.getLast hp) = none
  | [], hp, _ => absurd rfl hp
  | [_], _, _ => rfl
  | a :: b :: rest, _, hnd => by
    rw [List.nodup_cons] at hnd
    have hlastMem : (b :: rest).getLast (List.cons_ne_nil _ _) ∈ b :: rest :=
      List.getLast_mem _
    have hne : (b :: rest).getLast (List.cons_ne_nil _ _) ≠ a :=
      fun hEq => hnd.1 (hEq ▸ hlastMem)
    simpa [nextOnPath, ite_eq_right hne] using
      nextOnPath_getLast (List.cons_ne_nil b rest) hnd.2

theorem exists_nextOnPath_of_mem_ne_last {α : Type*} [DecidableEq α] {p : List α} (hpNe : p ≠ [])
    (hpNodup : p.Nodup) {u : α} (hu : u ∈ p) (hne : u ≠ p.getLast hpNe) :
    ∃ v ∈ p, nextOnPath p u = some v := by
  obtain ⟨p₁, p₂, hEq⟩ := List.append_of_mem hu
  cases p₂ with
  | nil =>
    have hlast : p.getLast? = some u := by
      rw [hEq]
      simp
    rw [List.getLast?_eq_some_getLast hpNe] at hlast
    exact absurd (Option.some.inj hlast).symm hne
  | cons v rest =>
    exact ⟨v, by rw [hEq]; simp, (nextOnPath_eq_some_iff hpNodup).2 ⟨p₁, rest, hEq⟩⟩

theorem nextOnPath_inj {α : Type*} [DecidableEq α] {p : List α} (hnd : p.Nodup)
    {u₁ u₂ v : α} (h1 : nextOnPath p u₁ = some v) (h2 : nextOnPath p u₂ = some v) :
    u₁ = u₂ := by
  obtain ⟨p₁, q₁, hEq₁⟩ := (nextOnPath_eq_some_iff hnd).1 h1
  obtain ⟨p₂, q₂, hEq₂⟩ := (nextOnPath_eq_some_iff hnd).1 h2
  have hv1 : p.idxOf v = p₁.length + 1 := by
    rw [hEq₁, List.idxOf_append_of_notMem]
    · have huv : u₁ ≠ v := by
        have hnd' := hEq₁ ▸ hnd
        rw [List.nodup_append] at hnd'
        exact (List.nodup_cons.1 hnd'.2.1).1 ∘ (by intro h; simp [h])
      simp [List.idxOf_cons_ne _ huv]
    · intro hvIn
      have hnd' := hEq₁ ▸ hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 v hvIn v (by simp) rfl
  have hv2 : p.idxOf v = p₂.length + 1 := by
    rw [hEq₂, List.idxOf_append_of_notMem]
    · have huv : u₂ ≠ v := by
        have hnd' := hEq₂ ▸ hnd
        rw [List.nodup_append] at hnd'
        exact (List.nodup_cons.1 hnd'.2.1).1 ∘ (by intro h; simp [h])
      simp [List.idxOf_cons_ne _ huv]
    · intro hvIn
      have hnd' := hEq₂ ▸ hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 v hvIn v (by simp) rfl
  have hlen : p₁.length = p₂.length := by omega
  have hget := congrArg (fun l => l[p₁.length]?) (hEq₁.symm.trans hEq₂)
  rw [List.getElem?_append_right le_rfl, Nat.sub_self, hlen,
    List.getElem?_append_right le_rfl, Nat.sub_self] at hget
  simpa using hget

/-- Shifts bundles backward along a simple path `p` ending at `i`, assigning `T ⊆ pool A` to `i`
and returning `A_{p.head}` to the pool (`main.tex:747`). -/
def shiftAlongPath (A : BundleAllocation n m) (p : List (Fin n)) (hpNe : p ≠ [])
    (hpNodup : p.Nodup) (T : Finset (Fin m)) (hT : T ⊆ pool A) : BundleAllocation n m where
  bundle u :=
    if u = p.getLast hpNe then T
    else match nextOnPath p u with
      | some v => A.bundle v
      | none => A.bundle u
  pairwiseDisjoint x y hxy := by
    have hdisjT (k : Fin n) : Disjoint T (A.bundle k) :=
      (disjoint_pool_bundle A k).mono_left hT
    have hnext_mem {u v : Fin n} (h : nextOnPath p u = some v) : v ∈ p := by
      obtain ⟨p₁, p₂, hEq⟩ := (nextOnPath_eq_some_iff hpNodup).1 h
      rw [hEq]; simp
    have hnone_not_mem {u : Fin n} (huNe : u ≠ p.getLast hpNe) (hnone : nextOnPath p u = none) :
        u ∉ p := by
      intro huP
      obtain ⟨v, _, hsome⟩ := exists_nextOnPath_of_mem_ne_last hpNe hpNodup huP huNe
      rw [hsome] at hnone
      exact absurd hnone (by simp)
    dsimp only
    by_cases hx : x = p.getLast hpNe <;> by_cases hy : y = p.getLast hpNe
    · exact absurd (hx.trans hy.symm) hxy
    · rw [ite_eq_left hx, ite_eq_right hy]
      cases nextOnPath p y <;> exact hdisjT _
    · rw [ite_eq_right hx, ite_eq_left hy]
      cases nextOnPath p x <;> exact (hdisjT _).symm
    · rw [ite_eq_right hx, ite_eq_right hy]
      cases hnx : nextOnPath p x with
      | none =>
        cases hny : nextOnPath p y with
        | none => exact A.pairwiseDisjoint hxy
        | some vy =>
          have hxNot : x ∉ p := hnone_not_mem hx hnx
          have hvyMem : vy ∈ p := hnext_mem hny
          exact A.pairwiseDisjoint (fun hEq => hxNot (hEq ▸ hvyMem))
      | some vx =>
        cases hny : nextOnPath p y with
        | none =>
          have hyNot : y ∉ p := hnone_not_mem hy hny
          have hvxMem : vx ∈ p := hnext_mem hnx
          exact A.pairwiseDisjoint (fun hEq => hyNot (hEq ▸ hvxMem))
        | some vy =>
          exact A.pairwiseDisjoint fun hEq => hxy (nextOnPath_inj hpNodup hnx (hEq ▸ hny))

theorem shiftAlongPath_last (A : BundleAllocation n m) (p : List (Fin n)) (hpNe : p ≠ [])
    (hpNodup : p.Nodup) (T : Finset (Fin m)) (hT : T ⊆ pool A) :
    (shiftAlongPath A p hpNe hpNodup T hT).bundle (p.getLast hpNe) = T :=
  ite_eq_left rfl

theorem shiftAlongPath_edge (A : BundleAllocation n m) {p : List (Fin n)} (hpNe : p ≠ [])
    (hpNodup : p.Nodup) (T : Finset (Fin m)) (hT : T ⊆ pool A)
    {u v : Fin n} (hedge : nextOnPath p u = some v) :
    (shiftAlongPath A p hpNe hpNodup T hT).bundle u = A.bundle v := by
  have huNe : u ≠ p.getLast hpNe := by
    intro hEq
    rw [hEq, nextOnPath_getLast hpNe hpNodup] at hedge
    exact absurd hedge (by simp)
  simp only [shiftAlongPath, ite_eq_right huNe, hedge]

theorem shiftAlongPath_not_mem (A : BundleAllocation n m) {p : List (Fin n)} (hpNe : p ≠ [])
    (hpNodup : p.Nodup) (T : Finset (Fin m)) (hT : T ⊆ pool A)
    {u : Fin n} (hu : u ∉ p) :
    (shiftAlongPath A p hpNe hpNodup T hT).bundle u = A.bundle u := by
  have huNe : u ≠ p.getLast hpNe := fun hEq => hu (hEq ▸ List.getLast_mem hpNe)
  simp only [shiftAlongPath, ite_eq_right huNe, nextOnPath_none_of_not_mem hu]

/-- **Counterexample to the literal formulation of Update Rule 2 (`main.tex:747-751`)**:
On a 2-agent, 5-good restricted additive `(2, ∞)`-bounded instance with inherent values
`(100, 40, 39, 39, 39)` where `g₀` is relevant only to agent `0`, `g₁` only to agent `1`, and
`g₂, g₃, g₄` to both agents:
1. The allocation `A` with `A₀ = {g₀}`, `A₁ = {g₁}`, `pool A = {g₂, g₃, g₄}` is a basic feasible
   allocation satisfying Properties `\ref{prop42}` and `\ref{prop43}`, and Rule 1 is inapplicable.
2. Agent `i = 0` and agent `j = 1` satisfy the literal Rule 2 trigger
   `virtualValue 0 = 100 < 117 = v(pool[0, 1])`, with `j = 1` uniquely minimizing `virtualValue j`
   among all `j` satisfying that trigger.
3. Applying literal Rule 2 replaces `A₀` with the unique minimal subset `T = {g₂, g₃, g₄}` of
   value `> 100`, giving `A'`. In `A'`, `virtualValue 0` strictly decreases (`40 < 100`),
   Property `\ref{prop43}` fails, and `A'` is not even `EFX` (agent `1` strongly envies agent `0`).
-/
theorem rule2_literal_counterexample :
    ∃ (W : RestrictedAdditive 2 5) (A A' : BundleAllocation 2 5),
      IsPQBounded W.toMonotoneValuation 2 ⊤ ∧
      IsBasicFeasibleAllocation W.toMonotoneValuation A ∧
      Property42 W Finset.univ A ∧
      Property43 W Finset.univ A ∧
      (∀ k : Fin 2, 0 < W.bundleVal k (A.bundle k)) ∧
      ¬ Rule1Applicable W Finset.univ A ∧
      virtualValue W.toMonotoneValuation A 0 <
        W.inherentVal (p2RelevantPair W Finset.univ (pool A) 0 1) ∧
      (∀ j : Fin 2,
        virtualValue W.toMonotoneValuation A 0 <
          W.inherentVal (p2RelevantPair W Finset.univ (pool A) 0 j) →
        virtualValue W.toMonotoneValuation A 1 ≤ virtualValue W.toMonotoneValuation A j) ∧
      (∃ (hT : ({2, 3, 4} : Finset (Fin 5)) ⊆ pool A),
        ({2, 3, 4} : Finset (Fin 5)) ⊆ p2RelevantPair W Finset.univ (pool A) 0 1 ∧
        virtualValue W.toMonotoneValuation A 0 < W.inherentVal {2, 3, 4} ∧
        (∀ g ∈ ({2, 3, 4} : Finset (Fin 5)),
          W.inherentVal (({2, 3, 4} : Finset (Fin 5)) \ {g}) ≤
            virtualValue W.toMonotoneValuation A 0) ∧
        A' = shiftAlongPath A (rankPath W.toMonotoneValuation A 0)
          (rankPathOn_ne_nil (Finset.mem_univ 0))
          (mem_simplePathsEndingAt.1 (rankPathOn_mem (Finset.mem_univ 0))).1
          {2, 3, 4} hT) ∧
      virtualValue W.toMonotoneValuation A' 0 < virtualValue W.toMonotoneValuation A 0 ∧
      ¬ Property43 W Finset.univ A' ∧
      ¬ W.toMonotoneValuation.IsEFX A' := by
  let inh : Fin 5 → ℝ := ![100, 40, 39, 39, 39]
  let wt : Fin 2 → Fin 5 → ℝ := fun i g =>
    match i.val, g.val with
    | 0, 0 => 100
    | 1, 1 => 40
    | _, 2 => 39
    | _, 3 => 39
    | _, 4 => 39
    | _, _ => 0
  let W : RestrictedAdditive 2 5 :=
    { weight := wt
      weight_nonneg := fun i g => by fin_cases i <;> fin_cases g <;> norm_num [wt]
      inherent := inh
      inherent_nonneg := fun g => by fin_cases g <;> norm_num [inh]
      weight_eq_zero_or_inherent := fun i g => by
        fin_cases i <;> fin_cases g <;> simp [wt, inh] }
  let A : BundleAllocation 2 5 :=
    { bundle := fun i => if i = 0 then {0} else {1}
      pairwiseDisjoint := fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all }
  have hPQ : IsPQBounded W.toMonotoneValuation 2 ⊤ := by
    refine ⟨fun _ S _ => ?_, fun _ _ _ _ _ => le_top⟩
    have hle : S.card ≤ 2 := by
      calc S.card ≤ (Finset.univ : Finset (Fin 2)).card :=
            Finset.card_le_card (Finset.subset_univ S)
        _ = 2 := by simp
    exact_mod_cast hle
  have hBFA : IsBasicFeasibleAllocation W.toMonotoneValuation A := by
    refine ⟨fun i => by fin_cases i <;> simp [A], fun B hB => ?_⟩
    obtain ⟨g0, hg0⟩ := Finset.card_eq_one.1 (hB 0)
    obtain ⟨g1, hg1⟩ := Finset.card_eq_one.1 (hB 1)
    have hAprod : ∏ i : Fin 2, W.toMonotoneValuation.val i (A.bundle i) = 4000 := by
      rw [Fin.prod_univ_two]
      simp only [A, W, AdditiveValuation.toMonotoneValuation_val, ↓reduceIte,
        AdditiveValuation.bundleVal_singleton, Fin.reduceEq, wt]
      norm_num
    rw [hAprod, Fin.prod_univ_two, hg0, hg1]
    simp only [AdditiveValuation.toMonotoneValuation_val, AdditiveValuation.bundleVal_singleton]
    have h0le : W.weight 0 g0 ≤ 100 := by fin_cases g0 <;> norm_num [W, wt]
    have h1le : W.weight 1 g1 ≤ 40 := by fin_cases g1 <;> norm_num [W, wt]
    have h0nn : 0 ≤ W.weight 0 g0 := W.weight_nonneg 0 g0
    have h1nn : 0 ≤ W.weight 1 g1 := W.weight_nonneg 1 g1
    nlinarith
  have hvalA0 : W.bundleVal 0 (A.bundle 0) = 100 := by simp [A, W, wt]
  have hvalA1 : W.bundleVal 1 (A.bundle 1) = 40 := by simp [A, W, wt]
  have hposA : ∀ k : Fin 2, 0 < W.bundleVal k (A.bundle k) := by
    intro k
    fin_cases k
    · change 0 < W.bundleVal 0 (A.bundle 0); rw [hvalA0]; norm_num
    · change 0 < W.bundleVal 1 (A.bundle 1); rw [hvalA1]; norm_num
  have h42A : Property42 W Finset.univ A := by
    rw [property42_iff]
    intro i _
    fin_cases i
    · refine ⟨0, Finset.mem_univ 0, fun g hg => ?_⟩
      have hg0 : g = 0 := Finset.mem_singleton.1 (by simpa [A] using hg)
      subst hg0
      refine mem_p2RelevantPair_self.2 ⟨Finset.mem_univ 0, by norm_num [W, wt], fun k _ hk => ?_⟩
      fin_cases k
      · exact absurd rfl hk
      · norm_num [W, wt]
    · refine ⟨1, Finset.mem_univ 1, fun g hg => ?_⟩
      have hg1 : g = 1 := Finset.mem_singleton.1 (by simpa [A] using hg)
      subst hg1
      refine mem_p2RelevantPair_self.2 ⟨Finset.mem_univ 1, by norm_num [W, wt], fun k _ hk => ?_⟩
      fin_cases k
      · norm_num [W, wt]
      · exact absurd rfl hk
  have hLP1A : LP1Feasible W.toMonotoneValuation A (fun _ => 1) := by
    refine ⟨fun _ _ => le_rfl, fun i _ j _ => ?_⟩
    rw [one_mul, envyWeight_eq_div, AdditiveValuation.toMonotoneValuation_val,
      AdditiveValuation.toMonotoneValuation_val]
    fin_cases i <;> fin_cases j <;> simp [A, W, wt]
  have hrankA0 : rankOn W.toMonotoneValuation A Finset.univ 0 = 1 :=
    le_antisymm (rank_le_of_lp1Feasible W.isNormalized hLP1A 0) (one_le_rankOn (Finset.mem_univ 0))
  have hrankA1 : rankOn W.toMonotoneValuation A Finset.univ 1 = 1 :=
    le_antisymm (rank_le_of_lp1Feasible W.isNormalized hLP1A 1) (one_le_rankOn (Finset.mem_univ 1))
  have hvvA0 : virtualValue W.toMonotoneValuation A 0 = 100 := by
    change virtualValueOn W.toMonotoneValuation A Finset.univ 0 = 100
    rw [virtualValueOn_eq_div, hrankA0, div_one]; exact hvalA0
  have hvvA1 : virtualValue W.toMonotoneValuation A 1 = 40 := by
    change virtualValueOn W.toMonotoneValuation A Finset.univ 1 = 40
    rw [virtualValueOn_eq_div, hrankA1, div_one]; exact hvalA1
  have h43A : Property43 W Finset.univ A := by
    rw [property43_iff]
    intro i _ j _ g hg
    have hemp : A.bundle j \ {g} = ∅ := by
      fin_cases j
      · have hg0 : g = 0 := Finset.mem_singleton.1 (by simpa [A] using hg)
        subst hg0; simp [A]
      · have hg1 : g = 1 := Finset.mem_singleton.1 (by simpa [A] using hg)
        subst hg1; simp [A]
    rw [hemp, W.bundleVal_empty]
    fin_cases i
    · change 0 ≤ virtualValue W.toMonotoneValuation A 0; rw [hvvA0]; norm_num
    · change 0 ≤ virtualValue W.toMonotoneValuation A 1; rw [hvvA1]; norm_num
  have hpoolA : pool A = {2, 3, 4} := by
    ext g
    simp only [mem_pool, Finset.mem_insert, Finset.mem_singleton]
    fin_cases g <;> simp [A]
  have hpair01 : p2RelevantPair W Finset.univ (pool A) 0 1 = {2, 3, 4} := by
    ext g
    rw [mem_p2RelevantPair_ne (by decide : (0 : Fin 2) ≠ 1), hpoolA]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by change 0 < wt 0 2; norm_num [wt], by change 0 < wt 1 2; norm_num [wt]⟩
      · exact ⟨Or.inr (Or.inl rfl), by change 0 < wt 0 3; norm_num [wt],
          by change 0 < wt 1 3; norm_num [wt]⟩
      · exact ⟨Or.inr (Or.inr rfl), by change 0 < wt 0 4; norm_num [wt],
          by change 0 < wt 1 4; norm_num [wt]⟩
  have hpair00 : p2RelevantPair W Finset.univ (pool A) 0 0 = ∅ := by
    ext g
    simp only [mem_p2RelevantPair_self, hpoolA, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨hg, _, hzero⟩
    have h1 := hzero 1 (Finset.mem_univ 1) (by decide)
    rcases hg with rfl | rfl | rfl
    · change wt 1 2 = 0 at h1; norm_num [wt] at h1
    · change wt 1 3 = 0 at h1; norm_num [wt] at h1
    · change wt 1 4 = 0 at h1; norm_num [wt] at h1
  have hpair11 : p2RelevantPair W Finset.univ (pool A) 1 1 = ∅ := by
    ext g
    simp only [mem_p2RelevantPair_self, hpoolA, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨hg, _, hzero⟩
    have h0 := hzero 0 (Finset.mem_univ 0) (by decide)
    rcases hg with rfl | rfl | rfl
    · change wt 0 2 = 0 at h0; norm_num [wt] at h0
    · change wt 0 3 = 0 at h0; norm_num [wt] at h0
    · change wt 0 4 = 0 at h0; norm_num [wt] at h0
  have hnoR1 : ¬ Rule1Applicable W Finset.univ A := by
    rw [rule1Applicable_iff]
    rintro ⟨i, _, j, _, _, hsub, ⟨g, hg⟩⟩
    fin_cases i <;> fin_cases j
    · change g ∈ p2RelevantPair W Finset.univ (pool A) 0 0 at hg
      rw [hpair00] at hg; exact Finset.notMem_empty g hg
    · have h0in : (0 : Fin 5) ∈ p2RelevantPair W Finset.univ Finset.univ 0 1 :=
        hsub (by simp [A])
      have hw10 := ((mem_p2RelevantPair_ne (by decide : (0 : Fin 2) ≠ 1)).1 h0in).2.2
      change 0 < wt 1 0 at hw10
      norm_num [wt] at hw10
    · have h1in : (1 : Fin 5) ∈ p2RelevantPair W Finset.univ Finset.univ 1 0 :=
        hsub (by simp [A])
      have hw01 := ((mem_p2RelevantPair_ne (by decide : (1 : Fin 2) ≠ 0)).1 h1in).2.2
      change 0 < wt 0 1 at hw01
      norm_num [wt] at hw01
    · change g ∈ p2RelevantPair W Finset.univ (pool A) 1 1 at hg
      rw [hpair11] at hg; exact Finset.notMem_empty g hg
  have hTval : W.inherentVal ({2, 3, 4} : Finset (Fin 5)) = 117 := by
    rw [W.inherentVal_insert (by decide), W.inherentVal_insert (by decide),
      W.inherentVal_singleton]
    norm_num [W, inh]
  have hTmin : ∀ g ∈ ({2, 3, 4} : Finset (Fin 5)),
      W.inherentVal (({2, 3, 4} : Finset (Fin 5)) \ {g}) ≤
        virtualValue W.toMonotoneValuation A 0 := by
    intro g hg
    rw [hvvA0]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · have hs : ({2, 3, 4} : Finset (Fin 5)) \ {2} = {3, 4} := by decide
      rw [hs, W.inherentVal_insert (by decide), W.inherentVal_singleton]
      norm_num [W, inh]
    · have hs : ({2, 3, 4} : Finset (Fin 5)) \ {3} = {2, 4} := by decide
      rw [hs, W.inherentVal_insert (by decide), W.inherentVal_singleton]
      norm_num [W, inh]
    · have hs : ({2, 3, 4} : Finset (Fin 5)) \ {4} = {2, 3} := by decide
      rw [hs, W.inherentVal_insert (by decide), W.inherentVal_singleton]
      norm_num [W, inh]
  have hTpool : ({2, 3, 4} : Finset (Fin 5)) ⊆ pool A := hpoolA ▸ Finset.Subset.rfl
  have hrp0 : rankPath W.toMonotoneValuation A 0 = [0] := by
    have hspec := rankPathOn_spec (V := W.toMonotoneValuation) (A := A) (Finset.mem_univ 0)
    have hlen : (rankPath W.toMonotoneValuation A 0).length ≤ 1 :=
      hspec.2.2.1 [0] (singleton_mem_simplePathsEndingAt (Finset.mem_univ 0))
        (by simp [hrankA0])
    have hlast := (mem_simplePathsEndingAt.1 hspec.1).2.2
    cases hp : rankPath W.toMonotoneValuation A 0 with
    | nil => simp [hp] at hlast
    | cons a t =>
      cases t with
      | nil =>
        simp only [hp, List.getLast?_singleton, Option.some.injEq] at hlast
        simp [hlast]
      | cons b r =>
        simp [hp] at hlen
  let A' := shiftAlongPath A (rankPath W.toMonotoneValuation A 0)
    (rankPathOn_ne_nil (Finset.mem_univ 0))
    (mem_simplePathsEndingAt.1 (rankPathOn_mem (Finset.mem_univ 0))).1
    {2, 3, 4} hTpool
  have hA'0 : A'.bundle 0 = {2, 3, 4} := by
    have hlast : (rankPath W.toMonotoneValuation A 0).getLast
        (rankPathOn_ne_nil (Finset.mem_univ 0)) = 0 := by
      simp [hrp0]
    simpa [A', hlast] using shiftAlongPath_last A (rankPath W.toMonotoneValuation A 0)
      (rankPathOn_ne_nil (Finset.mem_univ 0))
      (mem_simplePathsEndingAt.1 (rankPathOn_mem (Finset.mem_univ 0))).1 {2, 3, 4} hTpool
  have hA'1 : A'.bundle 1 = {1} := by
    have hnot : (1 : Fin 2) ∉ rankPath W.toMonotoneValuation A 0 := by simp [hrp0]
    have h := shiftAlongPath_not_mem A (rankPathOn_ne_nil (Finset.mem_univ 0))
      (mem_simplePathsEndingAt.1 (rankPathOn_mem (Finset.mem_univ 0))).1 {2, 3, 4} hTpool hnot
    simpa [A] using h
  have hvalA'0 : W.bundleVal 0 (A'.bundle 0) = 117 := by
    rw [hA'0, W.bundleVal_insert (by decide), W.bundleVal_insert (by decide),
      W.bundleVal_singleton]
    norm_num [W, wt]
  have hvalA'1 : W.bundleVal 1 (A'.bundle 1) = 40 := by
    rw [hA'1]; simp [W, wt]
  have hvalA'10 : W.bundleVal 1 (A'.bundle 0) = 117 := by
    rw [hA'0, W.bundleVal_insert (by decide), W.bundleVal_insert (by decide),
      W.bundleVal_singleton]
    norm_num [W, wt]
  have hrankA'0_ge : (117 : ℝ) / 40 ≤ rank W.toMonotoneValuation A' 0 := by
    have hpMem : ([1, 0] : List (Fin 2)) ∈ simplePathsEndingAt Finset.univ 0 :=
      mem_simplePathsEndingAt.2 ⟨by decide, fun _ _ => Finset.mem_univ _, rfl⟩
    have hle := pathWeight_le_rankOn (V := W.toMonotoneValuation) (A := A') hpMem
    have hpw : pathWeight W.toMonotoneValuation A' [1, 0] = 117 / 40 := by
      rw [pathWeight_cons_cons, pathWeight_singleton, mul_one, envyWeight_eq_div,
        AdditiveValuation.toMonotoneValuation_val, AdditiveValuation.toMonotoneValuation_val,
        hvalA'10, hvalA'1]
    linarith
  have hvvA'0_le : virtualValue W.toMonotoneValuation A' 0 ≤ 40 := by
    change virtualValueOn W.toMonotoneValuation A' Finset.univ 0 ≤ 40
    rw [virtualValueOn_eq_div, AdditiveValuation.toMonotoneValuation_val, hvalA'0,
      div_le_iff₀ (rankOn_pos (Finset.mem_univ 0))]
    nlinarith
  have hnotEFX : ¬ W.toMonotoneValuation.IsEFX A' := by
    intro hEFX
    have hle := hEFX 1 0 4 (by rw [hA'0]; decide)
    have hs : A'.bundle 0 \ {4} = {2, 3} := by rw [hA'0]; decide
    simp only [AdditiveValuation.toMonotoneValuation_val, hs, hvalA'1] at hle
    have h78 : W.bundleVal 1 ({2, 3} : Finset (Fin 5)) = 78 := by
      rw [W.bundleVal_insert (by decide), W.bundleVal_singleton]
      norm_num [W, wt]
    linarith
  have hnotP43 : ¬ Property43 W Finset.univ A' := by
    intro h43'
    have hle := property43_iff.1 h43' 1 (Finset.mem_univ 1) 0 (Finset.mem_univ 0) 4
      (by rw [hA'0]; decide)
    have hvv1le : virtualValue W.toMonotoneValuation A' 1 ≤ 40 :=
      hvalA'1 ▸ virtualValueOn_le_val W.isNormalized (Finset.mem_univ 1)
    have hs : A'.bundle 0 \ {4} = {2, 3} := by rw [hA'0]; decide
    rw [hs] at hle
    have h78 : W.bundleVal 1 ({2, 3} : Finset (Fin 5)) = 78 := by
      rw [W.bundleVal_insert (by decide), W.bundleVal_singleton]
      norm_num [W, wt]
    linarith
  refine ⟨W, A, A', hPQ, hBFA, h42A, h43A, hposA, hnoR1, ?_, ?_, ?_, ?_, hnotP43, hnotEFX⟩
  · rw [hvvA0, hpair01, hTval]; norm_num
  · intro j hj
    fin_cases j
    · change virtualValue W.toMonotoneValuation A 0 <
        W.inherentVal (p2RelevantPair W Finset.univ (pool A) 0 0) at hj
      rw [hvvA0, hpair00, W.inherentVal_empty] at hj; linarith
    · exact le_rfl
  · exact ⟨hTpool, hpair01 ▸ Finset.Subset.rfl, by rw [hvvA0, hTval]; norm_num, hTmin, rfl⟩
  · linarith

/-- Applicability condition for Update Rule 2 (`main.tex:747`). -/
def Rule2Applicable (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (A : BundleAllocation n m) : Prop :=
  ∃ i ∈ rem, ∃ j ∈ rem,
    virtualValueOn W.toMonotoneValuation A rem i <
      W.inherentVal (p2RelevantPair W rem (pool A) i j)

theorem rule2Applicable_iff {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} :
    Rule2Applicable W rem A ↔
      ∃ i ∈ rem, ∃ j ∈ rem,
        virtualValueOn W.toMonotoneValuation A rem i <
          W.inherentVal (p2RelevantPair W rem (pool A) i j) :=
  Iff.rfl

/-- Sharp repair equivalence: Rule 2 is applicable iff there exists a pair `(i, j)` in `rem` with
`virtualValueOn i ≤ virtualValueOn j` and `virtualValueOn i < v(pool[i, j])`. -/
theorem exists_rule2_ordered_pair {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h : Rule2Applicable W rem A) :
    ∃ i ∈ rem, ∃ j ∈ rem,
      virtualValueOn W.toMonotoneValuation A rem i ≤ virtualValueOn W.toMonotoneValuation A rem j ∧
      virtualValueOn W.toMonotoneValuation A rem i <
        W.inherentVal (p2RelevantPair W rem (pool A) i j) := by
  obtain ⟨i, hi, j, hj, hlt⟩ := h
  rcases le_total (virtualValueOn W.toMonotoneValuation A rem i)
      (virtualValueOn W.toMonotoneValuation A rem j) with hle | hle
  · exact ⟨i, hi, j, hj, hle, hlt⟩
  · refine ⟨j, hj, i, hi, hle, ?_⟩
    rw [p2RelevantPair_comm]
    exact lt_of_le_of_lt hle hlt

/-- **Lemma `\label{lem:U82}` (repaired)** (`main.tex:749-756`): applying Update Rule 2 to an
ordered pair `(i, j)` with `virtualValueOn i ≤ virtualValueOn j` and
`virtualValueOn i < v(pool[i, j])` preserves Properties `\ref{prop42}` and `\ref{prop43}` and
positive bundle values on `rem`, strictly increases `pqraxPotential`, does not decrease
`virtualValueOn` for any remaining agent, and leaves all agents outside `rem` untouched. -/
theorem rule2_preserves_invariants {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A) (h43 : Property43 W rem A)
    (hpos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k))
    {i j : Fin n} (hi : i ∈ rem) (hj : j ∈ rem)
    (hvv_le : virtualValueOn W.toMonotoneValuation A rem i ≤
      virtualValueOn W.toMonotoneValuation A rem j)
    {T : Finset (Fin m)} (hTpair : T ⊆ p2RelevantPair W rem (pool A) i j)
    (hTgt : virtualValueOn W.toMonotoneValuation A rem i < W.inherentVal T)
    (hTmin : ∀ g ∈ T, W.inherentVal (T \ {g}) ≤ virtualValueOn W.toMonotoneValuation A rem i) :
    let p := rankPathOn W.toMonotoneValuation A rem i
    have hpNe : p ≠ [] := rankPathOn_ne_nil hi
    have hpNodup : p.Nodup := (mem_simplePathsEndingAt.1 (rankPathOn_mem hi)).1
    have hTpool : T ⊆ pool A := hTpair.trans (p2RelevantPair_subset W rem (pool A) i j)
    let A' := shiftAlongPath A p hpNe hpNodup T hTpool
    Property42 W rem A' ∧
      Property43 W rem A' ∧
      (∀ k ∈ rem, 0 < W.bundleVal k (A'.bundle k)) ∧
      Prod.Lex (· < ·) (· < ·) (pqraxPotential W rem A) (pqraxPotential W rem A') ∧
      (∀ k ∈ rem, virtualValueOn W.toMonotoneValuation A rem k ≤
        virtualValueOn W.toMonotoneValuation A' rem k) ∧
      (∀ k ∉ rem, A'.bundle k = A.bundle k) := by
  let p := rankPathOn W.toMonotoneValuation A rem i
  have hpSpec := mem_simplePathsEndingAt.1 (rankPathOn_mem (V := W.toMonotoneValuation) (A := A) hi)
  have hpNe : p ≠ [] := rankPathOn_ne_nil hi
  have hpNodup : p.Nodup := hpSpec.1
  have hpSub : ∀ u ∈ p, u ∈ rem := hpSpec.2.1
  have hpLast : p.getLast hpNe = i := by
    have h := hpSpec.2.2
    rw [List.getLast?_eq_some_getLast hpNe] at h
    exact Option.some.inj h
  have hTpool : T ⊆ pool A := hTpair.trans (p2RelevantPair_subset W rem (pool A) i j)
  let A' := shiftAlongPath A p hpNe hpNodup T hTpool
  have hTpairUniv : T ⊆ p2RelevantPair W rem Finset.univ i j := fun g hg => by
    have hgP := hTpair hg
    by_cases hij : i = j
    · subst hij
      exact mem_p2RelevantPair_self.2 ⟨Finset.mem_univ g, (mem_p2RelevantPair_self.1 hgP).2⟩
    · exact (mem_p2RelevantPair_ne hij).2
        ⟨Finset.mem_univ g, ((mem_p2RelevantPair_ne hij).1 hgP).2⟩
  have hpEdge : ∀ {u v : Fin n}, nextOnPath p u = some v →
      u ∈ rem ∧ v ∈ rem ∧ IsPosEnvyEdge W.toMonotoneValuation A u v := by
    intro u v hnext
    obtain ⟨p₁, p₂, hEq⟩ := (nextOnPath_eq_some_iff hpNodup).1 hnext
    have hu : u ∈ rem := hpSub u (by rw [hEq]; simp)
    have hv : v ∈ rem := hpSub v (by rw [hEq]; simp)
    have huv : u ≠ v := by
      have hnd := hEq ▸ hpNodup
      rw [List.nodup_append] at hnd
      intro h; subst h
      exact (List.nodup_cons.1 hnd.2.1).1 (by simp)
    have hmul := rankPathOn_edge_mul_eq W.isNormalized (h42.noCycleWeightGtOneOn hpos) hi hEq
    have hwPos : 0 < envyWeight W.toMonotoneValuation A u v := by
      by_contra hle
      have h0 : envyWeight W.toMonotoneValuation A u v = 0 :=
        le_antisymm (not_lt.1 hle) (envyWeight_nonneg W.isNormalized A u v)
      rw [h0, mul_zero] at hmul
      linarith [rankOn_pos (V := W.toMonotoneValuation) (A := A) hv]
    exact ⟨hu, hv, (isPosEnvyEdge_iff_envyWeight_pos (hpos u hu)).2 ⟨huv, hwPos⟩⟩
  have hp_vv_eq : ∀ u ∈ p,
      virtualValueOn W.toMonotoneValuation A rem u =
        virtualValueOn W.toMonotoneValuation A rem i := by
    have hpReach : ∀ {a b : Fin n} (p₁ p₂ p₃ : List (Fin n)),
        p = p₁ ++ a :: p₂ ++ b :: p₃ → PosReachable W A rem a b := by
      intro a b p₁ p₂
      induction p₂ generalizing a p₁ with
      | nil =>
        intro p₃ hEq
        have hnext : nextOnPath p a = some b :=
          (nextOnPath_eq_some_iff hpNodup).2 ⟨p₁, p₃, by simpa using hEq⟩
        obtain ⟨ha, hb, hedge⟩ := hpEdge hnext
        exact posReachable_single ha hb hedge
      | cons c rest ih =>
        intro p₃ hEq
        have hnext : nextOnPath p a = some c :=
          (nextOnPath_eq_some_iff hpNodup).2
            ⟨p₁, rest ++ b :: p₃, by simpa [List.append_assoc] using hEq⟩
        obtain ⟨ha, hc, hedge⟩ := hpEdge hnext
        have h2 := ih (p₁ ++ [a]) p₃ (by simpa [List.append_assoc] using hEq)
        exact posReachable_trans (posReachable_single ha hc hedge) h2
    intro u huP
    have huMem : u ∈ rem := hpSub u huP
    obtain ⟨hviRoot, _⟩ := virtualValueOn_eq_inherentVal_rootOn hP2 h42 hpos hi
    have hrHead : rootOn W.toMonotoneValuation A rem i = p.head hpNe := rootOn_eq_head hi
    have hreach_ui : PosReachable W A rem u i := by
      obtain ⟨p₁, p₂, hEq⟩ := List.append_of_mem huP
      cases p₂ with
      | nil =>
        have hlast : p.getLast? = some u := by rw [hEq]; simp
        rw [List.getLast?_eq_some_getLast hpNe, hpLast] at hlast
        have hui : i = u := Option.some.inj hlast
        exact hui ▸ posReachable_refl W A rem i
      | cons c rest =>
        have hne_cr : c :: rest ≠ [] := List.cons_ne_nil _ _
        have hlast_cr : (c :: rest).getLast hne_cr = i := by
          have h1 : p.getLast? = (c :: rest).getLast? := by
            rw [hEq, show p₁ ++ u :: c :: rest = (p₁ ++ [u]) ++ c :: rest by simp]
            exact List.getLast?_append_of_ne_nil _ hne_cr
          rw [List.getLast?_eq_some_getLast hpNe, hpLast,
            List.getLast?_eq_some_getLast hne_cr] at h1
          exact (Option.some.inj h1).symm
        have hsplit_cr : c :: rest = (c :: rest).dropLast ++ [i] := by
          conv_lhs => rw [← List.dropLast_append_getLast hne_cr, hlast_cr]
        have hEq'' : p = p₁ ++ u :: (c :: rest).dropLast ++ i :: [] := by
          rw [hEq, hsplit_cr]; simp [List.append_assoc]
        exact hpReach p₁ (c :: rest).dropLast [] hEq''
    have hreach_ru : PosReachable W A rem (rootOn W.toMonotoneValuation A rem i) u := by
      obtain ⟨p₁, p₂, hEq⟩ := List.append_of_mem huP
      cases p₁ with
      | nil =>
        have hru : rootOn W.toMonotoneValuation A rem i = u := by
          rw [hrHead]; simp [hEq]
        exact hru ▸ posReachable_refl W A rem u
      | cons r rest =>
        have hrEq : r = rootOn W.toMonotoneValuation A rem i := by
          rw [hrHead]; simp [hEq]
        subst hrEq
        exact hpReach [] rest p₂ (by simpa using hEq)
    have hle1 := virtualValueOn_le_of_posReachable hP2 h42 hpos huMem hi hreach_ui
    have hle2 := virtualValueOn_le_inherentVal_of_posReachable hP2 h42 hpos
      (rootOn_mem hi) huMem hreach_ru
    linarith
  have h42' : Property42 W rem A' := by
    rw [property42_iff]
    intro k hk
    by_cases hki : k = i
    · subst hki
      refine ⟨j, hj, ?_⟩
      simpa [A', ← hpLast, shiftAlongPath_last] using hTpairUniv
    · by_cases hkP : k ∈ p
      · obtain ⟨v, _, hnext⟩ :=
          exists_nextOnPath_of_mem_ne_last hpNe hpNodup hkP (hpLast.symm ▸ hki)
        obtain ⟨_, hv, hedge⟩ := hpEdge hnext
        have hsub := posEnvyEdge_subset_pair hP2 h42 hk hv hedge
        rw [p2RelevantPair_comm] at hsub
        refine ⟨v, hv, ?_⟩
        simpa [A', shiftAlongPath_edge A hpNe hpNodup T hTpool hnext] using hsub
      · rw [shiftAlongPath_not_mem A hpNe hpNodup T hTpool hkP]
        exact property42_iff.1 h42 k hk
  have hTpos : 0 < W.inherentVal T :=
    lt_trans (virtualValueOn_pos hi (hpos i hi)) hTgt
  have hpos' : ∀ k ∈ rem, 0 < W.bundleVal k (A'.bundle k) := by
    intro k hk
    rw [h42'.bundleVal_eq_inherentVal hk]
    by_cases hki : k = i
    · subst hki
      simpa [A', ← hpLast, shiftAlongPath_last] using hTpos
    · by_cases hkP : k ∈ p
      · obtain ⟨v, _, hnext⟩ :=
          exists_nextOnPath_of_mem_ne_last hpNe hpNodup hkP (hpLast.symm ▸ hki)
        obtain ⟨_, hv, _⟩ := hpEdge hnext
        rw [shiftAlongPath_edge A hpNe hpNodup T hTpool hnext,
          ← h42.bundleVal_eq_inherentVal hv]
        exact hpos v hv
      · rw [shiftAlongPath_not_mem A hpNe hpNodup T hTpool hkP,
          ← h42.bundleVal_eq_inherentVal hk]
        exact hpos k hk
  have hp_val'_ge : ∀ u ∈ p,
      virtualValueOn W.toMonotoneValuation A rem i ≤ W.inherentVal (A'.bundle u) := by
    intro u huP
    by_cases hui : u = i
    · subst hui
      have hEq : A'.bundle u = T := by
        simpa [A', ← hpLast] using shiftAlongPath_last A p hpNe hpNodup T hTpool
      rw [hEq]
      exact hTgt.le
    · obtain ⟨v, hvP, hnext⟩ :=
        exists_nextOnPath_of_mem_ne_last hpNe hpNodup huP (hpLast.symm ▸ hui)
      have hvMem : v ∈ rem := hpSub v hvP
      rw [shiftAlongPath_edge A hpNe hpNodup T hTpool hnext,
        ← hp_vv_eq v hvP, ← h42.bundleVal_eq_inherentVal hvMem]
      exact virtualValueOn_le_val W.isNormalized hvMem
  have hedge'_cases : ∀ {a b : Fin n}, a ∈ rem → b ∈ rem →
      IsPosEnvyEdge W.toMonotoneValuation A' a b →
      (b ∉ p ∧ IsPosEnvyEdge W.toMonotoneValuation A a b) ∨
      (b = i ∧ a = j) ∨
      (b ∈ p ∧ a ∈ p ∧ nextOnPath p b = some a) := by
    intro a b ha hb hedge'
    by_cases hbP : b ∈ p
    · by_cases hbi : b = i
      · subst hbi
        right; left
        refine ⟨rfl, ?_⟩
        by_contra haj
        have h0 : W.bundleVal a (A'.bundle b) = 0 := by
          have hEq : A'.bundle b = T := by
            simpa [A', ← hpLast] using shiftAlongPath_last A p hpNe hpNodup T hTpool
          rw [hEq]
          exact W.bundleVal_eq_zero_of_forall_eq_zero fun g hg =>
            weight_eq_zero_of_mem_p2RelevantPair hP2 ha hedge'.ne haj (hTpairUniv hg)
        have hpos'ab := hedge'.pos
        rw [AdditiveValuation.toMonotoneValuation_val, h0] at hpos'ab
        exact lt_irrefl 0 hpos'ab
      · obtain ⟨v, hvP, hnext⟩ :=
          exists_nextOnPath_of_mem_ne_last hpNe hpNodup hbP (hpLast.symm ▸ hbi)
        obtain ⟨_, hv, hedgebv⟩ := hpEdge hnext
        have hsub := posEnvyEdge_subset_pair hP2 h42 hb hv hedgebv
        rw [p2RelevantPair_comm] at hsub
        have hav : a = v := by
          by_contra hne
          have h0 : W.bundleVal a (A'.bundle b) = 0 := by
            rw [shiftAlongPath_edge A hpNe hpNodup T hTpool hnext]
            exact W.bundleVal_eq_zero_of_forall_eq_zero fun g hg =>
              weight_eq_zero_of_mem_p2RelevantPair hP2 ha hedge'.ne hne (hsub hg)
          have hpos'ab := hedge'.pos
          rw [AdditiveValuation.toMonotoneValuation_val, h0] at hpos'ab
          exact lt_irrefl 0 hpos'ab
        subst hav
        exact Or.inr (Or.inr ⟨hbP, hvP, hnext⟩)
    · left
      refine ⟨hbP, hedge'.ne, ?_⟩
      simpa [A', shiftAlongPath_not_mem A hpNe hpNodup T hTpool hbP] using hedge'.pos
  have hreach'_vv : ∀ {r k : Fin n}, PosReachable W A' rem r k → r ∈ rem → k ∈ rem →
      virtualValueOn W.toMonotoneValuation A rem k ≤ W.inherentVal (A'.bundle r) := by
    intro r k hr
    rw [posReachable_iff] at hr
    induction hr with
    | refl =>
      intro hrMem _
      by_cases hrP : r ∈ p
      · rw [hp_vv_eq r hrP]
        exact hp_val'_ge r hrP
      · rw [shiftAlongPath_not_mem A hpNe hpNodup T hTpool hrP,
          ← h42.bundleVal_eq_inherentVal hrMem]
        exact virtualValueOn_le_val W.isNormalized hrMem
    | @tail a b _ hab ih =>
      intro hrMem hbMem
      obtain ⟨haMem, _, hedge'⟩ := hab
      have haLe := ih hrMem haMem
      rcases hedge'_cases haMem hbMem hedge' with ⟨_, hedgeA⟩ | ⟨rfl, rfl⟩ | ⟨hbP, haP, _⟩
      · exact (virtualValueOn_le_of_posReachable hP2 h42 hpos haMem hbMem
          (posReachable_single haMem hbMem hedgeA)).trans haLe
      · exact hvv_le.trans haLe
      · rw [hp_vv_eq b hbP, ← hp_vv_eq a haP]
        exact haLe
  have hvv_ge : ∀ k ∈ rem, virtualValueOn W.toMonotoneValuation A rem k ≤
      virtualValueOn W.toMonotoneValuation A' rem k := by
    intro k hk
    obtain ⟨hvk'Eq, hr'Reach⟩ := virtualValueOn_eq_inherentVal_rootOn hP2 h42' hpos' hk
    rw [hvk'Eq]
    exact hreach'_vv hr'Reach (rootOn_mem hk) hk
  have h43' : Property43 W rem A' := by
    refine property43_of_self_bound hP2 h42' hpos' fun k hk g hg => ?_
    by_cases hki : k = i
    · subst hki
      have hEq : A'.bundle k = T := by
        simpa [A', ← hpLast] using shiftAlongPath_last A p hpNe hpNodup T hTpool
      rw [hEq] at hg ⊢
      exact (hTmin g hg).trans (hvv_ge k hk)
    · by_cases hkP : k ∈ p
      · obtain ⟨v, hvP, hnext⟩ :=
          exists_nextOnPath_of_mem_ne_last hpNe hpNodup hkP (hpLast.symm ▸ hki)
        have hvMem : v ∈ rem := hpSub v hvP
        have hBkEq : A'.bundle k = A.bundle v :=
          shiftAlongPath_edge A hpNe hpNodup T hTpool hnext
        rw [hBkEq] at hg ⊢
        have hrelSub : W.inherentVal (A.bundle v \ {g}) = W.bundleVal v (A.bundle v \ {g}) := by
          symm
          refine W.bundleVal_eq_inherentVal_of_forall_pos fun x hx => ?_
          have hxRel := h42.relevantGoods_eq hvMem ▸ (Finset.mem_sdiff.1 hx).1
          exact (W.mem_relevantGoods_iff.1 hxRel).2
        calc W.inherentVal (A.bundle v \ {g})
            = W.bundleVal v (A.bundle v \ {g}) := hrelSub
          _ ≤ virtualValueOn W.toMonotoneValuation A rem v :=
              property43_iff.1 h43 v hvMem v hvMem g hg
          _ = virtualValueOn W.toMonotoneValuation A rem k := by
              rw [hp_vv_eq v hvP, hp_vv_eq k hkP]
          _ ≤ virtualValueOn W.toMonotoneValuation A' rem k := hvv_ge k hk
      · have hBkEq : A'.bundle k = A.bundle k :=
          shiftAlongPath_not_mem A hpNe hpNodup T hTpool hkP
        rw [hBkEq] at hg ⊢
        have hrelSub : W.inherentVal (A.bundle k \ {g}) = W.bundleVal k (A.bundle k \ {g}) := by
          symm
          refine W.bundleVal_eq_inherentVal_of_forall_pos fun x hx => ?_
          have hxRel := h42.relevantGoods_eq hk ▸ (Finset.mem_sdiff.1 hx).1
          exact (W.mem_relevantGoods_iff.1 hxRel).2
        calc W.inherentVal (A.bundle k \ {g})
            = W.bundleVal k (A.bundle k \ {g}) := hrelSub
          _ ≤ virtualValueOn W.toMonotoneValuation A rem k := property43_iff.1 h43 k hk k hk g hg
          _ ≤ virtualValueOn W.toMonotoneValuation A' rem k := hvv_ge k hk
  have hpot : Prod.Lex (· < ·) (· < ·) (pqraxPotential W rem A) (pqraxPotential W rem A') := by
    rw [pqraxPotential_eq, pqraxPotential_eq]
    refine Prod.Lex.right _ ?_
    let Pset : Finset (Fin n) := p.toFinset
    have hPsub : Pset ⊆ rem := fun u hu => hpSub u (List.mem_toFinset.1 hu)
    have hsplitA : ∏ k ∈ rem, W.bundleVal k (A.bundle k) =
        (∏ k ∈ Pset, W.inherentVal (A.bundle k)) *
          (∏ k ∈ rem \ Pset, W.bundleVal k (A.bundle k)) := by
      rw [← Finset.prod_sdiff hPsub, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun k hk => h42.bundleVal_eq_inherentVal (hPsub hk)
    have hsplitA' : ∏ k ∈ rem, W.bundleVal k (A'.bundle k) =
        (∏ k ∈ Pset, W.inherentVal (A'.bundle k)) *
          (∏ k ∈ rem \ Pset, W.bundleVal k (A.bundle k)) := by
      rw [← Finset.prod_sdiff hPsub, mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun k hk => h42'.bundleVal_eq_inherentVal (hPsub hk)
      · exact Finset.prod_congr rfl fun k hk => by
          have hkNotP : k ∉ p := fun h => (Finset.mem_sdiff.1 hk).2 (List.mem_toFinset.2 h)
          rw [shiftAlongPath_not_mem A hpNe hpNodup T hTpool hkNotP]
    rw [hsplitA, hsplitA']
    have hrestPos : 0 < ∏ k ∈ rem \ Pset, W.bundleVal k (A.bundle k) :=
      Finset.prod_pos fun k hk => hpos k (Finset.mem_sdiff.1 hk).1
    refine mul_lt_mul_of_pos_right ?_ hrestPos
    have hAprod : ∏ k ∈ Pset, W.inherentVal (A.bundle k) =
        (p.map fun k => W.inherentVal (A.bundle k)).prod :=
      List.prod_toFinset _ hpNodup
    have hA'prod : ∏ k ∈ Pset, W.inherentVal (A'.bundle k) =
        (p.map fun k => W.inherentVal (A'.bundle k)).prod :=
      List.prod_toFinset _ hpNodup
    have hlist_shift : ∀ (q : List (Fin n)) (hqNe : q ≠ []) (hqNodup : q.Nodup),
        (∀ u v, nextOnPath q u = some v → A'.bundle u = A.bundle v) →
        A'.bundle (q.getLast hqNe) = T →
        (q.map fun k => W.inherentVal (A'.bundle k)).prod =
          W.inherentVal T * (q.tail.map fun k => W.inherentVal (A.bundle k)).prod := by
      intro q hqNe hqNodup hedge_q hlast_q
      induction q with
      | nil => exact absurd rfl hqNe
      | cons a rest ih =>
        cases rest with
        | nil =>
          simp only [List.getLast_singleton] at hlast_q
          simp [hlast_q]
        | cons b rest' =>
          rw [List.nodup_cons] at hqNodup
          have hab : nextOnPath (a :: b :: rest') a = some b := by simp [nextOnPath]
          have hAa : A'.bundle a = A.bundle b := hedge_q a b hab
          have hsub_edge : ∀ u v, nextOnPath (b :: rest') u = some v →
              A'.bundle u = A.bundle v := by
            intro u v huv
            have hua : u ≠ a := fun hEq => by
              obtain ⟨p₁, p₂, hE⟩ := (nextOnPath_eq_some_iff hqNodup.2).1 huv
              exact hqNodup.1 (by rw [← hEq, hE]; simp)
            exact hedge_q u v (by simpa [nextOnPath, ite_eq_right hua] using huv)
          have hrec := ih (List.cons_ne_nil b rest') hqNodup.2 hsub_edge hlast_q
          rw [List.map_cons, List.prod_cons, hAa, hrec]
          simp only [List.tail_cons, List.map_cons, List.prod_cons]
          ring
    rw [hAprod, hA'prod, hlist_shift p hpNe hpNodup
      (fun u v huv => shiftAlongPath_edge A hpNe hpNodup T hTpool huv)
      (shiftAlongPath_last A p hpNe hpNodup T hTpool)]
    have hhead_cons : p = p.head hpNe :: p.tail := (List.cons_head_tail hpNe).symm
    have hAprod_split : (p.map fun k => W.inherentVal (A.bundle k)).prod =
        W.inherentVal (A.bundle (p.head hpNe)) *
          (p.tail.map fun k => W.inherentVal (A.bundle k)).prod := by
      conv_lhs => rw [hhead_cons]
      rw [List.map_cons, List.prod_cons]
    rw [hAprod_split]
    have htailPos : 0 < (p.tail.map fun k => W.inherentVal (A.bundle k)).prod := by
      have hlist_pos : ∀ l : List ℝ, (∀ x ∈ l, 0 < x) → 0 < l.prod := by
        intro l
        induction l with
        | nil => intro _; exact zero_lt_one
        | cons a t ih =>
          intro h
          rw [List.prod_cons]
          exact mul_pos (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
      refine hlist_pos _ fun x hx => ?_
      obtain ⟨u, huTail, rfl⟩ := List.mem_map.1 hx
      have huRem : u ∈ rem := hpSub u (List.mem_of_mem_tail huTail)
      exact h42.bundleVal_eq_inherentVal huRem ▸ hpos u huRem
    have hheadEq : W.inherentVal (A.bundle (p.head hpNe)) =
        virtualValueOn W.toMonotoneValuation A rem i := by
      rw [← rootOn_eq_head hi]
      exact (virtualValueOn_eq_inherentVal_rootOn hP2 h42 hpos hi).1.symm
    rw [hheadEq]
    exact mul_lt_mul_of_pos_right hTgt htailPos
  have houtside : ∀ k ∉ rem, A'.bundle k = A.bundle k := fun k hk =>
    shiftAlongPath_not_mem A hpNe hpNodup T hTpool fun hkP => hk (hpSub k hkP)
  exact ⟨h42', h43', hpos', hpot, hvv_ge, houtside⟩

end Rule2

end Papers.arxiv_2407_05139
