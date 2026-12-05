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

public import Papers.arxiv_2407_05139.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basic Concepts Theory and Section 4 Warmup Envy-Cycle Resolution

This module formalizes all lemmas and observations in Section 2 (`sec:bc`) and the compiled
envy-cycle resolution claim in Section 4 (`sec:7`) of Kaviani, Seddighin, and Shahrezaei,
*Almost Envy-free Allocation of Indivisible Goods: A Tale of Two Valuations* (`arXiv:2407.05139`).

## Main results

* `exists_basicFeasibleAllocation`, `bfa_zero_val_reduction` (Lemma `\label{lem:bfa}`,
  `main.tex:367-374`): existence of basic feasible allocations and Hall's-theorem reduction when
  some agent receives zero value, preserving both `α-EFX` and `α-EF2X` (complete and partial),
  `(p, q)`-boundedness, and restricted additivity.
* `noCycleWeightGtOneOn_of_lp1FeasibleOn`, `noCycleWeightGtOne_of_lp1Feasible`
  (Lemma `\label{upper-bound-no-cycle}`, `main.tex:415-422`).
* `rankOn_le_of_lp1FeasibleOn`, `rank_le_of_lp1Feasible`
  (Lemma `\label{rank-upper-bound}`, `main.tex:425-435`).
* `rankPathOn_edge_mul_eq`, `rankPath_edge_mul_eq`, `rankOn_rootOn_eq_one`
  (Observation `\label{obs:rankpath}` and Definition `\label{def:rank}`, `main.tex:386, 437-439`).
* `restrictedAdditive_noCycleWeightGtOneOn`, `restrictedAdditive_noCycleWeightGtOne`
  (Lemma `\label{lem:11}`, `main.tex:444-457`).
* `restrictedAdditive_envyEdge_val_eq_inherentVal` (Lemma `\label{lem:12}`, `main.tex:465-470`).
* `Property51`, `warmupPotential`, `resolveEnvyCycle`,
  `resolveEnvyCycle_preserves_property51_and_increases_potential` (Section 4, `main.tex:535-550`).
-/

public section

namespace Papers.arxiv_2407_05139

open Cslib.GameTheory.FairDivision.Indivisible

section RankAndLP1

variable {n m : ℕ}

private theorem exists_repeat_split {α : Type*} :
    ∀ {l : List α}, ¬ l.Nodup →
      ∃ (u : α) (w₁ w₂ w₃ : List α), l = w₁ ++ u :: w₂ ++ u :: w₃
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    rw [List.nodup_cons] at h
    by_cases hat : a ∈ t
    · obtain ⟨w₂, w₃, rfl⟩ := List.append_of_mem hat
      exact ⟨a, [], w₂, w₃, by simp⟩
    · have hnt : ¬ t.Nodup := fun ht => h ⟨hat, ht⟩
      obtain ⟨u, w₁, w₂, w₃, rfl⟩ := exists_repeat_split hnt
      exact ⟨u, a :: w₁, w₂, w₃, by simp⟩

/-- Removing cycles from any walk in `rem` ending at `i` produces a simple path in `rem` ending at
`i` with at least the same weight product whenever `NoCycleWeightGtOneOn V A rem` holds. -/
theorem exists_simplePath_weight_ge {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {rem : Finset (Fin n)}
    (hNoCyc : NoCycleWeightGtOneOn V A rem) {i : Fin n} :
    ∀ (w : List (Fin n)), (∀ u ∈ w, u ∈ rem) → w.getLast? = some i →
      ∃ p ∈ simplePathsEndingAt rem i,
        pathWeight V A w ≤ pathWeight V A p ∧ p.length ≤ w.length ∧ p.head? = w.head? := by
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    intro hwMem hwLast
    by_cases hnd : w.Nodup
    · exact ⟨w, mem_simplePathsEndingAt.2 ⟨hnd, hwMem, hwLast⟩, le_rfl, hlen.le, rfl⟩
    · obtain ⟨u, w₁, w₂, w₃, rfl⟩ := exists_repeat_split hnd
      let w' : List (Fin n) := w₁ ++ u :: w₃
      have hw'_len : w'.length < k := by
        subst hlen
        simp only [w', List.length_append, List.length_cons]
        omega
      have hw'_mem : ∀ x ∈ w', x ∈ rem := by
        intro x hx
        apply hwMem
        simp only [w', List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with h₁ | rfl | h₃
        · exact Or.inl (Or.inl h₁)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h₃)
      have hw'_last : w'.getLast? = some i := by
        have h1 : (w₁ ++ u :: w₂ ++ u :: w₃).getLast? = (u :: w₃).getLast? :=
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        have h2 : (w₁ ++ u :: w₃).getLast? = (u :: w₃).getLast? :=
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        simpa [w', h2] using h1.symm.trans hwLast
      have hw'_head : w'.head? = (w₁ ++ u :: w₂ ++ u :: w₃).head? := by
        cases w₁ with
        | nil => simp [w']
        | cons a t => simp [w']
      have hcyc_mem : ∀ x ∈ u :: w₂, x ∈ rem := by
        intro x hx
        apply hwMem
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with rfl | h₂
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr h₂))
      have hcyc_le : cycleWeight V A (u :: w₂) (List.cons_ne_nil _ _) ≤ 1 :=
        noCycleWeightGtOneOn_iff.1 hNoCyc (u :: w₂) (List.cons_ne_nil _ _) hcyc_mem
      have hweight_le : pathWeight V A (w₁ ++ u :: w₂ ++ u :: w₃) ≤ pathWeight V A w' := by
        have h1 : pathWeight V A (w₁ ++ u :: w₂ ++ u :: w₃) =
            pathWeight V A (w₁ ++ [u]) *
              (cycleWeight V A (u :: w₂) (List.cons_ne_nil _ _) *
                pathWeight V A (u :: w₃)) := by
          have hassoc : w₁ ++ u :: w₂ ++ u :: w₃ = w₁ ++ u :: (w₂ ++ u :: w₃) := by simp
          rw [hassoc, pathWeight_append V A w₁ (w₂ ++ u :: w₃) u]
          congr 1
          rw [cycleWeight_cons]
          exact pathWeight_append V A (u :: w₂) w₃ u
        have h2 : pathWeight V A w' = pathWeight V A (w₁ ++ [u]) * pathWeight V A (u :: w₃) :=
          pathWeight_append V A w₁ w₃ u
        rw [h1, h2]
        have hA := pathWeight_nonneg hN A (w₁ ++ [u])
        have hB := pathWeight_nonneg hN A (u :: w₃)
        calc pathWeight V A (w₁ ++ [u]) *
              (cycleWeight V A (u :: w₂) (List.cons_ne_nil _ _) * pathWeight V A (u :: w₃))
            ≤ pathWeight V A (w₁ ++ [u]) * (1 * pathWeight V A (u :: w₃)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcyc_le hB) hA
          _ = pathWeight V A (w₁ ++ [u]) * pathWeight V A (u :: w₃) := by rw [one_mul]
      obtain ⟨p, hpMem, hpW, hpLen, hpHead⟩ := ih w'.length hw'_len w' rfl hw'_mem hw'_last
      exact ⟨p, hpMem, hweight_le.trans hpW, hpLen.trans hw'_len.le,
        hpHead.trans hw'_head⟩

/-- Along any walk in `rem`, any LP `\eqref{lp1}` feasible vector `r` bounds the product of
weights: `r u * pathWeight V A (u :: rest) ≤ r last`. -/
theorem lp1_pathWeight_le {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {rem : Finset (Fin n)} {r : Fin n → ℝ}
    (hLP : LP1FeasibleOn V A rem r) :
    ∀ (u : Fin n) (rest : List (Fin n)),
      (∀ x ∈ u :: rest, x ∈ rem) →
      r u * pathWeight V A (u :: rest) ≤ r ((u :: rest).getLast (List.cons_ne_nil _ _))
  | u, [], _ => by simp
  | u, v :: rest, hmem => by
    have hu : u ∈ rem := hmem u (by simp)
    have hv : v ∈ rem := hmem v (by simp)
    have hrest : ∀ x ∈ v :: rest, x ∈ rem := fun x hx => hmem x (List.mem_cons_of_mem u hx)
    have ih := lp1_pathWeight_le hN hLP v rest hrest
    have hstep : r u * envyWeight V A u v ≤ r v := hLP.2 u hu v hv
    calc r u * pathWeight V A (u :: v :: rest)
        = (r u * envyWeight V A u v) * pathWeight V A (v :: rest) := by
          rw [pathWeight_cons_cons, mul_assoc]
      _ ≤ r v * pathWeight V A (v :: rest) :=
          mul_le_mul_of_nonneg_right hstep (pathWeight_nonneg hN A (v :: rest))
      _ ≤ r ((v :: rest).getLast (List.cons_ne_nil _ _)) := ih
      _ = r ((u :: v :: rest).getLast (List.cons_ne_nil _ _)) := rfl

/-- **Lemma `\label{upper-bound-no-cycle}`** (`main.tex:415-422`, restricted to `rem`): if LP
`\eqref{lp1}` is feasible for `G_A` on `rem`, then `G_A` has no cycle in `rem` with total weight
product greater than `1`. -/
theorem noCycleWeightGtOneOn_of_lp1FeasibleOn {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {rem : Finset (Fin n)} {r : Fin n → ℝ}
    (hLP : LP1FeasibleOn V A rem r) :
    NoCycleWeightGtOneOn V A rem := by
  rw [noCycleWeightGtOneOn_iff]
  intro c hc hcmem
  cases c with
  | nil => exact absurd rfl hc
  | cons u rest =>
    have hu : u ∈ rem := hcmem u (by simp)
    have hrPos : 0 < r u := lt_of_lt_of_le zero_lt_one (hLP.1 u hu)
    have hmem' : ∀ x ∈ u :: (rest ++ [u]), x ∈ rem := by
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hrest | rfl
      · exact hu
      · exact hcmem x (List.mem_cons_of_mem u hrest)
      · exact hu
    have hle := lp1_pathWeight_le hN hLP u (rest ++ [u]) hmem'
    have hlast : (u :: (rest ++ [u])).getLast (List.cons_ne_nil _ _) = u := by
      simp
    rw [hlast] at hle
    rw [cycleWeight_cons]
    exact le_of_mul_le_mul_left (by simpa [mul_one] using hle) hrPos

/-- **Lemma `\label{upper-bound-no-cycle}`** (`main.tex:415-422`, full instance): if LP
`\eqref{lp1}` is feasible for `G_A`, then `G_A` has no cycle with total weight product greater
than `1`. -/
theorem noCycleWeightGtOne_of_lp1Feasible {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {r : Fin n → ℝ} (hLP : LP1Feasible V A r) :
    NoCycleWeightGtOne V A :=
  noCycleWeightGtOneOn_of_lp1FeasibleOn hN hLP

/-- **Lemma `\label{rank-upper-bound}`** (`main.tex:425-435`, restricted to `rem`): if `r` is a
feasible solution to LP `\eqref{lp1}` on `rem`, then `rankOn V A rem i ≤ r i` for every
`i ∈ rem`. -/
theorem rankOn_le_of_lp1FeasibleOn {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {rem : Finset (Fin n)} {r : Fin n → ℝ}
    (hLP : LP1FeasibleOn V A rem r) {i : Fin n} (hi : i ∈ rem) :
    rankOn V A rem i ≤ r i := by
  have hmem := mem_simplePathsEndingAt.1 (rankPathOn_mem (V := V) (A := A) hi)
  rw [← rankPathOn_weight (V := V) (A := A) hi]
  generalize hp : rankPathOn V A rem i = p at hmem ⊢
  cases p with
  | nil => simp at hmem
  | cons u rest =>
    have hu : u ∈ rem := hmem.2.1 u (by simp)
    have hlast : (u :: rest).getLast (List.cons_ne_nil _ _) = i := by
      have h := hmem.2.2
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h
      exact Option.some.inj h
    calc pathWeight V A (u :: rest)
        = 1 * pathWeight V A (u :: rest) := (one_mul _).symm
      _ ≤ r u * pathWeight V A (u :: rest) :=
          mul_le_mul_of_nonneg_right (hLP.1 u hu) (pathWeight_nonneg hN A _)
      _ ≤ r ((u :: rest).getLast (List.cons_ne_nil _ _)) := lp1_pathWeight_le hN hLP u rest hmem.2.1
      _ = r i := by rw [hlast]

/-- **Lemma `\label{rank-upper-bound}`** (`main.tex:425-435`, full instance): if `r` is a feasible
solution to LP `\eqref{lp1}`, then `rank V A i ≤ r i` for every agent `i`. -/
theorem rank_le_of_lp1Feasible {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {r : Fin n → ℝ} (hLP : LP1Feasible V A r) (i : Fin n) :
    rank V A i ≤ r i :=
  rankOn_le_of_lp1FeasibleOn hN hLP (Finset.mem_univ i)

/-- Under `NoCycleWeightGtOneOn`, `rankOn V A rem` is itself a feasible solution to LP
`\eqref{lp1}` on `rem` (and hence the componentwise minimum feasible solution). -/
theorem rankOn_lp1FeasibleOn {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {rem : Finset (Fin n)}
    (hNoCyc : NoCycleWeightGtOneOn V A rem) :
    LP1FeasibleOn V A rem (rankOn V A rem) := by
  refine ⟨fun i hi => one_le_rankOn hi, fun i hi j hj => ?_⟩
  let p := rankPathOn V A rem i
  have hpSpec := mem_simplePathsEndingAt.1 (rankPathOn_mem (V := V) (A := A) hi)
  have hpNe : p ≠ [] := rankPathOn_ne_nil hi
  have hpLast : p.getLast hpNe = i := by
    have h := hpSpec.2.2
    rw [List.getLast?_eq_some_getLast hpNe] at h
    exact Option.some.inj h
  have hpSplit : p = p.dropLast ++ [i] := by
    conv_lhs => rw [← List.dropLast_append_getLast hpNe, hpLast]
  let w : List (Fin n) := p ++ [j]
  have hwWeight : pathWeight V A w = rankOn V A rem i * envyWeight V A i j := by
    have hwEq : w = p.dropLast ++ [i, j] := by
      dsimp only [w]
      conv_lhs => rw [hpSplit]
      simp [List.append_assoc]
    rw [hwEq, pathWeight_concat, ← hpSplit, rankPathOn_weight hi]
  have hwMem : ∀ u ∈ w, u ∈ rem := by
    intro u hu
    simp only [w, List.mem_append, List.mem_singleton] at hu
    rcases hu with hup | rfl
    · exact hpSpec.2.1 u hup
    · exact hj
  have hwLast : w.getLast? = some j := by simp [w]
  obtain ⟨q, hqMem, hqW, _, _⟩ := exists_simplePath_weight_ge hN hNoCyc w hwMem hwLast
  exact hwWeight ▸ hqW.trans (pathWeight_le_rankOn hqMem)

/-- Concatenation upper bound: for any walk `u :: rest` in `rem` ending at `i`,
`rankOn V A rem u * pathWeight V A (u :: rest) ≤ rankOn V A rem i`. -/
theorem rankOn_mul_pathWeight_le {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {rem : Finset (Fin n)}
    (hNoCyc : NoCycleWeightGtOneOn V A rem) {u i : Fin n} {rest : List (Fin n)}
    (hmem : ∀ x ∈ u :: rest, x ∈ rem) (hlast : (u :: rest).getLast? = some i) :
    rankOn V A rem u * pathWeight V A (u :: rest) ≤ rankOn V A rem i := by
  have hle := lp1_pathWeight_le hN (rankOn_lp1FeasibleOn hN hNoCyc) u rest hmem
  have hlast' : (u :: rest).getLast (List.cons_ne_nil _ _) = i := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
    exact Option.some.inj hlast
  rwa [hlast'] at hle

/-- **Root has rank 1** (Definition `\label{def:rank}`, `main.tex:386`):
`rankOn V A rem (rootOn V A rem i) = 1`. -/
theorem rankOn_rootOn_eq_one {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {rem : Finset (Fin n)}
    (hNoCyc : NoCycleWeightGtOneOn V A rem) {i : Fin n} (hi : i ∈ rem) :
    rankOn V A rem (rootOn V A rem i) = 1 := by
  have hrMem : rootOn V A rem i ∈ rem := rootOn_mem hi
  have hge : 1 ≤ rankOn V A rem (rootOn V A rem i) := one_le_rankOn hrMem
  have hpSpec := mem_simplePathsEndingAt.1 (rankPathOn_mem (V := V) (A := A) hi)
  have hpWeight : pathWeight V A (rankPathOn V A rem i) = rankOn V A rem i := rankPathOn_weight hi
  have hpos : 0 < rankOn V A rem i := rankOn_pos hi
  have hrEq : rootOn V A rem i = (rankPathOn V A rem i).head (rankPathOn_ne_nil hi) :=
    rootOn_eq_head hi
  have hle : rankOn V A rem (rootOn V A rem i) * rankOn V A rem i ≤ rankOn V A rem i := by
    rw [← hpWeight, hrEq]
    have haux : ∀ (p : List (Fin n)) (hp : p ≠ []),
        (∀ x ∈ p, x ∈ rem) → p.getLast? = some i →
        rankOn V A rem (p.head hp) * pathWeight V A p ≤ rankOn V A rem i := by
      intro p hp hpmem hplast
      cases p with
      | nil => exact absurd rfl hp
      | cons u rest => exact rankOn_mul_pathWeight_le hN hNoCyc hpmem hplast
    simpa [hpWeight] using haux (rankPathOn V A rem i) (rankPathOn_ne_nil hi) hpSpec.2.1 hpSpec.2.2
  exact le_antisymm (le_of_mul_le_mul_right (by simpa [one_mul] using hle) hpos) hge

/-- **Observation `\label{obs:rankpath}`** (`main.tex:437-439`, restricted to `rem`): for every
consecutive edge `j → k` along `rankPathOn V A rem i`,
`rankOn V A rem j * envyWeight V A j k = rankOn V A rem k`. -/
theorem rankPathOn_edge_mul_eq {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {rem : Finset (Fin n)}
    (hNoCyc : NoCycleWeightGtOneOn V A rem) {i j k : Fin n} (hi : i ∈ rem)
    {p₁ p₂ : List (Fin n)} (hsplit : rankPathOn V A rem i = p₁ ++ j :: k :: p₂) :
    rankOn V A rem j * envyWeight V A j k = rankOn V A rem k := by
  have hpSpec := mem_simplePathsEndingAt.1 (rankPathOn_mem (V := V) (A := A) hi)
  have hsub := hpSpec.2.1
  have hj : j ∈ rem := hsub j (by rw [hsplit]; simp)
  have hk : k ∈ rem := hsub k (by rw [hsplit]; simp)
  have hle : rankOn V A rem j * envyWeight V A j k ≤ rankOn V A rem k :=
    (rankOn_lp1FeasibleOn hN hNoCyc).2 j hj k hk
  have hp1Mem : p₁ ++ [j] ∈ simplePathsEndingAt rem j := by
    refine mem_simplePathsEndingAt.2 ⟨?_, ?_, by simp⟩
    · have hnd : (p₁ ++ j :: k :: p₂).Nodup := hsplit ▸ hpSpec.1
      have hsub1 : List.Sublist (p₁ ++ [j]) (p₁ ++ j :: k :: p₂) :=
        List.Sublist.append_left (List.Sublist.cons_cons j (List.nil_sublist _)) p₁
      exact hnd.sublist hsub1
    · intro x hx
      apply hsub
      rw [hsplit]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h1 | rfl
      · exact Or.inl h1
      · exact Or.inr (Or.inl rfl)
  have hp1Le : pathWeight V A (p₁ ++ [j]) ≤ rankOn V A rem j := pathWeight_le_rankOn hp1Mem
  have hdecomp : rankOn V A rem i =
      pathWeight V A (p₁ ++ [j]) * envyWeight V A j k * pathWeight V A (k :: p₂) := by
    rw [← rankPathOn_weight (V := V) (A := A) hi, hsplit, pathWeight_append,
      pathWeight_cons_cons, mul_assoc]
  have hp2Mem : ∀ x ∈ k :: p₂, x ∈ rem := fun x hx =>
    hsub x (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem j hx))
  have hp2Last : (k :: p₂).getLast? = some i := by
    have hlast := hpSpec.2.2
    rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    simpa [List.getLast?_cons_cons] using hlast
  have hchain : rankOn V A rem k * pathWeight V A (k :: p₂) ≤ rankOn V A rem i :=
    rankOn_mul_pathWeight_le hN hNoCyc hp2Mem hp2Last
  have hp2Nonneg : 0 ≤ pathWeight V A (k :: p₂) := pathWeight_nonneg hN A (k :: p₂)
  have hwNonneg : 0 ≤ envyWeight V A j k := envyWeight_nonneg hN A j k
  have hp2Pos : 0 < pathWeight V A (k :: p₂) := by
    by_contra hle0
    have h0 : pathWeight V A (k :: p₂) = 0 := le_antisymm (not_lt.1 hle0) hp2Nonneg
    have hri0 : rankOn V A rem i = 0 := by rw [hdecomp, h0, mul_zero]
    linarith [one_le_rankOn (V := V) (A := A) hi]
  have hgeMul :
      rankOn V A rem i ≤ (rankOn V A rem j * envyWeight V A j k) * pathWeight V A (k :: p₂) := by
    rw [hdecomp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp1Le hwNonneg) hp2Nonneg
  exact le_antisymm hle (le_of_mul_le_mul_right (hchain.trans hgeMul) hp2Pos)

/-- **Observation `\label{obs:rankpath}`** (`main.tex:437-439`, full instance): for every
consecutive edge `j → k` along `rankPath V A i`, `rank V A j * envyWeight V A j k = rank V A k`. -/
theorem rankPath_edge_mul_eq {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} (hNoCyc : NoCycleWeightGtOne V A) {i j k : Fin n}
    {p₁ p₂ : List (Fin n)} (hsplit : rankPath V A i = p₁ ++ j :: k :: p₂) :
    rank V A j * envyWeight V A j k = rank V A k :=
  rankPathOn_edge_mul_eq hN hNoCyc (Finset.mem_univ i) hsplit

/-- **Lemma `\label{lem:11}`** (`main.tex:444-457`, restricted to `rem`): for restricted additive
valuations, if every agent `i ∈ rem` holds only relevant goods (`A_i[i] = A_i`) and has strictly
positive bundle value, then LP `\eqref{lp1}` is feasible on `rem` and no cycle in `G_A` on `rem`
has weight product greater than `1`. -/
theorem restrictedAdditive_lp1FeasibleOn (W : RestrictedAdditive n m) {A : BundleAllocation n m}
    {rem : Finset (Fin n)}
    (hrel : ∀ i ∈ rem, relevantGoods W.toMonotoneValuation (A.bundle i) i = A.bundle i)
    (hpos : ∀ i ∈ rem, 0 < W.bundleVal i (A.bundle i)) :
    ∃ r : Fin n → ℝ, LP1FeasibleOn W.toMonotoneValuation A rem r := by
  rcases rem.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 1, ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  · set vals := rem.image fun i => W.inherentVal (A.bundle i)
    set m₀ := vals.min' (hne.image _)
    have hm₀_pos : 0 < m₀ := by
      obtain ⟨i₀, hi₀, heq⟩ := Finset.mem_image.1 (vals.min'_mem (hne.image _))
      change 0 < vals.min' (hne.image _)
      rw [← heq, ← W.bundleVal_eq_inherentVal_of_relevantGoods_eq (hrel i₀ hi₀)]
      exact hpos i₀ hi₀
    refine ⟨fun i => W.inherentVal (A.bundle i) / m₀, ?_, ?_⟩
    · intro i hi
      rw [one_le_div hm₀_pos]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
    · intro i hi j _
      have hvi_eq : W.bundleVal i (A.bundle i) = W.inherentVal (A.bundle i) :=
        W.bundleVal_eq_inherentVal_of_relevantGoods_eq (hrel i hi)
      have hvi_pos : 0 < W.inherentVal (A.bundle i) := hvi_eq ▸ hpos i hi
      have hmul :
          (W.inherentVal (A.bundle i) / m₀) * envyWeight W.toMonotoneValuation A i j =
            W.bundleVal i (A.bundle j) / m₀ := by
        rw [envyWeight_eq_div, AdditiveValuation.toMonotoneValuation_val,
          AdditiveValuation.toMonotoneValuation_val, hvi_eq]
        field_simp [hvi_pos.ne', hm₀_pos.ne']
      rw [hmul]
      exact div_le_div_of_nonneg_right (W.bundleVal_le_inherentVal i (A.bundle j)) hm₀_pos.le

/-- **Lemma `\label{lem:11}`** (`main.tex:444-457`, restricted to `rem`): for restricted additive
valuations with `A_i[i] = A_i` and `v_i(A_i) > 0` on `rem`, every cycle in `G_A` on `rem` has
weight product at most `1`. -/
theorem restrictedAdditive_noCycleWeightGtOneOn (W : RestrictedAdditive n m)
    {A : BundleAllocation n m} {rem : Finset (Fin n)}
    (hrel : ∀ i ∈ rem, relevantGoods W.toMonotoneValuation (A.bundle i) i = A.bundle i)
    (hpos : ∀ i ∈ rem, 0 < W.bundleVal i (A.bundle i)) :
    NoCycleWeightGtOneOn W.toMonotoneValuation A rem := by
  obtain ⟨r, hr⟩ := restrictedAdditive_lp1FeasibleOn W hrel hpos
  exact noCycleWeightGtOneOn_of_lp1FeasibleOn W.isNormalized hr

/-- **Lemma `\label{lem:11}`** (`main.tex:444-457`, full instance): for restricted additive
valuations with `A_i[i] = A_i` and `v_i(A_i) > 0` for all `i`, every cycle in `G_A` has weight
product at most `1`. -/
theorem restrictedAdditive_noCycleWeightGtOne (W : RestrictedAdditive n m)
    {A : BundleAllocation n m}
    (hrel : ∀ i : Fin n, relevantGoods W.toMonotoneValuation (A.bundle i) i = A.bundle i)
    (hpos : ∀ i : Fin n, 0 < W.bundleVal i (A.bundle i)) :
    NoCycleWeightGtOne W.toMonotoneValuation A :=
  restrictedAdditive_noCycleWeightGtOneOn W (fun i _ => hrel i) (fun i _ => hpos i)

/-- **Lemma `\label{lem:12}`** (`main.tex:465-470`): for restricted additive valuations, if `A` is
`(1/β)`-EFX (`β ≥ 1`) and `i → j` is an edge in `G_{β, A}`, then `v_i(A_j) = v(A_j)`. -/
theorem restrictedAdditive_envyEdge_val_eq_inherentVal (W : RestrictedAdditive n m)
    {β : ℝ} (_hβ : 1 ≤ β) {A : BundleAllocation n m}
    (hEFX : IsInvBetaEFX W.toMonotoneValuation β A)
    {i j : Fin n} (hedge : IsBetaEnvyEdge W.toMonotoneValuation β A i j) :
    W.bundleVal i (A.bundle j) = W.inherentVal (A.bundle j) := by
  refine le_antisymm (W.bundleVal_le_inherentVal i (A.bundle j)) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨g, hg, hwg0⟩ := W.exists_weight_eq_zero_of_bundleVal_lt_inherentVal hlt
  have hsdiff : W.bundleVal i (A.bundle j \ {g}) = W.bundleVal i (A.bundle j) := by
    have hadd := W.bundleVal_sdiff_singleton_add (i := i) hg
    linarith
  have hle := isInvBetaEFX_iff.1 hEFX i j g hg
  simp only [AdditiveValuation.toMonotoneValuation_val, hsdiff] at hle
  exact not_lt_of_ge hle hedge.2

end RankAndLP1

/-! ### Basic feasible allocations and Lemma `\label{lem:bfa}` -/

section BasicFeasibleAllocation

variable {n m : ℕ}

/-- Every instance with `n ≤ m` admits a basic feasible allocation (`main.tex:360-362`). -/
theorem exists_basicFeasibleAllocation (V : MonotoneValuation n m ℝ) (hnm : n ≤ m) :
    ∃ A : BundleAllocation n m, IsBasicFeasibleAllocation V A := by
  classical
  let singleAlloc (f : Fin n ↪ Fin m) : BundleAllocation n m :=
    { bundle := fun i => {f i}
      pairwiseDisjoint := fun i j hij =>
        Finset.disjoint_singleton.2 (f.injective.ne hij) }
  let S : Finset (BundleAllocation n m) :=
    (Finset.univ : Finset (Fin n ↪ Fin m)).image singleAlloc
  have hne : S.Nonempty := ⟨singleAlloc (Fin.castLEEmb hnm),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let obj (A : BundleAllocation n m) : ℝ := ∏ i : Fin n, V.val i (A.bundle i)
  obtain ⟨A, hAS, hAmax⟩ := Finset.exists_max_image S obj hne
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hAS
  refine ⟨singleAlloc f, fun i => Finset.card_singleton (f i), fun B hB => ?_⟩
  have hBmem : B ∈ S := by
    have hex : ∀ i : Fin n, ∃ g : Fin m, B.bundle i = {g} := fun i => Finset.card_eq_one.1 (hB i)
    choose g hg using hex
    have hginj : Function.Injective g := fun i j hij => by
      by_contra hne_ij
      have hdisj : Disjoint (B.bundle i) (B.bundle j) := B.pairwiseDisjoint hne_ij
      rw [hg i, hg j, hij] at hdisj
      exact Finset.disjoint_singleton.1 hdisj rfl
    refine Finset.mem_image.2 ⟨⟨g, hginj⟩, Finset.mem_univ _, ?_⟩
    ext i x
    simp [singleAlloc, hg i]
  exact hAmax B hBmem

/-- Induced monotone valuation on a subset of agents `eN : Fin n' ↪ Fin n` and a subset of goods
`eM : Fin m' ↪ Fin m`. -/
def inducedMonotoneValuation {n' m' : ℕ} (V : MonotoneValuation n m ℝ)
    (eN : Fin n' ↪ Fin n) (eM : Fin m' ↪ Fin m) : MonotoneValuation n' m' ℝ where
  val i S := V.val (eN i) (S.map eM)
  mono i _ _ hST := V.mono (eN i) (Finset.map_subset_map.2 hST)

/-- Induced restricted additive valuation on subsets of agents and goods. -/
def inducedRestrictedAdditive {n' m' : ℕ} (W : RestrictedAdditive n m)
    (eN : Fin n' ↪ Fin n) (eM : Fin m' ↪ Fin m) : RestrictedAdditive n' m' where
  weight i g := W.weight (eN i) (eM g)
  weight_nonneg i g := W.weight_nonneg (eN i) (eM g)
  inherent g := W.inherent (eM g)
  inherent_nonneg g := W.inherent_nonneg (eM g)
  weight_eq_zero_or_inherent i g := W.weight_eq_zero_or_inherent (eN i) (eM g)

theorem inducedRestrictedAdditive_toMonotoneValuation {n' m' : ℕ} (W : RestrictedAdditive n m)
    (eN : Fin n' ↪ Fin n) (eM : Fin m' ↪ Fin m) :
    (inducedRestrictedAdditive W eN eM).toMonotoneValuation =
      inducedMonotoneValuation W.toMonotoneValuation eN eM := by
  cases h1 : (inducedRestrictedAdditive W eN eM).toMonotoneValuation
  cases h2 : inducedMonotoneValuation W.toMonotoneValuation eN eM
  congr 1
  funext i S
  have := congrArg (fun V => V.val i S) h1
  have := congrArg (fun V => V.val i S) h2
  simp only [inducedRestrictedAdditive, inducedMonotoneValuation,
    AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal, Finset.sum_map] at *
  linarith

theorem isRelevant_inducedMonotoneValuation_imp {n' m' : ℕ} {V : MonotoneValuation n m ℝ}
    {eN : Fin n' ↪ Fin n} {eM : Fin m' ↪ Fin m} {i : Fin n'} {g : Fin m'}
    (h : IsRelevant (inducedMonotoneValuation V eN eM) i g) :
    IsRelevant V (eN i) (eM g) := by
  obtain ⟨S, hgS, hne⟩ := isRelevant_iff.1 h
  refine isRelevant_iff.2 ⟨S.map eM, by simpa using hgS, ?_⟩
  simpa [inducedMonotoneValuation, Finset.map_insert] using hne

theorem isPQBounded_inducedMonotoneValuation {n' m' : ℕ} {V : MonotoneValuation n m ℝ}
    {p q : ℕ∞} (hPQ : IsPQBounded V p q) (eN : Fin n' ↪ Fin n) (eM : Fin m' ↪ Fin m) :
    IsPQBounded (inducedMonotoneValuation V eN eM) p q := by
  refine ⟨fun g S hS => ?_, fun i j hij T hT => ?_⟩
  · have hcard : (S.map eN).card = S.card := Finset.card_map eN
    rw [← hcard]
    refine hPQ.1 (eM g) (S.map eN) fun a ha => ?_
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.1 ha
    exact isRelevant_inducedMonotoneValuation_imp (hS i hiS)
  · have hcard : (T.map eM).card = T.card := Finset.card_map eM
    rw [← hcard]
    refine hPQ.2 (eN i) (eN j) (eN.injective.ne hij) (T.map eM) fun g' hg' => ?_
    obtain ⟨g, hgT, rfl⟩ := Finset.mem_map.1 hg'
    exact ⟨isRelevant_inducedMonotoneValuation_imp (hT g hgT).1,
      isRelevant_inducedMonotoneValuation_imp (hT g hgT).2⟩

/-- Lift any allocation on `(eN, eM)` to `(Fin n, Fin m)` by matching `M[N_c]` to `N_c` (at most
one good per agent) and assigning any globally irrelevant leftover goods (when `n' = 0`) to an
unmatched agent in `N_c`. -/
private theorem lift_allocation_from_hall_constrained {V : MonotoneValuation n m ℝ}
    (hN : IsNormalized V) (hSM : IsStrictlyMonotoneRelevant V)
    {Nc : Finset (Fin n)}
    (hHall : (Nc.biUnion fun i => relevantGoods V Finset.univ i).card < Nc.card) :
    ∃ (n' m' : ℕ) (eN : Fin n' ↪ Fin n) (eM : Fin m' ↪ Fin m),
      n' < n ∧ (n' = 0 → m' = 0) ∧
      (∀ (α : ℝ), 0 ≤ α → ∀ (Y' : BundleAllocation n' m'),
        ∃ Y : BundleAllocation n m,
          (Y'.IsComplete → Y.IsComplete) ∧
          (pool Y).card ≤ (pool Y').card ∧
          (IsApproxEFX (inducedMonotoneValuation V eN eM) α Y' → IsApproxEFX V α Y) ∧
          (IsApproxEF2X (inducedMonotoneValuation V eN eM) α Y' → IsApproxEF2X V α Y)) := by
  classical
  let Mc : Finset (Fin m) := Nc.biUnion fun i => relevantGoods V Finset.univ i
  have hNc_ne : Nc.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hHall)
  let Nrem : Finset (Fin n) := Finset.univ \ Nc
  let Mrem : Finset (Fin m) := if Nrem.Nonempty then Finset.univ \ Mc else ∅
  have hNrem_lt : Nrem.card < n := by
    have hsum : Nrem.card + Nc.card = n := by
      simpa [Nrem, Fintype.card_fin] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Nc)
    have hpos : 0 < Nc.card := Finset.card_pos.2 hNc_ne
    omega
  let eN : Fin Nrem.card ↪ Fin n :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Nrem)).symm.toEmbedding.trans
      (Function.Embedding.subtype _)
  let eM : Fin Mrem.card ↪ Fin m :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Mrem)).symm.toEmbedding.trans
      (Function.Embedding.subtype _)
  have hrangeN : ∀ a : Fin n, (∃ i : Fin Nrem.card, eN i = a) ↔ a ∈ Nrem := by
    intro a
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFinOfCardEq (Fintype.card_coe Nrem)).symm i).2
    · intro ha
      refine ⟨Fintype.equivFinOfCardEq (Fintype.card_coe Nrem) ⟨a, ha⟩, ?_⟩
      simp [eN]
  have hrangeM : ∀ g : Fin m, (∃ x : Fin Mrem.card, eM x = g) ↔ g ∈ Mrem := by
    intro g
    constructor
    · rintro ⟨x, rfl⟩
      exact ((Fintype.equivFinOfCardEq (Fintype.card_coe Mrem)).symm x).2
    · intro hg
      refine ⟨Fintype.equivFinOfCardEq (Fintype.card_coe Mrem) ⟨g, hg⟩, ?_⟩
      simp [eM]
  -- Build an injection `matchGood : Mc ↪ Nc` and pick an unmatched agent `u₀ ∈ Nc`
  let eqMc := Fintype.equivFinOfCardEq (Fintype.card_coe Mc)
  let eqNc := Fintype.equivFinOfCardEq (Fintype.card_coe Nc)
  have hcard_lt : Mc.card < Nc.card := hHall
  let matchFun (g : Fin m) : Option (Fin n) :=
    if hg : g ∈ Mc then
      some (eqNc.symm ⟨(eqMc ⟨g, hg⟩).val, lt_trans (eqMc ⟨g, hg⟩).isLt hcard_lt⟩).1
    else none
  let u₀ : Fin n := (eqNc.symm ⟨Mc.card, hcard_lt⟩).1
  have hu₀_mem : u₀ ∈ Nc := (eqNc.symm ⟨Mc.card, hcard_lt⟩).2
  have hu₀_unmatched : ∀ g : Fin m, matchFun g ≠ some u₀ := by
    intro g hEq
    simp only [matchFun] at hEq
    split_ifs at hEq with hg
    have hval := congrArg (Fin.val (n := Nc.card))
      (eqNc.symm.injective (Subtype.ext (Option.some.inj hEq)))
    exact (eqMc ⟨g, hg⟩).isLt.ne hval
  have hmatch_mem : ∀ {g : Fin m} {a : Fin n}, matchFun g = some a → g ∈ Mc ∧ a ∈ Nc := by
    intro g a hEq
    simp only [matchFun] at hEq
    split_ifs at hEq with hg
    refine ⟨hg, ?_⟩
    rw [← Option.some.inj hEq]
    exact (eqNc.symm _).2
  have hmatch_inj : ∀ {g₁ g₂ : Fin m} {a : Fin n},
      matchFun g₁ = some a → matchFun g₂ = some a → g₁ = g₂ := by
    intro g₁ g₂ a h₁ h₂
    simp only [matchFun] at h₁ h₂
    split_ifs at h₁ with hg₁
    split_ifs at h₂ with hg₂
    have hsub : (eqNc.symm ⟨(eqMc ⟨g₁, hg₁⟩).val, lt_trans (eqMc ⟨g₁, hg₁⟩).isLt hcard_lt⟩) =
        (eqNc.symm ⟨(eqMc ⟨g₂, hg₂⟩).val, lt_trans (eqMc ⟨g₂, hg₂⟩).isLt hcard_lt⟩) :=
      Subtype.ext ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    have hfin : (eqMc ⟨g₁, hg₁⟩) = (eqMc ⟨g₂, hg₂⟩) :=
      Fin.ext (congrArg (Fin.val (n := Nc.card)) (eqNc.symm.injective hsub))
    exact congrArg Subtype.val (eqMc.injective hfin)
  have hirr_outside_Mc : ∀ a ∈ Nc, ∀ g : Fin m, g ∉ Mc → ¬ IsRelevant V a g := by
    intro a ha g hgMc hrel
    have hpos : 0 < V.val a {g} := (isRelevant_iff_val_singleton_pos hN hSM a g).1 hrel
    exact hgMc (Finset.mem_biUnion.2 ⟨a, ha, mem_relevantGoods.2 ⟨Finset.mem_univ g, hpos⟩⟩)
  have hMrem_zero : Nrem.card = 0 → Mrem.card = 0 := fun h0 => by
    have hnot : ¬ Nrem.Nonempty := Finset.not_nonempty_iff_eq_empty.2 (Finset.card_eq_zero.1 h0)
    simp [Mrem, hnot]
  refine ⟨Nrem.card, Mrem.card, eN, eM, hNrem_lt, hMrem_zero, fun α _hα Y' => ?_⟩
  let bundleFun (a : Fin n) : Finset (Fin m) :=
    if hNrem : a ∈ Nrem then
      (Y'.bundle (Fintype.equivFinOfCardEq (Fintype.card_coe Nrem) ⟨a, hNrem⟩)).map eM
    else if a = u₀ ∧ ¬ Nrem.Nonempty then
      Finset.univ \ Mc
    else
      Mc.filter fun g => matchFun g = some a
  have hdisj : Pairwise fun a b => Disjoint (bundleFun a) (bundleFun b) := by
    intro a b hab
    refine Finset.disjoint_left.2 fun g hga hgb => ?_
    dsimp only [bundleFun] at hga hgb
    by_cases haN : a ∈ Nrem <;> by_cases hbN : b ∈ Nrem
    · rw [dite_eq_left haN] at hga
      rw [dite_eq_left hbN] at hgb
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.1 hga
      obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_map.1 hgb
      have hxx := eM.injective hxEq
      subst hxx
      have hiEq := Y'.eq_of_mem_bundle hx₁ hx₂
      exact hab (congrArg Subtype.val
        ((Fintype.equivFinOfCardEq (Fintype.card_coe Nrem)).injective hiEq))
    · rw [dite_eq_left haN] at hga
      rw [dite_eq_right hbN] at hgb
      have hneNrem : Nrem.Nonempty := ⟨a, haN⟩
      rw [ite_eq_right (fun h => h.2 hneNrem)] at hgb
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hga
      have hgMrem : eM x ∈ Mrem := (hrangeM (eM x)).1 ⟨x, rfl⟩
      simp only [Mrem, ite_eq_left hneNrem, Finset.mem_sdiff, Finset.mem_univ, true_and] at hgMrem
      exact hgMrem (Finset.mem_filter.1 hgb).1
    · rw [dite_eq_right haN] at hga
      rw [dite_eq_left hbN] at hgb
      have hneNrem : Nrem.Nonempty := ⟨b, hbN⟩
      rw [ite_eq_right (fun h => h.2 hneNrem)] at hga
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hgb
      have hgMrem : eM x ∈ Mrem := (hrangeM (eM x)).1 ⟨x, rfl⟩
      simp only [Mrem, ite_eq_left hneNrem, Finset.mem_sdiff, Finset.mem_univ, true_and] at hgMrem
      exact hgMrem (Finset.mem_filter.1 hga).1
    · rw [dite_eq_right haN] at hga
      rw [dite_eq_right hbN] at hgb
      split_ifs at hga with hau <;> split_ifs at hgb with hbu
      · exact hab (hau.1.trans hbu.1.symm)
      · exact (Finset.mem_sdiff.1 hga).2 (Finset.mem_filter.1 hgb).1
      · exact (Finset.mem_sdiff.1 hgb).2 (Finset.mem_filter.1 hga).1
      · have h1 := (Finset.mem_filter.1 hga).2
        have h2 := (Finset.mem_filter.1 hgb).2
        exact hab (Option.some.inj (h1.symm.trans h2))
  let Y : BundleAllocation n m := ⟨bundleFun, hdisj⟩
  have hY_Nrem (i : Fin Nrem.card) : Y.bundle (eN i) = (Y'.bundle i).map eM := by
    have hmem : eN i ∈ Nrem := (hrangeN (eN i)).1 ⟨i, rfl⟩
    have hinv : Fintype.equivFinOfCardEq (Fintype.card_coe Nrem) ⟨eN i, hmem⟩ = i := by
      simp [eN]
    simp [Y, bundleFun, dite_eq_left hmem, hinv]
  have hMc_alloc : ∀ g ∈ Mc, g ∈ Y.allocatedGoods := by
    intro g hgMc
    have hval : ∃ a : Fin n, matchFun g = some a := by
      refine ⟨(eqNc.symm ⟨(eqMc ⟨g, hgMc⟩).val, lt_trans (eqMc ⟨g, hgMc⟩).isLt hcard_lt⟩).1, ?_⟩
      simp [matchFun, dite_eq_left hgMc]
    obtain ⟨a, ha⟩ := hval
    have haNc : a ∈ Nc := (hmatch_mem ha).2
    have haNotNrem : a ∉ Nrem := fun h => (Finset.mem_sdiff.1 h).2 haNc
    have haNeU : a ≠ u₀ := fun hEq => hu₀_unmatched g (hEq ▸ ha)
    refine BundleAllocation.mem_allocatedGoods.2 ⟨a, ?_⟩
    simp only [Y, bundleFun, dite_eq_right haNotNrem,
      ite_eq_right (fun h : a = u₀ ∧ _ => haNeU h.1), Finset.mem_filter]
    exact ⟨hgMc, ha⟩
  have hY_pool_sub : pool Y ⊆ (pool Y').map eM := by
    intro g hgPool
    have hgNotMc : g ∉ Mc := fun hgMc =>
      (mem_pool.1 hgPool) (BundleAllocation.mem_allocatedGoods.1 (hMc_alloc g hgMc)).choose
        (BundleAllocation.mem_allocatedGoods.1 (hMc_alloc g hgMc)).choose_spec
    by_cases hneNrem : Nrem.Nonempty
    · have hgMrem : g ∈ Mrem := by
        simp [Mrem, ite_eq_left hneNrem, hgNotMc]
      obtain ⟨x, rfl⟩ := (hrangeM g).2 hgMrem
      refine Finset.mem_map.2 ⟨x, mem_pool.2 fun i hxi => ?_, rfl⟩
      have hmemY : eM x ∈ Y.bundle (eN i) := by
        rw [hY_Nrem i]
        exact Finset.mem_map_of_mem eM hxi
      exact mem_pool.1 hgPool (eN i) hmemY
    · have hu₀NotNrem : u₀ ∉ Nrem := fun h => (Finset.mem_sdiff.1 h).2 hu₀_mem
      have hmemY : g ∈ Y.bundle u₀ := by
        simp [Y, bundleFun, dite_eq_right hu₀NotNrem, hneNrem, hgNotMc]
      exact absurd hmemY (mem_pool.1 hgPool u₀)
  have hNc_card_le_one : ∀ a : Fin n, a ∉ Nrem → ¬ (a = u₀ ∧ ¬ Nrem.Nonempty) →
      (Y.bundle a).card ≤ 1 := by
    intro a haNotNrem hnotu
    simp only [Y, bundleFun, dite_eq_right haNotNrem, ite_eq_right hnotu]
    refine Finset.card_le_one.2 fun g₁ hg₁ g₂ hg₂ =>
      hmatch_inj (Finset.mem_filter.1 hg₁).2 (Finset.mem_filter.1 hg₂).2
  have hY_Nrem_sub_sdiff_Mc : ∀ a ∈ Nrem, ∀ g ∈ Y.bundle a, g ∉ Mc := by
    intro a haNrem g hg
    obtain ⟨i, rfl⟩ := (hrangeN a).2 haNrem
    rw [hY_Nrem i] at hg
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hg
    have hgMrem : eM x ∈ Mrem := (hrangeM (eM x)).1 ⟨x, rfl⟩
    have hneNrem : Nrem.Nonempty := ⟨eN i, haNrem⟩
    simp only [Mrem, ite_eq_left hneNrem, Finset.mem_sdiff, Finset.mem_univ, true_and] at hgMrem
    exact hgMrem
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro hcomp'
    rw [isComplete_iff_pool_eq_empty] at hcomp' ⊢
    rw [hcomp', Finset.map_empty] at hY_pool_sub
    exact Finset.subset_empty.1 hY_pool_sub
  · calc (pool Y).card ≤ ((pool Y').map eM).card := Finset.card_le_card hY_pool_sub
      _ = (pool Y').card := Finset.card_map eM
  · intro hEFX'
    rw [isApproxEFX_iff] at hEFX' ⊢
    intro a b g hg
    by_cases hbN : b ∈ Nrem
    · by_cases haN : a ∈ Nrem
      · obtain ⟨ia, rfl⟩ := (hrangeN a).2 haN
        obtain ⟨ib, rfl⟩ := (hrangeN b).2 hbN
        rw [hY_Nrem ib] at hg
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hg
        rw [hY_Nrem ia, hY_Nrem ib, ← Finset.map_singleton, ← Finset.map_sdiff]
        exact hEFX' ia ib x hx
      · have haNc : a ∈ Nc := by
          by_contra h
          exact haN (Finset.mem_sdiff.2 ⟨Finset.mem_univ a, h⟩)
        have hzero : V.val a (Y.bundle b \ {g}) = 0 :=
          val_eq_zero_of_forall_not_isRelevant hN fun x hx =>
            hirr_outside_Mc a haNc x (hY_Nrem_sub_sdiff_Mc b hbN x (Finset.mem_sdiff.1 hx).1)
        rw [hzero, mul_zero]
        exact hN.val_nonneg a _
    · by_cases hbu : b = u₀ ∧ ¬ Nrem.Nonempty
      · have haNc : a ∈ Nc := by
          by_contra h
          exact hbu.2 ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_univ a, h⟩⟩
        have hbEq : Y.bundle b = Finset.univ \ Mc := by
          simp only [Y, bundleFun, dite_eq_right hbN, ite_eq_left hbu]
        have hzero : V.val a (Y.bundle b \ {g}) = 0 := by
          refine val_eq_zero_of_forall_not_isRelevant hN fun x hx =>
            hirr_outside_Mc a haNc x ?_
          have hxB := (Finset.mem_sdiff.1 hx).1
          rw [hbEq] at hxB
          exact (Finset.mem_sdiff.1 hxB).2
        rw [hzero, mul_zero]
        exact hN.val_nonneg a _
      · have hle1 := hNc_card_le_one b hbN hbu
        have hemp : Y.bundle b \ {g} = ∅ := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and, not_not]
          intro hxb
          exact Finset.card_le_one.1 hle1 x hxb g hg
        rw [hemp, hN.val_empty a, mul_zero]
        exact hN.val_nonneg a _
  · intro hEF2X'
    rw [isApproxEF2X_iff] at hEF2X' ⊢
    intro a b g₁ hg₁ g₂ hg₂
    by_cases hbN : b ∈ Nrem
    · by_cases haN : a ∈ Nrem
      · obtain ⟨ia, rfl⟩ := (hrangeN a).2 haN
        obtain ⟨ib, rfl⟩ := (hrangeN b).2 hbN
        rw [hY_Nrem ib] at hg₁ hg₂
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.1 hg₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.1 hg₂
        have hpair : ({eM x₁, eM x₂} : Finset (Fin m)) =
            ({x₁, x₂} : Finset (Fin Mrem.card)).map eM := by
          ext z; simp
        rw [hY_Nrem ia, hY_Nrem ib, hpair, ← Finset.map_sdiff]
        exact hEF2X' ia ib x₁ hx₁ x₂ hx₂
      · have haNc : a ∈ Nc := by
          by_contra h
          exact haN (Finset.mem_sdiff.2 ⟨Finset.mem_univ a, h⟩)
        have hzero : V.val a (Y.bundle b \ {g₁, g₂}) = 0 :=
          val_eq_zero_of_forall_not_isRelevant hN fun x hx =>
            hirr_outside_Mc a haNc x (hY_Nrem_sub_sdiff_Mc b hbN x (Finset.mem_sdiff.1 hx).1)
        rw [hzero, mul_zero]
        exact hN.val_nonneg a _
    · by_cases hbu : b = u₀ ∧ ¬ Nrem.Nonempty
      · have haNc : a ∈ Nc := by
          by_contra h
          exact hbu.2 ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_univ a, h⟩⟩
        have hbEq : Y.bundle b = Finset.univ \ Mc := by
          simp only [Y, bundleFun, dite_eq_right hbN, ite_eq_left hbu]
        have hzero : V.val a (Y.bundle b \ {g₁, g₂}) = 0 := by
          refine val_eq_zero_of_forall_not_isRelevant hN fun x hx =>
            hirr_outside_Mc a haNc x ?_
          have hxB := (Finset.mem_sdiff.1 hx).1
          rw [hbEq] at hxB
          exact (Finset.mem_sdiff.1 hxB).2
        rw [hzero, mul_zero]
        exact hN.val_nonneg a _
      · have hle1 := hNc_card_le_one b hbN hbu
        have hemp : Y.bundle b \ {g₁, g₂} = ∅ := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and, not_not]
          intro hxb
          exact Or.inl (Finset.card_le_one.1 hle1 x hxb g₁ hg₁)
        rw [hemp, hN.val_empty a, mul_zero]
        exact hN.val_nonneg a _

/-- **Lemma `\label{lem:bfa}`** (`main.tex:367-374`): if `A` is a basic feasible allocation and
some agent `i₀` has `v_{i₀}(A_{i₀}) = 0`, then by Hall's marriage theorem there exists a strictly
smaller sub-instance `(eN, eM)` (`n' < n`) such that any `α-EFX` or `α-EF2X` allocation (complete
or partial) for the sub-instance induces an allocation with the same guarantee (and no more
unallocated goods) for the original instance. -/
theorem bfa_zero_val_reduction {V : MonotoneValuation n m ℝ}
    (hN : IsNormalized V) (hSM : IsStrictlyMonotoneRelevant V)
    {A : BundleAllocation n m} (hBFA : IsBasicFeasibleAllocation V A)
    {i₀ : Fin n} (hzero : V.val i₀ (A.bundle i₀) = 0) :
    ∃ (n' m' : ℕ) (eN : Fin n' ↪ Fin n) (eM : Fin m' ↪ Fin m),
      n' < n ∧ (n' = 0 → m' = 0) ∧
      (∀ (α : ℝ), 0 ≤ α → ∀ (Y' : BundleAllocation n' m'),
        ∃ Y : BundleAllocation n m,
          (Y'.IsComplete → Y.IsComplete) ∧
          (pool Y).card ≤ (pool Y').card ∧
          (IsApproxEFX (inducedMonotoneValuation V eN eM) α Y' → IsApproxEFX V α Y) ∧
          (IsApproxEF2X (inducedMonotoneValuation V eN eM) α Y' → IsApproxEF2X V α Y)) := by
  have hprod0 : ∏ i : Fin n, V.val i (A.bundle i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
  have hno_inj : ¬ ∃ f : Fin n → Fin m, Function.Injective f ∧
      ∀ i : Fin n, f i ∈ relevantGoods V Finset.univ i := by
    rintro ⟨f, hfinj, hfmem⟩
    let B : BundleAllocation n m :=
      { bundle := fun i => {f i}
        pairwiseDisjoint := fun i j hij => Finset.disjoint_singleton.2 (hfinj.ne hij) }
    have hBcard : ∀ i : Fin n, (B.bundle i).card = 1 := fun i => Finset.card_singleton (f i)
    have hBpos : 0 < ∏ i : Fin n, V.val i (B.bundle i) :=
      Finset.prod_pos fun i _ => (mem_relevantGoods.1 (hfmem i)).2
    have hle := hBFA.2 B hBcard
    linarith
  have hHall_fail : ¬ ∀ S : Finset (Fin n),
      S.card ≤ (S.biUnion fun i => relevantGoods V Finset.univ i).card := by
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
    exact hno_inj
  push Not at hHall_fail
  obtain ⟨Nc, hHall⟩ := hHall_fail
  exact lift_allocation_from_hall_constrained hN hSM hHall

/-- When `m < n`, Hall's condition fails with `Nc = Finset.univ` and the instance directly admits a
complete `EFX` allocation (allocating each good to a distinct agent). -/
theorem exists_complete_efx_of_lt (V : MonotoneValuation n m ℝ) (hN : IsNormalized V)
    (hmn : m < n) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ V.IsEFX A := by
  let A : BundleAllocation n m :=
    { bundle := fun i => if h : i.val < m then {⟨i.val, h⟩} else ∅
      pairwiseDisjoint := fun i j hij => by
        dsimp only
        split_ifs with hi hj
        · exact Finset.disjoint_singleton.2 fun hEq =>
            hij (Fin.ext (congrArg (Fin.val (n := m)) hEq))
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _ }
  refine ⟨A, fun g => ⟨⟨g.val, lt_trans g.isLt hmn⟩, ?_⟩, fun i j g hg => ?_⟩
  · simp [A]
  · have hle1 : (A.bundle j).card ≤ 1 := by
      dsimp only [A]
      split_ifs <;> simp
    have hemp : A.bundle j \ {g} = ∅ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and, not_not]
      intro hxj
      exact Finset.card_le_one.1 hle1 x hxj g hg
    rw [hemp, hN.val_empty i]
    exact hN.val_nonneg i _

end BasicFeasibleAllocation

/-! ### Section 4 (`sec:7`) Warmup: Property `\ref{prop:51}` and envy-cycle resolution -/

section WarmupSection4

variable {n m : ℕ}

/-- Property `\ref{prop:51}` (`main.tex:544`): every non-source agent `i` in `G_{1, A}` holds only
goods relevant to `i`. -/
def Property51 (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, (∃ j : Fin n, IsBetaEnvyEdge V 1 A j i) →
    relevantGoods V (A.bundle i) i = A.bundle i

/-- Section 4 potential function `φ(χ) = (∑ v_i(χ_i), ∑ |χ_i|)` (`main.tex:537`). -/
def warmupPotential (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) : ℝ × ℕ :=
  (∑ i : Fin n, V.val i (A.bundle i), ∑ i : Fin n, (A.bundle i).card)

/-- Resolving an envy cycle given by a permutation `σ` in `G_{1, A}` (`main.tex:550`): each moved
agent `i` (`σ i ≠ i`) receives `A_{σ(i)}[i]` (returning irrelevant goods to the pool), while
fixed agents (`σ i = i`) keep their bundles unchanged. -/
noncomputable def resolveEnvyCycle (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (σ : Equiv.Perm (Fin n)) : BundleAllocation n m where
  bundle i := if σ i ≠ i then relevantGoods V (A.bundle (σ i)) i else A.bundle i
  pairwiseDisjoint i j hij := by
    have hsub (k : Fin n) :
        (if σ k ≠ k then relevantGoods V (A.bundle (σ k)) k else A.bundle k) ⊆
          A.bundle (σ k) := by
      split_ifs with hk
      · exact relevantGoods_subset V _ k
      · push Not at hk; rw [hk]
    exact (A.pairwiseDisjoint (σ.injective.ne hij)).mono (hsub i) (hsub j)

/-- Section 4 envy-cycle resolution (`main.tex:550`): resolving a nontrivial directed envy cycle
`σ` in `G_{1, A}` preserves `IsEFX` and Property `\ref{prop:51}`, and strictly increases the
social welfare (first coordinate of `warmupPotential`). -/
theorem resolveEnvyCycle_preserves_property51_and_increases_potential
    {V : MonotoneValuation n m ℝ} (hN : IsNormalized V) (hSM : IsStrictlyMonotoneRelevant V)
    {A : BundleAllocation n m} (hP51 : Property51 V A) (hEFX : V.IsEFX A)
    {σ : Equiv.Perm (Fin n)}
    (hcyc : ∀ i : Fin n, σ i ≠ i → IsBetaEnvyEdge V 1 A i (σ i))
    (hne : ∃ i₀ : Fin n, σ i₀ ≠ i₀) :
    let A' := resolveEnvyCycle V A σ
    V.IsEFX A' ∧ Property51 V A' ∧
      (warmupPotential V A).1 < (warmupPotential V A').1 := by
  let A' := resolveEnvyCycle V A σ
  have hval_moved : ∀ i : Fin n, σ i ≠ i →
      V.val i (A'.bundle i) = V.val i (A.bundle (σ i)) := by
    intro i hi
    simp only [A', resolveEnvyCycle, ite_eq_left hi]
    exact val_relevantGoods_eq hN hSM i (A.bundle (σ i))
  have hval_fixed : ∀ i : Fin n, σ i = i → A'.bundle i = A.bundle i := by
    intro i hi
    simp only [A', resolveEnvyCycle, ite_eq_right (not_not.2 hi)]
  have hval_ge : ∀ i : Fin n, V.val i (A.bundle i) ≤ V.val i (A'.bundle i) := by
    intro i
    by_cases hi : σ i ≠ i
    · rw [hval_moved i hi]
      have hedge := (hcyc i hi).2
      linarith
    · push Not at hi
      rw [hval_fixed i hi]
  refine ⟨?_, ?_, ?_⟩
  · intro i j g hg
    have hsub : A'.bundle j ⊆ A.bundle (σ j) := by
      dsimp only [A', resolveEnvyCycle]
      split_ifs with hj
      · exact relevantGoods_subset V _ j
      · push Not at hj; rw [hj]
    have hsdiff : A'.bundle j \ {g} ⊆ A.bundle (σ j) \ {g} :=
      Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl
    exact (V.mono i hsdiff).trans ((hEFX i (σ j) g (hsub hg)).trans (hval_ge i))
  · intro i ⟨j, hji⟩
    by_cases hi : σ i ≠ i
    · simp only [resolveEnvyCycle, ite_eq_left hi]
      ext g
      simp only [mem_relevantGoods, and_self_right]
    · push Not at hi
      rw [hval_fixed i hi]
      refine hP51 i ⟨j, hji.1, ?_⟩
      have hge := hval_ge j
      have hgt := hji.2
      rw [hval_fixed i hi] at hgt
      linarith
  · obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.sum_lt_sum (fun i _ => hval_ge i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [hval_moved i₀ hi₀]
    have hgt := (hcyc i₀ hi₀).2
    linarith

end WarmupSection4

end Papers.arxiv_2407_05139
