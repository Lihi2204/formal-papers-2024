module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "Anarchy in the APSP:
   Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall", arXiv:2404.08173,
   https://arxiv.org/abs/2404.08173, DOI: https://doi.org/10.4230/LIPIcs.FUN.2024.19. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.ShortestPaths.Power
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2404_08173.MainTheorem
import Mathlib.Data.Fintype.BigOperators

/-!
# Proper-to-Valley Reduction (Lemma 5.4) and Algorithm 4 Counterexample

This module formalizes the first part of Section 5.2 of Jaehyun Koo, *Anarchy in the APSP:
Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall* (`arXiv:2404.08173`):

1. **Lemma 5.4** (`lem:propvalley`, `main.tex:713-718`): we give a compiling 3-vertex DAG
   counterexample (`lem_propvalley_literal_counterexample`) showing that exact weight equality fails
   when `G^2` introduces a cheaper 2-edge shortcut, and prove the sharp minimum-weight repair
   (`isGLB_properPath_iff_valleyPath_sq`).
2. **Algorithm 4** (`alg:complete`, `main.tex:736-767`): we formalize the paper's original
   doubling procedure (`paperAlg4`) and prove a compiling 4-vertex DAG counterexample
   (`paperAlg4_counterexample`) showing `paperAlg4` returns `3` on `0 → 1 → 3 → 2` where `alg:ijk`
   returns `∞` (because `APSP(AscendingValley)` admits interior vertices `v` with `i < v < j`).

The repaired Schur-complement divide-and-conquer theory replacing Algorithm 4 is proved in
`Papers.arxiv_2404_08173.LowerPrefix`.

## Main definitions

* `sqGraph`: the squared adjacency matrix `A(G) ⊙ A(G) = withOneDiag W * withOneDiag W`.
* `paperAlg4Step`, `paperAlg4`: the paper's original Algorithm 4 (`alg:complete`,
  `main.tex:736-767`).

## Main results

* `lem_propvalley_literal_counterexample`, `isGLB_properPath_iff_valleyPath_sq`: counterexample
  and repaired minimum-weight version of Lemma 5.4 (`lem:propvalley`).
* `paperAlg4_counterexample`: counterexample to the paper's original Algorithm 4 (`alg:complete`).
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths

namespace Papers.arxiv_2404_08173

/-! ### Squared graph `G^2` and Lemma 5.4 (`lem:propvalley`) -/

/-- Squared adjacency matrix `A(G^2) = A(G) ⊙ A(G)` where entry `(i, j)` is the minimum weight of
a walk from `i` to `j` in `G` using at most `2` edges (`main.tex:711-715`). -/
@[expose] def sqGraph {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) : Matrix (Fin n) (Fin n) (MinTropical R) :=
  withOneDiag W * withOneDiag W

theorem sqGraph_eq_one_add_sq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) :
    sqGraph W = (1 + W) ^ 2 := by
  rw [sqGraph, one_add_eq_withOneDiag hW, sq]

theorem sqGraph_le_walkWeight_of_length_le_two {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {n : ℕ} {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (i : Fin n) (l : List (Fin n)) (hl : l.length ≤ 2) :
    sqGraph W i (l.getLastD i) ≤ walkWeight W i l := by
  rw [sqGraph_eq_one_add_sq hW]
  exact one_add_pow_apply_le W 2 i l hl

theorem exists_walk_of_sqGraph {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) (i j : Fin n) :
    sqGraph W i j = 0 ∨
      ∃ l : List (Fin n), l.length ≤ 2 ∧ l.getLastD i = j ∧ walkWeight W i l = sqGraph W i j := by
  rw [sqGraph_eq_one_add_sq hW]
  exact exists_walk_of_one_add_pow W 2 i j

theorem noNegCycle_sqGraph {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) :
    NoNegCycle (sqGraph W) := by
  have expand : ∀ (i : Fin n) (l : List (Fin n)),
      walkWeight (sqGraph W) i l = 0 ∨
        ∃ l' : List (Fin n), l'.getLastD i = l.getLastD i ∧
          walkWeight W i l' = walkWeight (sqGraph W) i l := by
    intro i l
    induction l generalizing i with
    | nil => exact Or.inr ⟨[], rfl, rfl⟩
    | cons v t ih =>
      rw [walkWeight_cons, List.getLastD_cons]
      rcases exists_walk_of_sqGraph hW i v with h0 | ⟨l₁, _, hl₁, hw₁⟩
      · exact Or.inl (by rw [h0, zero_mul])
      rcases ih v with h0' | ⟨l₂, hl₂, hw₂⟩
      · exact Or.inl (by rw [h0', mul_zero])
      exact Or.inr ⟨l₁ ++ l₂, by rw [List.getLastD_append, hl₁, hl₂],
        by rw [walkWeight_append, hl₁, hw₁, hw₂]⟩
  intro i l hl
  rcases expand i l with h0 | ⟨l', hl', hw'⟩
  · exact h0 ▸ le_zero 1
  · exact hw' ▸ hW i l' (hl'.trans hl)

theorem sqGraph_diag_eq_one {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) (i : Fin n) :
    sqGraph W i i = 1 := by
  apply le_antisymm
  · simpa using sqGraph_le_walkWeight_of_length_le_two hW i [] (by simp)
  · simpa using noNegCycle_sqGraph hW i [i] rfl

/-- Fixed-threshold forward direction of Lemma 5.4: any walk with no two consecutive interior
vertices `> thr` compresses to a walk in `G^2` with all interior vertices `≤ thr` of no larger
weight. -/
private theorem exists_valley_sq_le_of_noAdj {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {n : ℕ} {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (thr : Fin n) :
    ∀ (u : Fin n) (xs : List (Fin n)), NoAdjBoth (fun v => thr < v) xs.dropLast →
      ∃ q : List (Fin n), q.getLastD u = xs.getLastD u ∧
        (∀ v ∈ q.dropLast, v ≤ thr) ∧ walkWeight (sqGraph W) u q ≤ walkWeight W u xs := by
  intro u xs
  induction hn : xs.length using Nat.strong_induction_on generalizing u xs with
  | _ m ih =>
    intro hno
    match xs with
    | [] => exact ⟨[], rfl, by simp, le_rfl⟩
    | [v] =>
      refine ⟨[v], rfl, by simp, ?_⟩
      simpa using sqGraph_le_walkWeight_of_length_le_two hW u [v] (by simp)
    | [a, b] =>
      refine ⟨[b], by simp, by simp, ?_⟩
      simpa [walkWeight_cons, walkWeight_nil] using
        sqGraph_le_walkWeight_of_length_le_two hW u [a, b] (by simp)
    | a :: b :: c :: t =>
      have hdrop : (a :: b :: c :: t).dropLast = a :: b :: (c :: t).dropLast := rfl
      rw [hdrop, noAdjBoth_cons_cons] at hno
      by_cases ha : a ≤ thr
      · obtain ⟨q', hlast', hval', hw'⟩ :=
          ih (b :: c :: t).length (by simp [← hn]) a (b :: c :: t) rfl hno.2
        refine ⟨a :: q', by rw [List.getLastD_cons, List.getLastD_cons, hlast'], ?_, ?_⟩
        · intro v hv
          cases q' with
          | nil => simp at hv
          | cons y ys =>
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys)] at hv
            rcases List.mem_cons.mp hv with rfl | hvy
            · exact ha
            · exact hval' v hvy
        · rw [walkWeight_cons, walkWeight_cons]
          have h1 : sqGraph W u a ≤ W u a := by
            simpa using sqGraph_le_walkWeight_of_length_le_two hW u [a] (by simp)
          exact mul_le_mul' h1 hw'
      · have hb : b ≤ thr := by
          by_contra hnb
          exact hno.1 ⟨lt_of_not_ge ha, lt_of_not_ge hnb⟩
        obtain ⟨q', hlast', hval', hw'⟩ :=
          ih (c :: t).length (by simp [← hn]) b (c :: t) rfl hno.2.tail
        refine ⟨b :: q',
          by rw [List.getLastD_cons, List.getLastD_cons, List.getLastD_cons, hlast'], ?_, ?_⟩
        · intro v hv
          cases q' with
          | nil => simp at hv
          | cons y ys =>
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys)] at hv
            rcases List.mem_cons.mp hv with rfl | hvy
            · exact hb
            · exact hval' v hvy
        · rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, ← mul_assoc]
          have h2 : sqGraph W u b ≤ W u a * W a b := by
            simpa [walkWeight_cons, walkWeight_nil] using
              sqGraph_le_walkWeight_of_length_le_two hW u [a, b] (by simp)
          exact mul_le_mul' h2 hw'

/-- **Repaired Lemma 5.4 (forward)**: under `NoNegCycle W`, every proper walk in `G` compresses
to a valley walk in `G^2` of no larger weight. -/
theorem exists_valley_sq_le_of_proper {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    {i : Fin n} {l : List (Fin n)} (hprop : IsProperPath i l) :
    ∃ q : List (Fin n), q.getLastD i = l.getLastD i ∧ IsValleyPath i q ∧
      walkWeight (sqGraph W) i q ≤ walkWeight W i l := by
  obtain ⟨q, hlast, hval, hw⟩ := exists_valley_sq_le_of_noAdj hW (min i (l.getLastD i)) i l hprop
  exact ⟨q, hlast, by rw [isValleyPath_iff, hlast]; exact hval, hw⟩

/-- Fixed-threshold backward direction of Lemma 5.4: any finite-weight walk in `G^2` with all
interior vertices `≤ thr` expands to a walk in `G` of the exact same weight with no two
consecutive interior vertices `> thr`. -/
private theorem exists_noAdj_of_valley_sq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) (thr : Fin n) :
    ∀ (u : Fin n) (q : List (Fin n)), (∀ v ∈ q.dropLast, v ≤ thr) →
      walkWeight (sqGraph W) u q ≠ 0 →
      ∃ l : List (Fin n), l.getLastD u = q.getLastD u ∧
        (u ≤ thr → NoAdjBoth (fun v => thr < v) (u :: l.dropLast)) ∧
        NoAdjBoth (fun v => thr < v) l.dropLast ∧
        walkWeight W u l = walkWeight (sqGraph W) u q := by
  intro u q
  induction q generalizing u with
  | nil =>
    intro _ _
    exact ⟨[], rfl, fun _ => trivial, trivial, rfl⟩
  | cons v t ih =>
    intro hval hne
    rw [walkWeight_cons] at hne
    have h1 : sqGraph W u v ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have h2 : walkWeight (sqGraph W) v t ≠ 0 := fun h => hne (by rw [h, mul_zero])
    rcases exists_walk_of_sqGraph hW u v with h0 | ⟨e, helen, helast, hewt⟩
    · exact absurd h0 h1
    cases t with
    | nil =>
      refine ⟨e, by simpa using helast, ?_, ?_, ?_⟩
      · intro hu
        match e, helen with
        | [], _ => exact trivial
        | [_], _ => exact trivial
        | [z, _], _ =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton]
          exact ⟨fun ⟨h, _⟩ => not_lt.mpr hu h, trivial⟩
        | _ :: _ :: _ :: _, h => simp at h
      · match e, helen with
        | [], _ => exact trivial
        | [_], _ => exact trivial
        | [_, _], _ => simp
        | _ :: _ :: _ :: _, h => simp at h
      · rw [walkWeight_cons, walkWeight_nil, mul_one, hewt]
    | cons w t' =>
      have hv_le : v ≤ thr := hval v (by simp)
      have hval_t : ∀ x ∈ (w :: t').dropLast, x ≤ thr := fun x hx =>
        hval x (by
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w t')]
          exact List.mem_cons_of_mem _ hx)
      obtain ⟨l₂, hl₂_last, hl₂_with, hl₂_drop, hl₂_wt⟩ := ih v hval_t h2
      have hno_v : NoAdjBoth (fun x => thr < x) (v :: l₂.dropLast) := hl₂_with hv_le
      match e, helen, helast, hewt with
      | [], _, helast, hewt =>
        rw [List.getLastD_nil] at helast
        subst helast
        refine ⟨l₂, by rw [List.getLastD_cons, hl₂_last], fun hu => hl₂_with hu, hl₂_drop, ?_⟩
        rw [walkWeight_cons, ← hewt, walkWeight_nil, one_mul, hl₂_wt]
      | [v'], _, helast, hewt =>
        rw [List.getLastD_cons, List.getLastD_nil] at helast
        subst helast
        cases l₂ with
        | nil =>
          refine ⟨[v'], by simpa only [List.getLastD_cons] using hl₂_last,
            fun _ => trivial, trivial, ?_⟩
          rw [walkWeight_cons (sqGraph W), ← hewt, ← hl₂_wt, walkWeight_nil, mul_one]
        | cons a rest =>
          refine ⟨v' :: a :: rest, by simpa only [List.getLastD_cons] using hl₂_last,
            ?_, ?_, ?_⟩
          · intro hu
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil a rest), noAdjBoth_cons_cons]
            exact ⟨fun ⟨h, _⟩ => not_lt.mpr hu h, hno_v⟩
          · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil a rest)]
            exact hno_v
          · rw [walkWeight_cons (sqGraph W), ← hewt, ← hl₂_wt]
            simp only [walkWeight_cons, walkWeight_nil, mul_one]
      | [z, v'], _, helast, hewt =>
        rw [List.getLastD_cons, List.getLastD_cons, List.getLastD_nil] at helast
        subst helast
        cases l₂ with
        | nil =>
          refine ⟨[z, v'], by simpa only [List.getLastD_cons] using hl₂_last,
            ?_, by simp, ?_⟩
          · intro hu
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_singleton, noAdjBoth_cons_cons]
            exact ⟨fun ⟨h, _⟩ => not_lt.mpr hu h, trivial⟩
          · rw [walkWeight_cons (sqGraph W), ← hewt, ← hl₂_wt, walkWeight_nil, mul_one]
        | cons a rest =>
          refine ⟨z :: v' :: a :: rest, by simpa only [List.getLastD_cons] using hl₂_last,
              ?_, ?_, ?_⟩
          · intro hu
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v' _),
              List.dropLast_cons_of_ne_nil (List.cons_ne_nil a rest), noAdjBoth_cons_cons,
              noAdjBoth_cons_cons]
            exact ⟨fun ⟨h, _⟩ => not_lt.mpr hu h, fun ⟨_, hv⟩ => not_lt.mpr hv_le hv, hno_v⟩
          · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v' _),
              List.dropLast_cons_of_ne_nil (List.cons_ne_nil a rest), noAdjBoth_cons_cons]
            exact ⟨fun ⟨_, hv⟩ => not_lt.mpr hv_le hv, hno_v⟩
          · rw [walkWeight_cons (sqGraph W), ← hewt, ← hl₂_wt]
            simp only [walkWeight_cons, walkWeight_nil, mul_one, mul_assoc]
      | _ :: _ :: _ :: _, h, _, _ => simp at h

/-- **Repaired Lemma 5.4 (backward)**: under `NoNegCycle W`, every finite-weight valley walk in
`G^2` expands to a proper walk in `G` of the exact same weight. -/
theorem exists_proper_of_valley_sq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    {i : Fin n} {q : List (Fin n)} (hval : IsValleyPath i q)
    (hne : walkWeight (sqGraph W) i q ≠ 0) :
    ∃ l : List (Fin n), l.getLastD i = q.getLastD i ∧ IsProperPath i l ∧
      walkWeight W i l = walkWeight (sqGraph W) i q := by
  obtain ⟨l, hlast, _, hdrop, hwt⟩ :=
    exists_noAdj_of_valley_sq hW (min i (q.getLastD i)) i q hval hne
  exact ⟨l, hlast, by rw [isProperPath_iff, hlast]; exact hdrop, hwt⟩

/-- **Repaired Lemma 5.4** (`lem:propvalley`): under `NoNegCycle W`, the minimum weight of a
proper path from `i` to `j` in `G` equals the minimum weight of a valley path from `i` to `j` in
`G^2` (exact `IsGLB` equivalence). -/
theorem isGLB_properPath_iff_valleyPath_sq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) (i j : Fin n)
    (d : MinTropical R) :
    IsGLB {x | ∃ l : List (Fin n), l.getLastD i = j ∧ IsProperPath i l ∧
        walkWeight W i l = x} d ↔
      IsGLB {x | ∃ q : List (Fin n), q.getLastD i = j ∧ IsValleyPath i q ∧
        walkWeight (sqGraph W) i q = x} d := by
  constructor
  · intro h
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨q, hq, hval, rfl⟩
      by_cases h0 : walkWeight (sqGraph W) i q = 0
      · exact h0 ▸ le_zero d
      · obtain ⟨l, hl, hprop, hwt⟩ := exists_proper_of_valley_sq hW hval h0
        exact hwt ▸ h.1 ⟨l, hl.trans hq, hprop, rfl⟩
    · refine h.2 ?_
      rintro _ ⟨l, hl, hprop, rfl⟩
      obtain ⟨q, hq, hval, hle⟩ := exists_valley_sq_le_of_proper hW hprop
      exact (hb ⟨q, hq.trans hl, hval, rfl⟩).trans hle
  · intro h
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨l, hl, hprop, rfl⟩
      obtain ⟨q, hq, hval, hle⟩ := exists_valley_sq_le_of_proper hW hprop
      exact (h.1 ⟨q, hq.trans hl, hval, rfl⟩).trans hle
    · refine h.2 ?_
      rintro _ ⟨q, hq, hval, rfl⟩
      by_cases h0 : walkWeight (sqGraph W) i q = 0
      · exact h0 ▸ le_zero b
      · obtain ⟨l, hl, hprop, hwt⟩ := exists_proper_of_valley_sq hW hval h0
        exact hwt ▸ hb ⟨l, hl.trans hq, hprop, rfl⟩

/-- 3-vertex DAG `0 → 1 (weight 10)`, `0 → 2 (weight 1)`, `2 → 1 (weight 1)` refuting the literal
exact-weight equality in Lemma 5.4 (`main.tex:714`). -/
@[expose] def propValleyCounterexampleMatrix :
    Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then trop (10 : WithTop ℤ)
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then trop (1 : WithTop ℤ)
    else 0

theorem noNegCycle_propValleyCounterexampleMatrix : NoNegCycle propValleyCounterexampleMatrix := by
  have hge : ∀ a b : Fin 3, (1 : MinTropical (WithTop ℤ)) ≤ propValleyCounterexampleMatrix a b := by
    intro a b
    unfold propValleyCounterexampleMatrix
    simp only [Matrix.of_apply]
    split_ifs
    · change trop (0 : WithTop ℤ) ≤ trop (10 : WithTop ℤ)
      rw [← untrop_le_iff]; decide
    · change trop (0 : WithTop ℤ) ≤ trop (1 : WithTop ℤ)
      rw [← untrop_le_iff]; decide
    · exact le_zero 1
  have hall : ∀ (i : Fin 3) (l : List (Fin 3)),
      1 ≤ walkWeight propValleyCounterexampleMatrix i l := by
    intro i l
    induction l generalizing i with
    | nil => exact le_rfl
    | cons v t ih =>
      rw [walkWeight_cons]
      exact one_le_mul (hge i v) (ih v)
  exact fun i l _ => hall i l

/-- **Counterexample to the literal exact-weight statement of Lemma 5.4 (`main.tex:714`)**:
on `propValleyCounterexampleMatrix`, `NoNegCycle` holds and the simple proper path `0 → 1` has
exact weight `10` in `G`, whereas every valley walk from `0` to `1` in `G^2` has weight `2 ≠ 10`. -/
theorem lem_propvalley_literal_counterexample :
    NoNegCycle propValleyCounterexampleMatrix ∧
    (∃ l : List (Fin 3), (0 :: l).Nodup ∧ l.getLastD 0 = 1 ∧ IsProperPath 0 l ∧
      walkWeight propValleyCounterexampleMatrix 0 l = trop (10 : WithTop ℤ)) ∧
    ∀ q : List (Fin 3), q.getLastD 0 = 1 → IsValleyPath 0 q →
      walkWeight (sqGraph propValleyCounterexampleMatrix) 0 q ≠ trop (10 : WithTop ℤ) := by
  have h00 : sqGraph propValleyCounterexampleMatrix 0 0 = 1 := by decide
  have h01 : sqGraph propValleyCounterexampleMatrix 0 1 = trop (2 : WithTop ℤ) := by decide
  refine ⟨noNegCycle_propValleyCounterexampleMatrix,
    ⟨[1], by decide, rfl, isProperPath_singleton 0 1, by decide⟩, ?_⟩
  intro q hq hval
  have hwt2 : walkWeight (sqGraph propValleyCounterexampleMatrix) 0 q = trop (2 : WithTop ℤ) := by
    rw [isValleyPath_iff, hq] at hval
    have hmin : min (0 : Fin 3) 1 = 0 := by decide
    rw [hmin] at hval
    induction q with
    | nil => simp at hq
    | cons a t ih =>
      cases t with
      | nil =>
        rw [List.getLastD_cons, List.getLastD_nil] at hq
        subst hq
        rw [walkWeight_cons, walkWeight_nil, mul_one, h01]
      | cons b t' =>
        have ha0 : a = 0 := Fin.le_zero_iff.mp (hval a (by simp))
        subst ha0
        rw [walkWeight_cons, h00, one_mul]
        apply ih
        · simpa using hq
        · intro v hv
          apply hval v
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t')]
          exact List.mem_cons_of_mem _ hv
  rw [hwt2]
  decide

/-! ### Counterexample to the paper's original Algorithm 4 (`alg:complete`, `main.tex:736-767`) -/

/-- One doubling iteration of the paper's original Algorithm 4 (`alg:complete`, lines 2–13):
overwriting `i < j` to `∞` for `DescendingValley` and `i > j` to `∞` for `AscendingValley`, then
multiplying `APSP(DescendingValley) ⊙ APSP(AscendingValley)`. -/
@[expose] def paperAlg4Step {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) (MinTropical R)) : Matrix (Fin n) (Fin n) (MinTropical R) :=
  let desc : Matrix (Fin n) (Fin n) (MinTropical R) :=
    Matrix.of fun i j => if i < j then 0 else V i j
  let asc : Matrix (Fin n) (Fin n) (MinTropical R) :=
    Matrix.of fun i j => if j < i then 0 else V i j
  kijMatrix desc * kijMatrix asc

/-- Faithful formalization of the paper's original Algorithm 4 (`alg:complete`,
`main.tex:736-767`). -/
@[expose] def paperAlg4 {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) : Matrix (Fin n) (Fin n) (MinTropical R) :=
  let V := paperAlg4Step^[Nat.clog 2 n] (sqGraph W)
  let Ginc : Matrix (Fin n) (Fin n) (MinTropical R) :=
    Matrix.of fun i j => if i < j then W i j else 0
  V * kijMatrix Ginc

/-- 4-vertex DAG `0 → 1 → 3 → 2` (all edge weights `1`) refuting the paper's original
Algorithm 4 (`alg:complete`, `main.tex:736-767`). -/
@[expose] def alg4CounterexampleMatrix :
    Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℤ)) :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then trop (1 : WithTop ℤ) else 0

theorem noNegCycle_alg4CounterexampleMatrix : NoNegCycle alg4CounterexampleMatrix := by
  have hge : ∀ a b : Fin 4, (1 : MinTropical (WithTop ℤ)) ≤ alg4CounterexampleMatrix a b := by
    intro a b
    unfold alg4CounterexampleMatrix
    simp only [Matrix.of_apply]
    split_ifs
    · change trop (0 : WithTop ℤ) ≤ trop (1 : WithTop ℤ)
      rw [← untrop_le_iff]; decide
    · exact le_zero 1
  have hall : ∀ (i : Fin 4) (l : List (Fin 4)),
      1 ≤ walkWeight alg4CounterexampleMatrix i l := by
    intro i l
    induction l generalizing i with
    | nil => exact le_rfl
    | cons v t ih =>
      rw [walkWeight_cons]
      exact one_le_mul (hge i v) (ih v)
  exact fun i l _ => hall i l

private theorem alg4Counterexample_walk_unique {xs : List (Fin 4)}
    (hl : xs.getLastD 0 = 2) (hne0 : walkWeight alg4CounterexampleMatrix 0 xs ≠ 0) :
    xs = [1, 3, 2] := by
  have hedge : ∀ u v : Fin 4, alg4CounterexampleMatrix u v ≠ 0 →
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
    intro u v huv
    unfold alg4CounterexampleMatrix at huv
    simp only [Matrix.of_apply] at huv
    split_ifs at huv with hc
    · exact hc
    · exact absurd rfl huv
  cases xs with
  | nil => simp at hl
  | cons v₁ r₁ =>
    rw [walkWeight_cons] at hne0
    have he1 := hedge 0 v₁ (fun h => hne0 (by rw [h, zero_mul]))
    have hv1 : v₁ = 1 := by
      rcases he1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | rfl | cases h
    subst hv1
    cases r₁ with
    | nil => simp at hl
    | cons v₂ r₂ =>
      rw [walkWeight_cons] at hne0
      have he2 := hedge 1 v₂ (fun h => hne0 (by rw [h, zero_mul, mul_zero]))
      have hv2 : v₂ = 3 := by
        rcases he2 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | rfl | cases h
      subst hv2
      cases r₂ with
      | nil => simp at hl
      | cons v₃ r₃ =>
        rw [walkWeight_cons] at hne0
        have he3 := hedge 3 v₃ (fun h => hne0 (by rw [h, zero_mul, mul_zero, mul_zero]))
        have hv3 : v₃ = 2 := by
          rcases he3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first | rfl | cases h
        subst hv3
        cases r₃ with
        | nil => rfl
        | cons v₄ r₄ =>
          rw [walkWeight_cons] at hne0
          have he4 := hedge 2 v₄ (fun h => hne0 (by rw [h, zero_mul, mul_zero, mul_zero, mul_zero]))
          rcases he4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

private theorem walkWeight_mono {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (MinTropical R)} (h : ∀ a b, A a b ≤ B a b)
    (i : Fin n) (l : List (Fin n)) : walkWeight A i l ≤ walkWeight B i l := by
  induction l generalizing i with
  | nil => exact le_rfl
  | cons v t ih =>
    rw [walkWeight_cons, walkWeight_cons]
    exact mul_le_mul' (h i v) (ih v)

private theorem noNegCycle_of_le {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (MinTropical R)} (hA : NoNegCycle A) (h : ∀ a b, A a b ≤ B a b) :
    NoNegCycle B :=
  fun i l hl => (hA i l hl).trans (walkWeight_mono h i l)

private theorem kijMatrix_tri {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) (a k b : Fin n) :
    kijMatrix W a b ≤ kijMatrix W a k * kijMatrix W k b := by
  rcases exists_realized_walk_of_runSeq W (kijSeq n) a k with h0 | ⟨l₁, hl₁, _, hw₁⟩
  · change kijMatrix W a k = 0 at h0
    rw [h0, zero_mul]
    exact le_zero _
  rcases exists_realized_walk_of_runSeq W (kijSeq n) k b with h0 | ⟨l₂, hl₂, _, hw₂⟩
  · change kijMatrix W k b = 0 at h0
    rw [h0, mul_zero]
    exact le_zero _
  change walkWeight W a l₁ = kijMatrix W a k at hw₁
  change walkWeight W k l₂ = kijMatrix W k b at hw₂
  rw [← hw₁, ← hw₂, ← hl₁, ← walkWeight_append]
  exact (isShortestDistances_kijMatrix hW a b).1
    ⟨l₁ ++ l₂, by rw [List.getLastD_append, hl₁, hl₂], rfl⟩

private theorem kijMatrix_le_kijMatrix_of_kijMatrix_le {R : Type*}
    [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W M : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (hM : ∀ u v, kijMatrix W u v ≤ M u v) (u v : Fin n) :
    kijMatrix W u v ≤ kijMatrix M u v := by
  have hkij_nc : NoNegCycle (kijMatrix W) := noNegCycle_runSeq hW (kijSeq n)
  have hM_nc : NoNegCycle M := noNegCycle_of_le hkij_nc hM
  refine (isShortestDistances_kijMatrix hM_nc u v).2 ?_
  rintro _ ⟨l, hl, rfl⟩
  have htri : ∀ (x : Fin n) (xs : List (Fin n)),
      kijMatrix W x (xs.getLastD x) ≤ walkWeight (kijMatrix W) x xs := by
    intro x xs
    induction xs generalizing x with
    | nil =>
      rw [List.getLastD_nil, walkWeight_nil]
      exact le_of_eq (runSeq_diag_eq_one hW (kijSeq n) x)
    | cons y ys ihy =>
      rw [List.getLastD_cons, walkWeight_cons]
      exact (kijMatrix_tri hW x y (ys.getLastD y)).trans (mul_le_mul' le_rfl (ihy y))
  rw [← hl]
  exact (htri u l).trans (walkWeight_mono hM u l)

/-- **Counterexample to the paper's original Algorithm 4 (`alg:complete`, `main.tex:736-767`)**:
on the 4-vertex DAG `0 → 1 → 3 → 2`, `NoNegCycle` holds and `ijkMatrix W 0 2 = ∞` (since
`0 → 1 → 3 → 2` is neither proper nor proper-then-increasing), whereas `paperAlg4 W 0 2 = 3`
(because `V_0[0, 1] = 1` and `V_0[1, 2] = 2`, so `APSP(AscendingValley)[0, 2] = 3` through
interior vertex `1 > min(0, 2) = 0`). -/
theorem paperAlg4_counterexample :
    NoNegCycle alg4CounterexampleMatrix ∧
    ijkMatrix alg4CounterexampleMatrix 0 2 = 0 ∧
    paperAlg4 alg4CounterexampleMatrix 0 2 = trop (3 : WithTop ℤ) := by
  have hW_nc := noNegCycle_alg4CounterexampleMatrix
  have hijk : ijkMatrix alg4CounterexampleMatrix 0 2 = 0 := by
    have hglb := ijkMatrix_isGLB_properInc hW_nc (show (0 : Fin 4) < 2 by decide)
    apply le_antisymm (le_zero (ijkMatrix alg4CounterexampleMatrix 0 2))
    refine hglb.2 ?_
    rintro _ ⟨l, hl, ⟨l₁, l₂, rfl, hprop, hinc, _⟩, rfl⟩
    by_contra hlt0
    have hne0 : walkWeight alg4CounterexampleMatrix 0 (l₁ ++ l₂) ≠ 0 :=
      fun h0 => hlt0 (by rw [h0])
    have huniq := alg4Counterexample_walk_unique hl hne0
    rcases l₁ with _ | ⟨a₁, l₁'⟩
    · simp only [List.nil_append] at huniq
      subst huniq
      rw [List.getLastD_nil, isIncreasingPath_cons, isIncreasingPath_cons,
        isIncreasingPath_cons] at hinc
      exact absurd hinc.2.2.1 (by decide)
    · rcases List.cons.inj huniq with ⟨rfl, huniq1⟩
      rcases l₁' with _ | ⟨a₂, l₁''⟩
      · change l₂ = [3, 2] at huniq1
        subst huniq1
        rw [List.getLastD_cons, List.getLastD_nil, isIncreasingPath_cons,
          isIncreasingPath_cons] at hinc
        exact absurd hinc.2.1 (by decide)
      · rcases List.cons.inj huniq1 with ⟨rfl, huniq2⟩
        rcases l₁'' with _ | ⟨a₃, l₁'''⟩
        · change l₂ = [2] at huniq2
          subst huniq2
          rw [List.getLastD_cons, List.getLastD_cons, List.getLastD_nil,
            isIncreasingPath_cons] at hinc
          exact absurd hinc.1 (by decide)
        · rcases List.cons.inj huniq2 with ⟨rfl, huniq3⟩
          have hl₁''' : l₁''' = [] := (List.append_eq_nil_iff.mp huniq3).1
          subst hl₁'''
          rw [isProperPath_iff] at hprop
          have hbad : ¬((0 : Fin 4) < 1 ∧ (0 : Fin 4) < 3) := by
            simpa [noAdjBoth_cons_cons] using hprop.1
          exact hbad ⟨by decide, by decide⟩
  have halg4 : paperAlg4 alg4CounterexampleMatrix 0 2 = trop (3 : WithTop ℤ) := by
    have hV0_01 : sqGraph alg4CounterexampleMatrix 0 1 = trop (1 : WithTop ℤ) := by decide
    have hV0_12 : sqGraph alg4CounterexampleMatrix 1 2 = trop (2 : WithTop ℤ) := by decide
    have hV0_nc : NoNegCycle (sqGraph alg4CounterexampleMatrix) := noNegCycle_sqGraph hW_nc
    have hdesc_ge : ∀ (V : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℤ))) a b,
        V a b ≤ (Matrix.of fun i j : Fin 4 => if i < j then 0 else V i j) a b := fun V a b => by
      simp only [Matrix.of_apply]; split_ifs <;> [exact le_zero _; exact le_rfl]
    have hasc_ge : ∀ (V : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℤ))) a b,
        V a b ≤ (Matrix.of fun i j : Fin 4 => if j < i then 0 else V i j) a b := fun V a b => by
      simp only [Matrix.of_apply]; split_ifs <;> [exact le_zero _; exact le_rfl]
    have hstep_nc : ∀ (V : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℤ))),
        NoNegCycle V → NoNegCycle (paperAlg4Step V) := by
      intro V hV
      refine noNegCycle_of_le (noNegCycle_runSeq hV (kijSeq 4)) fun a b => ?_
      unfold paperAlg4Step
      rw [Matrix.mul_apply]
      obtain ⟨k, _, hk⟩ := exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨0⟩)
        (fun k => kijMatrix (Matrix.of fun i j : Fin 4 => if i < j then 0 else V i j) a k *
          kijMatrix (Matrix.of fun i j : Fin 4 => if j < i then 0 else V i j) k b)
      rw [hk]
      have h1 := kijMatrix_le_kijMatrix_of_kijMatrix_le hV
        (fun u v => ((isShortestDistances_kijMatrix hV u v).1 ⟨[v], rfl, by simp⟩).trans
          (hdesc_ge V u v)) a k
      have h2 := kijMatrix_le_kijMatrix_of_kijMatrix_le hV
        (fun u v => ((isShortestDistances_kijMatrix hV u v).1 ⟨[v], rfl, by simp⟩).trans
          (hasc_ge V u v)) k b
      exact (kijMatrix_tri hV a k b).trans (mul_le_mul' h1 h2)
    have hstep_le : ∀ (V : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℤ))),
        NoNegCycle V → ∀ a b, paperAlg4Step V a b ≤ V a b := by
      intro V hV a b
      unfold paperAlg4Step
      rw [Matrix.mul_apply]
      have hdesc_nc := noNegCycle_of_le hV (hdesc_ge V)
      have hasc_nc := noNegCycle_of_le hV (hasc_ge V)
      by_cases hab : a < b
      · refine (sum_le_of_mem (f := fun j =>
            kijMatrix (Matrix.of fun i j : Fin 4 => if i < j then 0 else V i j) a j *
              kijMatrix (Matrix.of fun i j : Fin 4 => if j < i then 0 else V i j) j b)
            (Finset.mem_univ a)).trans ?_
        have hdiag : kijMatrix (Matrix.of fun i j : Fin 4 => if i < j then 0 else V i j) a a = 1 :=
          runSeq_diag_eq_one hdesc_nc (kijSeq 4) a
        rw [hdiag, one_mul]
        have h := (isShortestDistances_kijMatrix hasc_nc a b).1 ⟨[b], rfl, rfl⟩
        simpa [walkWeight_cons, walkWeight_nil, not_lt.mpr hab.le] using h
      · refine (sum_le_of_mem (f := fun j =>
            kijMatrix (Matrix.of fun i j : Fin 4 => if i < j then 0 else V i j) a j *
              kijMatrix (Matrix.of fun i j : Fin 4 => if j < i then 0 else V i j) j b)
            (Finset.mem_univ b)).trans ?_
        have hdiag : kijMatrix (Matrix.of fun i j : Fin 4 => if j < i then 0 else V i j) b b = 1 :=
          runSeq_diag_eq_one hasc_nc (kijSeq 4) b
        rw [hdiag, mul_one]
        have h := (isShortestDistances_kijMatrix hdesc_nc a b).1 ⟨[b], rfl, rfl⟩
        simpa [walkWeight_cons, walkWeight_nil, hab] using h
    have hV1_le : paperAlg4Step (sqGraph alg4CounterexampleMatrix) 0 2 ≤ trop (3 : WithTop ℤ) := by
      unfold paperAlg4Step
      rw [Matrix.mul_apply]
      refine (sum_le_of_mem (f := fun j : Fin 4 =>
          kijMatrix (Matrix.of fun i j : Fin 4 =>
            if i < j then 0 else sqGraph alg4CounterexampleMatrix i j) 0 j *
          kijMatrix (Matrix.of fun i j : Fin 4 =>
            if j < i then 0 else sqGraph alg4CounterexampleMatrix i j) j 2)
          (Finset.mem_univ (0 : Fin 4))).trans ?_
      have hdesc_nc := noNegCycle_of_le hV0_nc (hdesc_ge _)
      have hasc_nc := noNegCycle_of_le hV0_nc (hasc_ge _)
      have hdiag : kijMatrix (Matrix.of fun i j : Fin 4 =>
          if i < j then 0 else sqGraph alg4CounterexampleMatrix i j) 0 0 = 1 :=
        runSeq_diag_eq_one hdesc_nc (kijSeq 4) 0
      rw [hdiag, one_mul]
      have hwalk := (isShortestDistances_kijMatrix hasc_nc 0 2).1 ⟨[1, 2], rfl, rfl⟩
      have hwt : walkWeight (Matrix.of fun i j : Fin 4 =>
          if j < i then 0 else sqGraph alg4CounterexampleMatrix i j) 0 [1, 2] =
          trop (3 : WithTop ℤ) := by
        rw [walkWeight_cons, walkWeight_cons, walkWeight_nil, mul_one]
        simp only [Matrix.of_apply]
        have h01' : ¬((1 : Fin 4) < 0) := by decide
        have h12' : ¬((2 : Fin 4) < 1) := by decide
        simp only [h01', h12', ↓reduceIte, hV0_01, hV0_12]
        decide
      exact hwalk.trans_eq hwt
    have hclog : Nat.clog 2 4 = 2 := by decide
    have hGinc_ge : ∀ u v : Fin 4, alg4CounterexampleMatrix u v ≤
        (Matrix.of fun i j : Fin 4 => if i < j then alg4CounterexampleMatrix i j else 0) u v :=
      fun u v => by simp only [Matrix.of_apply]; split_ifs <;> [exact le_rfl; exact le_zero _]
    have hGinc_nc := noNegCycle_of_le hW_nc hGinc_ge
    have hupper : paperAlg4 alg4CounterexampleMatrix 0 2 ≤ trop (3 : WithTop ℤ) := by
      unfold paperAlg4
      rw [hclog, Function.iterate_succ_apply', Function.iterate_one, Matrix.mul_apply]
      refine (sum_le_of_mem (f := fun j : Fin 4 =>
          paperAlg4Step (paperAlg4Step (sqGraph alg4CounterexampleMatrix)) 0 j *
          kijMatrix (Matrix.of fun i j : Fin 4 =>
            if i < j then alg4CounterexampleMatrix i j else 0) j 2)
          (Finset.mem_univ (2 : Fin 4))).trans ?_
      have hdiag : kijMatrix (Matrix.of fun i j : Fin 4 =>
          if i < j then alg4CounterexampleMatrix i j else 0) 2 2 = 1 :=
        runSeq_diag_eq_one hGinc_nc (kijSeq 4) 2
      rw [hdiag, mul_one]
      exact (hstep_le _ (hstep_nc _ hV0_nc) 0 2).trans hV1_le
    have hlower : trop (3 : WithTop ℤ) ≤ paperAlg4 alg4CounterexampleMatrix 0 2 := by
      have hkij_le_V0 : ∀ a b, kijMatrix alg4CounterexampleMatrix a b ≤
          sqGraph alg4CounterexampleMatrix a b := by
        intro a b
        rcases exists_walk_of_sqGraph hW_nc a b with h0 | ⟨l, _, hl, hw⟩
        · exact h0 ▸ le_zero _
        · exact hw ▸ (isShortestDistances_kijMatrix hW_nc a b).1 ⟨l, hl, rfl⟩
      have hkij_le_step : ∀ (V : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℤ))),
          (∀ a b, kijMatrix alg4CounterexampleMatrix a b ≤ V a b) →
          ∀ a b, kijMatrix alg4CounterexampleMatrix a b ≤ paperAlg4Step V a b := by
        intro V hV a b
        unfold paperAlg4Step
        rw [Matrix.mul_apply]
        obtain ⟨k, _, hk⟩ := exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨0⟩)
          (fun k => kijMatrix (Matrix.of fun i j : Fin 4 => if i < j then 0 else V i j) a k *
            kijMatrix (Matrix.of fun i j : Fin 4 => if j < i then 0 else V i j) k b)
        rw [hk]
        have h1 := kijMatrix_le_kijMatrix_of_kijMatrix_le hW_nc
          (fun u v => (hV u v).trans (hdesc_ge V u v)) a k
        have h2 := kijMatrix_le_kijMatrix_of_kijMatrix_le hW_nc
          (fun u v => (hV u v).trans (hasc_ge V u v)) k b
        exact (kijMatrix_tri hW_nc a k b).trans (mul_le_mul' h1 h2)
      have hV2_ge := hkij_le_step _ (hkij_le_step _ hkij_le_V0)
      have hkij_02 : kijMatrix alg4CounterexampleMatrix 0 2 = trop (3 : WithTop ℤ) := by
        apply le_antisymm
        · exact ((isShortestDistances_kijMatrix hW_nc 0 2).1 ⟨[1, 3, 2], rfl, rfl⟩).trans_eq
            (by decide)
        · refine (isShortestDistances_kijMatrix hW_nc 0 2).2 ?_
          rintro _ ⟨l, hl, rfl⟩
          by_cases h0 : walkWeight alg4CounterexampleMatrix 0 l = 0
          · exact h0 ▸ le_zero _
          · rw [alg4Counterexample_walk_unique hl h0]
            exact le_of_eq (by decide)
      rw [← hkij_02]
      unfold paperAlg4
      rw [hclog, Function.iterate_succ_apply', Function.iterate_one, Matrix.mul_apply]
      obtain ⟨k, _, hk⟩ := exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨0⟩)
        (fun k => paperAlg4Step (paperAlg4Step (sqGraph alg4CounterexampleMatrix)) 0 k *
          kijMatrix (Matrix.of fun i j : Fin 4 =>
            if i < j then alg4CounterexampleMatrix i j else 0) k 2)
      rw [hk]
      have hGinc_le := kijMatrix_le_kijMatrix_of_kijMatrix_le hW_nc
        (fun u v => ((isShortestDistances_kijMatrix hW_nc u v).1 ⟨[v], rfl, by simp⟩).trans
          (hGinc_ge u v)) k 2
      exact (kijMatrix_tri hW_nc 0 k 2).trans (mul_le_mul' (hV2_ge 0 k) hGinc_le)
    exact le_antisymm hupper hlower
  exact ⟨hW_nc, hijk, halg4⟩

end Papers.arxiv_2404_08173
