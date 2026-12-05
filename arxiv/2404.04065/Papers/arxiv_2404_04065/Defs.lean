module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import PaperLib.Geometry.Euclidean.DelaunayEdges

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Discrete Fréchet Distance Oracles

This module provides the foundational definitions and basic properties for the formalization of
Boris Aronov, Tsuri Farhana, Matthew J. Katz, and Indu Ramesh, *Discrete Fréchet Distance Oracles*
(`arXiv:2404.04065`, Sections 1, 3, and 4).

## Main definitions

* `Point`, `Point2`: Euclidean space `ℝ^d` and the Euclidean plane `ℝ^2`.
* `Curve`, `subcurve`, `reverseCurve`, `concatCurve`, `walkCurve`: polygonal curves, contiguous
  subcurves, reversed curves, concatenations, and curves traced along graph walks.
* `WalkStep`, `IsFrechetWalk`, `walkCost`, `discreteFrechet`: monotone walks, walk cost, and the
  discrete Fréchet distance `d_dF(A, B)` as the infimum of walk costs.
* `dMax`, `dMin`, `endpointDelta`, `prefixLen`, `suffixStart`: farthest/nearest curve vertex
  distances, endpoint lower bound `Δ(P, Q)`, and longest feasible prefix/suffix lengths.
* `walkEuclideanLength`, `IsGeometricTSpanner`, `IsTLocal`, `graphFrechetDist`,
  `delaunaySimpleGraph`, `InGeneralPosition`: geometric graph notions from Section 3.
* `DAGNode`, `SearchDAG`, `IsOStar`: concrete acyclic planar point-location search DAGs with exact
  size and comparison step counts, plus subpolynomial `O*(·)` bounds.

## Main results

* `discreteFrechet_eq_dp`, `exists_optimal_frechetWalk`, `discreteFrechet_le_iff`: equivalence
  between the walk-infimum definition and the dynamic programming characterization.
* `endpointDelta_le_discreteFrechet`, `discreteFrechet_single_right`,
  `exists_pair_dist_eq_discreteFrechet`: basic properties and critical-value characterization.
* `isOStar_log_pow`: elementary polylog-to-subpolynomial bound (`O*(1)`).
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Euclidean Points and Polygonal Curves -/

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Euclidean plane `ℝ^2`. -/
abbrev Point2 := Point 2

/-- A polygonal curve of length `n` in a metric space `X`. -/
abbrev Curve (X : Type*) (n : ℕ) := Fin n → X

/-- Contiguous subcurve `P[l, r]` (0-indexed inclusive) of a curve `P` of length `n`. -/
@[expose] def subcurve {X : Type*} {n : ℕ} (P : Curve X n) (l r : ℕ) (_hlr : l ≤ r)
    (hr : r < n) : Curve X (r - l + 1) :=
  fun i ↦ P ⟨l + i.val, by omega⟩

@[simp]
theorem subcurve_apply {X : Type*} {n : ℕ} (P : Curve X n) (l r : ℕ) (hlr : l ≤ r) (hr : r < n)
    (i : Fin (r - l + 1)) : subcurve P l r hlr hr i = P ⟨l + i.val, by omega⟩ := rfl

/-- The reverse of a polygonal curve. -/
@[expose] def reverseCurve {X : Type*} {n : ℕ} (P : Curve X n) : Curve X n :=
  fun i ↦ P ⟨n - 1 - i.val, by omega⟩

@[simp]
theorem reverseCurve_apply {X : Type*} {n : ℕ} (P : Curve X n) (i : Fin n) :
    reverseCurve P i = P ⟨n - 1 - i.val, by omega⟩ := rfl

/-- Concatenation of two polygonal curves `A` (length `m`) and `B` (length `n`). -/
@[expose] def concatCurve {X : Type*} {m n : ℕ} (A : Curve X m) (B : Curve X n) :
    Curve X (m + n) :=
  Fin.append A B

/-- The polygonal curve traced by a walk `w` in a geometric graph `(G, pos)`. -/
@[expose] def walkCurve {V X : Type*} {G : SimpleGraph V} (pos : V → X) {u v : V}
    (w : G.Walk u v) : Curve X (w.length + 1) :=
  fun i ↦ pos (w.getVert i.val)

/-- Indexing evaluation of `walkCurve`. -/
theorem walkCurve_apply {V X : Type*} {G : SimpleGraph V} (pos : V → X) {u v : V}
    (w : G.Walk u v) (i : Fin (w.length + 1)) : walkCurve pos w i = pos (w.getVert i.val) := rfl

@[simp]
theorem walkCurve_zero {V X : Type*} {G : SimpleGraph V} (pos : V → X) {u v : V}
    (w : G.Walk u v) : walkCurve pos w 0 = pos u := by
  simp [walkCurve]

@[simp]
theorem walkCurve_last {V X : Type*} {G : SimpleGraph V} (pos : V → X) {u v : V}
    (w : G.Walk u v) : walkCurve pos w ⟨w.length, Nat.lt_succ_self _⟩ = pos v := by
  simp [walkCurve]

/-! ### Section 2: Monotone Walks and Discrete Fréchet Distance -/

/-- A valid single step of a monotone Fréchet walk between curves of lengths `m` and `n`. -/
@[expose] def WalkStep {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val) ∨
  (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1) ∨
  (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val + 1)

/-- Predicate asserting that `w` is a valid monotone walk from `(0, 0)` to `(m - 1, n - 1)`. -/
@[expose] def IsFrechetWalk (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (w : List (Fin m × Fin n)) : Prop :=
  w.head? = some (⟨0, hm⟩, ⟨0, hn⟩) ∧
  w.getLast? = some (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩,
    ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ∧
  w.IsChain WalkStep

/-- Every valid Fréchet walk is non-empty. -/
theorem IsFrechetWalk.ne_nil {m n : ℕ} {hm : 0 < m} {hn : 0 < n}
    {w : List (Fin m × Fin n)} (hw : IsFrechetWalk m n hm hn w) : w ≠ [] := by
  rintro rfl; simp [IsFrechetWalk] at hw

/-- The cost of a walk `w` of `A` and `B` is the maximum pairwise distance along `w`. -/
noncomputable def walkCost {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (w : List (Fin m × Fin n)) : ℝ :=
  (w.map fun p ↦ dist (A p.1) (B p.2)).foldr max 0

theorem walkCost_nonneg {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (w : List (Fin m × Fin n)) :
    0 ≤ walkCost A B w := by
  induction w with
  | nil => simp [walkCost]
  | cons p tl ih =>
    simp only [walkCost, List.map_cons, List.foldr_cons]
    exact le_trans dist_nonneg (le_max_left _ _)

theorem walkCost_le_iff {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (w : List (Fin m × Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    walkCost A B w ≤ r ↔ ∀ p ∈ w, dist (A p.1) (B p.2) ≤ r := by
  induction w with
  | nil => simp [walkCost, hr]
  | cons p tl ih =>
    simp only [walkCost, List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

theorem dist_le_walkCost {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) {w : List (Fin m × Fin n)} {p : Fin m × Fin n}
    (hp : p ∈ w) : dist (A p.1) (B p.2) ≤ walkCost A B w :=
  (walkCost_le_iff A B w (walkCost_nonneg A B w)).mp le_rfl p hp

theorem exists_mem_dist_eq_walkCost {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) {w : List (Fin m × Fin n)} (hw : w ≠ []) :
    ∃ p ∈ w, dist (A p.1) (B p.2) = walkCost A B w := by
  induction w with
  | nil => contradiction
  | cons p tl ih =>
    cases tl with
    | nil =>
      refine ⟨p, List.mem_cons_self, ?_⟩
      simp only [walkCost, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      exact (max_eq_left dist_nonneg).symm
    | cons q tl' =>
      obtain ⟨r, hr_mem, hr_eq⟩ := ih (List.cons_ne_nil q tl')
      have hcons : walkCost A B (p :: q :: tl') =
          max (dist (A p.1) (B p.2)) (walkCost A B (q :: tl')) := rfl
      rw [hcons]
      rcases le_total (dist (A p.1) (B p.2)) (walkCost A B (q :: tl')) with hle | hle
      · rw [max_eq_right hle]
        exact ⟨r, List.mem_cons_of_mem p hr_mem, hr_eq⟩
      · rw [max_eq_left hle]
        exact ⟨p, List.mem_cons_self, rfl⟩

/-- Dynamic programming value for the discrete Fréchet distance on prefixes `[0..i]` and
`[0..j]`. -/
noncomputable def dfDP {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) : (i : ℕ) → (j : ℕ) → i < m → j < n → ℝ
  | 0, 0, hi, hj => dist (A ⟨0, hi⟩) (B ⟨0, hj⟩)
  | 0, j + 1, hi, hj =>
      max (dist (A ⟨0, hi⟩) (B ⟨j + 1, hj⟩)) (dfDP A B 0 j hi (by omega))
  | i + 1, 0, hi, hj =>
      max (dist (A ⟨i + 1, hi⟩) (B ⟨0, hj⟩)) (dfDP A B i 0 (by omega) hj)
  | i + 1, j + 1, hi, hj =>
      max (dist (A ⟨i + 1, hi⟩) (B ⟨j + 1, hj⟩))
        (min (dfDP A B i (j + 1) (by omega) hj)
          (min (dfDP A B (i + 1) j hi (by omega))
            (dfDP A B i j (by omega) (by omega))))

/-- An explicit optimal monotone walk from `(0, 0)` to `(i, j)` realizing `dfDP A B i j`. -/
noncomputable def optWalk {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) :
    (i : ℕ) → (j : ℕ) → i < m → j < n → List (Fin m × Fin n)
  | 0, 0, hi, hj => [(⟨0, hi⟩, ⟨0, hj⟩)]
  | 0, j + 1, hi, hj => optWalk A B 0 j hi (by omega) ++ [(⟨0, hi⟩, ⟨j + 1, hj⟩)]
  | i + 1, 0, hi, hj => optWalk A B i 0 (by omega) hj ++ [(⟨i + 1, hi⟩, ⟨0, hj⟩)]
  | i + 1, j + 1, hi, hj =>
      let prev :=
        if dfDP A B i (j + 1) (by omega) hj ≤
            min (dfDP A B (i + 1) j hi (by omega)) (dfDP A B i j (by omega) (by omega)) then
          optWalk A B i (j + 1) (by omega) hj
        else if dfDP A B (i + 1) j hi (by omega) ≤
            dfDP A B i j (by omega) (by omega) then
          optWalk A B (i + 1) j hi (by omega)
        else
          optWalk A B i j (by omega) (by omega)
      prev ++ [(⟨i + 1, hi⟩, ⟨j + 1, hj⟩)]

private lemma walkCost_append_singleton {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (w : List (Fin m × Fin n)) (p : Fin m × Fin n) :
    walkCost A B (w ++ [p]) = max (dist (A p.1) (B p.2)) (walkCost A B w) := by
  induction w with
  | nil =>
    simp only [List.nil_append, walkCost, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil]
  | cons q tl ih =>
    simp only [List.cons_append, walkCost, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    ac_rfl

private lemma isChain_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {a b : α}
    (hc : l.IsChain R) (hlast : l.getLast? = some a) (hab : R a b) :
    (l ++ [b]).IsChain R := by
  induction l with
  | nil => simp at hlast
  | cons x tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [hab]
    | cons y tl' =>
      rw [List.cons_append, List.cons_append]
      rw [List.isChain_cons_cons] at hc ⊢
      refine ⟨hc.1, ih hc.2 ?_⟩
      simpa using hlast

private lemma isChain_append_singleton_rel {α : Type*} {R : α → α → Prop} {l : List α}
    {a b : α} (hc : (l ++ [b]).IsChain R) (hlast : l.getLast? = some a) : R a b := by
  induction l with
  | nil => simp at hlast
  | cons x tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simpa using hc
    | cons y tl' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
      exact ih hc.2 (by simpa using hlast)

private lemma isChain_map_of_imp {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ {x y}, R x y → S (f x) (f y)) {l : List α} (hc : l.IsChain R) :
    (l.map f).IsChain S := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    cases tl with
    | nil => simp
    | cons y tl' =>
      rw [List.isChain_cons_cons] at hc
      simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨hf hc.1, ih hc.2⟩

private lemma optWalk_spec {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (optWalk A B i j hi hj).head? = some (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
    (optWalk A B i j hi hj).getLast? = some (⟨i, hi⟩, ⟨j, hj⟩) ∧
    (optWalk A B i j hi hj).IsChain WalkStep ∧
    walkCost A B (optWalk A B i j hi hj) = dfDP A B i j hi hj := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero =>
      rw [optWalk, dfDP]
      refine ⟨rfl, rfl, List.isChain_singleton _, ?_⟩
      simp only [walkCost, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      exact max_eq_left dist_nonneg
    | succ j ihj =>
      obtain ⟨hh, hl, hc, hcost⟩ := ihj (by omega)
      have hne : optWalk A B 0 j hi (by omega) ≠ [] := by
        intro he; rw [he] at hh; simp at hh
      rw [optWalk, dfDP]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.head?_append_of_ne_nil _ hne, hh]
      · simp
      · exact isChain_append_singleton hc hl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · simp only [walkCost_append_singleton, hcost]
  | succ i ihi =>
    induction j with
    | zero =>
      obtain ⟨hh, hl, hc, hcost⟩ := ihi 0 (by omega) hj
      have hne : optWalk A B i 0 (by omega) hj ≠ [] := by
        intro he; rw [he] at hh; simp at hh
      rw [optWalk, dfDP]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.head?_append_of_ne_nil _ hne, hh]
      · simp
      · exact isChain_append_singleton hc hl (Or.inl ⟨rfl, rfl⟩)
      · simp only [walkCost_append_singleton, hcost]
    | succ j ihj =>
      obtain ⟨hh1, hl1, hc1, hcost1⟩ := ihi (j + 1) (by omega) hj
      obtain ⟨hh2, hl2, hc2, hcost2⟩ := ihj (by omega)
      obtain ⟨hh3, hl3, hc3, hcost3⟩ := ihi j (by omega) (by omega)
      rw [optWalk, dfDP]
      split_ifs with h1 h2
      · have hne : optWalk A B i (j + 1) (by omega) hj ≠ [] := by
          intro he; rw [he] at hh1; simp at hh1
        refine ⟨by rw [List.head?_append_of_ne_nil _ hne, hh1], by simp,
          isChain_append_singleton hc1 hl1 (Or.inl ⟨rfl, rfl⟩), ?_⟩
        rw [walkCost_append_singleton, hcost1, min_eq_left h1]
      · have hne : optWalk A B (i + 1) j hi (by omega) ≠ [] := by
          intro he; rw [he] at hh2; simp at hh2
        refine ⟨by rw [List.head?_append_of_ne_nil _ hne, hh2], by simp,
          isChain_append_singleton hc2 hl2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
        rw [walkCost_append_singleton, hcost2, min_eq_left h2,
          min_eq_right (le_of_not_ge (by rwa [min_eq_left h2] at h1))]
      · have hne : optWalk A B i j (by omega) (by omega) ≠ [] := by
          intro he; rw [he] at hh3; simp at hh3
        refine ⟨by rw [List.head?_append_of_ne_nil _ hne, hh3], by simp,
          isChain_append_singleton hc3 hl3 (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
        have h3 := le_of_not_ge h2
        rw [walkCost_append_singleton, hcost3, min_eq_right h3,
          min_eq_right (le_of_not_ge (by rwa [min_eq_right h3] at h1))]

private lemma dfDP_le_of_step {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) {a b : Fin m × Fin n} (hstep : WalkStep a b) :
    dfDP A B b.1.val b.2.val b.1.isLt b.2.isLt ≤
      max (dist (A b.1) (B b.2)) (dfDP A B a.1.val a.2.val a.1.isLt a.2.isLt) := by
  rcases a with ⟨⟨ai, hai⟩, ⟨aj, haj⟩⟩
  rcases b with ⟨⟨bi, hbi⟩, ⟨bj, hbj⟩⟩
  rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · dsimp only at hi hj
    subst hi; subst hj
    cases bj with
    | zero => simp only [dfDP]; exact le_rfl
    | succ bj' => simp only [dfDP]; exact max_le_max_left _ (min_le_left _ _)
  · dsimp only at hi hj
    subst hi; subst hj
    cases bi with
    | zero => simp only [dfDP]; exact le_rfl
    | succ bi' =>
      simp only [dfDP]
      exact max_le_max_left _ (le_trans (min_le_right _ _) (min_le_left _ _))
  · dsimp only at hi hj
    subst hi; subst hj
    simp only [dfDP]
    exact max_le_max_left _ (le_trans (min_le_right _ _) (min_le_right _ _))

private lemma dfDP_le_walkCost_of_prefix {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (w : List (Fin m × Fin n))
    (hm : 0 < m) (hn : 0 < n)
    (hh : w.head? = some (⟨0, hm⟩, ⟨0, hn⟩))
    (hc : w.IsChain WalkStep) :
    ∀ p : Fin m × Fin n, w.getLast? = some p →
      dfDP A B p.1.val p.2.val p.1.isLt p.2.isLt ≤ walkCost A B w := by
  induction w using List.reverseRecOn with
  | nil => simp at hh
  | append_singleton l b ih =>
    intro p hlast
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    cases l with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
      have hb1 : b.1 = ⟨0, hm⟩ := congrArg Prod.fst hh
      have hb2 : b.2 = ⟨0, hn⟩ := congrArg Prod.snd hh
      rcases b with ⟨b1, b2⟩
      dsimp only at hb1 hb2
      subst hb1; subst hb2
      simp only [dfDP, List.nil_append, walkCost, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil]
      exact le_max_left _ _
    | cons x tl =>
      have hne : x :: tl ≠ [] := List.cons_ne_nil _ _
      have hh' : (x :: tl).head? = some (⟨0, hm⟩, ⟨0, hn⟩) := by
        rwa [List.head?_append_of_ne_nil _ hne] at hh
      have hc' : (x :: tl).IsChain WalkStep := hc.left_of_append
      obtain ⟨a, ha⟩ : ∃ a, (x :: tl).getLast? = some a :=
        ⟨(x :: tl).getLast hne, List.getLast?_eq_some_getLast hne⟩
      have hstep : WalkStep a b := isChain_append_singleton_rel hc ha
      have hprev := ih hh' hc' a ha
      rw [walkCost_append_singleton]
      exact (dfDP_le_of_step A B hstep).trans (max_le_max_left _ hprev)

/-- The discrete Fréchet distance `d_dF(A, B)` between two nonempty curves `A` and `B`, defined
as the infimum of the costs of all monotone walks of `A` and `B`. -/
noncomputable def discreteFrechet {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) : ℝ :=
  sInf { c : ℝ | ∃ w, IsFrechetWalk m n hm hn w ∧ c = walkCost A B w }

/-- Exact equality between the walk-infimum definition `discreteFrechet` and `dfDP`. -/
theorem discreteFrechet_eq_dp {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) :
    discreteFrechet A B hm hn =
      dfDP A B (m - 1) (n - 1) (Nat.sub_lt hm Nat.zero_lt_one)
        (Nat.sub_lt hn Nat.zero_lt_one) := by
  have hspec := optWalk_spec A B (m - 1) (n - 1) (Nat.sub_lt hm Nat.zero_lt_one)
    (Nat.sub_lt hn Nat.zero_lt_one)
  apply IsLeast.csInf_eq
  refine ⟨⟨optWalk A B (m - 1) (n - 1) _ _,
    ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩, hspec.2.2.2.symm⟩, ?_⟩
  rintro c ⟨w, ⟨hh, hl, hc⟩, rfl⟩
  exact dfDP_le_walkCost_of_prefix A B w hm hn hh hc _ hl

/-- Every pair of nonempty curves admits an optimal monotone walk attaining `discreteFrechet`. -/
theorem exists_optimal_frechetWalk {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) :
    ∃ w, IsFrechetWalk m n hm hn w ∧ walkCost A B w = discreteFrechet A B hm hn := by
  have hspec := optWalk_spec A B (m - 1) (n - 1) (Nat.sub_lt hm Nat.zero_lt_one)
    (Nat.sub_lt hn Nat.zero_lt_one)
  refine ⟨optWalk A B (m - 1) (n - 1) _ _, ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩, ?_⟩
  rw [discreteFrechet_eq_dp, hspec.2.2.2]

/-- The discrete Fréchet distance is always nonnegative. -/
theorem discreteFrechet_nonneg {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) :
    0 ≤ discreteFrechet A B hm hn := by
  obtain ⟨w, -, hw⟩ := exists_optimal_frechetWalk A B hm hn
  rw [← hw]
  exact walkCost_nonneg A B w

/-- Every valid walk bounds `discreteFrechet` from above. -/
theorem discreteFrechet_le_walkCost {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) {w : List (Fin m × Fin n)}
    (hw : IsFrechetWalk m n hm hn w) :
    discreteFrechet A B hm hn ≤ walkCost A B w := by
  rw [discreteFrechet_eq_dp]
  exact dfDP_le_walkCost_of_prefix A B w hm hn hw.1 hw.2.2 _ hw.2.1

/-- Walk-existence characterization of `discreteFrechet A B ≤ r`. -/
theorem discreteFrechet_le_iff {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    discreteFrechet A B hm hn ≤ r ↔
      ∃ w, IsFrechetWalk m n hm hn w ∧ ∀ p ∈ w, dist (A p.1) (B p.2) ≤ r := by
  constructor
  · intro hle
    obtain ⟨w, hw, hcost⟩ := exists_optimal_frechetWalk A B hm hn
    exact ⟨w, hw, (walkCost_le_iff A B w hr).mp (hcost.le.trans hle)⟩
  · rintro ⟨w, hw, hall⟩
    exact (discreteFrechet_le_walkCost A B hm hn hw).trans ((walkCost_le_iff A B w hr).mpr hall)

/-- Critical-value property: `discreteFrechet A B` equals some inter-vertex distance. -/
theorem exists_pair_dist_eq_discreteFrechet {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) :
    ∃ (i : Fin m) (j : Fin n), dist (A i) (B j) = discreteFrechet A B hm hn := by
  obtain ⟨w, hw, hcost⟩ := exists_optimal_frechetWalk A B hm hn
  have hne : w ≠ [] := by intro h; have := hw.1; simp [h] at this
  obtain ⟨⟨i, j⟩, -, hij⟩ := exists_mem_dist_eq_walkCost A B hne
  exact ⟨i, j, hij.trans hcost⟩

/-- Symmetry of the discrete Fréchet distance: `d_dF(A, B) = d_dF(B, A)`. -/
theorem discreteFrechet_comm {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) :
    discreteFrechet A B hm hn = discreteFrechet B A hn hm := by
  have swapStep : ∀ {p q : Fin m × Fin n}, WalkStep p q → WalkStep p.swap q.swap := by
    intro p q h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
  have swapStep' : ∀ {p q : Fin n × Fin m}, WalkStep p q → WalkStep p.swap q.swap := by
    intro p q h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
  have swapCost : ∀ {a b : ℕ} (P : Curve X a) (Q : Curve X b) (w : List (Fin a × Fin b)),
      walkCost Q P (w.map Prod.swap) = walkCost P Q w := by
    intro a b P Q w
    simp only [walkCost, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact dist_comm (Q p.2) (P p.1)
  apply le_antisymm
  · obtain ⟨w, hw, hcost⟩ := exists_optimal_frechetWalk B A hn hm
    have hsw : IsFrechetWalk m n hm hn (w.map Prod.swap) :=
      ⟨by simp [List.head?_map, hw.1], by simp [List.getLast?_map, hw.2.1],
        isChain_map_of_imp Prod.swap swapStep' hw.2.2⟩
    calc discreteFrechet A B hm hn
        ≤ walkCost A B (w.map Prod.swap) := discreteFrechet_le_walkCost A B hm hn hsw
      _ = walkCost B A w := swapCost B A w
      _ = discreteFrechet B A hn hm := hcost
  · obtain ⟨w, hw, hcost⟩ := exists_optimal_frechetWalk A B hm hn
    have hsw : IsFrechetWalk n m hn hm (w.map Prod.swap) :=
      ⟨by simp [List.head?_map, hw.1], by simp [List.getLast?_map, hw.2.1],
        isChain_map_of_imp Prod.swap swapStep hw.2.2⟩
    calc discreteFrechet B A hn hm
        ≤ walkCost B A (w.map Prod.swap) := discreteFrechet_le_walkCost B A hn hm hsw
      _ = walkCost A B w := swapCost A B w
      _ = discreteFrechet A B hm hn := hcost

/-! ### Section 3: Curve Extremal Distances, Endpoint Lower Bound, and Prefix/Suffix -/

/-- Distance from `q` to the farthest vertex of a nonempty curve `P`. -/
noncomputable def dMax {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun i ↦ dist (P i) q)

/-- Distance from `q` to the nearest vertex of a nonempty curve `P`. -/
noncomputable def dMin {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) : ℝ :=
  (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun i ↦ dist (P i) q)

theorem dMax_le_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) {r : ℝ} :
    dMax P hn q ≤ r ↔ ∀ i : Fin n, dist (P i) q ≤ r := by
  simp [dMax, Finset.sup'_le_iff]

theorem le_dMax {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) (i : Fin n) :
    dist (P i) q ≤ dMax P hn q :=
  Finset.le_sup' (fun j : Fin n ↦ dist (P j) q) (Finset.mem_univ i)

theorem dMax_nonneg {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) : 0 ≤ dMax P hn q :=
  dist_nonneg.trans (le_dMax P hn q ⟨0, hn⟩)

theorem exists_dist_eq_dMax {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) : ∃ i : Fin n, dist (P i) q = dMax P hn q := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun j : Fin n ↦ dist (P j) q)
  exact ⟨i, hi.symm⟩

theorem dMin_le_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) {r : ℝ} :
    dMin P hn q ≤ r ↔ ∃ i : Fin n, dist (P i) q ≤ r := by
  simp [dMin, Finset.inf'_le_iff]

theorem dMin_le {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) (i : Fin n) :
    dMin P hn q ≤ dist (P i) q :=
  Finset.inf'_le (fun j : Fin n ↦ dist (P j) q) (Finset.mem_univ i)

theorem dMin_nonneg {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) : 0 ≤ dMin P hn q := by
  rw [dMin, Finset.le_inf'_iff]
  intro i _
  exact dist_nonneg

theorem exists_dist_eq_dMin {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (q : X) : ∃ i : Fin n, dist (P i) q = dMin P hn q := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun j : Fin n ↦ dist (P j) q)
  exact ⟨i, hi.symm⟩

/-- Endpoint lower bound `Δ(P, Q) = max(‖p_1 - q_1‖, ‖p_n - q_k‖)`. -/
@[expose] noncomputable def endpointDelta {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) : ℝ :=
  max (dist (A ⟨0, hm⟩) (B ⟨0, hn⟩))
    (dist (A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (B ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩))

theorem endpointDelta_nonneg {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) :
    0 ≤ endpointDelta A B hm hn :=
  dist_nonneg.trans (le_max_left _ _)

/-- From the definition of a walk, `Δ(A, B) ≤ d_dF(A, B)` (Section 4, line 655). -/
theorem endpointDelta_le_discreteFrechet {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) :
    endpointDelta A B hm hn ≤ discreteFrechet A B hm hn := by
  obtain ⟨w, ⟨hh, hl, _⟩, hcost⟩ := exists_optimal_frechetWalk A B hm hn
  rw [← hcost, endpointDelta]
  exact max_le (dist_le_walkCost A B (List.mem_of_head? hh))
    (dist_le_walkCost A B (List.mem_of_getLast? hl))

/-- Warm-up `k = 1`: `d_dF(P, (a)) = d_max(P, a)` (Section 4, line 661). -/
theorem discreteFrechet_single_right {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (a : X) :
    discreteFrechet P (fun _ : Fin 1 ↦ a) hn Nat.zero_lt_one = dMax P hn a := by
  apply le_antisymm
  · rw [discreteFrechet_le_iff _ _ _ _ (dMax_nonneg P hn a)]
    let w : List (Fin n × Fin 1) := (List.finRange n).map (fun i ↦ (i, ⟨0, Nat.zero_lt_one⟩))
    refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [w, List.head?_map]
      cases n with
      | zero => omega
      | succ k => simp [List.finRange_succ]
    · simp only [w, List.getLast?_map]
      have hne : List.finRange n ≠ [] := by
        rw [ne_eq, List.eq_nil_iff_length_eq_zero, List.length_finRange]; omega
      rw [List.getLast?_eq_some_getLast hne, Option.map_some]
      congr 1; apply Prod.ext
      · apply Fin.ext
        rw [List.getLast_eq_getElem]
        simp [List.length_finRange]
      · rfl
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [w, List.length_map, List.length_finRange] at hi
      simp only [w, List.getElem_map, List.getElem_finRange]
      exact Or.inl ⟨rfl, rfl⟩
    · intro p hp
      simp only [w, List.mem_map] at hp
      rcases hp with ⟨i, -, rfl⟩
      exact le_dMax P hn a i
  · rw [dMax_le_iff]
    intro i
    obtain ⟨w, ⟨hh, hl, hc⟩, hcost⟩ := exists_optimal_frechetWalk P (fun _ : Fin 1 ↦ a) hn
      Nat.zero_lt_one
    rw [← hcost]
    have hmem : (i, ⟨0, Nat.zero_lt_one⟩) ∈ w := by
      have hstep1 : ∀ {p q : Fin n × Fin 1}, WalkStep p q → q.1.val ≤ p.1.val + 1 := by
        intro p q hs
        rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      suffices h : ∀ (l : List (Fin n × Fin 1)) (u v : Fin n × Fin 1),
          l.head? = some u → l.getLast? = some v → l.IsChain WalkStep →
          ∀ k : Fin n, u.1.val ≤ k.val → k.val ≤ v.1.val → (k, ⟨0, Nat.zero_lt_one⟩) ∈ l by
        exact h w (⟨0, hn⟩, ⟨0, Nat.zero_lt_one⟩)
          (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)
          hh hl hc i (Nat.zero_le _) (Nat.le_sub_one_of_lt i.isLt)
      intro l
      induction l with
      | nil => intro _ _ h; simp at h
      | cons x tl ih =>
        intro u v hhd hlst hch k huk hkv
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        by_cases hkx : k.val = x.1.val
        · have hx1 : k = x.1 := Fin.ext hkx
          have hx2 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = x.2 := Subsingleton.elim _ _
          rw [hx1, hx2]; exact List.mem_cons_self
        · cases tl with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlst
            subst hlst; omega
          | cons y tl' =>
            rw [List.isChain_cons_cons] at hch
            have hyx : y.1.val ≤ x.1.val + 1 := hstep1 hch.1
            have hky : y.1.val ≤ k.val := by omega
            have hlst' : (y :: tl').getLast? = some v := by simpa using hlst
            exact List.mem_cons_of_mem x (ih y v rfl hlst' hch.2 k hky hkv)
    exact dist_le_walkCost P (fun _ : Fin 1 ↦ a) hmem

/-- Warm-up `k = 1` (left version): `d_dF((a), P) = d_max(P, a)`. -/
theorem discreteFrechet_single_left {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (a : X) (P : Curve X n) (hn : 0 < n) :
    discreteFrechet (fun _ : Fin 1 ↦ a) P Nat.zero_lt_one hn = dMax P hn a := by
  rw [discreteFrechet_comm, discreteFrechet_single_right]

/-- Length `i ∈ {0, ..., n}` of the longest prefix `P_⊢(r)` of `P` whose vertices all lie within
distance `r` of `a`. When `dist (P 0) a ≤ r`, we have `1 ≤ prefixLen P a r ≤ n`. -/
noncomputable def prefixLen {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (a : X) (r : ℝ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter
    (fun k ↦ ∀ t : Fin n, t.val < k → dist (P t) a ≤ r)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), fun _ h ↦ by omega⟩⟩

theorem prefixLen_le {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (a : X) (r : ℝ) : prefixLen P a r ≤ n := by
  classical
  have hmem := Finset.max'_mem ((Finset.range (n + 1)).filter
    (fun k ↦ ∀ t : Fin n, t.val < k → dist (P t) a ≤ r))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), fun _ h ↦ by omega⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

theorem dist_le_of_lt_prefixLen {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (a : X) (r : ℝ) {t : Fin n} (ht : t.val < prefixLen P a r) :
    dist (P t) a ≤ r := by
  classical
  have hmem := Finset.max'_mem ((Finset.range (n + 1)).filter
    (fun k ↦ ∀ t : Fin n, t.val < k → dist (P t) a ≤ r))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), fun _ h ↦ by omega⟩⟩
  exact (Finset.mem_filter.mp hmem).2 t ht

theorem le_prefixLen_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (a : X) (r : ℝ) {k : ℕ} (hk : k ≤ n) :
    k ≤ prefixLen P a r ↔ ∀ t : Fin n, t.val < k → dist (P t) a ≤ r := by
  classical
  constructor
  · intro hle t ht
    exact dist_le_of_lt_prefixLen P a r (lt_of_lt_of_le ht hle)
  · intro hall
    exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall⟩)

theorem lt_dist_prefixLen {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (a : X) (r : ℝ) (h : prefixLen P a r < n) :
    r < dist (P ⟨prefixLen P a r, h⟩) a := by
  by_contra hle
  push Not at hle
  have hsucc : prefixLen P a r + 1 ≤ prefixLen P a r := by
    rw [le_prefixLen_iff P a r (by omega)]
    intro t ht
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | heq
    · exact dist_le_of_lt_prefixLen P a r hlt
    · have : t = ⟨prefixLen P a r, h⟩ := Fin.ext heq
      rw [this]; exact hle
  omega

theorem prefixLen_pos {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (a : X) {r : ℝ} (h0 : dist (P ⟨0, hn⟩) a ≤ r) :
    0 < prefixLen P a r := by
  have : 1 ≤ prefixLen P a r := by
    rw [le_prefixLen_iff P a r hn]
    intro t ht
    have htv : t.val = 0 := by omega
    have : t = ⟨0, hn⟩ := Fin.ext htv
    rw [this]; exact h0
  omega

theorem prefixLen_mono {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (a : X) {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    prefixLen P a r₁ ≤ prefixLen P a r₂ := by
  rw [le_prefixLen_iff P a r₂ (prefixLen_le P a r₁)]
  intro t ht
  exact (dist_le_of_lt_prefixLen P a r₁ ht).trans hle

/-- Starting index `j ∈ {0, ..., n}` of the longest suffix `P_⊣(r)` of `P` whose vertices all lie
within distance `r` of `b`. When `dist (P (n - 1)) b ≤ r`, we have `suffixStart P b r < n`. -/
noncomputable def suffixStart {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (b : X) (r : ℝ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter
    (fun k ↦ ∀ t : Fin n, k ≤ t.val → dist (P t) b ≤ r)).min'
      ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
        fun t h ↦ by omega⟩⟩

theorem suffixStart_le {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (b : X) (r : ℝ) : suffixStart P b r ≤ n := by
  classical
  have hmem := Finset.min'_mem ((Finset.range (n + 1)).filter
    (fun k ↦ ∀ t : Fin n, k ≤ t.val → dist (P t) b ≤ r))
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), fun t h ↦ by omega⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

theorem dist_le_of_suffixStart_le {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (b : X) (r : ℝ) {t : Fin n} (ht : suffixStart P b r ≤ t.val) :
    dist (P t) b ≤ r := by
  classical
  have hmem := Finset.min'_mem ((Finset.range (n + 1)).filter
    (fun k ↦ ∀ t : Fin n, k ≤ t.val → dist (P t) b ≤ r))
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), fun t h ↦ by omega⟩⟩
  exact (Finset.mem_filter.mp hmem).2 t ht

theorem suffixStart_le_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (b : X) (r : ℝ) {k : ℕ} (hk : k ≤ n) :
    suffixStart P b r ≤ k ↔ ∀ t : Fin n, k ≤ t.val → dist (P t) b ≤ r := by
  classical
  constructor
  · intro hle t ht
    exact dist_le_of_suffixStart_le P b r (hle.trans ht)
  · intro hall
    exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall⟩)

theorem lt_dist_suffixStart_pred {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (b : X) (r : ℝ) (h : 0 < suffixStart P b r) :
    r < dist (P ⟨suffixStart P b r - 1, by have := suffixStart_le P b r; omega⟩) b := by
  by_contra hle
  push Not at hle
  have hle' : suffixStart P b r ≤ suffixStart P b r - 1 := by
    have hs := suffixStart_le P b r
    rw [suffixStart_le_iff P b r (by omega)]
    intro t ht
    rcases Nat.lt_or_eq_of_le ht with hlt | heq
    · exact dist_le_of_suffixStart_le P b r (by omega)
    · have : t = ⟨suffixStart P b r - 1, by omega⟩ := Fin.ext heq.symm
      rw [this]; exact hle
  omega

theorem suffixStart_lt {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (hn : 0 < n) (b : X) {r : ℝ}
    (hlast : dist (P ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) b ≤ r) :
    suffixStart P b r < n := by
  have : suffixStart P b r ≤ n - 1 := by
    rw [suffixStart_le_iff P b r (by omega)]
    intro t ht
    have htv : t.val = n - 1 := by omega
    have : t = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := Fin.ext htv
    rw [this]; exact hlast
  omega

theorem suffixStart_anti {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (P : Curve X n) (b : X) {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    suffixStart P b r₂ ≤ suffixStart P b r₁ := by
  rw [suffixStart_le_iff P b r₂ (suffixStart_le P b r₁)]
  intro t ht
  exact (dist_le_of_suffixStart_le P b r₁ ht).trans hle

/-! ### Section 4: Geometric Graphs, Spanners, `t`-Local Graphs, and Delaunay Graph -/

/-- Total Euclidean length of a walk in a geometric graph `(G, pos)`. -/
@[expose] noncomputable def walkEuclideanLength {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (pos : V → Point d) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => dist (pos u) (pos v) + walkEuclideanLength pos p

@[simp]
theorem walkEuclideanLength_nil {V : Type*} {d : ℕ} {G : SimpleGraph V} (pos : V → Point d)
    (u : V) : walkEuclideanLength pos (SimpleGraph.Walk.nil : G.Walk u u) = 0 := rfl

@[simp]
theorem walkEuclideanLength_cons {V : Type*} {d : ℕ} {G : SimpleGraph V} (pos : V → Point d)
    {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkEuclideanLength pos (SimpleGraph.Walk.cons h p) =
      dist (pos u) (pos v) + walkEuclideanLength pos p := rfl

theorem walkEuclideanLength_nonneg {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (pos : V → Point d) {u v : V} (w : G.Walk u v) :
    0 ≤ walkEuclideanLength pos w := by
  induction w with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg dist_nonneg ih

theorem walkEuclideanLength_append {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (pos : V → Point d) {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    walkEuclideanLength pos (p.append q) =
      walkEuclideanLength pos p + walkEuclideanLength pos q := by
  induction p with
  | nil => simp [walkEuclideanLength]
  | cons h p ih => simp [walkEuclideanLength, ih, add_assoc]

theorem walkEuclideanLength_reverse {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (pos : V → Point d) {u v : V} (p : G.Walk u v) :
    walkEuclideanLength pos p.reverse = walkEuclideanLength pos p := by
  induction p with
  | nil => simp [walkEuclideanLength]
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkEuclideanLength_append, ih]
    simp [walkEuclideanLength, dist_comm, add_comm]

theorem dist_le_walkEuclideanLength {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (pos : V → Point d) {u v : V} (w : G.Walk u v) :
    dist (pos u) (pos v) ≤ walkEuclideanLength pos w := by
  induction w with
  | nil => simp [walkEuclideanLength]
  | cons _ _ ih =>
    exact (dist_triangle _ _ _).trans (add_le_add_right ih _)

/-- A geometric graph `(G, pos)` in `ℝ^d` is a `t`-spanner (`t ≥ 1`) if every pair of vertices
is connected by a walk of Euclidean length at most `t · ‖p - q‖` (Section 3, line 495). -/
@[expose] def IsGeometricTSpanner {V : Type*} {d : ℕ} (G : SimpleGraph V) (pos : V → Point d)
    (t : ℝ) : Prop :=
  1 ≤ t ∧ ∀ u v : V, ∃ w : G.Walk u v, walkEuclideanLength pos w ≤ t * dist (pos u) (pos v)

/-- A geometric graph `(G, pos)` in `ℝ^d` is `t`-local (`t ≥ 1`) if for every closed ball
`B = closedBall c r` and any `u, v` with `pos u, pos v ∈ B`, there is a walk from `u` to `v`
whose vertices all lie in `tB = closedBall c (t * r)` (Section 3, lines 491-492). -/
@[expose] def IsTLocal {V : Type*} {d : ℕ} (G : SimpleGraph V) (pos : V → Point d) (t : ℝ) : Prop :=
  1 ≤ t ∧ ∀ (c : Point d) (r : ℝ), 0 ≤ r → ∀ u v : V,
    pos u ∈ Metric.closedBall c r → pos v ∈ Metric.closedBall c r →
      ∃ w : G.Walk u v, ∀ x ∈ w.support, pos x ∈ Metric.closedBall c (t * r)

/-- Discrete Fréchet distance `d_dF(Q, P_G(u, v))` between a query curve `Q` and the set of all
paths from `u` to `v` in `(G, pos)` (Section 1 line 269, Section 3 line 574). -/
@[expose] noncomputable def graphFrechetDist {V : Type*} {d k : ℕ}
    (G : SimpleGraph V) (pos : V → Point d) (hk : 0 < k) (Q : Curve (Point d) k) (u v : V) : ℝ :=
  sInf { c : ℝ | ∃ w : G.Walk u v, w.IsPath ∧
    c = discreteFrechet Q (walkCurve pos w) hk (Nat.succ_pos _) }

/-- Characterization of `graphFrechetDist` as the infimum over simple paths from `u` to `v`. -/
theorem graphFrechetDist_eq_sInf {V : Type*} {d k : ℕ}
    (G : SimpleGraph V) (pos : V → Point d) (hk : 0 < k) (Q : Curve (Point d) k) (u v : V) :
    graphFrechetDist G pos hk Q u v =
      sInf { c : ℝ | ∃ w : G.Walk u v, w.IsPath ∧
        c = discreteFrechet Q (walkCurve pos w) hk (Nat.succ_pos _) } := rfl

/-- The strict empty-circle Delaunay graph `DT(P)` on a finite planar point set `P`, directly
reusing `IsDelaunayEdge` from `PaperLib.Geometry.Euclidean.DelaunayEdges`. -/
@[expose] def delaunaySimpleGraph (P : Finset Point2) : SimpleGraph P where
  Adj u v := IsDelaunayEdge P u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (isDelaunayEdge_iff.mp h).2.2.1 rfl⟩

/-- Adjacency characterization for `delaunaySimpleGraph`. -/
theorem delaunaySimpleGraph_adj {P : Finset Point2} {u v : P} :
    (delaunaySimpleGraph P).Adj u v ↔ IsDelaunayEdge P u.1 v.1 := Iff.rfl

/-- General position for a finite planar point set `P`: no line passes through 3 or more points
of `P` and no circle passes through 4 or more points of `P` (Section 3, line 548). -/
@[expose] def InGeneralPosition (P : Finset Point2) : Prop :=
  (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Point2)) ∧
  (∀ (c : Point2) (r : ℝ), 0 < r → (P.filter (fun p ↦ dist c p = r)).card ≤ 3)

/-! ### Section 5: Concrete Planar Point-Location Search DAGs and `O*` Bounds -/

/-- A node in an acyclic planar point-location search DAG of `N` nodes returning values in `α`.
Internal nodes test either an `x`-coordinate threshold (`xNode`) or a non-vertical line
`y ≤ a * x + b` (`yNode`). -/
inductive DAGNode (N : ℕ) (α : Type*) where
  /-- Leaf returning a value `val : α`. -/
  | leaf (val : α)
  /-- Vertical split on rotated first coordinate `q.x ≤ x₀`. -/
  | xNode (x₀ : ℝ) (lo hi : Fin N)
  /-- Line split on rotated coordinates `q.y ≤ a * q.x + b`. -/
  | yNode (a b : ℝ) (lo hi : Fin N)

/-- Predicate stating that every child index of `node` is strictly smaller than `idx`. -/
@[expose] def DAGNode.IsAcyclicAt {N : ℕ} {α : Type*} (idx : Fin N) : DAGNode N α → Prop
  | .leaf _ => True
  | .xNode _ lo hi => lo.val < idx.val ∧ hi.val < idx.val
  | .yNode _ _ lo hi => lo.val < idx.val ∧ hi.val < idx.val

/-- Acyclicity characterization at an `xNode`. -/
theorem DAGNode.isAcyclicAt_xNode {N : ℕ} {α : Type*} (idx : Fin N) (x₀ : ℝ) (lo hi : Fin N) :
    (DAGNode.xNode (α := α) x₀ lo hi).IsAcyclicAt idx ↔ lo.val < idx.val ∧ hi.val < idx.val :=
  Iff.rfl

/-- Acyclicity characterization at a `yNode`. -/
theorem DAGNode.isAcyclicAt_yNode {N : ℕ} {α : Type*} (idx : Fin N) (a b : ℝ) (lo hi : Fin N) :
    (DAGNode.yNode (α := α) a b lo hi).IsAcyclicAt idx ↔ lo.val < idx.val ∧ hi.val < idx.val :=
  Iff.rfl

/-- A concrete acyclic planar point-location search DAG with a stored orthogonal frame rotation
`(cosθ, sinθ)` (satisfying `cosθ^2 + sinθ^2 = 1`), exact node count `numNodes`, and exact
comparison step count. -/
structure SearchDAG (α : Type*) where
  /-- Number of nodes in the DAG (exact space complexity). -/
  numNodes : ℕ
  /-- The DAG node array. -/
  nodes : Fin numNodes → DAGNode numNodes α
  /-- Root node index. -/
  root : Fin numNodes
  /-- Topological ordering ensuring termination. -/
  acyclic : ∀ i : Fin numNodes, (nodes i).IsAcyclicAt i
  /-- Cosine of frame rotation angle. -/
  cosθ : ℝ
  /-- Sine of frame rotation angle. -/
  sinθ : ℝ
  /-- Orthogonality of frame rotation. -/
  unit_rot : cosθ ^ 2 + sinθ ^ 2 = 1

/-- Rotated first coordinate `x'` of a planar point `q` under a `SearchDAG`'s stored frame. -/
@[expose] def SearchDAG.rotX {α : Type*} (D : SearchDAG α) (q : Point2) : ℝ :=
  D.cosθ * q 0 - D.sinθ * q 1

/-- Explicit coordinate formula for `SearchDAG.rotX`. -/
theorem SearchDAG.rotX_eq {α : Type*} (D : SearchDAG α) (q : Point2) :
    D.rotX q = D.cosθ * q 0 - D.sinθ * q 1 := rfl

/-- Second rotated coordinate `y'` of `q` under `D`'s stored frame. -/
@[expose] def SearchDAG.rotY {α : Type*} (D : SearchDAG α) (q : Point2) : ℝ :=
  D.sinθ * q 0 + D.cosθ * q 1

/-- Explicit coordinate formula for `SearchDAG.rotY`. -/
theorem SearchDAG.rotY_eq {α : Type*} (D : SearchDAG α) (q : Point2) :
    D.rotY q = D.sinθ * q 0 + D.cosθ * q 1 := rfl

/-- Evaluate a `SearchDAG` starting at node `idx`, returning `(value, comparisons)`. -/
noncomputable def SearchDAG.evalAt {α : Type*} (D : SearchDAG α) (q : Point2)
    (idx : Fin D.numNodes) : α × ℕ :=
  match h : D.nodes idx with
  | .leaf v => (v, 0)
  | .xNode x₀ lo hi =>
      have hac : (D.nodes idx).IsAcyclicAt idx := D.acyclic idx
      have hlo : lo.val < idx.val := by rw [h] at hac; exact hac.1
      have hhi : hi.val < idx.val := by rw [h] at hac; exact hac.2
      let res := if D.rotX q ≤ x₀ then D.evalAt q lo else D.evalAt q hi
      (res.1, res.2 + 1)
  | .yNode a b lo hi =>
      have hac : (D.nodes idx).IsAcyclicAt idx := D.acyclic idx
      have hlo : lo.val < idx.val := by rw [h] at hac; exact hac.1
      have hhi : hi.val < idx.val := by rw [h] at hac; exact hac.2
      let res := if D.rotY q ≤ a * D.rotX q + b then D.evalAt q lo else D.evalAt q hi
      (res.1, res.2 + 1)
termination_by idx.val

theorem SearchDAG.evalAt_leaf {α : Type*} (D : SearchDAG α) (q : Point2) {idx : Fin D.numNodes}
    {v : α} (h : D.nodes idx = .leaf v) : D.evalAt q idx = (v, 0) := by
  rw [SearchDAG.evalAt]; split <;> simp_all

theorem SearchDAG.evalAt_xNode {α : Type*} (D : SearchDAG α) (q : Point2) {idx : Fin D.numNodes}
    {x₀ : ℝ} {lo hi : Fin D.numNodes} (h : D.nodes idx = .xNode x₀ lo hi) :
    D.evalAt q idx =
      let res := if D.rotX q ≤ x₀ then D.evalAt q lo else D.evalAt q hi
      (res.1, res.2 + 1) := by
  rw [SearchDAG.evalAt]; split <;> simp_all

theorem SearchDAG.evalAt_yNode {α : Type*} (D : SearchDAG α) (q : Point2) {idx : Fin D.numNodes}
    {a b : ℝ} {lo hi : Fin D.numNodes} (h : D.nodes idx = .yNode a b lo hi) :
    D.evalAt q idx =
      let res := if D.rotY q ≤ a * D.rotX q + b then D.evalAt q lo else D.evalAt q hi
      (res.1, res.2 + 1) := by
  rw [SearchDAG.evalAt]; split <;> simp_all

/-- The output of querying `D` at planar point `q`. -/
@[expose] noncomputable def SearchDAG.eval {α : Type*} (D : SearchDAG α) (q : Point2) : α :=
  (D.evalAt q D.root).1

/-- Exact number of node comparisons performed by querying `D` at `q`. -/
@[expose] noncomputable def SearchDAG.steps {α : Type*} (D : SearchDAG α) (q : Point2) : ℕ :=
  (D.evalAt q D.root).2

/-- A single-leaf `SearchDAG` of size `1` and query time `0`. -/
def SearchDAG.const {α : Type*} (v : α) : SearchDAG α where
  numNodes := 1
  nodes := fun _ ↦ .leaf v
  root := ⟨0, Nat.zero_lt_one⟩
  acyclic := fun _ ↦ trivial
  cosθ := 1
  sinθ := 0
  unit_rot := by norm_num

theorem SearchDAG.eval_const {α : Type*} (v : α) (q : Point2) :
    (SearchDAG.const v).eval q = v := by
  simp [SearchDAG.eval, SearchDAG.evalAt, SearchDAG.const]

theorem SearchDAG.steps_const {α : Type*} (v : α) (q : Point2) :
    (SearchDAG.const v).steps q = 0 := by
  simp [SearchDAG.steps, SearchDAG.evalAt, SearchDAG.const]

/-- Subpolynomial `O*(n^α)` growth: for every `ε > 0`, bounded by `C * n^(α + ε)` for `n ≥ 1`. -/
@[expose] def IsOStar (α : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * (n : ℝ) ^ (α + ε)

/-- Elementary polylog-to-subpolynomial bridge: `(Nat.log 2 n + 1)^k = O*(1)`. -/
theorem isOStar_log_pow (k : ℕ) :
    IsOStar 0 (fun n ↦ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ k) := by
  intro ε hε
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨1, one_pos, fun n hn ↦ ?_⟩
    simp only [pow_zero, zero_add, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
  · have hδ : 0 < ε / (k : ℝ) := div_pos hε (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
    let C1 : ℝ := (1 / Real.log 2) * (1 / (ε / (k : ℝ))) + 1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hC1_pos : 0 < C1 := by positivity
    refine ⟨C1 ^ k, pow_pos hC1_pos k, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ (ε / (k : ℝ)) := Real.one_le_rpow hn1 hδ.le
    have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      have h2 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at hlog
      exact (le_div_iff₀ hlog2_pos).mpr hlog
    have hrpow_log : Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / (k : ℝ)) / (ε / (k : ℝ)) :=
      Real.log_le_rpow_div (by positivity) hδ
    have hbase : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ C1 * (n : ℝ) ^ (ε / (k : ℝ)) := by
      push_cast
      have h1 : (Nat.log 2 n : ℝ) ≤
          (1 / Real.log 2) * (1 / (ε / (k : ℝ))) * (n : ℝ) ^ (ε / (k : ℝ)) := by
        calc (Nat.log 2 n : ℝ)
            ≤ Real.log (n : ℝ) / Real.log 2 := hnatlog
          _ ≤ ((n : ℝ) ^ (ε / (k : ℝ)) / (ε / (k : ℝ))) / Real.log 2 :=
              div_le_div_of_nonneg_right hrpow_log hlog2_pos.le
          _ = (1 / Real.log 2) * (1 / (ε / (k : ℝ))) * (n : ℝ) ^ (ε / (k : ℝ)) := by ring
      dsimp only [C1]
      nlinarith
    calc ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ k
        ≤ (C1 * (n : ℝ) ^ (ε / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ = C1 ^ k * ((n : ℝ) ^ (ε / (k : ℝ))) ^ k := mul_pow _ _ _
      _ = C1 ^ k * (n : ℝ) ^ (0 + ε) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
          field_simp [hk']
          ring

end Papers.arxiv_2404_04065
