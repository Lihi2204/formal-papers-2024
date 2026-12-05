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

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
public import Papers.arxiv_2404_08173.MainTheorem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse SSSP-Based Algorithm for `Incorrect-APSP` (Algorithm 3 & Theorem 1.2)

This module formalizes Section 4 of Jaehyun Koo, *Anarchy in the APSP: Algorithm and Hardness
for Incorrect Implementation of Floyd-Warshall* (`arXiv:2404.08173`), implementing Algorithm 3
(`alg:sparse`) on sparse weighted directed graphs and proving Theorem 1.2 (`thm:sparse`).

To account transparently for both single-source shortest-path (SSSP) subroutine invocations and
all surrounding graph/DP operations (`O(n + m)` per source), we model Algorithm 3 in
`Cslib.FreeM` with two query constructors (`SparseQuery.sssp` and `SparseQuery.tick`).

## Main definitions

* `SparseGraph`: weighted directed graph on `Fin n` represented by an explicit edge list of size
  `m`, with induced tropical weight matrix `SparseGraph.weightMatrix`, filtered subgraph
  `SparseGraph.filterNotBothGt`, and edge reversal `SparseGraph.reverse`.
* `SparseQuery`, `SparseQuery.costWeight`, `IsHonestSSSP`: query interface charging `T_sssp n m'`
  per SSSP invocation and `1` per elementary edge/vertex operation.
* `sparseRowUpper`, `sparseUpper`, `sparseIncorrectApsp`: Algorithm 3 (`alg:sparse`) and the full
  two-pass solver (forward for `i ≤ j`, reversed for `i > j`).

## Main results

* `eval_sparseIncorrectApsp_eq_ijkMatrix`: exact correctness of Algorithm 3 under any honest SSSP
  oracle whenever `G.weightMatrix` has no negative cycles.
* `cost_sparseIncorrectApsp_le`: exact cost bound showing `2 n` SSSP calls on subgraphs with at
  most `m` edges plus `O(n (n + m))` elementary operations.
* `thm_sparse`: **Theorem 1.2** (`thm:sparse`) — when `T_sssp` is monotone in `m` and at least
  `n + m`, `sparseIncorrectApsp` solves `Incorrect-APSP` in `≤ 11 * n * T_sssp n m` total cost.
* `honestSSSPOracle_of_kijMatrix`: explicit witness inhabiting `IsHonestSSSP`.
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths Cslib

namespace Papers.arxiv_2404_08173

/-! ### Sparse weighted directed graphs -/

/-- A weighted directed graph on `Fin n` represented by an explicit list of directed weighted edges
`(u, v, w)` with `w : MinTropical R`. -/
@[ext] structure SparseGraph (n : ℕ) (R : Type) where
  /-- List of directed weighted edges `(u, v, w)`. -/
  edges : List (Fin n × Fin n × MinTropical R)

namespace SparseGraph

section Structural

variable {n : ℕ} {R : Type}

/-- Number of edges `m = |E|` of a sparse graph. -/
@[expose] def numEdges (G : SparseGraph n R) : ℕ :=
  G.edges.length

/-- Subgraph `G'` obtained by deleting all edges `(u, v)` with both `u > i` and `v > i`
(`alg:sparse`, line 1). -/
@[expose] def filterNotBothGt (G : SparseGraph n R) (i : Fin n) : SparseGraph n R :=
  ⟨G.edges.filter fun e => decide (¬(i < e.1 ∧ i < e.2.1))⟩

/-- Reversed sparse graph `G^rev` obtained by reversing every edge `(u, v, w) ↦ (v, u, w)`. -/
@[expose] def reverse (G : SparseGraph n R) : SparseGraph n R :=
  ⟨G.edges.map fun e => (e.2.1, e.1, e.2.2)⟩

/-- Precomputed incoming adjacency list `inAdj G j` listing `(u, w)` for all edges `(u, j, w)`. -/
@[expose] def inAdj (G : SparseGraph n R) (j : Fin n) : List (Fin n × MinTropical R) :=
  (G.edges.filter fun e => decide (e.2.1 = j)).map fun e => (e.1, e.2.2)

theorem numEdges_filterNotBothGt_le (G : SparseGraph n R) (i : Fin n) :
    (G.filterNotBothGt i).numEdges ≤ G.numEdges :=
  List.length_filter_le _ _

theorem numEdges_reverse (G : SparseGraph n R) :
    G.reverse.numEdges = G.numEdges :=
  List.length_map _

/-- Sum of incoming adjacency list lengths equals `G.numEdges`. -/
theorem sum_length_inAdj (G : SparseGraph n R) :
    ∑ j : Fin n, (G.inAdj j).length = G.numEdges := by
  unfold inAdj numEdges
  simp only [List.length_map]
  induction G.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.filter_cons, List.length_cons]
    have hsplit : ∑ j : Fin n,
        (if decide (e.2.1 = j) = true then e :: es.filter (fun x => decide (x.2.1 = j))
          else es.filter (fun x => decide (x.2.1 = j))).length =
        ∑ j : Fin n, ((if e.2.1 = j then 1 else 0) +
          (es.filter (fun x => decide (x.2.1 = j))).length) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : e.2.1 = j <;> simp [hj, Nat.add_comm]
    rw [hsplit, Finset.sum_add_distrib, ih]
    simp [Nat.add_comm]

end Structural

section Weighted

variable {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]

/-- Tropical weight matrix induced by a sparse edge list: `weightMatrix G u v` is the minimum
weight of all edges `(u, v, w)` in `G.edges` (or `0 = ∞` if no such edge exists). -/
@[expose] def weightMatrix (G : SparseGraph n R) : Matrix (Fin n) (Fin n) (MinTropical R) :=
  Matrix.of fun u v =>
    G.edges.foldl (fun acc e => if e.1 = u ∧ e.2.1 = v then acc + e.2.2 else acc) 0

private theorem foldl_edge_add (es : List (Fin n × Fin n × MinTropical R))
    (u v : Fin n) (init : MinTropical R) :
    es.foldl (fun acc e => if e.1 = u ∧ e.2.1 = v then acc + e.2.2 else acc) init =
      init + es.foldl (fun acc e => if e.1 = u ∧ e.2.1 = v then acc + e.2.2 else acc) 0 := by
  induction es generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons]
    split_ifs with h
    · rw [ih (init + e.2.2), ih (0 + e.2.2), zero_add, add_assoc]
    · exact ih init

theorem weightMatrix_le_of_mem {G : SparseGraph n R} {u v : Fin n} {w : MinTropical R}
    (hmem : (u, v, w) ∈ G.edges) :
    G.weightMatrix u v ≤ w := by
  unfold weightMatrix
  simp only [Matrix.of_apply]
  obtain ⟨es₁, es₂, heq⟩ := List.append_of_mem hmem
  rw [heq, List.foldl_append, List.foldl_cons]
  simp only [and_self, ↓reduceIte]
  rw [foldl_edge_add]
  exact (add_le_left _ _).trans (add_le_right _ _)

theorem weightMatrix_eq_zero_or_exists_mem (G : SparseGraph n R) (u v : Fin n) :
    G.weightMatrix u v = 0 ∨ ∃ w, (u, v, w) ∈ G.edges ∧ w = G.weightMatrix u v := by
  unfold weightMatrix
  simp only [Matrix.of_apply]
  induction G.edges with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    by_cases h : e.1 = u ∧ e.2.1 = v
    · simp only [h.1, h.2, and_self, ↓reduceIte, zero_add]
      rw [foldl_edge_add]
      rcases add_eq_or e.2.2
          (es.foldl (fun acc x => if x.1 = u ∧ x.2.1 = v then acc + x.2.2 else acc) 0) with
        hadd | hadd
      · rw [hadd]
        right
        refine ⟨e.2.2, ?_, rfl⟩
        rcases e with ⟨a, b, w⟩
        simp only at h
        obtain ⟨rfl, rfl⟩ := h
        exact List.mem_cons_self
      · rw [hadd]
        rcases ih with h0 | ⟨w, hw, heq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, heq⟩
    · simp only [h, ↓reduceIte]
      rcases ih with h0 | ⟨w, hw, heq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, heq⟩

/-- Weight matrix of `filterNotBothGt G i` masks out edges with both endpoints `> i`. -/
theorem weightMatrix_filterNotBothGt (G : SparseGraph n R) (i u v : Fin n) :
    (G.filterNotBothGt i).weightMatrix u v =
      if i < u ∧ i < v then 0 else G.weightMatrix u v := by
  unfold weightMatrix filterNotBothGt
  simp only [Matrix.of_apply]
  have hgen : ∀ (es : List (Fin n × Fin n × MinTropical R)) (init : MinTropical R),
      (es.filter fun e => decide (¬(i < e.1 ∧ i < e.2.1))).foldl
        (fun acc e => if e.1 = u ∧ e.2.1 = v then acc + e.2.2 else acc) init =
      if i < u ∧ i < v then init
      else es.foldl (fun acc e => if e.1 = u ∧ e.2.1 = v then acc + e.2.2 else acc) init := by
    intro es
    induction es with
    | nil => intro init; split_ifs <;> rfl
    | cons e es ih =>
      intro init
      simp only [List.filter_cons, List.foldl_cons]
      by_cases hgt : i < e.1 ∧ i < e.2.1
      · have hd : decide (¬(i < e.1 ∧ i < e.2.1)) = false := by simp [hgt]
        rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte, ih init]
        by_cases huv : i < u ∧ i < v
        · simp [huv]
        · have hne : ¬(e.1 = u ∧ e.2.1 = v) := fun ⟨h1, h2⟩ => huv ⟨h1 ▸ hgt.1, h2 ▸ hgt.2⟩
          simp [huv, hne]
      · have hd : decide (¬(i < e.1 ∧ i < e.2.1)) = true := by simp [hgt]
        rw [hd]
        simp only [↓reduceIte, List.foldl_cons]
        by_cases huv : i < u ∧ i < v
        · have hne : ¬(e.1 = u ∧ e.2.1 = v) :=
            fun ⟨h1, h2⟩ => hgt ⟨h1.symm ▸ huv.1, h2.symm ▸ huv.2⟩
          simp only [hne, ↓reduceIte, ih init, huv]
        · simp only [huv, ↓reduceIte]
          split_ifs with he
          · exact ih (init + e.2.2) |> fun h => by simpa [huv] using h
          · exact ih init |> fun h => by simpa [huv] using h
  exact hgen G.edges 0

/-- Weight matrix of `G.reverse` is the transpose of `G.weightMatrix`. -/
theorem weightMatrix_reverse (G : SparseGraph n R) :
    G.reverse.weightMatrix = G.weightMatrix.transpose := by
  ext u v
  unfold weightMatrix reverse
  simp only [Matrix.transpose_apply, Matrix.of_apply, List.foldl_map]
  congr 1
  funext acc e
  by_cases h : e.2.1 = u ∧ e.1 = v
  · simp [h]
  · have h' : ¬(e.1 = v ∧ e.2.1 = u) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

/-- Filtering edges out preserves `NoNegCycle`. -/
theorem noNegCycle_filterNotBothGt {G : SparseGraph n R} (hG : NoNegCycle G.weightMatrix)
    (i : Fin n) : NoNegCycle (G.filterNotBothGt i).weightMatrix := by
  have hle : ∀ a b : Fin n, G.weightMatrix a b ≤ (G.filterNotBothGt i).weightMatrix a b := by
    intro a b
    rw [weightMatrix_filterNotBothGt]
    split_ifs
    · exact le_zero _
    · exact le_rfl
  have hwalk : ∀ (a : Fin n) (l : List (Fin n)),
      walkWeight G.weightMatrix a l ≤ walkWeight (G.filterNotBothGt i).weightMatrix a l := by
    intro a l
    induction l generalizing a with
    | nil => exact le_rfl
    | cons v t ih =>
      rw [walkWeight_cons, walkWeight_cons]
      exact mul_le_mul' (hle a v) (ih v)
  exact fun a l hl => (hG a l hl).trans (hwalk a l)

end Weighted

end SparseGraph

/-! ### Query interface with explicit SSSP and elementary-step accounting -/

/-- Query type for Algorithm 3 (`alg:sparse`): either an SSSP call on a sparse graph `G'` from
source `src`, or an elementary operation tick. -/
inductive SparseQuery (n : ℕ) (R : Type) : Type → Type
  | sssp (G' : SparseGraph n R) (src : Fin n) : SparseQuery n R (Fin n → MinTropical R)
  | tick : SparseQuery n R PUnit

/-- Cost weight for `SparseQuery`: `T_sssp n G'.numEdges` per SSSP call and `1` per elementary
operation tick. -/
@[expose] def SparseQuery.costWeight {n : ℕ} {R : Type} (T_sssp : ℕ → ℕ → ℕ)
    {ι : Type} : SparseQuery n R ι → ℕ
  | .sssp G' _ => T_sssp n G'.numEdges
  | .tick => 1

/-- An oracle for `SparseQuery n R` is **honest** if every `.sssp G' src` query on a graph without
negative cycles returns the exact single-source shortest distance vector from `src` in
`G'.weightMatrix`. -/
@[expose] def IsHonestSSSP {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → SparseQuery n R ι → ι) : Prop :=
  ∀ (G' : SparseGraph n R), NoNegCycle G'.weightMatrix → ∀ (src j : Fin n),
    IsGLB {x | ∃ l : List (Fin n), l.getLastD src = j ∧ walkWeight G'.weightMatrix src l = x}
      (oracle (.sssp G' src) j)

/-- Concrete honest SSSP oracle realized by `kijMatrix` (proving `IsHonestSSSP` is inhabited). -/
@[expose] def honestSSSPOracle {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R] :
    {ι : Type} → SparseQuery n R ι → ι
  | _, .sssp G' src => fun j => kijMatrix G'.weightMatrix src j
  | _, .tick => ()

theorem isHonestSSSP_honestSSSPOracle {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R] :
    IsHonestSSSP (honestSSSPOracle (n := n) (R := R)) :=
  fun _ hG src j => isShortestDistances_kijMatrix hG src j

/-! ### Algorithm 3 (`alg:sparse`) as a `FreeM` program -/

/-- Charge `c` elementary operation ticks. -/
@[expose] def chargeTicks {n : ℕ} {R : Type} : ℕ → FreeM (SparseQuery n R) PUnit
  | 0 => pure ()
  | c + 1 => do
    let _ ← FreeM.lift SparseQuery.tick
    chargeTicks c

theorem cost_chargeTicks {n : ℕ} {R : Type}
    (oracle : {ι : Type} → SparseQuery n R ι → ι) (T_sssp : ℕ → ℕ → ℕ) (c : ℕ) :
    (chargeTicks (n := n) (R := R) c).cost oracle (SparseQuery.costWeight T_sssp) = c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [chargeTicks, FreeM.cost_bind, FreeM.cost_lift, SparseQuery.costWeight, ih]
    omega

/-- Pure functional Step 4 of Algorithm 3 (`alg:sparse`, lines 4–6): relax every edge `(u, v, w)`
against `properEx` to produce `proper`. -/
@[expose] def relaxEdgesStep {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (es : List (Fin n × Fin n × MinTropical R)) (properEx : Fin n → MinTropical R)
    (proper : Fin n → MinTropical R) : Fin n → MinTropical R :=
  es.foldl (fun acc e => fun v => if v = e.2.1 then acc v + properEx e.1 * e.2.2 else acc v) proper

/-- Pure functional Step 5 DP of Algorithm 3 (`alg:sparse`, lines 7–12): compute `M[i, j]` for
`j = i, i + 1, ..., n - 1` using incoming adjacency lists `inAdj`. -/
@[expose] def increasingDPStep {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (inAdj : Fin n → List (Fin n × MinTropical R)) (i : Fin n) (proper : Fin n → MinTropical R) :
    Fin n → MinTropical R :=
  (List.finRange n).foldl (fun M j =>
    if i ≤ j then
      let val := (inAdj j).foldl (fun acc e =>
        if i ≤ e.1 ∧ e.1 < j then acc + M e.1 * e.2 else acc) (proper j)
      fun v => if v = j then val else M v
    else M) proper

/-- **Algorithm 3** (`alg:sparse`, `main.tex:643-660`) for a fixed source `i`, computing row `i`
for all `j ≥ i` while explicitly charging the SSSP call plus all `O(n + m)` edge/vertex steps. -/
@[expose] def sparseRowUpper {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (G : SparseGraph n R) (inAdj : Fin n → List (Fin n × MinTropical R)) (i : Fin n) :
    FreeM (SparseQuery n R) (Fin n → MinTropical R) := do
  -- Line 1: build `G'` by scanning `G.edges` (`m` ticks).
  let _ ← chargeTicks G.numEdges
  let G' := G.filterNotBothGt i
  -- Line 2: invoke SSSP on `(G', i)`.
  let properEx ← FreeM.lift (.sssp G' i)
  -- Lines 3–6: copy `properEx` (`n` ticks) and relax all `m` edges (`m` ticks).
  let _ ← chargeTicks (n + G.numEdges)
  let proper := relaxEdgesStep G.edges properEx properEx
  -- Lines 7–12: DP over `j = i, ..., n - 1` scanning each incoming edge once (`n + m` ticks).
  let _ ← chargeTicks (n + ∑ j : Fin n, (inAdj j).length)
  return increasingDPStep inAdj i proper

/-- Run Algorithm 3 for every source `i : Fin n` to obtain `M[i, j]` for all `i ≤ j`. -/
@[expose] def sparseUpper {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (G : SparseGraph n R) :
    FreeM (SparseQuery n R) (Matrix (Fin n) (Fin n) (MinTropical R)) := do
  -- Precompute incoming adjacency lists in `O(n + m)` ticks.
  let _ ← chargeTicks (n + G.numEdges)
  let inAdj := G.inAdj
  let rows ← FreeM.tabulate n (sparseRowUpper G inAdj)
  return Matrix.of rows

/-- Full sparse algorithm for `Incorrect-APSP` (Section 4, `main.tex:629-662`): run `sparseUpper`
on `G` (for `i ≤ j`) and on `G.reverse` (for `i > j` by Observation 4.1), then combine. -/
@[expose] def sparseIncorrectApsp {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (G : SparseGraph n R) :
    FreeM (SparseQuery n R) (Matrix (Fin n) (Fin n) (MinTropical R)) := do
  let U ← sparseUpper G
  let _ ← chargeTicks G.numEdges
  let L ← sparseUpper G.reverse
  let _ ← chargeTicks (n * n)
  return Matrix.of fun i j => if i ≤ j then U i j else L j i

/-! ### Correctness of Algorithm 3 (`alg:sparse`) -/

private theorem foldl_relax_add {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (xs : List (Fin n × Fin n × MinTropical R)) (properEx : Fin n → MinTropical R)
    (v : Fin n) (init : MinTropical R) :
    xs.foldl (fun acc x => if x.2.1 = v then acc + properEx x.1 * x.2.2 else acc) init =
      init + xs.foldl (fun acc x => if x.2.1 = v then acc + properEx x.1 * x.2.2 else acc) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ihx =>
    simp only [List.foldl_cons]
    split_ifs
    · rw [ihx (init + properEx x.1 * x.2.2), ihx (0 + properEx x.1 * x.2.2), zero_add, add_assoc]
    · exact ihx init

private theorem relaxEdgesStep_apply {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (es : List (Fin n × Fin n × MinTropical R)) (properEx proper : Fin n → MinTropical R)
    (v : Fin n) :
    relaxEdgesStep es properEx proper v =
      proper v + es.foldl (fun acc e =>
        if e.2.1 = v then acc + properEx e.1 * e.2.2 else acc) 0 := by
  unfold relaxEdgesStep
  induction es generalizing proper with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hv : v = e.2.1
    · subst hv
      simp only [↓reduceIte, zero_add]
      rw [foldl_relax_add es properEx e.2.1 (properEx e.1 * e.2.2), add_assoc]
    · have hv' : e.2.1 ≠ v := Ne.symm hv
      simp only [hv, hv', ↓reduceIte]

private theorem relaxEdgesStep_le_init {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (es : List (Fin n × Fin n × MinTropical R)) (properEx proper : Fin n → MinTropical R)
    (v : Fin n) :
    relaxEdgesStep es properEx proper v ≤ proper v := by
  rw [relaxEdgesStep_apply]
  exact add_le_left _ _

private theorem relaxEdgesStep_le_edge {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (G : SparseGraph n R) (properEx proper : Fin n → MinTropical R) (u v : Fin n) :
    relaxEdgesStep G.edges properEx proper v ≤ properEx u * G.weightMatrix u v := by
  rcases G.weightMatrix_eq_zero_or_exists_mem u v with h0 | ⟨w, hmem, hw⟩
  · rw [h0, mul_zero]
    exact le_zero _
  · rw [← hw, relaxEdgesStep_apply]
    refine (add_le_right _ _).trans ?_
    obtain ⟨es₁, es₂, heq⟩ := List.append_of_mem hmem
    rw [heq, List.foldl_append, List.foldl_cons]
    simp only [↓reduceIte]
    have hfold : ∀ (xs : List (Fin n × Fin n × MinTropical R)) (init : MinTropical R),
        xs.foldl (fun acc x =>
          if x.2.1 = v then acc + properEx x.1 * x.2.2 else acc) init ≤ init := by
      intro xs
      induction xs with
      | nil => intro _; exact le_rfl
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons]
        split_ifs
        · exact (ih _).trans (add_le_left _ _)
        · exact ih _
    exact (hfold es₂ _).trans (add_le_right _ _)

private theorem relaxEdgesStep_eq_init_or_exists_edge {n : ℕ} {R : Type}
    [LinearOrderedAddCommMonoidWithTop R] (G : SparseGraph n R)
    (properEx proper : Fin n → MinTropical R) (v : Fin n) :
    relaxEdgesStep G.edges properEx proper v = proper v ∨
      ∃ u w, (u, v, w) ∈ G.edges ∧ relaxEdgesStep G.edges properEx proper v = properEx u * w := by
  unfold relaxEdgesStep
  induction G.edges generalizing proper with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rcases ih (fun x => if x = e.2.1 then proper x + properEx e.1 * e.2.2 else proper x) with
      hinit | ⟨u, w, hmem, heq⟩
    · rw [hinit]
      by_cases hv : v = e.2.1
      · simp only [hv, ↓reduceIte]
        rcases add_eq_or (proper e.2.1) (properEx e.1 * e.2.2) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨e.1, e.2.2, List.mem_cons_self, h2⟩
      · simp only [hv, ↓reduceIte, true_or]
    · exact Or.inr ⟨u, w, List.mem_cons_of_mem _ hmem, heq⟩

/-- **Step 4 correctness (`main.tex:633`)**: for every `j ≥ i`, `relaxEdgesStep` computes the
minimum weight of all proper walks from `i` to `j` in `G.weightMatrix`. -/
private theorem isGLB_proper_of_relaxEdgesStep {n : ℕ} {R : Type}
    [LinearOrderedAddCommMonoidWithTop R] (G : SparseGraph n R)
    (hG : NoNegCycle G.weightMatrix) (i : Fin n)
    {properEx : Fin n → MinTropical R}
    (hEx : ∀ v, IsGLB {x | ∃ l : List (Fin n), l.getLastD i = v ∧
      walkWeight (G.filterNotBothGt i).weightMatrix i l = x} (properEx v))
    {j : Fin n} (hij : i ≤ j) :
    IsGLB {x | ∃ l : List (Fin n), l.getLastD i = j ∧ IsProperPath i l ∧
      walkWeight G.weightMatrix i l = x} (relaxEdgesStep G.edges properEx properEx j) := by
  -- Helper: any finite-weight walk in `G'` has no edge with both endpoints `> i`.
  have hG'_walk : ∀ (a : Fin n) (l : List (Fin n)),
      walkWeight (G.filterNotBothGt i).weightMatrix a l ≠ 0 →
      walkWeight G.weightMatrix a l = walkWeight (G.filterNotBothGt i).weightMatrix a l ∧
        NoAdjBoth (fun v => i < v) (a :: l) := by
    intro a l
    induction l generalizing a with
    | nil =>
      intro _
      exact ⟨rfl, noAdjBoth_singleton _ a⟩
    | cons b t ih =>
      intro hne
      rw [walkWeight_cons] at hne
      have h1 : (G.filterNotBothGt i).weightMatrix a b ≠ 0 := fun h => hne (by rw [h, zero_mul])
      have h2 : walkWeight (G.filterNotBothGt i).weightMatrix b t ≠ 0 :=
        fun h => hne (by rw [h, mul_zero])
      have hnot : ¬(i < a ∧ i < b) := by
        intro hboth
        apply h1
        rw [G.weightMatrix_filterNotBothGt]
        simp [hboth]
      have hab_eq : (G.filterNotBothGt i).weightMatrix a b = G.weightMatrix a b := by
        rw [G.weightMatrix_filterNotBothGt]
        simp [hnot]
      obtain ⟨hwt_t, hno_t⟩ := ih b h2
      refine ⟨by rw [walkWeight_cons, walkWeight_cons, hab_eq, hwt_t], ?_⟩
      rw [noAdjBoth_cons_cons]
      exact ⟨hnot, hno_t⟩
  -- Helper: `properEx v` is `0` or attained by a walk in `G'`.
  have hEx_attained : ∀ v, properEx v = 0 ∨
      ∃ l : List (Fin n), l.getLastD i = v ∧
        walkWeight (G.filterNotBothGt i).weightMatrix i l = properEx v := by
    intro v
    have hkij := isShortestDistances_kijMatrix (G.noNegCycle_filterNotBothGt hG i) i v
    have heq : properEx v = kijMatrix (G.filterNotBothGt i).weightMatrix i v := (hEx v).unique hkij
    rw [heq]
    rcases exists_realized_walk_of_runSeq (G.filterNotBothGt i).weightMatrix (kijSeq n) i v with
      h0 | ⟨l, hl, _, hw⟩
    · exact Or.inl h0
    · exact Or.inr ⟨l, hl, hw⟩
  refine ⟨?_, fun b hb => ?_⟩
  · -- Completeness: `relaxEdgesStep ... j ≤ walkWeight G.weightMatrix i l` for every proper walk.
    rintro _ ⟨l, hl, hprop, rfl⟩
    rcases l.eq_nil_or_concat with rfl | ⟨pref, lastv, rfl⟩
    · rw [List.getLastD_nil] at hl
      subst hl
      exact (relaxEdgesStep_le_init G.edges properEx properEx i).trans
        ((hEx i).1 ⟨[], rfl, rfl⟩)
    · rw [List.concat_eq_append] at hl hprop ⊢
      rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hl
      subst hl
      -- Every edge along `i :: pref` lies in `G'`.
      have hpref_G' : walkWeight (G.filterNotBothGt i).weightMatrix i pref =
          walkWeight G.weightMatrix i pref := by
        rw [isProperPath_iff, List.getLastD_append, List.getLastD_cons, List.getLastD_nil,
          min_eq_left hij, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.append_nil] at hprop
        have hno_full : NoAdjBoth (fun v => i < v) (i :: pref) := by
          cases pref with
          | nil => exact trivial
          | cons a t =>
            rw [noAdjBoth_cons_cons]
            exact ⟨fun ⟨hii, _⟩ => lt_irrefl i hii, hprop⟩
        have hwalk_eq : ∀ (a : Fin n) (xs : List (Fin n)),
            NoAdjBoth (fun v => i < v) (a :: xs) →
            walkWeight (G.filterNotBothGt i).weightMatrix a xs =
              walkWeight G.weightMatrix a xs := by
          intro a xs
          induction xs generalizing a with
          | nil => intro _; rfl
          | cons b t ih =>
            intro hno
            rw [noAdjBoth_cons_cons] at hno
            rw [walkWeight_cons, walkWeight_cons, G.weightMatrix_filterNotBothGt]
            simp only [hno.1, ↓reduceIte, ih b hno.2]
        exact hwalk_eq i pref hno_full
      have h1 : properEx (pref.getLastD i) ≤ walkWeight G.weightMatrix i pref := by
        rw [← hpref_G']
        exact (hEx (pref.getLastD i)).1 ⟨pref, rfl, rfl⟩
      rw [walkWeight_append, walkWeight_cons, walkWeight_nil, mul_one]
      exact (relaxEdgesStep_le_edge G properEx properEx (pref.getLastD i) lastv).trans
        (mul_le_mul' h1 le_rfl)
  · -- Soundness: `b ≤ relaxEdgesStep ... j`.
    rcases relaxEdgesStep_eq_init_or_exists_edge G properEx properEx j with
      hinit | ⟨u, w, hmem, heq⟩
    · rw [hinit]
      rcases hEx_attained j with h0 | ⟨l, hl, hw⟩
      · exact h0 ▸ le_zero b
      · by_cases h0 : properEx j = 0
        · exact h0 ▸ le_zero b
        · obtain ⟨hwt, hno⟩ := hG'_walk i l (hw.symm ▸ h0)
          have hprop : IsProperPath i l := by
            rw [isProperPath_iff, hl, min_eq_left hij]
            exact hno.tail.dropLast
          exact (hw.symm.trans hwt.symm) ▸ hb ⟨l, hl, hprop, rfl⟩
    · rw [heq]
      rcases hEx_attained u with h0 | ⟨l, hl, hw⟩
      · rw [h0, zero_mul]
        exact le_zero b
      · by_cases h0 : properEx u = 0
        · rw [h0, zero_mul]
          exact le_zero b
        · obtain ⟨hwt, hno⟩ := hG'_walk i l (hw.symm ▸ h0)
          have hprop : IsProperPath i (l ++ [j]) := by
            rw [isProperPath_iff, List.getLastD_append, List.getLastD_cons, List.getLastD_nil,
              min_eq_left hij, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_singleton, List.append_nil]
            exact hno.tail
          have hle_wt : walkWeight G.weightMatrix i (l ++ [j]) ≤ properEx u * w := by
            rw [walkWeight_append, walkWeight_cons, walkWeight_nil, mul_one, hl, hwt, hw]
            exact mul_le_mul' le_rfl (G.weightMatrix_le_of_mem hmem)
          exact (hb ⟨l ++ [j], by simp, hprop, rfl⟩).trans hle_wt

/-- Inner fold over `G.inAdj j` for Step 5 DP (`alg:sparse`, lines 9–11). -/
private theorem foldl_inAdj_le_init {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (es : List (Fin n × MinTropical R)) (i j : Fin n) (M : Fin n → MinTropical R)
    (init : MinTropical R) :
    es.foldl (fun acc e => if i ≤ e.1 ∧ e.1 < j then acc + M e.1 * e.2 else acc) init ≤ init := by
  induction es generalizing init with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact (ih _).trans (add_le_left _ _)
    · exact ih _

private theorem foldl_inAdj_le_edge {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (G : SparseGraph n R) (i j k : Fin n) (hik : i ≤ k) (hkj : k < j)
    (M : Fin n → MinTropical R) (init : MinTropical R) :
    (G.inAdj j).foldl (fun acc e => if i ≤ e.1 ∧ e.1 < j then acc + M e.1 * e.2 else acc) init ≤
      M k * G.weightMatrix k j := by
  rcases G.weightMatrix_eq_zero_or_exists_mem k j with h0 | ⟨w, hmem, hw⟩
  · rw [h0, mul_zero]
    exact le_zero _
  · rw [← hw]
    have hmem_in : (k, w) ∈ G.inAdj j := by
      unfold SparseGraph.inAdj
      rw [List.mem_map]
      exact ⟨(k, j, w), List.mem_filter.mpr ⟨hmem, by simp⟩, rfl⟩
    obtain ⟨es₁, es₂, heq⟩ := List.append_of_mem hmem_in
    rw [heq, List.foldl_append, List.foldl_cons]
    simp only [hik, hkj, and_self, ↓reduceIte]
    exact (foldl_inAdj_le_init es₂ i j M _).trans (add_le_right _ _)

private theorem foldl_inAdj_eq_init_or_exists {n : ℕ} {R : Type}
    [LinearOrderedAddCommMonoidWithTop R] (G : SparseGraph n R) (i j : Fin n)
    (M : Fin n → MinTropical R) (init : MinTropical R) :
    (G.inAdj j).foldl (fun acc e => if i ≤ e.1 ∧ e.1 < j then acc + M e.1 * e.2 else acc) init =
      init ∨
      ∃ k w, i ≤ k ∧ k < j ∧ (k, j, w) ∈ G.edges ∧
        (G.inAdj j).foldl (fun acc e => if i ≤ e.1 ∧ e.1 < j then acc + M e.1 * e.2 else acc)
          init = M k * w := by
  have hgen : ∀ (es : List (Fin n × MinTropical R)) (acc : MinTropical R),
      es.foldl (fun a e => if i ≤ e.1 ∧ e.1 < j then a + M e.1 * e.2 else a) acc = acc ∨
        ∃ e ∈ es, i ≤ e.1 ∧ e.1 < j ∧
          es.foldl (fun a x => if i ≤ x.1 ∧ x.1 < j then a + M x.1 * x.2 else a) acc =
            M e.1 * e.2 := by
    intro es
    induction es with
    | nil => intro acc; exact Or.inl rfl
    | cons e es ih =>
      intro acc
      simp only [List.foldl_cons]
      split_ifs with hcond
      · rcases ih (acc + M e.1 * e.2) with h1 | ⟨e', he', hc', h2⟩
        · rw [h1]
          rcases add_eq_or acc (M e.1 * e.2) with ha | hb
          · exact Or.inl ha
          · exact Or.inr ⟨e, List.mem_cons_self, hcond.1, hcond.2, hb⟩
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hc', h2⟩
      · rcases ih acc with h1 | ⟨e', he', hc', h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hc', h2⟩
  rcases hgen (G.inAdj j) init with h1 | ⟨⟨k, w⟩, hmem, hik, hkj, heq⟩
  · exact Or.inl h1
  · right
    unfold SparseGraph.inAdj at hmem
    rw [List.mem_map] at hmem
    obtain ⟨⟨a, b, c⟩, hf, hpair⟩ := hmem
    simp only [List.mem_filter, decide_eq_true_eq] at hf
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    obtain ⟨hmem_e, rfl⟩ := hf
    exact ⟨a, c, hik, hkj, hmem_e, heq⟩

/-- Clean helper extracting a finite attaining `IsProperIncPath` walk when `ijkMatrix W i k ≠ 0`. -/
private theorem exists_properInc_walk_eq_ijkMatrix {n : ℕ} {R : Type}
    [LinearOrderedAddCommMonoidWithTop R] {W : Matrix (Fin n) (Fin n) (MinTropical R)}
    (hW : NoNegCycle W) {i k : Fin n} (hik : i < k) :
    ijkMatrix W i k = 0 ∨
      ∃ l : List (Fin n), l.getLastD i = k ∧ IsProperIncPath i l ∧
        walkWeight W i l = ijkMatrix W i k := by
  have hdist := exists_realized_walk_of_runSeq W (distinctTriples (ijkSeq n)) i k
  rw [runSeq_distinctTriples hW (ijkSeq n)] at hdist
  rcases hdist with h0 | ⟨l, hl, hr, hw⟩
  · exact Or.inl h0
  · right
    have hpat := isIjkPattern_of_realized_distinctPrefix List.prefix_rfl hr
      (hl.symm ▸ ne_of_lt hik)
    rcases hpat with ⟨_, hpi⟩ | ⟨hgt, _⟩
    · exact ⟨l, hl, hpi, hw⟩
    · rw [hl] at hgt
      exact absurd hgt (not_lt.mpr hik.le)

/-- **Step 5 DP correctness (`main.tex:635-660`)**: for `i ≤ j`, `increasingDPStep` computes
`ijkMatrix G.weightMatrix i j`. -/
private theorem increasingDPStep_eq_ijkMatrix {n : ℕ} {R : Type}
    [LinearOrderedAddCommMonoidWithTop R] (G : SparseGraph n R)
    (hG : NoNegCycle G.weightMatrix) (i : Fin n)
    {proper : Fin n → MinTropical R}
    (hprop : ∀ j, i ≤ j → IsGLB {x | ∃ l : List (Fin n), l.getLastD i = j ∧ IsProperPath i l ∧
      walkWeight G.weightMatrix i l = x} (proper j)) :
    ∀ j : Fin n, i ≤ j →
      increasingDPStep G.inAdj i proper j = ijkMatrix G.weightMatrix i j := by
  let step : (Fin n → MinTropical R) → Fin n → (Fin n → MinTropical R) := fun M j =>
    if i ≤ j then
      let val := (G.inAdj j).foldl (fun acc e =>
        if i ≤ e.1 ∧ e.1 < j then acc + M e.1 * e.2 else acc) (proper j)
      fun v => if v = j then val else M v
    else M
  -- Prove the invariant after processing the first `t` vertices `0, ..., t - 1`.
  have hinv : ∀ t ≤ n, ∀ j : Fin n, i ≤ j → (j : ℕ) < t →
      ((List.finRange n).take t).foldl step proper j = ijkMatrix G.weightMatrix i j := by
    intro t ht
    induction t with
    | zero => intro j _ hlt; omega
    | succ t ih =>
      have htake : (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
        rw [List.take_add_one]
        have hget : (List.finRange n)[t]? = some ⟨t, ht⟩ := by
          rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact ht),
            List.getElem_finRange]
          rfl
        rw [hget]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := ((List.finRange n).take t).foldl step proper
      have hprev : ∀ k : Fin n, i ≤ k → (k : ℕ) < t → prev k = ijkMatrix G.weightMatrix i k :=
        ih (Nat.le_of_succ_le ht)
      intro j hij hjlt
      let cur : Fin n := ⟨t, ht⟩
      by_cases hjcur : j = cur
      · subst hjcur
        change step prev cur cur = ijkMatrix G.weightMatrix i cur
        simp only [step, hij, ↓reduceIte]
        set val := (G.inAdj cur).foldl (fun acc e =>
          if i ≤ e.1 ∧ e.1 < cur then acc + prev e.1 * e.2 else acc) (proper cur)
        -- Case `cur = i`: `i ≤ k < i` is vacuous, `proper i = 1 = ijkMatrix W i i`.
        rcases eq_or_lt_of_le hij with rfl | hlt
        · have hproper_i : proper cur = 1 := by
            have h1 := hprop cur le_rfl
            apply le_antisymm
            · exact h1.1 ⟨[], rfl, isProperPath_nil cur, rfl⟩
            · exact h1.2 fun _ ⟨l, hl, _, hw⟩ => hw ▸ hG cur l hl
          rw [ijkMatrix_diag hG cur]
          apply le_antisymm
          · exact (foldl_inAdj_le_init (G.inAdj cur) cur cur prev (proper cur)).trans_eq hproper_i
          · rcases foldl_inAdj_eq_init_or_exists G cur cur prev (proper cur) with
              h1 | ⟨k, _, hik, hki, _, _⟩
            · rw [show val = proper cur from h1, hproper_i]
            · exact absurd (lt_of_le_of_lt hik hki) (lt_irrefl cur)
        · -- Case `i < cur`: compare `val` with `ijkMatrix_isGLB_properInc hG hlt`.
          have hglb := ijkMatrix_isGLB_properInc hG hlt
          apply le_antisymm
          · -- `val ≤ ijkMatrix`: show `val` is a lower bound for all `IsProperIncPath` walks.
            refine hglb.2 ?_
            rintro _ ⟨l, hl, ⟨l₁, l₂, rfl, hpr, hinc, hle₁⟩, rfl⟩
            rcases l₂.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
            · rw [List.append_nil] at hl ⊢
              exact (foldl_inAdj_le_init (G.inAdj cur) i cur prev (proper cur)).trans
                ((hprop cur hij).1 ⟨l₁, hl, hpr, rfl⟩)
            · rw [List.concat_eq_append] at hl hinc ⊢
              rw [List.getLastD_append, List.getLastD_append, List.getLastD_cons,
                List.getLastD_nil] at hl
              subst hl
              set k := (l₁ ++ m).getLastD i
              have hsplit_inc := hinc.split_append
              have hkj : k < cur := by
                have h2 := hsplit_inc.2
                rw [isIncreasingPath_cons] at h2
                simpa [k, List.getLastD_append] using h2.1
              have hik : i ≤ k :=
                hle₁.trans (by simpa [k, List.getLastD_append] using hsplit_inc.1.le_last)
              have hk_lt_t : (k : ℕ) < t := hkj
              have hprev_k : prev k = ijkMatrix G.weightMatrix i k := hprev k hik hk_lt_t
              have hpat_k :
                  ijkMatrix G.weightMatrix i k ≤ walkWeight G.weightMatrix i (l₁ ++ m) := by
                rcases eq_or_lt_of_le hik with hik_eq | hik_lt
                · rw [← hik_eq, ijkMatrix_diag hG i]
                  exact hG i (l₁ ++ m) hik_eq.symm
                · exact (ijkMatrix_isGLB_properInc hG hik_lt).1
                    ⟨l₁ ++ m, rfl, ⟨l₁, m, rfl, hpr, hsplit_inc.1, hle₁⟩, rfl⟩
              have hstep_le : val ≤ prev k * G.weightMatrix k cur :=
                foldl_inAdj_le_edge G i cur k hik hkj prev (proper cur)
              rw [← List.append_assoc, walkWeight_append, walkWeight_cons, walkWeight_nil, mul_one]
              exact hstep_le.trans (mul_le_mul' (hprev_k.trans_le hpat_k) le_rfl)
          · -- `ijkMatrix ≤ val`.
            rcases foldl_inAdj_eq_init_or_exists G i cur prev (proper cur) with
              hinit | ⟨k, w, hik, hkj, hmem, heq⟩
            · rw [show val = proper cur from hinit]
              exact (hprop cur hij).2 fun _ ⟨l, hl, hpr, hw⟩ =>
                hw ▸ hglb.1 ⟨l, hl, ⟨l, [], by simp, hpr, isIncreasingPath_nil _, hl.symm ▸ hij⟩,
                  rfl⟩
            · rw [show val = prev k * w from heq, hprev k hik hkj]
              rcases eq_or_lt_of_le hik with rfl | hik_lt
              · rw [ijkMatrix_diag hG i, one_mul]
                exact (hglb.1 ⟨[cur], by simp, ⟨[], [cur], rfl, isProperPath_nil i,
                  List.isChain_cons_cons.mpr ⟨hkj, List.isChain_singleton cur⟩, le_rfl⟩,
                  by simp⟩).trans (G.weightMatrix_le_of_mem hmem)
              · rcases exists_properInc_walk_eq_ijkMatrix hG hik_lt with
                  h0 | ⟨l, hl, ⟨l₁, l₂, rfl, hpr, hinc, hle₁⟩, hw⟩
                · rw [h0, zero_mul]
                  exact le_zero _
                · rw [← hw]
                  have hpi_ext : IsProperIncPath i ((l₁ ++ l₂) ++ [cur]) := by
                    refine ⟨l₁, l₂ ++ [cur], by simp [List.append_assoc], hpr, ?_, hle₁⟩
                    refine hinc.append_singleton ?_
                    rw [List.getLastD_append] at hl
                    rwa [hl]
                  have hwt_ext : walkWeight G.weightMatrix i ((l₁ ++ l₂) ++ [cur]) ≤
                      walkWeight G.weightMatrix i (l₁ ++ l₂) * w := by
                    rw [walkWeight_append, hl, walkWeight_cons, walkWeight_nil, mul_one]
                    exact mul_le_mul' le_rfl (G.weightMatrix_le_of_mem hmem)
                  exact (hglb.1 ⟨(l₁ ++ l₂) ++ [cur], by simp, hpi_ext, rfl⟩).trans hwt_ext
      · -- `j ≠ cur`, so `(j : ℕ) < t`, and `step prev cur j = prev j`.
        have hjlt_t : (j : ℕ) < t := by
          have : (j : ℕ) ≠ t := fun h => hjcur (Fin.ext h)
          omega
        have hkeep : step prev cur j = prev j := by
          by_cases h1 : i ≤ cur <;> simp only [step, h1, hjcur, ↓reduceIte]
        rw [hkeep]
        exact hprev j hij hjlt_t
  intro j hij
  have h := hinv n le_rfl j hij j.isLt
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- **Correctness of `sparseUpper`**: for every `i ≤ j`, `sparseUpper G` returns
`ijkMatrix G.weightMatrix i j`. -/
theorem eval_sparseUpper_eq_ijkMatrix {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → SparseQuery n R ι → ι) (hO : IsHonestSSSP oracle)
    (G : SparseGraph n R) (hG : NoNegCycle G.weightMatrix) {i j : Fin n} (hij : i ≤ j) :
    ((sparseUpper G).eval oracle) i j = ijkMatrix G.weightMatrix i j := by
  simp only [sparseUpper, sparseRowUpper, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_tabulate,
    FreeM.eval_lift, Matrix.of_apply]
  have hEx := hO (G.filterNotBothGt i) (G.noNegCycle_filterNotBothGt hG i) i
  have hprop : ∀ k, i ≤ k → IsGLB {x | ∃ l : List (Fin n), l.getLastD i = k ∧ IsProperPath i l ∧
      walkWeight G.weightMatrix i l = x}
      (relaxEdgesStep G.edges (oracle (.sssp (G.filterNotBothGt i) i))
        (oracle (.sssp (G.filterNotBothGt i) i)) k) :=
    fun k hik => isGLB_proper_of_relaxEdgesStep G hG i hEx hik
  exact increasingDPStep_eq_ijkMatrix G hG i hprop j hij

/-- **Correctness of Algorithm 3 (`alg:sparse`)**: under any honest SSSP oracle and `NoNegCycle`,
`sparseIncorrectApsp G` computes the exact `Incorrect-APSP` matrix `ijkMatrix G.weightMatrix`. -/
theorem eval_sparseIncorrectApsp_eq_ijkMatrix {n : ℕ} {R : Type}
    [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → SparseQuery n R ι → ι) (hO : IsHonestSSSP oracle)
    (G : SparseGraph n R) (hG : NoNegCycle G.weightMatrix) :
    (sparseIncorrectApsp G).eval oracle = ijkMatrix G.weightMatrix := by
  ext i j
  simp only [sparseIncorrectApsp, FreeM.eval_bind, FreeM.eval_pure, Matrix.of_apply]
  split_ifs with hij
  · exact eval_sparseUpper_eq_ijkMatrix oracle hO G hG hij
  · have hji : j ≤ i := le_of_not_ge hij
    have hGrev : NoNegCycle G.reverse.weightMatrix := by
      rw [G.weightMatrix_reverse]
      exact noNegCycle_transpose hG
    rw [eval_sparseUpper_eq_ijkMatrix oracle hO G.reverse hGrev hji, G.weightMatrix_reverse,
      ijkMatrix_transpose hG, Matrix.transpose_apply]

/-! ### Exact cost analysis and Theorem 1.2 (`thm:sparse`) -/

/-- Exact cost bound for `sparseUpper G` when `T_sssp` is monotone in edge count `m`. -/
theorem cost_sparseUpper_le {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → SparseQuery n R ι → ι) {T_sssp : ℕ → ℕ → ℕ}
    (hmono : ∀ m₁ m₂, m₁ ≤ m₂ → T_sssp n m₁ ≤ T_sssp n m₂) (G : SparseGraph n R) :
    (sparseUpper G).cost oracle (SparseQuery.costWeight T_sssp) ≤
      n * T_sssp n G.numEdges + 2 * n ^ 2 + 3 * n * G.numEdges + n + G.numEdges := by
  simp only [sparseUpper, sparseRowUpper, FreeM.cost_bind, FreeM.cost_pure, FreeM.cost_tabulate,
    FreeM.cost_lift, cost_chargeTicks, SparseQuery.costWeight, G.sum_length_inAdj, add_zero]
  have hsum : ∑ i : Fin n,
      (G.numEdges + (T_sssp n (G.filterNotBothGt i).numEdges +
        (n + G.numEdges + (n + G.numEdges)))) ≤
      ∑ _i : Fin n, (T_sssp n G.numEdges + 2 * n + 3 * G.numEdges) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hle := hmono _ _ (G.numEdges_filterNotBothGt_le i)
    omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hexpand : n * (T_sssp n G.numEdges + 2 * n + 3 * G.numEdges) =
      n * T_sssp n G.numEdges + 2 * n ^ 2 + 3 * n * G.numEdges := by ring
  omega

/-- Exact cost bound for `sparseIncorrectApsp G`: at most `2 n` SSSP calls on graphs with `≤ m`
edges plus `O(n (n + m))` elementary operations. -/
theorem cost_sparseIncorrectApsp_le {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → SparseQuery n R ι → ι) {T_sssp : ℕ → ℕ → ℕ}
    (hmono : ∀ m₁ m₂, m₁ ≤ m₂ → T_sssp n m₁ ≤ T_sssp n m₂) (G : SparseGraph n R) :
    (sparseIncorrectApsp G).cost oracle (SparseQuery.costWeight T_sssp) ≤
      2 * n * T_sssp n G.numEdges + 5 * n ^ 2 + 6 * n * G.numEdges + 2 * n + 3 * G.numEdges := by
  simp only [sparseIncorrectApsp, FreeM.cost_bind, FreeM.cost_pure, cost_chargeTicks, add_zero]
  have h1 := cost_sparseUpper_le oracle hmono G
  have h2 := cost_sparseUpper_le oracle hmono G.reverse
  rw [G.numEdges_reverse] at h2
  nlinarith

/-- **Theorem 1.2** (`thm:sparse`): given a weighted graph with `n ≥ 1` vertices and `m` edges
without negative cycles, and any SSSP oracle costing `T_sssp n m'` (monotone in `m'` and at least
`n + m` to read the graph), `sparseIncorrectApsp` solves `Incorrect-APSP` in
`≤ 11 * n * T_sssp n m = O(n * T_sssp(n, m))` total cost. -/
theorem thm_sparse {n : ℕ} {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (hn : 1 ≤ n) (oracle : {ι : Type} → SparseQuery n R ι → ι) (hO : IsHonestSSSP oracle)
    {T_sssp : ℕ → ℕ → ℕ} (hmono : ∀ m₁ m₂, m₁ ≤ m₂ → T_sssp n m₁ ≤ T_sssp n m₂)
    (G : SparseGraph n R) (hG : NoNegCycle G.weightMatrix)
    (hread : n + G.numEdges ≤ T_sssp n G.numEdges) :
    IsIncorrectApsp G.weightMatrix ((sparseIncorrectApsp G).eval oracle) ∧
    (sparseIncorrectApsp G).cost oracle (SparseQuery.costWeight T_sssp) ≤
      11 * n * T_sssp n G.numEdges := by
  refine ⟨eval_sparseIncorrectApsp_eq_ijkMatrix oracle hO G hG, ?_⟩
  have hcost := cost_sparseIncorrectApsp_le oracle hmono G
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : G.numEdges ≤ n * G.numEdges := by nlinarith
  have h3 : n ^ 2 + n * G.numEdges ≤ n * T_sssp n G.numEdges := by nlinarith
  nlinarith

/-- Sparse edge-list representation of the 4-vertex separating graph `introExampleMatrix`
(`1 → 3`, `2 → 0`, `3 → 2`, all of weight `1`). -/
@[expose] def introExampleSparseGraph : SparseGraph 4 (WithTop ℤ) :=
  ⟨[(1, 3, trop (1 : WithTop ℤ)), (2, 0, trop (1 : WithTop ℤ)), (3, 2, trop (1 : WithTop ℤ))]⟩

theorem weightMatrix_introExampleSparseGraph :
    introExampleSparseGraph.weightMatrix = introExampleMatrix := by
  ext i j
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | _, hj⟩ <;>
    first | omega | rfl

/-- Non-degenerate concrete witness for Theorem 1.2 (`thm_sparse`): on the 4-vertex separating
graph `introExampleSparseGraph` (`n = 4`, `m = 3`) with `honestSSSPOracle` and
`T_sssp n m = n + m`, `sparseIncorrectApsp` computes `ijkMatrix introExampleMatrix` (with
`(1, 0) = ∞`) in cost at most `11 * 4 * (4 + 3) = 308`. -/
theorem witness_thm_sparse_introExample :
    IsIncorrectApsp introExampleMatrix
      ((sparseIncorrectApsp introExampleSparseGraph).eval honestSSSPOracle) ∧
    (sparseIncorrectApsp introExampleSparseGraph).cost honestSSSPOracle
      (SparseQuery.costWeight (fun n m => n + m)) ≤ 308 := by
  have hnc : NoNegCycle introExampleSparseGraph.weightMatrix := by
    rw [weightMatrix_introExampleSparseGraph]
    exact noNegCycle_introExampleMatrix
  have h := thm_sparse (show 1 ≤ 4 by decide) honestSSSPOracle isHonestSSSP_honestSSSPOracle
    (T_sssp := fun n m => n + m) (fun _ _ hm => by omega) introExampleSparseGraph hnc le_rfl
  rw [weightMatrix_introExampleSparseGraph] at h
  have hm : introExampleSparseGraph.numEdges = 3 := rfl
  rw [hm] at h
  exact ⟨h.1, h.2⟩

end Papers.arxiv_2404_08173
