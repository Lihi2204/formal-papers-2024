module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Bordihn, Helena Schulz,
   "Determinism in Multi-Soliton Automata", arXiv:2409.06969, https://arxiv.org/abs/2409.06969,
   DOI: https://doi.org/10.4204/EPTCS.407.4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06969.Acyclicity
public import Papers.arxiv_2409_06969.TreeDeterminism
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card

/-!
# Determinism of Soliton Graphs (Propositions 2–3 and Theorem 5)

This module completes Section 4 of Bordihn and Schulz, *Determinism in Multi-Soliton Automata*
(`arXiv:2409.06969`, `main.tex:605-742`):

## Main definitions

* `notPerfDetChestnut`: A 6-vertex chestnut soliton graph on `Fin 6` witnessing Proposition 3.
* `chestnutBurst`: The 3-soliton burst `(0, 0) ‖_2 (1, 0) ‖_1 (1, 0) ⊥` on `notPerfDetChestnut`.
* `pathGraph3`: The 3-vertex tree soliton graph `0 - 1 = 2` on `Fin 3`.
* `twoDisjointEdges`: A disconnected 4-vertex soliton graph (`K₂ ⊔ K₂`) with no impervious paths.

## Main results

* `not_stronglyDeterministic_of_isChestnut`: Proposition 2 (`prop:chestnut`, `main.tex:656-681`) —
  every indecomposable chestnut soliton graph is not strongly deterministic.
* `exists_chestnut_not_perfectlyDeterministic`: Proposition 3 (`main.tex:701-711`) — there exists a
  chestnut soliton graph that is not perfectly deterministic.
* `stronglyDeterministic_iff_isTree`: Theorem 5 (`main.tex:734-741`) — an indecomposable soliton
  graph is strongly deterministic if and only if its underlying graph `(N, E)` is a tree.
* `notPerfDetChestnut_isChestnut` and `pathGraph3_isTree_and_indecomposable`: non-degenerate joint
  non-vacuity witnesses for Propositions 2 and 4 and Theorem 5.
* `literalPotentialSuccessor_forces_immediate_exit` and
  `disconnected_stronglyDeterministic_not_tree`: formalization-note witnesses documenting
  `def:potSucMap` (`main.tex:280, 307-308`) and `def:indecomp` (`main.tex:638, 641-643`).
-/

public section

namespace Papers.arxiv_2409_06969

/-! ### Proposition 2 and Theorem 5 -/

/-- **Proposition 2** (`prop:chestnut`, `main.tex:656-681`): every indecomposable chestnut soliton
graph is not strongly deterministic. -/
public theorem not_stronglyDeterministic_of_isChestnut {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (hInd : G.IsIndecomposable) (hCh : G.IsChestnut) :
    ¬ G.IsStronglyDeterministic := by
  intro hDet
  have hConn : G.graph.Connected := ((G.isIndecomposable_iff_no_imperviousEdge).mp hInd).1
  have hTree := isTree_of_connected_stronglyDeterministic hG hConn hDet
  rcases ((G.isChestnut_iff).mp hCh).2 with ⟨v₀, c, hc, _⟩
  exact hTree.isAcyclic c hc

/-- **Theorem 5** (`main.tex:734-741`): an indecomposable soliton graph `G` is strongly
deterministic if and only if its underlying simple graph `(N, E)` is a tree. -/
public theorem stronglyDeterministic_iff_isTree {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (hInd : G.IsIndecomposable) :
    G.IsStronglyDeterministic ↔ G.graph.IsTree :=
  ⟨isTree_of_connected_stronglyDeterministic hG
    ((G.isIndecomposable_iff_no_imperviousEdge).mp hInd).1,
   stronglyDeterministic_of_isTree hG⟩

/-! ### Proposition 3: A Chestnut Soliton Graph That Is Not Perfectly Deterministic -/

/-- Edge weight function for the 6-vertex chestnut soliton graph witnessing Proposition 3:
exterior vertices `0` (attached to `2`, weight `1`) and `1` (attached to `4`, weight `1`), and
4-cycle `2 = 3 - 4 = 5 - 2`. -/
public def chestnutWeight (u v : Fin 6) : ℕ :=
  match u.val, v.val with
  | 0, 2 | 2, 0 => 1
  | 1, 4 | 4, 1 => 1
  | 2, 3 | 3, 2 => 2
  | 3, 4 | 4, 3 => 1
  | 4, 5 | 5, 4 => 2
  | 2, 5 | 5, 2 => 1
  | _, _ => 0

/-- The 6-vertex chestnut soliton graph witnessing Proposition 3. -/
public def notPerfDetChestnut : WeightedGraph (Fin 6) where
  graph := {
    Adj := fun u v ↦ 0 < chestnutWeight u v
    symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [chestnutWeight]⟩
    loopless := ⟨fun u h ↦ by fin_cases u <;> simp [chestnutWeight] at h⟩
  }
  weight := chestnutWeight
  weight_symm u v := by fin_cases u <;> fin_cases v <;> rfl
  weight_pos_iff _ _ := Iff.rfl

private local instance instDecidableRelChestnutAdj :
    DecidableRel notPerfDetChestnut.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (0 < chestnutWeight u v))

private theorem chestnut_connected : notPerfDetChestnut.graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h02 : notPerfDetChestnut.graph.Adj 0 2 := by decide
  have h23 : notPerfDetChestnut.graph.Adj 2 3 := by decide
  have h34 : notPerfDetChestnut.graph.Adj 3 4 := by decide
  have h45 : notPerfDetChestnut.graph.Adj 4 5 := by decide
  have h14 : notPerfDetChestnut.graph.Adj 1 4 := by decide
  have hreach0 : ∀ x : Fin 6, notPerfDetChestnut.graph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl _
    · exact ((h02.reachable.trans h23.reachable).trans h34.reachable).trans h14.symm.reachable
    · exact h02.reachable
    · exact h02.reachable.trans h23.reachable
    · exact (h02.reachable.trans h23.reachable).trans h34.reachable
    · exact ((h02.reachable.trans h23.reachable).trans h34.reachable).trans h45.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

private theorem chestnut_nodeDegree (n : Fin 6) :
    notPerfDetChestnut.nodeDegree n =
      match n.val with
      | 0 | 1 => 1
      | 2 | 4 => 3
      | _ => 2 := by
  rw [notPerfDetChestnut.nodeDegree_eq_card_filter]
  fin_cases n <;> decide

private theorem chestnut_isExterior_iff (n : Fin 6) :
    notPerfDetChestnut.IsExterior n ↔ n = 0 ∨ n = 1 := by
  rw [WeightedGraph.isExterior_iff, chestnut_nodeDegree]
  fin_cases n <;> simp

private theorem chestnut_isInterior_iff (n : Fin 6) :
    notPerfDetChestnut.IsInterior n ↔ n ≠ 0 ∧ n ≠ 1 := by
  rw [WeightedGraph.isInterior_iff, chestnut_nodeDegree]
  fin_cases n <;> simp

/-- `notPerfDetChestnut` is a soliton graph. -/
public theorem notPerfDetChestnut_isSolitonGraph : notPerfDetChestnut.IsSolitonGraph := by
  have hwt : ∀ n : Fin 6, notPerfDetChestnut.nodeWeight n = ∑ v : Fin 6, chestnutWeight n v :=
    fun n ↦ notPerfDetChestnut.nodeWeight_eq_sum n
  have hwt_val : ∀ n : Fin 6, (∑ v : Fin 6, chestnutWeight n v) =
      match n.val with
      | 0 | 1 => 1
      | 2 | 4 => 4
      | _ => 3 := by decide
  refine {
    finite_nodes := inferInstance
    nonempty_nodes := ⟨0⟩
    degree_bounds := fun n ↦ by
      rw [chestnut_nodeDegree]; fin_cases n <;> decide
    exterior_weight := fun n hex ↦ by
      rw [chestnut_isExterior_iff] at hex
      rw [hwt, hwt_val]
      rcases hex with rfl | rfl <;> decide
    interior_weight := fun n hint ↦ by
      rw [chestnut_isInterior_iff] at hint
      rw [hwt, hwt_val, chestnut_nodeDegree]
      fin_cases n <;> simp_all
    component_has_exterior := fun c ↦ by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        refine ⟨0, ?_, (chestnut_isExterior_iff 0).mpr (Or.inl rfl)⟩
        rw [SimpleGraph.ConnectedComponent.eq]
        exact chestnut_connected 0 u
  }

/-- The 3-soliton burst `(0, 0) ‖_2 (1, 0) ‖_1 (1, 0) ⊥` on `notPerfDetChestnut`. -/
public abbrev chestnutBurst : Burst (Fin 6 × Fin 6) :=
  ⟨(0, 0), [(2, (1, 0)), (1, (1, 0))]⟩

private def chestnutSym : Fin 3 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (1, 0)

private theorem chestnutBurst_symbol (i : Fin 3) :
    chestnutBurst.symbol i = chestnutSym i := by
  fin_cases i
  · exact Burst.symbol_zero chestnutBurst
  · exact Burst.symbol_succ chestnutBurst 0 (by decide)
  · exact Burst.symbol_succ chestnutBurst 1 (by decide)

private theorem chestnutBurst_arrivalTime (i : Fin 3) :
    chestnutBurst.arrivalTime i =
      match i.val with
      | 0 => 0
      | 1 => 2
      | _ => 3 := by
  fin_cases i
  · exact Burst.arrivalTime_zero chestnutBurst
  · rw [Burst.arrivalTime_succ chestnutBurst 0 (by decide), Burst.arrivalTime_zero,
      Burst.delay_eq]; rfl
  · rw [Burst.arrivalTime_succ chestnutBurst 1 (by decide),
      Burst.arrivalTime_succ chestnutBurst 0 (by decide), Burst.arrivalTime_zero,
      Burst.delay_eq, Burst.delay_eq]; rfl

private theorem chestnutBurst_isBurstFor : IsBurstFor notPerfDetChestnut chestnutBurst := by
  rw [isBurstFor_iff]
  intro i
  rw [chestnutBurst_symbol]
  fin_cases i <;> simp [chestnutSym, chestnut_isExterior_iff]

private def mkPos3 (p0 p1 p2 : SolitonPos (Fin 6)) : PositionMap (Fin 6) 3
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2

private def solPosEq : SolitonPos (Fin 6) → SolitonPos (Fin 6) → Bool
  | .node a, .node b => a == b
  | .wait s, .wait t => s == t
  | _, _ => false

private theorem solPosEq_eq_true_iff (a b : SolitonPos (Fin 6)) :
    solPosEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [solPosEq]

/-- First perfect total legal position-map sequence for `notPerfDetChestnut` and
`chestnutBurst`. -/
private def chestnutPosA : Fin 12 → PositionMap (Fin 6) 3
  | ⟨0, _⟩ => mkPos3 (.node 0) (.wait 2) (.wait 3)
  | ⟨1, _⟩ => mkPos3 (.node 2) (.wait 1) (.wait 2)
  | ⟨2, _⟩ => mkPos3 (.node 3) (.node 1) (.wait 1)
  | ⟨3, _⟩ => mkPos3 (.node 4) (.node 4) (.node 1)
  | ⟨4, _⟩ => mkPos3 (.node 5) (.node 3) (.node 4)
  | ⟨5, _⟩ => mkPos3 (.node 2) (.node 2) (.node 5)
  | ⟨6, _⟩ => mkPos3 (.node 3) (.node 0) (.node 2)
  | ⟨7, _⟩ => mkPos3 (.node 4) (.wait 0) (.node 0)
  | ⟨8, _⟩ => mkPos3 (.node 5) (.wait 0) (.wait 0)
  | ⟨9, _⟩ => mkPos3 (.node 2) (.wait 0) (.wait 0)
  | ⟨10, _⟩ => mkPos3 (.node 0) (.wait 0) (.wait 0)
  | ⟨11, _⟩ => mkPos3 (.wait 0) (.wait 0) (.wait 0)

/-- Second perfect total legal position-map sequence for `notPerfDetChestnut` and
`chestnutBurst` (branches at step 5: soliton 2 moves `4 → 3` instead of `4 → 5`). -/
private def chestnutPosB : Fin 12 → PositionMap (Fin 6) 3
  | ⟨0, _⟩ => mkPos3 (.node 0) (.wait 2) (.wait 3)
  | ⟨1, _⟩ => mkPos3 (.node 2) (.wait 1) (.wait 2)
  | ⟨2, _⟩ => mkPos3 (.node 3) (.node 1) (.wait 1)
  | ⟨3, _⟩ => mkPos3 (.node 4) (.node 4) (.node 1)
  | ⟨4, _⟩ => mkPos3 (.node 5) (.node 3) (.node 4)
  | ⟨5, _⟩ => mkPos3 (.node 2) (.node 2) (.node 3)
  | ⟨6, _⟩ => mkPos3 (.node 0) (.node 5) (.node 2)
  | ⟨7, _⟩ => mkPos3 (.wait 0) (.node 4) (.node 0)
  | ⟨8, _⟩ => mkPos3 (.wait 0) (.node 3) (.wait 0)
  | ⟨9, _⟩ => mkPos3 (.wait 0) (.node 2) (.wait 0)
  | ⟨10, _⟩ => mkPos3 (.wait 0) (.node 0) (.wait 0)
  | ⟨11, _⟩ => mkPos3 (.wait 0) (.wait 0) (.wait 0)

private def chestnutTraversed (π π' : PositionMap (Fin 6) 3) (u v : Fin 6) : Bool :=
  (List.finRange 3).any fun i ↦
    (solPosEq (π i) (.node u) && solPosEq (π' i) (.node v)) ||
    (solPosEq (π i) (.node v) && solPosEq (π' i) (.node u))

private theorem chestnutTraversed_eq_true_iff (π π' : PositionMap (Fin 6) 3) (u v : Fin 6) :
    chestnutTraversed π π' u v = true ↔
      ∃ i : Fin 3, (π i = .node u ∧ π' i = .node v) ∨ (π i = .node v ∧ π' i = .node u) := by
  simp [chestnutTraversed, List.mem_finRange, solPosEq_eq_true_iff]

private theorem chestnutTraversed_symm (π π' : PositionMap (Fin 6) 3) (u v : Fin 6) :
    chestnutTraversed π π' u v = chestnutTraversed π π' v u := by
  apply Bool.eq_iff_iff.mpr
  rw [chestnutTraversed_eq_true_iff, chestnutTraversed_eq_true_iff]
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨i, Or.inr h⟩
    · exact ⟨i, Or.inl h⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨i, Or.inr h⟩
    · exact ⟨i, Or.inl h⟩

private def chestnutStepW (w : Fin 6 → Fin 6 → ℕ) (π π' : PositionMap (Fin 6) 3)
    (u v : Fin 6) : ℕ :=
  if chestnutTraversed π π' u v && decide (0 < chestnutWeight u v) then 3 - w u v else w u v

private def chestnutTrailW (pos : Fin 12 → PositionMap (Fin 6) 3) : ℕ → Fin 6 → Fin 6 → ℕ
  | 0 => chestnutWeight
  | j + 1 =>
    if h : j + 1 < 12 then
      chestnutStepW (chestnutTrailW pos j) (pos ⟨j, by omega⟩) (pos ⟨j + 1, h⟩)
    else chestnutTrailW pos j

private theorem chestnutTrailW_symm (pos : Fin 12 → PositionMap (Fin 6) 3) (t : ℕ) (u v : Fin 6) :
    chestnutTrailW pos t u v = chestnutTrailW pos t v u := by
  have hsym : chestnutWeight u v = chestnutWeight v u := notPerfDetChestnut.weight_symm u v
  induction t with
  | zero => exact hsym
  | succ t ih =>
    unfold chestnutTrailW
    split_ifs with h
    · unfold chestnutStepW
      rw [chestnutTraversed_symm, hsym, ih]
    · exact ih

private theorem chestnutTrailW_bin (pos : Fin 12 → PositionMap (Fin 6) 3) (t : ℕ) (u v : Fin 6)
    (hpos : 0 < chestnutWeight u v) :
    chestnutTrailW pos t u v = 1 ∨ chestnutTrailW pos t u v = 2 := by
  induction t with
  | zero =>
    fin_cases u <;> fin_cases v <;> simp [chestnutTrailW, chestnutWeight] at hpos ⊢
  | succ t ih =>
    unfold chestnutTrailW
    split_ifs with h
    · unfold chestnutStepW
      split_ifs
      · rcases ih with h1 | h2 <;> omega
      · exact ih
    · exact ih

private theorem chestnutTrailW_zero (pos : Fin 12 → PositionMap (Fin 6) 3) (t : ℕ) (u v : Fin 6)
    (hz : chestnutWeight u v = 0) :
    chestnutTrailW pos t u v = 0 := by
  induction t with
  | zero => exact hz
  | succ t ih =>
    unfold chestnutTrailW
    split_ifs with h
    · unfold chestnutStepW
      have : decide (0 < chestnutWeight u v) = false := by simp [hz]
      simp [this, ih]
    · exact ih

private theorem chestnutTrailW_pos_iff (pos : Fin 12 → PositionMap (Fin 6) 3) (t : ℕ)
    (u v : Fin 6) :
    0 < chestnutTrailW pos t u v ↔ 0 < chestnutWeight u v := by
  by_cases h : 0 < chestnutWeight u v
  · rcases chestnutTrailW_bin pos t u v h with h1 | h2 <;> omega
  · have hz : chestnutWeight u v = 0 := by omega
    rw [chestnutTrailW_zero pos t u v hz]
    omega

private def chestnutGraphAt (pos : Fin 12 → PositionMap (Fin 6) 3) (t : Fin 12) :
    WeightedGraph (Fin 6) where
  graph := notPerfDetChestnut.graph
  weight := chestnutTrailW pos t.val
  weight_symm := chestnutTrailW_symm pos t.val
  weight_pos_iff := chestnutTrailW_pos_iff pos t.val

private def chestnutConfigAt (pos : Fin 12 → PositionMap (Fin 6) 3) (t : Fin 12) :
    Configuration (Fin 6) chestnutBurst.length :=
  ⟨chestnutGraphAt pos t, pos t⟩

private def chestnutTrail (pos : Fin 12 → PositionMap (Fin 6) 3) :
    List (Configuration (Fin 6) chestnutBurst.length) :=
  (List.finRange 12).map (chestnutConfigAt pos)

private theorem chestnutTrail_length (pos : Fin 12 → PositionMap (Fin 6) 3) :
    (chestnutTrail pos).length = 12 := by
  simp [chestnutTrail]

private theorem chestnutTrail_getElem (pos : Fin 12 → PositionMap (Fin 6) 3)
    (j : ℕ) (hj : j < (chestnutTrail pos).length) :
    (chestnutTrail pos)[j]'hj = chestnutConfigAt pos ⟨j, by simpa [chestnutTrail] using hj⟩ := by
  simp [chestnutTrail]

private theorem chestnutTrail_weightUpdate (pos : Fin 12 → PositionMap (Fin 6) 3)
    (j : ℕ) (hj : j + 1 < 12) :
    IsWeightUpdate (chestnutGraphAt pos ⟨j, by omega⟩) (chestnutGraphAt pos ⟨j + 1, hj⟩)
      (pos ⟨j, by omega⟩) (pos ⟨j + 1, hj⟩) := by
  rw [isWeightUpdate_iff]
  refine ⟨rfl, fun u v ↦ ?_⟩
  change (((∃ i : Fin 3, _) ∧ 0 < chestnutWeight u v) →
      chestnutTrailW pos (j + 1) u v = 3 - chestnutTrailW pos j u v) ∧
    (¬ ((∃ i : Fin 3, _) ∧ 0 < chestnutWeight u v) →
      chestnutTrailW pos (j + 1) u v = chestnutTrailW pos j u v)
  simp only [chestnutTrailW, hj, ↓reduceDIte, chestnutStepW]
  have hiff : (chestnutTraversed (pos ⟨j, by omega⟩) (pos ⟨j + 1, hj⟩) u v &&
        decide (0 < chestnutWeight u v)) = true ↔
      (∃ i : Fin 3,
        (pos ⟨j, by omega⟩ i = .node u ∧ pos ⟨j + 1, hj⟩ i = .node v) ∨
        (pos ⟨j, by omega⟩ i = .node v ∧ pos ⟨j + 1, hj⟩ i = .node u)) ∧
      0 < chestnutWeight u v := by
    simp [chestnutTraversed_eq_true_iff]
  constructor
  · intro h; simp [hiff.mpr h]
  · intro h
    have hf : (chestnutTraversed (pos ⟨j, by omega⟩) (pos ⟨j + 1, hj⟩) u v &&
        decide (0 < chestnutWeight u v)) = false := by
      cases hb : chestnutTraversed (pos ⟨j, by omega⟩) (pos ⟨j + 1, hj⟩) u v &&
          decide (0 < chestnutWeight u v)
      · rfl
      · exact absurd (hiff.mp hb) h
    simp [hf]

/-- Pure Boolean checkers for all finite trail properties on `notPerfDetChestnut`. -/
private def checkPotSol (p p' : SolitonPos (Fin 6)) (sym : Fin 6 × Fin 6) : Bool :=
  match p with
  | .wait 0 => solPosEq p' (.wait 0)
  | .wait 1 => solPosEq p' (.node sym.1)
  | .wait (t + 2) => solPosEq p' (.wait (t + 1))
  | .node v =>
    match p' with
    | .node u => decide (0 < chestnutWeight v u)
    | .wait 0 => v == sym.2
    | .wait (_ + 1) => false

private def isNodePos : SolitonPos (Fin 6) → Bool
  | .node _ => true
  | .wait _ => false

private def checkStepGe2 (pos : Fin 12 → PositionMap (Fin 6) 3) (j : Fin 10) : Bool :=
  let p2 := pos ⟨j.val, by omega⟩
  let p1 := pos ⟨j.val + 1, by omega⟩
  let p0 := pos ⟨j.val + 2, by omega⟩
  (List.finRange 3).any (fun i ↦ !solPosEq (p1 i) (.wait 0)) &&
  (List.finRange 3).all (fun i ↦
    let cEntry :=
      match p2 i, p1 i with
      | .wait 1, .node v => if v == 0 || v == 1 then isNodePos (p0 i) else true
      | _, _ => true
    let cExit :=
      match p2 i, p1 i with
      | .node _, .node v =>
        if (v == 0 || v == 1) && v == (chestnutSym i).2 then solPosEq (p0 i) (.wait 0) else true
      | _, _ => true
    let cAlt :=
      match p2 i, p1 i, p0 i with
      | .node u, .node v, .node w =>
        if v != 0 && v != 1 then
          chestnutTrailW pos j.val u v != chestnutTrailW pos (j.val + 1) v w
        else true
      | _, _, _ => true
    let cNoBack :=
      solPosEq (p0 i) (.wait 0) || (!solPosEq (p0 i) (p1 i) && !solPosEq (p0 i) (p2 i))
    cEntry && cExit && cAlt && cNoBack)

private def checkLegalStep (π π' : PositionMap (Fin 6) 3) : Bool :=
  (List.finRange 3).all fun i ↦
    (List.finRange 3).all fun i' ↦
      let c1 :=
        match π i, π i' with
        | .node v, .node v' => if i != i' && v == v' then !solPosEq (π' i) (π' i') else true
        | _, _ => true
      let c2 :=
        match π i, π i' with
        | .node u, .node v =>
          if decide (0 < chestnutWeight u v) then
            !solPosEq (π' i) (.node v) || !solPosEq (π' i') (.node u)
          else true
        | _, _ => true
      c1 && c2

private def checkChestnutTrail (pos : Fin 12 → PositionMap (Fin 6) 3) : Bool :=
  (List.finRange 3).all (fun i ↦
    solPosEq (pos 0 i) (mkPos3 (.node 0) (.wait 2) (.wait 3) i)) &&
  (List.finRange 3).all (fun i ↦ solPosEq (pos 11 i) (.wait 0)) &&
  (List.finRange 11).all (fun j ↦
    (List.finRange 3).all fun i ↦ checkPotSol (pos j.castSucc i) (pos j.succ i) (chestnutSym i)) &&
  (List.finRange 3).all (fun i ↦ !isNodePos (pos 0 i) || isNodePos (pos 1 i)) &&
  (List.finRange 10).all (checkStepGe2 pos) &&
  (List.finRange 11).all (fun j ↦ checkLegalStep (pos j.castSucc) (pos j.succ)) &&
  (List.finRange 12).all (fun a ↦
    (List.finRange 12).all fun b ↦
      !(a < b) || (List.finRange 3).any fun i ↦ !solPosEq (pos a i) (pos b i))

/-- Soundness of the finite Boolean checker `checkChestnutTrail`. -/
private theorem chestnutTrail_of_check (pos : Fin 12 → PositionMap (Fin 6) 3)
    (hchk : checkChestnutTrail pos = true) :
    IsTotalLegalConfigTrail notPerfDetChestnut chestnutBurst (chestnutTrail pos) ∧
    IsPerfectTrail notPerfDetChestnut chestnutBurst (chestnutTrail pos) := by
  unfold checkChestnutTrail at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hinitB, hfinB⟩, hpotB⟩, hstayB⟩, hge2B⟩, hlegB⟩, hdistB⟩
  have hpot_step : ∀ j (hj : j + 1 < 12),
      IsPotentialSuccessor notPerfDetChestnut chestnutBurst
        (pos ⟨j, by omega⟩) (pos ⟨j + 1, hj⟩) := by
    intro j hj
    rw [isPotentialSuccessor_iff]
    intro i
    have hb := hpotB ⟨j, by omega⟩ i
    rw [chestnutBurst_symbol i]
    cases hp : pos ⟨j, by omega⟩ i with
    | wait t =>
      cases t with
      | zero =>
        simp only [checkPotSol, hp, Fin.castSucc_mk, Fin.succ_mk, solPosEq_eq_true_iff] at hb
        exact hb
      | succ t =>
        cases t with
        | zero =>
          simp only [checkPotSol, hp, Fin.castSucc_mk, Fin.succ_mk, solPosEq_eq_true_iff] at hb
          exact hb
        | succ t =>
          simp only [checkPotSol, hp, Fin.castSucc_mk, Fin.succ_mk, solPosEq_eq_true_iff] at hb
          exact hb
    | node v =>
      cases hp' : pos ⟨j + 1, hj⟩ i with
      | node u =>
        simp only [checkPotSol, hp, hp', Fin.castSucc_mk, Fin.succ_mk, decide_eq_true_eq] at hb
        exact Or.inl ⟨u, hb, rfl⟩
      | wait t =>
        cases t with
        | zero =>
          simp only [checkPotSol, hp, hp', Fin.castSucc_mk, Fin.succ_mk, beq_iff_eq] at hb
          exact Or.inr ⟨hb, rfl⟩
        | succ t =>
          simp [checkPotSol, hp, hp', Fin.castSucc_mk, Fin.succ_mk] at hb
  have htrail : IsConfigTrail notPerfDetChestnut chestnutBurst (chestnutTrail pos) := {
    nonempty := by rw [chestnutTrail_length]; omega
    all_config := fun c hc ↦ by
      rw [chestnutTrail, List.mem_map] at hc
      rcases hc with ⟨t, _, rfl⟩
      rw [isConfigurationFor_iff]
      exact ⟨rfl, (WeightedGraph.isBinaryWeighted_iff _).mpr fun u v hadj ↦
        chestnutTrailW_bin pos t.val u v hadj⟩
    init := by
      rw [chestnutTrail_getElem]
      apply Configuration.ext
      · apply WeightedGraph.ext rfl; rfl
      · funext i
        change pos 0 i = initialPosMap chestnutBurst i
        have hi := (solPosEq_eq_true_iff _ _).mp (hinitB i)
        rw [hi, initialPosMap_eq, chestnutBurst_arrivalTime, chestnutBurst_symbol]
        fin_cases i <;> rfl
    step_one := fun h1 ↦ by
      simp only [chestnutTrail_getElem, chestnutConfigAt]
      refine ⟨hpot_step 0 (by omega), fun i v hv ↦ ?_, chestnutTrail_weightUpdate pos 0 (by omega)⟩
      have hs := hstayB i
      change pos 0 i = .node v at hv
      rw [hv] at hs
      cases hp1 : pos 1 i with
      | node u => exact ⟨u, hp1⟩
      | wait t => simp [isNodePos, hp1] at hs
    step_ge_two := fun j hj hj2 ↦ by
      have hj12 : j < 12 := by simpa [chestnutTrail_length] using hj
      have hb := hge2B ⟨j - 2, by omega⟩
      unfold checkStepGe2 at hb
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange,
        true_and, forall_true_left, Bool.not_eq_true',
        show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega] at hb
      rcases hb with ⟨⟨i₀, hi₀⟩, hall⟩
      dsimp only
      simp only [chestnutTrail_getElem, chestnutConfigAt]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hfin'
        have h0 : pos ⟨j - 1, by omega⟩ i₀ = .wait 0 := (isFinalPosMap_iff _).mp hfin' i₀
        have : solPosEq (pos ⟨j - 1, by omega⟩ i₀) (.wait 0) = true :=
          (solPosEq_eq_true_iff _ _).mpr h0
        rw [this] at hi₀; exact Bool.noConfusion hi₀
      · have h := hpot_step (j - 1) (by omega)
        simpa only [show j - 1 + 1 = j by omega] using h
      · intro i v hv hex hw1
        have hc := (hall i).1.1.1
        rw [hw1, hv] at hc
        have hv01 : (v == 0 || v == 1) = true := by
          rcases (chestnut_isExterior_iff v).mp hex with rfl | rfl <;> rfl
        simp only [hv01, ↓reduceIte] at hc
        cases hp0 : pos ⟨j, hj12⟩ i with
        | node u => exact ⟨u, rfl⟩
        | wait t => simp [isNodePos, hp0] at hc
      · intro i v hv hex hsym ⟨w, hw⟩
        have hc := (hall i).1.1.2
        rw [hw, hv] at hc
        dsimp only at hc
        rw [chestnutBurst_symbol i] at hsym
        have hv01 : (v == 0 || v == 1) = true := by
          rcases (chestnut_isExterior_iff v).mp hex with rfl | rfl <;> rfl
        have hsymB : (v == (chestnutSym i).2) = true := beq_iff_eq.mpr hsym
        simp only [hv01, hsymB, and_self, ↓reduceIte, solPosEq_eq_true_iff] at hc
        exact hc
      · intro i u v w hu hv hint hw
        have hc := (hall i).1.2
        rw [hu, hv, hw] at hc
        dsimp only at hc
        have hint' := (chestnut_isInterior_iff v).mp hint
        have h0 : (v != 0) = true := bne_iff_ne.mpr hint'.1
        have h1 : (v != 1) = true := bne_iff_ne.mpr hint'.2
        simp only [h0, h1, and_self, ↓reduceIte, bne_iff_ne] at hc
        exact hc
      · intro i hne
        have hc := (hall i).2
        have hwf : solPosEq (pos ⟨j, hj12⟩ i) (.wait 0) = false := by
          cases hb0 : solPosEq (pos ⟨j, hj12⟩ i) (.wait 0)
          · rfl
          · exact absurd ((solPosEq_eq_true_iff _ _).mp hb0) hne
        simp only [hwf, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hc
        refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
        · have ht := (solPosEq_eq_true_iff _ _).mpr heq
          rw [ht] at hc; exact Bool.noConfusion hc.1
        · have ht := (solPosEq_eq_true_iff _ _).mpr heq
          rw [ht] at hc; exact Bool.noConfusion hc.2
      · have h := chestnutTrail_weightUpdate pos (j - 1) (by omega)
        simpa only [show j - 1 + 1 = j by omega] using h
  }
  have hlegal : IsLegalTrail notPerfDetChestnut (chestnutTrail pos) := by
    rw [isLegalTrail_iff]
    intro j hj hj1
    have hj12 : j < 12 := by simpa [chestnutTrail_length] using hj
    have hb := hlegB ⟨j - 1, by omega⟩
    unfold checkLegalStep at hb
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Bool.and_eq_true,
      Fin.castSucc_mk, Fin.succ_mk, show j - 1 + 1 = j by omega] at hb
    simp only [chestnutTrail_getElem, chestnutConfigAt]
    refine ⟨fun i i' v hne h1 h2 heq ↦ ?_, fun i i' u v h1 h2 hadj ↦ ?_⟩
    · have hc := (hb i i').1
      rw [h1, h2] at hc
      have hneB : (i != i') = true := bne_iff_ne.mpr hne
      simp only [hneB, beq_self_eq_true, and_self, ↓reduceIte, Bool.not_eq_true'] at hc
      have ht := (solPosEq_eq_true_iff _ _).mpr heq
      rw [ht] at hc; exact Bool.noConfusion hc
    · have hc := (hb i i').2
      rw [h1, h2] at hc
      have hadj' : decide (0 < chestnutWeight u v) = true := decide_eq_true hadj
      simp only [hadj', ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hc
      rcases hc with hL | hR
      · left; intro heq; have ht := (solPosEq_eq_true_iff _ _).mpr heq
        rw [ht] at hL; exact Bool.noConfusion hL
      · right; intro heq; have ht := (solPosEq_eq_true_iff _ _).mpr heq
        rw [ht] at hR; exact Bool.noConfusion hR
  have htot : IsTotalTrail (chestnutTrail pos) := by
    rw [isTotalTrail_iff]
    refine ⟨by intro hnil; have := chestnutTrail_length pos; rw [hnil] at this; simp at this, ?_⟩
    rw [List.getLast_eq_getElem]
    simp only [chestnutTrail_length, chestnutTrail_getElem, chestnutConfigAt]
    exact (isFinalPosMap_iff _).mpr fun i ↦ (solPosEq_eq_true_iff _ _).mp (hfinB i)
  have hperf : IsPerfectTrail notPerfDetChestnut chestnutBurst (chestnutTrail pos) := by
    apply isPerfectTrail_of_pairwise_pos_ne
    intro a b ha hb hab heq
    have ha12 : a < 12 := by simpa [chestnutTrail_length] using ha
    have hb12 : b < 12 := by simpa [chestnutTrail_length] using hb
    simp only [chestnutTrail_getElem, chestnutConfigAt] at heq
    have hd := hdistB ⟨a, ha12⟩ ⟨b, hb12⟩
    have hlt : decide ((⟨a, ha12⟩ : Fin 12) < ⟨b, hb12⟩) = true := decide_eq_true hab
    simp only [hlt, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
      Bool.not_eq_true'] at hd
    rcases hd with ⟨i, hi⟩
    have hpi : pos ⟨a, ha12⟩ i = pos ⟨b, hb12⟩ i := congrFun heq i
    have ht := (solPosEq_eq_true_iff _ _).mpr hpi
    rw [ht] at hi; exact Bool.noConfusion hi
  exact ⟨(isTotalLegalConfigTrail_iff _ _ _).mpr ⟨htrail, hlegal, htot⟩, hperf⟩

private theorem chestnutTrailA_spec :
    IsTotalLegalConfigTrail notPerfDetChestnut chestnutBurst (chestnutTrail chestnutPosA) ∧
    IsPerfectTrail notPerfDetChestnut chestnutBurst (chestnutTrail chestnutPosA) :=
  chestnutTrail_of_check chestnutPosA (by decide)

private theorem chestnutTrailB_spec :
    IsTotalLegalConfigTrail notPerfDetChestnut chestnutBurst (chestnutTrail chestnutPosB) ∧
    IsPerfectTrail notPerfDetChestnut chestnutBurst (chestnutTrail chestnutPosB) :=
  chestnutTrail_of_check chestnutPosB (by decide)

private theorem chestnut_adj_cases : ∀ u v : Fin 6, notPerfDetChestnut.graph.Adj u v →
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
    (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by
  decide

private theorem chestnut_interior_adj_edges : ∀ a b : Fin 6,
    notPerfDetChestnut.graph.Adj a b → a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
    s(a, b) ∈ ([s((2 : Fin 6), 3), s(3, 4), s(4, 5), s(5, 2)] : List (Sym2 (Fin 6))) := by
  decide

private theorem chestnut_bipartite : ∀ a b : Fin 6,
    notPerfDetChestnut.graph.Adj a b → a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
    a.val % 2 ≠ b.val % 2 := by
  decide

private theorem walk_support_getElem' {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (k : ℕ) (hk : k < p.support.length) :
    p.support[k]'hk = p.getVert k := by
  induction p generalizing k with
  | nil =>
    have : k = 0 := by simp at hk; omega
    subst this; rfl
  | cons hadj p ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (by simpa using hk)

/-- `notPerfDetChestnut` is indecomposable: it is connected and Trail A uses all 6 edges. -/
public theorem notPerfDetChestnut_isIndecomposable : notPerfDetChestnut.IsIndecomposable := by
  rw [WeightedGraph.isIndecomposable_iff_no_imperviousEdge]
  refine ⟨chestnut_connected, fun u v himp ↦ ?_⟩
  rcases (WeightedGraph.isImperviousEdge_iff _ _ _).mp himp with ⟨hadj, hno⟩
  have hused : IsUsedEdgeInTrail (chestnutTrail chestnutPosA) u v := by
    rw [isUsedEdgeInTrail_iff]
    rcases chestnut_adj_cases u v hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 1, by rw [chestnutTrail_length]; omega, le_rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 1, by rw [chestnutTrail_length]; omega, le_rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2, by rw [chestnutTrail_length]; omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2, by rw [chestnutTrail_length]; omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, 3, by rw [chestnutTrail_length]; omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 3, by rw [chestnutTrail_length]; omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, 4, by rw [chestnutTrail_length]; omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 4, by rw [chestnutTrail_length]; omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, 5, by rw [chestnutTrail_length]; omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 5, by rw [chestnutTrail_length]; omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, 3, by rw [chestnutTrail_length]; omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, 3, by rw [chestnutTrail_length]; omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
  have hB : IsBurstSetFor notPerfDetChestnut {chestnutBurst} :=
    (isBurstSetFor_iff _ _).mpr fun b hb ↦ by
      rw [Set.mem_singleton_iff] at hb; subst hb; exact chestnutBurst_isBurstFor
  exact hno {chestnutBurst} hB notPerfDetChestnut (self_mem_states _ _) chestnutBurst
    (Set.mem_singleton _) (chestnutTrail chestnutPosA) chestnutTrailA_spec.1 hused

/-- `notPerfDetChestnut` is a chestnut soliton graph (serves as a non-degenerate witness for
Proposition 2 as well as Proposition 3). -/
public theorem notPerfDetChestnut_isChestnut : notPerfDetChestnut.IsChestnut := by
  rw [WeightedGraph.isChestnut_iff]
  refine ⟨notPerfDetChestnut_isIndecomposable, ?_⟩
  have h23 : notPerfDetChestnut.graph.Adj 2 3 := by decide
  have h34 : notPerfDetChestnut.graph.Adj 3 4 := by decide
  have h45 : notPerfDetChestnut.graph.Adj 4 5 := by decide
  have h52 : notPerfDetChestnut.graph.Adj 5 2 := by decide
  let c : notPerfDetChestnut.graph.Walk 2 2 :=
    .cons h23 (.cons h34 (.cons h45 (.cons h52 .nil)))
  have hc_edges : c.edges = [s(2, 3), s(3, 4), s(4, 5), s(5, 2)] := rfl
  have hc_supp : c.support = [2, 3, 4, 5, 2] := rfl
  have hc_cyc : c.IsCycle :=
    ⟨⟨⟨by rw [hc_edges]; decide⟩,
      fun h ↦ by have hl := congrArg SimpleGraph.Walk.length h; simp [c] at hl⟩,
      by rw [hc_supp]; decide⟩
  refine ⟨2, c, hc_cyc, ⟨2, rfl⟩, ?_, ?_, ?_⟩
  · -- Uniqueness of the cycle: every cycle uses only interior vertices `{2, 3, 4, 5}`, and since
    -- `{2, 3, 4, 5}` is bipartite (no triangles), every cycle has length 4 and uses all 4 edges.
    intro u c' hc'
    have hL3 : 3 ≤ c'.length := hc'.three_le_length
    have htl_len : c'.support.tail.length = c'.length := by
      rw [List.length_tail, c'.length_support]; omega
    have htl_get : ∀ k (hk : k < c'.length),
        c'.support.tail[k]'(htl_len.symm ▸ hk) = c'.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, walk_support_getElem']
    have hgv_inj : ∀ i j, 1 ≤ i → i ≤ c'.length → 1 ≤ j → j ≤ c'.length →
        c'.getVert i = c'.getVert j → i = j := by
      intro i j hi1 hi2 hj1 hj2 heq
      have h1 : c'.support.tail[i - 1]'(by rw [htl_len]; omega) =
          c'.support.tail[j - 1]'(by rw [htl_len]; omega) := by
        rw [htl_get (i - 1) (by omega), htl_get (j - 1) (by omega),
          show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]
        exact heq
      have := (List.Nodup.getElem_inj_iff hc'.support_nodup).mp h1
      omega
    have hgv_int : ∀ k, k ≤ c'.length → c'.getVert k ≠ 0 ∧ c'.getVert k ≠ 1 := by
      intro k hk
      have htwo_adj : ∃ a b, a ≠ b ∧ notPerfDetChestnut.graph.Adj (c'.getVert k) a ∧
          notPerfDetChestnut.graph.Adj (c'.getVert k) b := by
        by_cases hk0 : k = 0 ∨ k = c'.length
        · have hv_eq : c'.getVert k = u := by
            rcases hk0 with rfl | rfl
            · exact c'.getVert_zero
            · exact c'.getVert_length
          refine ⟨c'.getVert 1, c'.getVert (c'.length - 1), ?_, ?_, ?_⟩
          · intro heq; have := hgv_inj 1 (c'.length - 1) le_rfl (by omega) (by omega) (by omega) heq
            omega
          · rw [hv_eq]
            have h := c'.adj_getVert_succ (by omega : 0 < c'.length)
            simpa only [SimpleGraph.Walk.getVert_zero] using h
          · rw [hv_eq]
            have h := (c'.adj_getVert_succ (by omega : c'.length - 1 < c'.length)).symm
            simpa only [show c'.length - 1 + 1 = c'.length by omega, c'.getVert_length] using h
        · refine ⟨c'.getVert (k - 1), c'.getVert (k + 1), ?_, ?_, ?_⟩
          · intro heq
            by_cases hk1 : k = 1
            · subst hk1
              have h0 : c'.getVert 0 = c'.getVert c'.length :=
                c'.getVert_zero.trans c'.getVert_length.symm
              rw [h0] at heq
              have := hgv_inj c'.length 2 (by omega) le_rfl (by omega) (by omega) heq
              omega
            · have := hgv_inj (k - 1) (k + 1) (by omega) (by omega) (by omega) (by omega) heq
              omega
          · have h := (c'.adj_getVert_succ (by omega : k - 1 < c'.length)).symm
            simpa only [show k - 1 + 1 = k by omega] using h
          · exact c'.adj_getVert_succ (by omega : k < c'.length)
      rcases htwo_adj with ⟨a, b, hab, ha, hb⟩
      have hnot_ext : ¬ notPerfDetChestnut.IsExterior (c'.getVert k) := by
        intro hex
        have huniq := (notPerfDetChestnut.isExterior_iff_existsUnique_adj _).mp hex
        exact hab (huniq.unique ha hb)
      have hne := mt (chestnut_isExterior_iff (c'.getVert k)).mpr hnot_ext
      push Not at hne
      exact hne
    have hsupp_sub : ∀ v ∈ c'.support, v ≠ 0 ∧ v ≠ 1 := by
      intro v hv
      rw [List.mem_iff_getElem] at hv
      rcases hv with ⟨k, hk, rfl⟩
      rw [walk_support_getElem']
      exact hgv_int k (by rw [c'.length_support] at hk; omega)
    have hsub_edges : ∀ e ∈ c'.edges, e ∈ c.edges := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : notPerfDetChestnut.graph.Adj a b := c'.adj_of_mem_edges he
        have ha := hsupp_sub a (c'.fst_mem_support_of_mem_edges he)
        have hb := hsupp_sub b (c'.snd_mem_support_of_mem_edges he)
        rw [hc_edges]
        exact chestnut_interior_adj_edges a b hadj ha.1 ha.2 hb.1 hb.2
    have hlen_le4 : c'.length ≤ 4 := by
      have hsub_fin : c'.support.tail.toFinset ⊆ ({2, 3, 4, 5} : Finset (Fin 6)) := by
        intro v hv
        rw [List.mem_toFinset] at hv
        have := hsupp_sub v (List.mem_of_mem_tail hv)
        fin_cases v <;> simp_all
      have hcard := Finset.card_le_card hsub_fin
      rw [List.toFinset_card_of_nodup hc'.support_nodup, htl_len] at hcard
      exact hcard
    have hlen_ne3 : c'.length ≠ 3 := by
      intro h3
      have h01 : notPerfDetChestnut.graph.Adj (c'.getVert 0) (c'.getVert 1) :=
        c'.adj_getVert_succ (by omega)
      have h12 : notPerfDetChestnut.graph.Adj (c'.getVert 1) (c'.getVert 2) :=
        c'.adj_getVert_succ (by omega)
      have h20 : notPerfDetChestnut.graph.Adj (c'.getVert 2) (c'.getVert 0) := by
        have h := c'.adj_getVert_succ (by omega : 2 < c'.length)
        have h3eq : c'.getVert 3 = c'.getVert 0 := by
          rw [← h3, c'.getVert_length, c'.getVert_zero]
        simpa only [h3eq] using h
      have hi0 := hgv_int 0 (by omega)
      have hi1 := hgv_int 1 (by omega)
      have hi2 := hgv_int 2 (by omega)
      have hp01 := chestnut_bipartite _ _ h01 hi0.1 hi0.2 hi1.1 hi1.2
      have hp12 := chestnut_bipartite _ _ h12 hi1.1 hi1.2 hi2.1 hi2.2
      have hp20 := chestnut_bipartite _ _ h20 hi2.1 hi2.2 hi0.1 hi0.2
      omega
    have hc'len : c'.length = 4 := by omega
    have htoFin : c'.edges.toFinset = c.edges.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he
        exact List.mem_toFinset.mpr (hsub_edges e (List.mem_toFinset.mp he))
      · rw [List.toFinset_card_of_nodup hc'.edges_nodup, c'.length_edges, hc'len]
        have hc_nodup : c.edges.Nodup := hc_cyc.edges_nodup
        rw [List.toFinset_card_of_nodup hc_nodup, c.length_edges]
        rfl
    intro e
    rw [← List.mem_toFinset, ← List.mem_toFinset, htoFin]
  · -- Condition (I): degree-3 vertices on `c` are `2` and `4`, with `dist 2 4 = 2` (even).
    intro u _ v _ hdu hdv
    have hu : u = 2 ∨ u = 4 := by rw [chestnut_nodeDegree] at hdu; fin_cases u <;> simp_all
    have hv : v = 2 ∨ v = 4 := by rw [chestnut_nodeDegree] at hdv; fin_cases v <;> simp_all
    have hdist24 : notPerfDetChestnut.graph.dist 2 4 = 2 := by
      have hle : notPerfDetChestnut.graph.dist 2 4 ≤ 2 :=
        SimpleGraph.dist_le (.cons h23 (.cons h34 .nil))
      have hpos : 0 < notPerfDetChestnut.graph.dist 2 4 :=
        (chestnut_connected 2 4).pos_dist_of_ne (by decide)
      have hne1 : notPerfDetChestnut.graph.dist 2 4 ≠ 1 := fun h1 ↦
        absurd ((SimpleGraph.dist_eq_one_iff_adj).mp h1) (by decide)
      omega
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [SimpleGraph.dist_self]; exact ⟨0, rfl⟩
    · rw [hdist24]; exact ⟨1, rfl⟩
    · rw [SimpleGraph.dist_comm, hdist24]; exact ⟨1, rfl⟩
    · rw [SimpleGraph.dist_self]; exact ⟨0, rfl⟩
  · -- Condition (II): no off-cycle vertex has degree 3 (`0` and `1` have degree `1`).
    intro w hw hdw
    rw [hc_supp] at hw
    rw [chestnut_nodeDegree] at hdw
    fin_cases w <;> simp_all

/-- **Proposition 3** (`main.tex:701-711`): there exists a chestnut soliton graph that is not
perfectly deterministic. -/
public theorem exists_chestnut_not_perfectlyDeterministic :
    ∃ G : WeightedGraph (Fin 6),
      G.IsSolitonGraph ∧ G.IsChestnut ∧ ¬ G.IsPerfectlyDeterministic := by
  refine ⟨notPerfDetChestnut, notPerfDetChestnut_isSolitonGraph, notPerfDetChestnut_isChestnut, ?_⟩
  intro hPerf
  rw [WeightedGraph.isPerfectlyDeterministic_iff] at hPerf
  have hB : IsBurstSetFor notPerfDetChestnut {chestnutBurst} :=
    (isBurstSetFor_iff _ _).mpr fun b hb ↦ by
      rw [Set.mem_singleton_iff] at hb; subst hb; exact chestnutBurst_isBurstFor
  have heq := (automatonIsPerfectlyDeterministic_iff _ _).mp (hPerf {chestnutBurst} hB)
    notPerfDetChestnut (self_mem_states _ _) chestnutBurst (Set.mem_singleton _)
    (chestnutTrail chestnutPosA) (chestnutTrail chestnutPosB)
    chestnutTrailA_spec.1 chestnutTrailA_spec.2
    chestnutTrailB_spec.1 chestnutTrailB_spec.2
  have h5 : ((chestnutTrail chestnutPosA)[5]'(by rw [chestnutTrail_length]; omega)).pos 2 =
      ((chestnutTrail chestnutPosB)[5]'(by rw [chestnutTrail_length]; omega)).pos 2 := by
    simp [heq]
  simp only [chestnutTrail_getElem, chestnutConfigAt, chestnutPosA, chestnutPosB, mkPos3] at h5
  injection h5 with h5'
  exact absurd h5' (by decide)

/-! ### Non-Degenerate Joint Witness for Proposition 4 and Theorem 5 -/

/-- Edge weight function for the 3-vertex tree soliton graph `0 - 1 = 2` on `Fin 3`. -/
public def path3Weight (u v : Fin 3) : ℕ :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => 1
  | 1, 2 | 2, 1 => 2
  | _, _ => 0

/-- The 3-vertex tree soliton graph `0 - 1 = 2` on `Fin 3`. -/
public def pathGraph3 : WeightedGraph (Fin 3) where
  graph := {
    Adj := fun u v ↦ 0 < path3Weight u v
    symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [path3Weight]⟩
    loopless := ⟨fun u h ↦ by fin_cases u <;> simp [path3Weight] at h⟩
  }
  weight := path3Weight
  weight_symm u v := by fin_cases u <;> fin_cases v <;> rfl
  weight_pos_iff _ _ := Iff.rfl

private local instance instDecidableRelPath3Adj : DecidableRel pathGraph3.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (0 < path3Weight u v))

private theorem path3_adj_cases : ∀ u v : Fin 3, pathGraph3.graph.Adj u v →
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  decide

/-- `pathGraph3` is a tree and an indecomposable soliton graph (non-degenerate joint witness for
Proposition 4 and Theorem 5). -/
public theorem pathGraph3_isTree_and_indecomposable :
    pathGraph3.IsSolitonGraph ∧ pathGraph3.IsIndecomposable ∧ pathGraph3.graph.IsTree := by
  have h01 : pathGraph3.graph.Adj 0 1 := by decide
  have h12 : pathGraph3.graph.Adj 1 2 := by decide
  have hconn : pathGraph3.graph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach0 : ∀ x : Fin 3, pathGraph3.graph.Reachable 0 x := by
      intro x; fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact (hreach0 u).symm.trans (hreach0 v)
  have hdeg : ∀ n : Fin 3, pathGraph3.nodeDegree n = if n = 1 then 2 else 1 := by
    intro n; rw [pathGraph3.nodeDegree_eq_card_filter]; fin_cases n <;> decide
  have hwt : ∀ n : Fin 3, pathGraph3.nodeWeight n =
      match n.val with | 0 => 1 | 1 => 3 | _ => 2 := by
    intro n; rw [pathGraph3.nodeWeight_eq_sum]; fin_cases n <;> decide
  have hsol : pathGraph3.IsSolitonGraph := {
    finite_nodes := inferInstance
    nonempty_nodes := ⟨0⟩
    degree_bounds := fun n ↦ by rw [hdeg n]; split_ifs <;> omega
    exterior_weight := fun n hex ↦ by
      rw [WeightedGraph.isExterior_iff, hdeg n] at hex
      rw [hwt n]; fin_cases n <;> simp_all
    interior_weight := fun n hint ↦ by
      rw [WeightedGraph.isInterior_iff, hdeg n] at hint
      rw [hwt n, hdeg n]; fin_cases n <;> simp_all
    component_has_exterior := fun c ↦ by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        exact ⟨0, SimpleGraph.ConnectedComponent.eq.mpr (hconn 0 u),
          (WeightedGraph.isExterior_iff _ _).mpr (by rw [hdeg 0]; simp)⟩
  }
  have hacyc : pathGraph3.graph.IsAcyclic := by
    by_contra hnot
    rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnot
    rcases hnot with ⟨v₀, c, hc⟩
    let C := simpleCycle_of_walk_isCycle hc
    have hL := C.length_ge_three
    have hint0 := (WeightedGraph.isInterior_iff _ _).mp (C.isInterior hsol (j := 0) (by omega))
    have hint1 := (WeightedGraph.isInterior_iff _ _).mp (C.isInterior hsol (j := 1) (by omega))
    rw [hdeg] at hint0 hint1
    have h0 : C.verts[0]'(by omega) = 1 := by by_contra h; simp [h] at hint0
    have h1 : C.verts[1]'(by omega) = 1 := by by_contra h; simp [h] at hint1
    exact absurd (C.inj (by omega) (by omega) (h0.trans h1.symm)) (by omega)
  have hind : pathGraph3.IsIndecomposable := by
    rw [WeightedGraph.isIndecomposable_iff_no_imperviousEdge]
    refine ⟨hconn, fun u v himp ↦ ?_⟩
    rcases (WeightedGraph.isImperviousEdge_iff _ _ _).mp himp with ⟨hadj, hno⟩
    let P : List (Fin 3) := [0, 1, 2]
    have hP : IsAltSimplePath pathGraph3 P := {
      length_ge_two := by decide
      nodup := by decide
      first_exterior := by
        change pathGraph3.IsExterior 0
        rw [WeightedGraph.isExterior_iff, hdeg 0]; simp
      adj := fun j hj ↦ by
        simp only [P, List.length_cons, List.length_nil] at hj
        by_cases hj0 : j = 0
        · subst hj0; exact h01
        · have hj1 : j = 1 := by omega
          subst hj1; exact h12
      alt := fun j hj ↦ by
        simp only [P, List.length_cons, List.length_nil] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        change pathGraph3.weight 0 1 ≠ pathGraph3.weight 1 2
        decide
    }
    have hlast_ext : pathGraph3.IsExterior 2 :=
      (WeightedGraph.isExterior_iff _ _).mpr (by rw [hdeg 2]; simp)
    let b := Burst.single ((0 : Fin 3), (2 : Fin 3))
    have hb : IsBurstFor pathGraph3 b := by
      rw [isBurstFor_iff]; intro i; rw [Burst.single_symbol]
      exact ⟨hP.first_exterior, hlast_ext⟩
    have hB : IsBurstSetFor pathGraph3 {b} :=
      (isBurstSetFor_iff _ _).mpr fun b' hb' ↦ by rw [Set.mem_singleton_iff] at hb'; exact hb' ▸ hb
    let C := buildSingleTrail pathGraph3 hsol.isBinaryWeighted P
    have hC : IsTotalLegalConfigTrail pathGraph3 b C := singleTrail_of_isAltSimplePath hsol hP
    have hC_len : C.length = 4 := by simp [C, buildSingleTrail_length, P]
    have hpos0 : (C[0]'(by omega)).pos ⟨0, by simp⟩ = .node 0 :=
      congrArg (fun c : Configuration (Fin 3) 1 ↦ c.pos 0)
        (buildSingleTrail_getElem_lt pathGraph3 hsol.isBinaryWeighted P (j := 0) (by simp [P]))
    have hpos1 : (C[1]'(by omega)).pos ⟨0, by simp⟩ = .node 1 :=
      congrArg (fun c : Configuration (Fin 3) 1 ↦ c.pos 0)
        (buildSingleTrail_getElem_lt pathGraph3 hsol.isBinaryWeighted P (j := 1) (by simp [P]))
    have hpos2 : (C[2]'(by omega)).pos ⟨0, by simp⟩ = .node 2 :=
      congrArg (fun c : Configuration (Fin 3) 1 ↦ c.pos 0)
        (buildSingleTrail_getElem_lt pathGraph3 hsol.isBinaryWeighted P (j := 2) (by simp [P]))
    have hused : IsUsedEdgeInTrail C u v := by
      rw [isUsedEdgeInTrail_iff]
      rcases path3_adj_cases u v hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨0, by simp⟩, 1, by omega, le_rfl, Or.inl ⟨hpos0, hpos1⟩⟩
      · exact ⟨⟨0, by simp⟩, 1, by omega, le_rfl, Or.inr ⟨hpos0, hpos1⟩⟩
      · exact ⟨⟨0, by simp⟩, 2, by omega, by omega, Or.inl ⟨hpos1, hpos2⟩⟩
      · exact ⟨⟨0, by simp⟩, 2, by omega, by omega, Or.inr ⟨hpos1, hpos2⟩⟩
    exact hno {b} hB pathGraph3 (self_mem_states _ _) b (Set.mem_singleton _) C hC hused
  exact ⟨hsol, hind, ⟨hconn, hacyc⟩⟩

/-! ### Formalization Notes Witnesses (`def:potSucMap` & `def:indecomp`) -/

/-- Formalization Note (`def:potSucMap`, `main.tex:280, 307-308`): under the literal case split
`IsLiteralPotentialSuccessor` (`n ≠ b₂` vs `n = b₂`), a soliton whose entry and exit node coincide
`(e, e)` is forced to exit immediately to `.wait 0` at step 1, contradicting `def:configTrail`
item 2(b) (`main.tex:307-308`) and preventing self-returning bursts such as `(1, 1)⊥`. -/
public theorem literalPotentialSuccessor_forces_immediate_exit {N : Type*}
    (G : WeightedGraph N) (e : N) {π₁ : PositionMap N (Burst.single (e, e)).length}
    (h : IsLiteralPotentialSuccessor G (Burst.single (e, e))
      (initialPosMap (Burst.single (e, e))) π₁) :
    π₁ ⟨0, Burst.length_pos _⟩ = .wait 0 := by
  have hi := (isLiteralPotentialSuccessor_iff G (Burst.single (e, e)) _ π₁).mp h
    ⟨0, Burst.length_pos _⟩
  rw [initialPosMap_zero, Burst.single_symbol] at hi
  rcases hi with ⟨hne, _⟩ | ⟨_, hwait⟩
  · exact absurd rfl hne
  · exact hwait

/-- Edge weights for the disconnected soliton graph `K₂ ⊔ K₂` on `Fin 4`: edges `(0, 1)` and
`(2, 3)`, both of weight `1`. -/
public def twoDisjointEdgesWeight (u v : Fin 4) : ℕ :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => 1
  | 2, 3 | 3, 2 => 1
  | _, _ => 0

/-- The disconnected soliton graph `K₂ ⊔ K₂` on `Fin 4`. -/
public def twoDisjointEdges : WeightedGraph (Fin 4) where
  graph := {
    Adj := fun u v ↦ 0 < twoDisjointEdgesWeight u v
    symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [twoDisjointEdgesWeight]⟩
    loopless := ⟨fun u h ↦ by fin_cases u <;> simp [twoDisjointEdgesWeight] at h⟩
  }
  weight := twoDisjointEdgesWeight
  weight_symm u v := by fin_cases u <;> fin_cases v <;> rfl
  weight_pos_iff _ _ := Iff.rfl

private local instance instDecidableRelTwoDisjointAdj :
    DecidableRel twoDisjointEdges.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (0 < twoDisjointEdgesWeight u v))

private theorem twoDisjoint_adj_div : ∀ a b : Fin 4,
    twoDisjointEdges.graph.Adj a b → a.val / 2 = b.val / 2 := by
  decide

/-- Formalization Note (`def:indecomp`, `main.tex:638, 641-643`): the disconnected soliton graph
`twoDisjointEdges` (`K₂ ⊔ K₂`) has no impervious edges (hence no impervious paths) and is strongly
deterministic, yet its underlying graph is not a tree. This shows connectedness (`main.tex:638`) is
necessary in `IsIndecomposable` for Theorem 5 to hold. -/
public theorem disconnected_stronglyDeterministic_not_tree :
    twoDisjointEdges.IsSolitonGraph ∧
    (∀ u v, ¬ twoDisjointEdges.IsImperviousEdge u v) ∧
    twoDisjointEdges.IsStronglyDeterministic ∧
    ¬ twoDisjointEdges.graph.IsTree := by
  have hdeg : ∀ n : Fin 4, twoDisjointEdges.nodeDegree n = 1 := by
    intro n; rw [twoDisjointEdges.nodeDegree_eq_card_filter]; fin_cases n <;> decide
  have hwt : ∀ n : Fin 4, twoDisjointEdges.nodeWeight n = 1 := by
    intro n; rw [twoDisjointEdges.nodeWeight_eq_sum]; fin_cases n <;> decide
  have hext : ∀ n : Fin 4, twoDisjointEdges.IsExterior n := fun n ↦
    (WeightedGraph.isExterior_iff _ _).mpr (hdeg n)
  have hsol : twoDisjointEdges.IsSolitonGraph := {
    finite_nodes := inferInstance
    nonempty_nodes := ⟨0⟩
    degree_bounds := fun n ↦ by rw [hdeg n]; omega
    exterior_weight := fun n _ ↦ by rw [hwt n]; omega
    interior_weight := fun n hint ↦ by rw [WeightedGraph.isInterior_iff, hdeg n] at hint; omega
    component_has_exterior := fun c ↦ by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u => exact ⟨u, rfl, hext u⟩
  }
  have hacyc : twoDisjointEdges.graph.IsAcyclic := by
    by_contra hnot
    rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnot
    rcases hnot with ⟨v₀, c, hc⟩
    let C := simpleCycle_of_walk_isCycle hc
    have hint := C.isInterior hsol (j := 0) (by have := C.length_ge_three; omega)
    rw [WeightedGraph.isInterior_iff, hdeg] at hint
    omega
  have hdet : twoDisjointEdges.IsStronglyDeterministic :=
    stronglyDeterministic_of_isAcyclic hsol hacyc
  have hnoimp : ∀ u v, ¬ twoDisjointEdges.IsImperviousEdge u v := by
    intro u v himp
    rcases (WeightedGraph.isImperviousEdge_iff _ _ _).mp himp with ⟨hadj, hno⟩
    let P : List (Fin 4) := [u, v]
    have hP : IsAltSimplePath twoDisjointEdges P := {
      length_ge_two := le_rfl
      nodup := by
        rw [List.nodup_cons, List.mem_singleton]
        exact ⟨fun h ↦ twoDisjointEdges.graph.loopless.irrefl u (h ▸ hadj), List.nodup_singleton v⟩
      first_exterior := hext u
      adj := fun j hj ↦ by
        have : j = 0 := by simp [P] at hj; omega
        subst this; exact hadj
      alt := fun j hj ↦ by simp [P] at hj
    }
    let b := Burst.single (u, v)
    have hb : IsBurstFor twoDisjointEdges b := by
      rw [isBurstFor_iff]; intro i; rw [Burst.single_symbol]; exact ⟨hext u, hext v⟩
    have hB : IsBurstSetFor twoDisjointEdges {b} :=
      (isBurstSetFor_iff _ _).mpr fun b' hb' ↦ by rw [Set.mem_singleton_iff] at hb'; exact hb' ▸ hb
    let C := buildSingleTrail twoDisjointEdges hsol.isBinaryWeighted P
    have hC : IsTotalLegalConfigTrail twoDisjointEdges b C :=
      singleTrail_of_isAltSimplePath hsol hP
    have hC_len : C.length = 3 := by simp [C, buildSingleTrail_length, P]
    have hpos0 : (C[0]'(by omega)).pos ⟨0, by simp⟩ = .node u :=
      congrArg (fun c : Configuration (Fin 4) 1 ↦ c.pos 0)
        (buildSingleTrail_getElem_lt twoDisjointEdges hsol.isBinaryWeighted P
          (j := 0) (by simp [P]))
    have hpos1 : (C[1]'(by omega)).pos ⟨0, by simp⟩ = .node v :=
      congrArg (fun c : Configuration (Fin 4) 1 ↦ c.pos 0)
        (buildSingleTrail_getElem_lt twoDisjointEdges hsol.isBinaryWeighted P
          (j := 1) (by simp [P]))
    have hused : IsUsedEdgeInTrail C u v := by
      rw [isUsedEdgeInTrail_iff]
      exact ⟨⟨0, by simp⟩, 1, by omega, le_rfl, Or.inl ⟨hpos0, hpos1⟩⟩
    exact hno {b} hB twoDisjointEdges (self_mem_states _ _) b (Set.mem_singleton _) C hC hused
  have hnotTree : ¬ twoDisjointEdges.graph.IsTree := by
    intro hT
    have hreach : twoDisjointEdges.graph.Reachable 0 2 := hT.connected 0 2
    obtain ⟨w⟩ := hreach
    have hcomp : ∀ {a b : Fin 4}, twoDisjointEdges.graph.Walk a b → a.val / 2 = b.val / 2 := by
      intro a b w
      induction w with
      | nil => rfl
      | @cons a b c hab _ ih =>
        exact (twoDisjoint_adj_div a b hab).trans ih
    have h02 := hcomp w
    exact absurd h02 (by decide)
  exact ⟨hsol, hnoimp, hdet, hnotTree⟩

end Papers.arxiv_2409_06969

end
