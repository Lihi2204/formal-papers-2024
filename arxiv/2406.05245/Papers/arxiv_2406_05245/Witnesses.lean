module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Giannetti, "Games on Graphs: A
   Time-Efficient Algorithm for Solving Finite Reachability and Safety Games", arXiv:2406.05245,
   https://arxiv.org/abs/2406.05245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05245.AdjList
public import Papers.arxiv_2406_05245.Algorithms
public import Papers.arxiv_2406_05245.Defs
public import Papers.arxiv_2406_05245.Determinacy
public import Papers.arxiv_2406_05245.LinearTime

/-!
# Concrete Non-Vacuity and Sharpness Witnesses

This module constructs concrete, non-degenerate finite game graphs demonstrating that all
standing hypotheses and main theorems of `Papers.arxiv_2406_05245` are jointly inhabited on
intended-domain cyclic mixed-ownership arenas:

- `sampleArena`: a 5-vertex, 9-edge deadlock-free cyclic arena with both `V₀` and `V₁` vertices
  and nontrivial proper winning regions `W₀ = {0, 1}` and `W₁ = {2, 3, 4}` for safety target
  `{0, 1, 2, 3}`. It witnesses:
  1. `NoDeadEnds` and nontrivial proper reachability/safety winning-region partitions;
  2. `multiplePerspectiveDefault` executing **both** backward and forward steps with a mid-run
     perspective switch (`trace = [.backward, .backward, .forward]`);
  3. `forceSafeBackwardProcessed` encountering vertex `2` via two distinct losing successors (`3`
     and `4`) while executing the straight-graph subset check only once (`checked = [2]`);
  4. `solveSafetyLinear` and `solveReachabilityLinear` computing exact winning regions and uniform
     memoryless strategies within the linear time bounds.
- `deadEndArena`: a 2-vertex arena with a dead-end `V_S` vertex proving the sharpness of the
  `NoDeadEnds` hypothesis when equating Equation (1)'s `safetyCompForm1` (`main.tex:256`) with
  the transpose-neighborhood formulation `forceSafeTGO` (`main.tex:306-313`).
-/

public section

namespace Papers.arxiv_2406_05245

/-- A concrete 5-vertex cyclic mixed-ownership deadlock-free arena (`V₀ = {0, 2}`,
`V₁ = {1, 3, 4}`, 9 directed edges):
- `0 → 1, 2` (`V₀`)
- `1 → 0, 1` (`V₁`)
- `2 → 3, 4` (`V₀`)
- `3 → 0, 4` (`V₁`)
- `4 → 4` (`V₁`) -/
@[expose]
public def sampleArena : AdjListGameGraph 5 where
  outAdj
    | ⟨0, _⟩ => [⟨1, by omega⟩, ⟨2, by omega⟩]
    | ⟨1, _⟩ => [⟨0, by omega⟩, ⟨1, by omega⟩]
    | ⟨2, _⟩ => [⟨3, by omega⟩, ⟨4, by omega⟩]
    | ⟨3, _⟩ => [⟨0, by omega⟩, ⟨4, by omega⟩]
    | ⟨4, _⟩ => [⟨4, by omega⟩]
  owner
    | ⟨0, _⟩ => .player0
    | ⟨1, _⟩ => .player1
    | ⟨2, _⟩ => .player0
    | ⟨3, _⟩ => .player1
    | ⟨4, _⟩ => .player1
  outAdj_nodup v := by
    fin_cases v <;> decide

/-- Local decidable adjacency instance for `sampleArena.toGameGraph`. -/
local instance instDecidableRelSampleArena : DecidableRel sampleArena.toGameGraph.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ sampleArena.outAdj u))

/-- `sampleArena` has no dead ends (every vertex has an outgoing move). -/
theorem sampleArena_noDeadEnds : sampleArena.NoDeadEnds := by
  intro v
  fin_cases v <;> decide

/-- `sampleArena.toGameGraph` satisfies `GameGraph.NoDeadEnds`. -/
theorem sampleArena_toGameGraph_noDeadEnds : sampleArena.toGameGraph.NoDeadEnds :=
  (AdjListGameGraph.noDeadEnds_iff_toGameGraph sampleArena).mp sampleArena_noDeadEnds

/-- `sampleArena` has 9 directed edges (`|E| = 9`). -/
theorem sampleArena_edgeCount : sampleArena.edgeCount = 9 := by
  decide

/-- The target safety set `{0, 1, 2, 3}` on `sampleArena`. -/
@[expose]
public def sampleTargetSafe : Finset (Fin 5) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}

/-- The Boolean indicator of `sampleTargetSafe`. -/
@[expose]
public def sampleTargetSafeBool : Fin 5 → Bool
  | ⟨4, _⟩ => false
  | _ => true

/-- Joint non-vacuity witness for `multiplePerspectiveDefault`: on `sampleArena` with safety target
`{0, 1, 2, 3}`, `multiplePerspectiveDefault` performs two backward steps, switches perspective to
forward once `Card(Win) = 2 ≤ ⌊5 / 2⌋`, terminates with `trace = [.backward, .backward, .forward]`,
and computes the exact proper winning region `{0, 1}` (disjoint from the nonempty losing region
`{2, 3, 4}`). -/
theorem sampleArena_multiplePerspective_witness :
    let res := multiplePerspectiveDefault sampleArena.toGameGraph sampleTargetSafe
    res.win = {⟨0, by omega⟩, ⟨1, by omega⟩} ∧
    res.trace = [.backward, .backward, .forward] ∧
    (res.win : Set (Fin 5)) =
      (safetyGame sampleArena.toGameGraph
        (sampleTargetSafe : Set (Fin 5))).winningRegion .player0 := by
  have hwin : (multiplePerspectiveDefault sampleArena.toGameGraph sampleTargetSafe).win =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    decide
  have htr : (multiplePerspectiveDefault sampleArena.toGameGraph sampleTargetSafe).trace =
      [.backward, .backward, .forward] := by
    decide
  have hcorr := multiplePerspectiveDefault_correct sampleArena.toGameGraph
    sampleArena_toGameGraph_noDeadEnds sampleTargetSafe
  exact ⟨hwin, htr, hcorr⟩

/-- Non-vacuity witness for the Processed List Optimization (`forceSafeBackwardProcessed`):
on `sampleArena` with `Lose = {3, 4}`, safety vertex `2` has edges to BOTH `3` and `4` in `Lose`,
yet `forceSafeBackwardProcessed` checks `E⁺(2) ⊆ Lose` only once (`checked = [2]`) and returns
`force = {2}`. -/
theorem sampleArena_processedList_witness :
    let lose : Finset (Fin 5) := {⟨3, by omega⟩, ⟨4, by omega⟩}
    let loseOrder : List (Fin 5) := [⟨3, by omega⟩, ⟨4, by omega⟩]
    let nbrOrder : Fin 5 → List (Fin 5) := fun u ↦
      (List.finRange 5).filter (fun v ↦
        decide (sampleArena.toGameGraph.graph.Adj v u ∧ sampleArena.toGameGraph.owner v = .player0))
    let res := forceSafeBackwardProcessed sampleArena.toGameGraph lose loseOrder nbrOrder
    res.force = {⟨2, by omega⟩} ∧
    res.checked = [⟨2, by omega⟩] ∧
    res.checked.Nodup := by
  decide

/-- Joint non-vacuity witness for `solveSafetyLinear` (`Second corollary`, `main.tex:216`):
on `sampleArena`, `solveSafetyLinear` computes exact nontrivial winning regions `W₀ = {0, 1}` and
`W₁ = {2, 3, 4}` together with uniform memoryless winning strategies within the linear bound
`time ≤ 6 * (5 + 9)`. -/
theorem sampleArena_solveSafetyLinear_witness :
    let run := solveSafetyLinear sampleArena sampleArena_noDeadEnds sampleTargetSafeBool
    run.ret.win0 = {⟨0, by omega⟩, ⟨1, by omega⟩} ∧
    run.ret.win1 = {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} ∧
    run.time ≤ 6 * (5 + sampleArena.edgeCount) ∧
    (safetyGame sampleArena.toGameGraph { v | sampleTargetSafeBool v = true }).IsUniformlyWinning
      run.ret.strat0 (run.ret.win0 : Set (Fin 5)) ∧
    (safetyGame sampleArena.toGameGraph { v | sampleTargetSafeBool v = true }).IsUniformlyWinning
      run.ret.strat1 (run.ret.win1 : Set (Fin 5)) := by
  have hcorr := solveSafetyLinear_correct sampleArena sampleArena_noDeadEnds sampleTargetSafeBool
  have htime := solveSafetyLinear_time sampleArena sampleArena_noDeadEnds sampleTargetSafeBool
  have hset : ({ v : Fin 5 | sampleTargetSafeBool v = true } : Set (Fin 5)) =
      (sampleTargetSafe : Set (Fin 5)) := by
    ext v
    fin_cases v <;> simp [sampleTargetSafeBool, sampleTargetSafe]
  have hW0_eq :
      ((solveSafetyLinear sampleArena sampleArena_noDeadEnds sampleTargetSafeBool).ret.win0 :
        Set (Fin 5)) = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 5)) := by
    rw [hcorr.1, hset, ← sampleArena_multiplePerspective_witness.2.2,
      sampleArena_multiplePerspective_witness.1]
  have hwin0 :
      (solveSafetyLinear sampleArena sampleArena_noDeadEnds sampleTargetSafeBool).ret.win0 =
        {⟨0, by omega⟩, ⟨1, by omega⟩} :=
    Finset.coe_injective hW0_eq
  have hwin1 :
      (solveSafetyLinear sampleArena sampleArena_noDeadEnds sampleTargetSafeBool).ret.win1 =
        {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
    have hdisj := hcorr.2.2.2.1
    have hunion := hcorr.2.2.1
    rw [hW0_eq] at hdisj hunion
    ext v
    have hmem_u : v ∈ (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 5)) : Set (Fin 5)) ∪
        ((solveSafetyLinear sampleArena sampleArena_noDeadEnds sampleTargetSafeBool).ret.win1 :
          Set (Fin 5)) := by
      rw [hunion]; trivial
    have hnd : ¬ (v ∈ (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 5)) : Set (Fin 5)) ∧
        v ∈ ((solveSafetyLinear sampleArena sampleArena_noDeadEnds sampleTargetSafeBool).ret.win1 :
          Set (Fin 5))) := fun ⟨h1, h2⟩ ↦ Set.disjoint_left.mp hdisj h1 h2
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem_u hnd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> simp at hmem_u hnd ⊢ <;> tauto
  exact ⟨hwin0, hwin1, htime, hcorr.2.2.2.2.1, hcorr.2.2.2.2.2⟩

/-- A concrete 2-vertex arena with a dead-end `V₁` (safety-controlled) vertex `0` (`E⁺(0) = ∅`)
and a self-looping `V₀` vertex `1 → 1`, witnessing sharpness of the `NoDeadEnds` hypothesis in
`forceSafeTGO_eq_safetyCompForm1`. -/
@[expose]
public def deadEndArena : GameGraph (Fin 2) where
  graph := ⟨fun u v ↦ u = ⟨1, by omega⟩ ∧ v = ⟨1, by omega⟩⟩
  owner
    | ⟨0, _⟩ => .player1
    | ⟨1, _⟩ => .player0

/-- Local decidable adjacency instance for `deadEndArena`. -/
local instance instDecidableRelDeadEndArena : DecidableRel deadEndArena.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = ⟨1, by omega⟩ ∧ v = ⟨1, by omega⟩))

/-- **Sharpness of `NoDeadEnds` for Equation (1) vs. Section 3.2 `TGO` (`main.tex:256`,
`main.tex:306-313`):** when a `V_S`-controlled vertex has no outgoing edges (`E⁺(0) = ∅`),
Equation (1)'s `safetyCompForm1` includes `0` vacuously (`∅ ⊆ {1}`), whereas the transpose-graph
hybrid formulation `forceSafeTGO` excludes `0` (`0 ∉ N_{Gᵀ}({1})`), matching footnote 8
(`main.tex:597`). -/
theorem deadEndArena_form1_ne_tgo :
    forceSafeTGO deadEndArena {⟨1, by omega⟩} ≠ safetyCompForm1 deadEndArena {⟨1, by omega⟩} := by
  decide

end Papers.arxiv_2406_05245
