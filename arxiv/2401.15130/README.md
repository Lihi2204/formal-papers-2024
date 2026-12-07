# Dichromatic Number and Cycle Inversions (`arXiv:2401.15130`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Pierre Charbit and Stéphan Thomassé, *"Dichromatic Number and Cycle Inversions"* (`arXiv:2401.15130v1`, `main.tex`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2401_15130`.

## Formalization Notes

The notes below record proof/statement discrepancies observed during the Lean 4 formalization of Pierre Charbit and Stéphan Thomassé, *"Dichromatic Number and Cycle Inversions"* (`arXiv:2401.15130v1`, `main.tex`).

### 1. Forward-Arc Termination Potential in Section 3 (`main.tex:145`)

- **Source location**: Section 3, Corollary 3.1 and proof (`main.tex:141-146`, `arXiv:2401.15130v1`).
- **Note**: In `main.tex:72`, digraphs in the paper are defined as simple (*"contain no loop and no multi-arc"*), which permits **digons** (two-cycles `(u, v)` and `(v, u)` both present). Under simple-digraph cycle reversal (`reverseCycle D C`: deleting the arcs of `C` and inserting their reversed arcs while keeping the relation simple with no parallel multi-arcs), the Corollary 3.1 statement (`main.tex:141-143`) holds for every finite loopless digraph. However, the proof sentence in `main.tex:145`:
  > *"As long as there is one circuit whose number of backward arcs is larger than its number of forward arcs, reverse it. By doing this the total number of forward arcs always increase..."*
  does not hold in general when `D` contains digons. Specifically, when reversing an unbalanced cycle `C` (which has length `≥ 3`, since every `2`-cycle has `1` forward and `1` backward arc), every forward arc of `C` is removed from `forwardArcSet` (decreasing `forwardArcCount` by `1` each), while a reversed backward arc `(y, x)` of `C` adds `(x, y)` to `forwardArcSet` only if `(x, y)` was not already an arc of `D` — any backward arc whose reversal already exists in `D` merges with that existing forward arc without incrementing `forwardArcCount`.
- **Formalized counterexample**: `Papers.arxiv_2401_15130.exists_fin_three_digon_forwardArcCount_decrease_witness` in [`Papers/arxiv_2401_15130/CycleInversion.lean`](Papers/arxiv_2401_15130/CycleInversion.lean):
  - Take `D := (⊤ : Digraph (Fin 3)).loopless` (the simple loopless bidirected triangle $K_3^{\leftrightarrow}$, with `arcCount = 6` and `chromaticNumber = 3`), vertex ordering `σ := Equiv.refl (Fin 3)`, and directed 3-cycle `C := [0, 2, 1]`.
  - Along `C`, `(0, 2)` is forward while `(2, 1)` and `(1, 0)` are backward (`cycleForwardArcCount σ C = 1 < 2 = cycleBackwardArcCount σ C`).
  - Reversing `C` yields `reverseCycle D C` (the directed 3-cycle `0 → 1 → 2 → 0`), which satisfies `AcyclicColorable 2` (`chromaticNumber = 2`), yet its total forward-arc count **strictly decreases** from `3` to `2` (`(reverseCycle D C).forwardArcCount σ < D.forwardArcCount σ`).
  - Moreover, every simple loopless digraph `E` on `Fin 3` preserving `E.arcCount = D.arcCount` (`= 6`) equals `D` and therefore satisfies `¬ E.AcyclicColorable 2`, showing that merging parallel arcs is required for the Corollary 3.1 statement to hold on simple digraphs with digons.
- **Formalized resolution**:
  - For all finite loopless digraphs (`corollary_exists_cycleInvertible_acyclicColorable_two` and `corollary_exists_cycleInvertible_chromaticNumber_le_two`), the total number of **backward** arcs `D.backwardArcCount σ` strictly decreases at every step by at least `cycleBackwardArcCount σ C - cycleForwardArcCount σ C ≥ 1` (`backwardArcCount_reverseCycle_lt`, decreasing `3 → 1` in the `Fin 3` witness), guaranteeing termination while preserving `D.IsLoopless` and `D.toSimpleGraphInclusive`.
  - When `D` is additionally **oriented** (`D.IsOriented`, i.e., digon-free), `reverseCycle D C` coincides with iterated single-arc reversal (`reverseCycle_eq_foldl_reverseArc`), preserves both `IsOriented` and `arcCount`, and strictly increases `D.forwardArcCount σ` (`forwardArcCount_reverseCycle_gt`, formalized in `corollary_oriented_exists_cycleInvertible_acyclicColorable_two` and witnessed in `exists_fin_three_oriented_cycleInversion_witness`).

## Source & Attribution

- **Title**: *Dichromatic Number and Cycle Inversions*
- **Author(s)**: Pierre Charbit, Stéphan Thomassé
- **Copyright**: Copyright © 2024 Pierre Charbit, Stéphan Thomassé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15130v1 (`arXiv:2401.15130v1`, submitted 2024-01-26); arXiv math.CO, cs.DM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Assumptions

- **Finite simple digraphs**: Following `main.tex:72, 92, 101, 105`, vertices are finite (`[Fintype V]` / `[Finite V]`) and digraphs are modeled on `Digraph V` (at most one arc per ordered pair, allowing opposite arcs / digons). Looplessness (`D.IsLoopless`) is explicit in the Section 3 Corollary 3.1 (`main.tex:141-143`) and finite `chromaticNumber` variants (`ENat.toNat` guards self-loops), while the `AcyclicColorable k` and `echromaticNumber ≤ k` forms of Theorem 2.1 hold unconditionally on all `Digraph V` for `1 ≤ k` (corresponding to `|C| / k` and interval indices `t ∈ {0, ..., k - 1}`).
- **Proof discrepancy note in Section 3 (`main.tex:145`)**: The proof claim that reversing a circuit with more backward than forward arcs always increases total forward arcs can fail when digons are present (while the Section 3 Corollary 3.1 statement itself holds for all finite loopless digraphs); see [Formalization Notes](#formalization-notes).

## Canonical Carriers & Imported Foundations

- `Digraph`, `Digraph.IsLoopless`, `Digraph.IsOriented`, `Digraph.toSimpleGraphInclusive`, `Digraph.arcCount`, `Digraph.induce` (`PaperLib.Combinatorics.Digraph.Basic`)
- `Digraph.IsAcyclic`, `Digraph.isAcyclic_iff_exists_equiv_fin` (`PaperLib.Combinatorics.Digraph.Acyclic`)
- `Digraph.IsDirectedCycle` (`PaperLib.Combinatorics.Digraph.DirectedPathCycle`)
- `Digraph.cycTournamentFinThree` (`PaperLib.Combinatorics.Digraph.Tournament`)
- `Digraph.IsAcyclicColoring`, `Digraph.AcyclicColorable`, `Digraph.echromaticNumber`, `Digraph.chromaticNumber` (`PaperLib.Combinatorics.Digraph.TournamentColoring`)
- `Digraph.forwardArcSet`, `Digraph.backwardArcSet`, `Digraph.forwardArcCount`, `Digraph.backwardArcCount` (`PaperLib.Combinatorics.Digraph.FeedbackArcSet`)
- `Digraph.reverseArc` (`PaperLib.Combinatorics.Digraph.ArcReversal`)
- `TauCeti.ArrowWalk`, `TauCeti.ArrowWalk.IsCycle` (`TauCeti.Combinatorics.Digraph.ArrowWalk`)
- `Matrix.exists_nonneg_mulVec_le_iff` (`PaperLib.Optimization.IntegerProgramming.Farkas`)

## Module Map & Source Correspondence

| Source Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2401_15130`) |
|:--- |:--- |:--- |
| Section 2 incidence matrix (`main.tex:101`) | [`Papers/arxiv_2401_15130/IncidenceFarkas.lean`](Papers/arxiv_2401_15130/IncidenceFarkas.lean) | `Arc`, `incidenceMatrix`, `cycleArcList`, `cycleArcFinset`, `cycleIndicator` |
| Section 2, Proposition 2.2 (`main.tex:104-117`) | [`Papers/arxiv_2401_15130/IncidenceFarkas.lean`](Papers/arxiv_2401_15130/IncidenceFarkas.lean) | `proposition_cycle_ker_potential_tfae`, `proposition_cycle_iff_ker`, `proposition_ker_iff_potential`, `proposition_cycle_iff_potential`, `proposition_arrowWalk_cycle_ker_potential_tfae` |
| Section 2, Theorem 2.1 (`main.tex:97-99, 120-138`) | [`Papers/arxiv_2401_15130/DichromaticOrdering.lean`](Papers/arxiv_2401_15130/DichromaticOrdering.lean) | `cycleForwardArcCount`, `cycleBackwardArcCount`, `theorem_acyclicColorable_iff_exists_ordering`, `theorem_acyclicColorable_iff_exists_ordering_real`, `theorem_echromaticNumber_le_iff_exists_ordering`, `theorem_chromaticNumber_le_iff_exists_ordering`, `theorem_partition_iff_exists_ordering`, `theorem_acyclicColorable_iff_exists_ordering_arrowWalk` |
| Section 3, Corollary 3.1 (`main.tex:141-146`) | [`Papers/arxiv_2401_15130/CycleInversion.lean`](Papers/arxiv_2401_15130/CycleInversion.lean) | `reverseCycle`, `CycleInvertible`, `ValidCycleSequence`, `backwardArcCount_reverseCycle_lt`, `corollary_exists_cycleInvertible_acyclicColorable_two`, `corollary_exists_cycleInvertible_chromaticNumber_le_two`, `corollary_oriented_exists_cycleInvertible_acyclicColorable_two` |
| Non-vacuity, boundary, and formalization note witnesses | All modules | `exists_positive_witness_proposition_fin_three`, `exists_negative_witness_proposition_fin_three`, `exists_fin_three_cycTournament_ordering_witness`, `exists_boundary_witness_dichromatic_ordering`, `exists_fin_three_digon_forwardArcCount_decrease_witness`, `exists_fin_three_oriented_cycleInversion_witness` |
