# Envy-Free and Efficient Allocations for Graphical Valuations (`arXiv:2410.14272`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all 16 compiled definitions, lemmas, theorems, and corollaries
in Neeldhara Misra and Aditi Sethia, *"Envy-Free and Efficient Allocations for Graphical
Valuations"* (`arXiv:2410.14272`), proved unconditionally under standard Lean axioms with zero
`sorry`s.

## Source & Attribution

- **Title**: *Envy-Free and Efficient Allocations for Graphical Valuations*
- **Author(s)**: Neeldhara Misra, Aditi Sethia
- **Copyright**: Copyright © 2024 Neeldhara Misra, Aditi Sethia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14272 (`arXiv:2410.14272v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every declaration in this formalization lives inside `namespace Papers.arxiv_2410_14272` and is
re-exported by `Papers/arxiv_2410_14272.lean`. The formalization directly reuses upstream
mathematical and complexity-theoretic infrastructure:

- **Mathlib**: `SimpleGraph`, `Sym2`, `Finset`, `ENNReal`, `Real.rpow`, `Matrix`, `PosDef`,
  `dotProduct`, and finite sums/products.
- **Cslib & CslibFrontier**:
  - `Cslib.GameTheory.FairDivision.Indivisible` (`AdditiveValuation`, `BundleAllocation`,
    `MonotoneValuation.IsEnvyFree`, `MonotoneValuation.IsEFX`) — bridged 1:1 to
    `GraphicalInstance.IsEF` and `GraphicalInstance.IsEFX` (`isEF_iff_cslib`, `isEFX_iff_cslib`).
  - `Cslib.Complexity` (`P`, `NPHard`, `FPT`, `ComputableInPolyTime`, `ComputableInFPTTime`,
    `Graph`, `Graph.vertexCoverNum`, `VertexCover`, `IntegerProgram`, `IntegerProgram.Feasible`,
    `IntegerProgram.check`, `IndependentSet`, `BoundedDegreeIndependentSet`, and multi-tape Turing
    machine resource-bound combinators).

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_14272.lean` | Root export module importing all 29 submodules |
| `Defs.lean` | `GraphicalInstance`, orientations, non-wastefulness, `IsEF`/`IsEFX` + `Cslib` bridges, welfare & `ℝ≥0∞` Price of Fairness, `EncodedGraphicalInstance`, and decision languages |
| `StructuralEF.lean` | Theorems/Corollaries 1–4 (`lem:AllocationToOrientation`, `lem:EForientation`, `cor:EFagent`, `priceOfEFUtilBinary_eq_one`) |
| `BinaryAlgoDefs.lean`, `BinaryOrient.lean`, `BinaryAlgorithms.lean` | Polynomial-time binary orientation algorithms, `binaryEFGraphical_mem_P` (`thm:EFexists01`), `findEFXBinary_spec` / `exists_nonWasteful_isEFX_binary` / `priceOfEFXUtilBinary_eq_one` (`thm:EFXutil`) |
| `TernaryPoF.lean` | Star-graph construction proving `priceOfEFXUtilTernary_eq_top` (`thm:pofinfinity`) and Lorenz-dominance optimality helper |
| `BinaryBalance.lean`, `BinaryBalanceProof.lean`, `BinaryWelfare.lean` | Polynomial-time BFS augmenting-path balancing, `priceOfEFXEgalBinary_eq_one` (`cor:Egalone`), `priceOfEFXNashBinary_eq_one` (`cor:Nashone`), and simultaneous EFX + UM + EM + NM optimality (Corollary 16) |
| `MCISHardness.lean` | `RegularMCIS 8` (`8`-regular Multi-Colored Independent Set) NP-hardness from `3`-regular Independent Set |
| `EFHardness.lean` | `symmetricTernaryEFGraphical_npHard` (`thm:EFHard`) and `efxEgalAtLeast_npHard` (`thm:egalhard`) |
| `WelfareHardness.lean` | `umEFXGraphical_npHard` (`thm:utilhard`) and `efxUtilAtLeast_npHard` (Corollary 12) |
| `LenstraEllipsoidMath.lean`, `LenstraEllipsoidDefs.lean`, `LenstraEllipsoidProof.lean` | Dyadic shallow-cut ellipsoid rounding in polynomial time |
| `LenstraLatticeDefs.lean`, `LenstraLatticePoly.lean`, `LenstraLatticeInv.lean`, `LenstraLatticeLLL.lean`, `LenstraLatticeProof.lean` | Exact integer LLL basis reduction, Babai rounding, and flatness trichotomy in polynomial time |
| `LenstraFPTDefs.lean`, `LenstraFPTAux.lean`, `LenstraFPT.lean` | Full Lenstra fixed-dimension ILP feasibility algorithm (`integerProgram_feasible_mem_FPT`, `thm:lenstra`) |
| `VertexCoverFPTDefs.lean`, `VertexCoverFPTPoly.lean`, `VertexCoverFPTRuntime.lean`, `VertexCoverFPTBridges.lean`, `VertexCoverFPT.lean` | FPT vertex-cover enumeration, two-sided type-signature ILP reduction, soundness/completeness, `efGraphical_mem_FPT_vc_distinct`, and `boundedUtilityEFGraphical_mem_FPT_vc` (`thm:ILP_VC`) |
| `Witnesses.lean` | Non-degenerate YES/NO witnesses across all languages, Table 1 non-graphical counterexample, and `thm:utilhard` gadget comparison |

## Fidelity Table (All 16 Compiled Claims)

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `lem:AllocationToOrientation` (`main.tex:174-177`) | `GraphicalInstance.exists_ef_iff_exists_ef_orientation`, `GraphicalInstance.exists_ef_iff_exists_nonWasteful_ef_orientation` | Source: any graphical allocation instance. Lean: arbitrary `V`, ordered commutative monoid `R`, `I : GraphicalInstance V R`, `[DecidableEq V]`, `[Fintype I.graph.edgeSet]`. No extra assumptions (the source proof's remark removing zero-valuation agents is avoided directly). | Source: EF allocation exists iff EF orientation exists. Lean: exact iff, plus refinement to a non-wasteful EF orientation. | `GraphicalInstance`, `Allocation`, `IsOrientation`, `IsNonWasteful`, `IsEF` (bridged 1:1 to `Cslib` `IsEnvyFree`). | All binders match; works for general `R`; jointly inhabited on `k3BinaryInstance` (`Witnesses.lean`). | `GENERALIZES` |
| `lem:EForientation` (`main.tex:187-190`) | `GraphicalInstance.isEF_iff_forall_maxVal_le_of_isNonWasteful`, `GraphicalInstance.isEF_iff_forall_maxVal_le_of_isOrientation` | Source: graphical allocation instance, non-wasteful allocation `φ`, maximum item value `v_i^{max}`. Lean: `I : GraphicalInstance V R`, `φ : I.Allocation`, `hnw : I.IsNonWasteful φ` (and orientation variant `hor : I.IsOrientation φ`). | Source: `φ` is EF iff every agent `i` gets utility at least `v_i^{max}`. Lean: `I.IsEF φ ↔ ∀ i, I.maxVal i ≤ I.agentUtil φ i`. | `GraphicalInstance.maxVal`, `agentUtil`, `IsNonWasteful`, `IsOrientation`, `IsEF`. | Exact 1:1 match over general `R`; `maxVal` safely guards empty edge sets via `0`; verified on `k3CyclicAlloc`. | `GENERALIZES` |
| `cor:EFagent` (`main.tex:206-208`) | `GraphicalInstance.agentIsEF_of_partialOrientation_maxVal_le` | Source: graphical instance, partial orientation `O_P` giving agent `i` utility at least `v_i^{max}`, complete orientation extending `O_P`. Lean: `hmax : I.maxVal i ≤ I.partialAgentUtil ψ i`, `hext : I.Extends ψ φ`, `hor : I.IsOrientation φ`. | Source: agent `i` remains EF under any orientation extension `φ`. Lean: `I.AgentIsEF φ i`. | `PartialAllocation`, `partialAgentUtil`, `Extends`, `IsOrientation`, `AgentIsEF`. | All binders accounted for; note `hor : I.IsOrientation φ` captures "extension of partial orientation" verbatim; generalizes `R`. | `GENERALIZES` |
| Corollary 4 (`main.tex:211-213`) | `priceOfEFUtilBinary_eq_one` | Source: `{0, 1}`-graphical instances (admitting EF). Lean: closed equality `priceOfEFUtilBinary = 1` taking supremum over all `n`, `I : GraphicalInstance (Fin n) ℕ`, `I.IsBinary`, `∃ φ, I.IsEF φ`. | Source: Price of EF with respect to utilitarian welfare is `1`. Lean: `priceOfEFUtilBinary = 1` in `ℝ≥0∞`. | `priceOfEFUtilBinary`, `instancePoF`, `optWelfare`, `optFairWelfare`, `utilitarianWelfare`, `IsBinary`, `IsEF`. | Lower bound strictly verified on non-degenerate `k3BinaryInstance` (positive finite welfare `3`), preventing vacuous `sSup` collapse; Table 1 non-graphical contrast also verified (`table1_exists_ef`, `table1_no_nonWasteful_ef`). | `FAITHFUL` |
| `thm:EFexists01` (`main.tex:231-234`) | `binaryEFGraphical_mem_P`, `findEFBinary_spec`, `computableInPolyTime_findEFBinary` | Source: `{0, 1}`-graphical instance. Lean: `EncodedGraphicalInstance` with `encGraphicalInstance` (unary `numAgents`, binary edge endpoints/values), `BinaryEFGraphical`. | Source: EF allocation can be decided and constructed in polynomial time. Lean: `BinaryEFGraphical ∈ P encGraphicalInstance` plus polynomial-time constructive solver `findEFBinary` returning a decoded non-wasteful EF orientation iff one exists. | `Cslib.Complexity.P`, `ComputableInPolyTime`, `BinaryEFGraphical`, `findEFBinary`, `decodeAllocation`. | Genuine multi-tape Turing machine `P` membership; both YES (`witnessK3Binary`) and NO (`witnessPath3NoEF`) non-degenerate witnesses proved. | `FAITHFUL` |
| `thm:EFHard` (`main.tex:250-253`) | `symmetricTernaryEFGraphical_npHard`, `exists_symmetricTernaryEFGraphical_npHard` | Source: symmetric `{0, 1, d}`-graphical valuations. Lean: `SymmetricTernaryEFGraphical 8` with `encGraphicalInstance` (and existential form `∃ d > 1, NPHard ...`). | Source: deciding EF existence is NP-hard even for symmetric `{0, 1, d}`-graphical valuations. Lean: `NPHard encGraphicalInstance (SymmetricTernaryEFGraphical 8)` via polynomial-time many-one reduction from `RegularMCIS 8`. | `Cslib.Complexity.NPHard`, `SymmetricTernaryEFGraphical`, `IsSymmetric`, `IsTernary`, `RegularMCIS`. | True `Cslib` Karp reduction from `3`-regular Independent Set (`BoundedDegreeIndependentSet 3`); non-degenerate YES (`witnessSymTernaryYes`) and NO (`efNo8`) witnesses proved. | `FAITHFUL` |
| `thm:lenstra` (`main.tex:286-289`) | `integerProgram_feasible_mem_FPT`, `lenstraSolve_spec`, `lenstraSolve_sound`, `computableInFPTTime_lenstraSolve` | Source: integer linear programming instance with `p` variables. Lean: `IntegerProgram` (`Cslib.Complexity.IntegerProgram`) parameterized by `IntegerProgram.numVars` under `IntegerProgram.enc`. | Source: ILP feasibility is solvable in FPT time parameterized by the number of variables `p`. Lean: `IntegerProgram.Feasible ∈ FPT IntegerProgram.enc IntegerProgram.numVars`, witnessed by `lenstraSolve` with soundness and completeness. | `Cslib.Complexity.FPT`, `IntegerProgram`, `IntegerProgram.Feasible`, `IntegerProgram.check`, `ComputableInFPTTime`. | Proved unconditionally under standard Lean axioms (dyadic shallow-cut ellipsoid + integer LLL + branch-and-bound tree); feasible (`witnessILPFeasible`) and LP-feasible integer-infeasible (`witnessILPInfeasible`) witnesses proved. | `FAITHFUL` |
| `thm:ILP_VC` (`main.tex:291-294`) | `boundedUtilityEFGraphical_mem_FPT_vc`, `efGraphical_mem_FPT_vc_distinct`, `findEFByVertexCover_spec`, `computableInFPTTime_findEFByVertexCover` | Source: graphical allocation instance with bounded number of distinct utilities, parameterized by vertex cover number. Lean: `BoundedUtilityEFGraphical b` parameterized by `vertexCoverNumber` (for every fixed `b : ℕ`), and combined `EFGraphical` parameterized by `vertexCoverNumber + distinctUtilities.card`. | Source: deciding and constructing an EF allocation admits an FPT algorithm parameterized by vertex cover number. Lean: membership in `Cslib.Complexity.FPT` plus constructive FPT solver `findEFByVertexCover` returning an encoded EF orientation iff one exists. | `Cslib.Complexity.FPT`, `Cslib.Complexity.Graph.vertexCoverNum`, `BoundedUtilityEFGraphical`, `EFGraphical`, `findEFByVertexCover`. | Reuses canonical `Cslib` `vertexCoverNum`; handles arbitrary asymmetric graphical valuations via two-sided signatures and exact Lemma 2 additive thresholds; verified on `witnessAsymmetricEF`. | `FAITHFUL` |
| `thm:EFXutil` (`main.tex:363-366`) | `exists_nonWasteful_isEFX_binary`, `findEFXBinary_spec`, `computableInPolyTime_findEFXBinary`, `priceOfEFXUtilBinary_eq_one` | Source: `{0, 1}`-graphical instances. Lean: abstract `I : GraphicalInstance (Fin n) ℕ` with `I.IsBinary` (and well-formed encoded instances with `0 < I.numAgents` for the poly-time algorithm). | Source: a non-wasteful EFX (hence UM) allocation always exists and is poly-time computable; Price of EFX for utilitarian welfare is `1`. Lean: universal existence + poly-time constructive `findEFXBinary` + `priceOfEFXUtilBinary = 1`. | `IsNonWasteful`, `IsEFX`, `IsUtilitarianMax`, `priceOfEFXUtilBinary`, `ComputableInPolyTime`. | Covers `n = 0` and all `n > 0` uniformly; lower bound on `priceOfEFXUtilBinary` witnessed by `k3BinaryInstance`. | `FAITHFUL` |
| `thm:pofinfinity` (`main.tex:414-417`) | `priceOfEFXUtilTernary_eq_top` | Source: `{0, 1, d}`-graphical valuations. Lean: closed equality `priceOfEFXUtilTernary = ⊤` over all `d, n : ℕ`, `I : GraphicalInstance (Fin n) ℕ`, `I.IsTernary d`. | Source: Price of EFX with respect to utilitarian welfare is `∞`. Lean: `priceOfEFXUtilTernary = ⊤` in `ℝ≥0∞`. | `priceOfEFXUtilTernary`, `starTernaryInstance`, `IsTernary`, `IsEFX`, `utilitarianWelfare`. | Star-graph witness family `starTernaryInstance d` achieves ratio `≥ d^2 / (2d - 1) → ∞`; zero `0 / 0` or `∞` artifact. | `FAITHFUL` |
| `thm:utilhard` (`main.tex:428-430`) | `umEFXGraphical_npHard` | Source: graphical valuation instances (`UM+EFX`). Lean: `UMEFXGraphical` under `encGraphicalInstance`. | Source: deciding existence of a utilitarian-maximizing EFX allocation is NP-hard. Lean: `NPHard encGraphicalInstance UMEFXGraphical`. | `Cslib.Complexity.NPHard`, `UMEFXGraphical`, `IsEFX`, `IsUtilitarianMax`, `umEFXReduce`. | Exact `Cslib` Karp reduction from `RegularMCIS 8` using `(8, 9)` on `(w_i^2, w_i^3)` (see Formalization Notes below); YES (`witnessK3Binary`) and NO (`umEFXNo`) witnesses proved. | `FAITHFUL` |
| Corollary 12 (`main.tex:468-470`) | `efxUtilAtLeast_npHard` | Source: graphical valuation instance and utilitarian welfare threshold `w` (`UM/EFX`). Lean: `EFXUtilAtLeast` on `EncodedGraphicalInstance × ℕ` under `encPair encGraphicalInstance encNat`. | Source: deciding existence of an EFX allocation with utilitarian welfare at least `w` is NP-hard. Lean: `NPHard (encPair encGraphicalInstance encNat) EFXUtilAtLeast`. | `Cslib.Complexity.NPHard`, `EFXUtilAtLeast`, `maxUtilSum`, `efxUtilAtLeastReduce`. | Reduces `UMEFXGraphical` to `(I, maxUtilSum I)` in polynomial time; non-degenerate witness `(witnessK3Binary, 3) ∈ EFXUtilAtLeast`. | `FAITHFUL` |
| `thm:egalhard` (`main.tex:478-480`) | `efxEgalAtLeast_npHard` | Source: graphical valuation instance and egalitarian welfare threshold `d` (`EM/EFX`). Lean: `EFXEgalAtLeast` on `EncodedGraphicalInstance × ℕ` under `encPair encGraphicalInstance encNat`. | Source: deciding existence of an EFX allocation with egalitarian welfare at least `d` is NP-hard. Lean: `NPHard (encPair encGraphicalInstance encNat) EFXEgalAtLeast`. | `Cslib.Complexity.NPHard`, `EFXEgalAtLeast`, `egalitarianWelfare`, `efxEgalAtLeastReduce`. | Reduces `RegularMCIS 8` via `efHardBuild` with threshold `d = 8`; non-degenerate witness `(witnessK3Binary, 1) ∈ EFXEgalAtLeast`. | `FAITHFUL` |
| `cor:Egalone` (`main.tex:498-501`) | `priceOfEFXEgalBinary_eq_one` | Source: `{0, 1}`-graphical instances. Lean: closed equality `priceOfEFXEgalBinary = 1` over all `n`, `I : GraphicalInstance (Fin n) ℕ`, `I.IsBinary`. | Source: Price of EFX with respect to egalitarian welfare is `1`. Lean: `priceOfEFXEgalBinary = 1` in `ℝ≥0∞`. | `priceOfEFXEgalBinary`, `egalitarianWelfare`, `IsEgalitarianMax`, `IsEFX`. | Proved via `exists_efx_all_welfare_binary`; lower bound strictly witnessed by `k3BinaryInstance` (`egalitarianWelfare = 1 > 0`). | `FAITHFUL` |
| `cor:Nashone` (`main.tex:510-513`) | `priceOfEFXNashBinary_eq_one` | Source: `{0, 1}`-graphical instances. Lean: closed equality `priceOfEFXNashBinary = 1` over all `n`, `I : GraphicalInstance (Fin n) ℕ`, `I.IsBinary`. | Source: Price of EFX with respect to Nash welfare is `1`. Lean: `priceOfEFXNashBinary = 1` in `ℝ≥0∞`. | `priceOfEFXNashBinary`, `nashWelfare`, `nashProduct`, `IsNashMax`, `IsEFX`. | Proved via `exists_efx_all_welfare_binary`; lower bound strictly witnessed by `k3BinaryInstance` (`nashWelfare = 1 > 0`). | `FAITHFUL` |
| Corollary 16 (`main.tex:526-528`) | `exists_efx_all_welfare_binary`, `findEFXAllWelfareBinary_spec`, `computableInPolyTime_findEFXAllWelfareBinary` | Source: `{0, 1}`-graphical instances. Lean: abstract `I : GraphicalInstance (Fin n) ℕ` with `I.IsBinary` (and well-formed encoded instances with `0 < I.numAgents` for the poly-time algorithm). | Source: an EFX allocation simultaneously maximizing Utilitarian, Egalitarian, and Nash welfare always exists and is poly-time computable. Lean: universal existence + poly-time constructive `findEFXAllWelfareBinary` attaining all five properties (`IsNonWasteful`, `IsEFX`, `IsUtilitarianMax`, `IsEgalitarianMax`, `IsNashMax`). | `findEFXAllWelfareBinary`, `balanceBinaryOwners`, `ComputableInPolyTime`, `IsEFX`, `IsUtilitarianMax`, `IsEgalitarianMax`, `IsNashMax`. | Proved completely self-contained via augmenting-path utility balancing + Lorenz dominance (`egalitarian_and_nash_max_of_lorenz`), without needing external leximin/Nash citations. | `FAITHFUL` |

## Formalization Notes

All 16 theorem, lemma, and corollary statements in `arXiv:2410.14272` hold verbatim as stated. Two
intermediate proof details in the source preprint required slight adjustments during formalization
to complete the proofs:

1. **Gadget edge weight in the proof of `thm:utilhard` (`main.tex:434, 458`, `arXiv:2410.14272`):**
   In the reduction from `d`-regular MCIS to `UM+EFX`, the construction in `main.tex:434` sets the
   edge `(w_i^2, w_i^3)` to be valued symmetrically at `(d, d)` by both `w_i^2` and `w_i^3`, and
   `main.tex:458` then deduces that every utilitarian-maximizing allocation must assign
   `(w_i^2, w_i^3)` to `w_i^3`. Under symmetric `(d, d)` weights, assigning `(w_i^2, w_i^3)` to
   `w_i^2` achieves the same utilitarian contribution `d`, allowing `w_i^2` to reach utility
   `d + 1` without taking any edge from `V_i` and yielding a `UM+EFX` allocation even on MCIS
   NO-instances. This is witnessed on a `2`-regular `K₃` NO-instance (`V₀ = {0, 1}`, `V₁ = {2}`) by
   `Papers.arxiv_2410_14272.umEFX_symmetric_gadget_spurious_yes`. Raising `w_i^3`'s valuation of
   `(w_i^2, w_i^3)` from `d` to `d + 1` (using `(8, 9)` in `WelfareHardness.umEFXBuild`) forces
   `(w_i^2, w_i^3) ↦ w_i^3` under utilitarian optimality while preserving the forward direction
   (`w_i^3` already receives `(w_i^2, w_i^3)` and is envy-free); elimination of the spurious
   solution on the same `K₃` NO-instance is certified by
   `Papers.arxiv_2410_14272.umEFX_repaired_gadget_no`.

2. **Type signatures and good orientations in the proof of `thm:ILP_VC` (`main.tex:298-308`,
   `arXiv:2410.14272`):**
   For general (potentially asymmetric) graphical instances, grouping independent-set vertices
   `v ∈ V \ S` by two-sided valuation signatures `s ↦ edgeValBetween I v s` (`Option (ℕ × ℕ)`)
   ensures that `crossUtil j τ mask` is genuinely constant on each type `τ` while keeping the
   number of types bounded by `(1 + |B|²)^k`, and defining good orientations via the exact Lemma 2
   additive threshold `typeSelfUtil τ mask ≥ typeMaxSelf τ` captures EF orientations in which an
   agent reaches `v_i^{max}` by summing multiple lower-valued incident edges. Both adjustments keep
   the ILP variable count bounded by a computable function of `k = |S|` and `|B|`, proving
   `thm:ILP_VC` verbatim.
