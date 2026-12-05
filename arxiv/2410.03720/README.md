# NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs

Formalization in Lean 4 of Zhixiao Xiong, Fangyu Zong, Huigen Ye, and Hua Xu,
*"NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs"*
(`arXiv:2410.03720v1`).

## Formalization Notes

The notes below record mathematical and algorithmic discrepancies identified in `Zhixiao Xiong,
Fangyu Zong, Huigen Ye, Hua Xu`, *"NeuralQP: A General Hypergraph-based Optimization Framework
for Large-scale QCQPs"* (`arXiv:2410.03720v1`, `main.tex`),
together with formal counterexamples and repairs proved under standard Lean axioms in
[`Papers/arxiv-2410.03720/Errata.lean`](Papers/arxiv_2410_03720/Errata.lean).

1. **Practical steplength condition is unbounded above and can exit the strict interior (`main.tex:731, 852, 856`)**
   - *Source discrepancy*: Eq. (28) (`main.tex:731`) and the
     nodewise formulation in Appendix B.3 (`main.tex:852, 856`) define the step size `α` as the
     maximum over `α ∈ (0, ∞)` satisfying pairwise complementarity-product nonnegativity
     `(xᵢ + α Δxᵢ)(zᵢ + α Δzᵢ) ≥ 0` and `(yⱼ + α Δyⱼ)(wⱼ + α Δwⱼ) ≥ 0`, followed by scaling
     `0.99 α`. When `Δxᵢ < 0` and `Δzᵢ < 0` simultaneously, this product becomes positive again
     for sufficiently large `α`, so the set (`qpProductStepSet`) is unbounded above (no maximum
     exists) and large elements push `x + 0.99 α Δx` and `z + 0.99 α Δz` negative. Notice also
     that `main.tex:856` mixes index `i` inside the constraint-level equation for `\tilde{α}ⱼ`.
   - *Counterexample & repair*:
     `Papers.arxiv_2410_03720.erratum_steplength_unbounded_and_exits_interior` exhibits a
     `1 × 1` convex `QPInstance` (`I.Q.PosSemidef`) and strictly interior iterate `it` where
     `Set.Ici (8 : ℝ) ⊆ qpProductStepSet`, `¬ BddAbove (qpProductStepSet ...)`, and `α = 10`
     drives both `x + 0.99 α dx < 0` and `z + 0.99 α dz < 0`, whereas the repaired unit-capped
     coordinatewise boundary step `qpPositivityStep` (`min (min 1 (stepToBoundary ...)) ...` in
     `qpIPMStepWithMu`) preserves strict positivity across all steps (`isInterior_qpIPMIter`).

2. **Uniform `UniEGNN` IPM simulation fails on sparse zero-row `varRelHypergraph` and mismatches output nodes (`main.tex:207-215, 261, 266, 808-871`)**
   - *Source discrepancy*: Constructing `H(I)` by adding hyperedges only for nonzero terms
     (`varRelHypergraph I.toQCQP`, `main.tex:207-215`) leaves a constraint vertex `.constraint k`
     with empty hyperedge neighborhood whenever constraint row `k` is identically zero (`A k = 0`),
     so any `UniEGNNNet` ignores objective perturbations on `I.c` at `.constraint k`, whereas
     Algorithm 2 couples all nodes via the global positivity steplength `α`
     (`qpPositivityStep`). Additionally, Lemma 1 (`main.tex:261`) writes that the
     CG output `Δy` resides on variable nodes, whereas the proof (`main.tex:808`) and downstream
     steps read `Δy` on constraint nodes.
   - *Counterexample & repair*:
     `Papers.arxiv_2410_03720.erratum_sparse_vrh_no_uniform_uniEGNNNet_ipm` constructs two
     `1 × 1` convex `QPInstance`s (`A = 0`, differing only in `c`) where every `UniEGNNNet` maps
     `.constraint 0` identically while `qpIPMStepWithMu` produces distinct `y'` values. Using the
     structural hypergraph `fullVarRelHypergraph n m` (`HypergraphRep.lean`) with edge-weight
     features and reading `Δy` on `.constraint` nodes restores uniform simulation
     (`exists_uniEGNNNet_eq_qpCGOutput`, `exists_uniEGNNNet_eq_qpIPMIter`).

3. **Missing primal inverse and wrong scaling/signs in Lemma 1 / IPM proofs (`main.tex:814, 820, 844`)**
   - *Source discrepancy*: In Appendix B.3, Line 1 (`main.tex:814`) writes
     `h₆ = -x + (X⁻¹ Z + h₅)(h₃ - h₁ + h₄ - h₂ X)` instead of
     `-x + (X⁻¹ Z + Q)⁻¹ (c - Aᵀ y + Q x - μ X⁻¹ e)`, omitting the inverse `⁻¹` and multiplying
     `μ e` by `X` rather than `X⁻¹` (the `+ μ X e` factor also appears in `main.tex:844`), and
     subsequently writes `p = b + h₇ - h₈ Y⁻¹` instead of `b + h₇ + h₈ Y⁻¹`; Line 5
     (`main.tex:820`) similarly writes `h₃ = (X⁻¹ Z + h₂) h₁` instead of `(X⁻¹ Z + Q)⁻¹ (Aᵀ p)`.
   - *Counterexample & repair*:
     `Papers.arxiv_2410_03720.erratum_innerCG_missing_inv_main_tex_814_820` separates literal
     `h6Lit` and `pLit` from the repaired `h6Fix` and `qpSchurRhs`, and checks `(X⁻¹ Z + Q) (Aᵀ p)`
     vs `(X⁻¹ Z + Q)⁻¹ (Aᵀ p)` on a `1 × 1` convex QP. `qpDeltaX` and
     `EquivalenceProofs.innerCGSolveSim` compute `(X⁻¹ Z + Q)⁻¹ *ᵥ ...`, `μ / xᵢ`, and
     `+ μ / yⱼ`.

4. **Inverted diagonal scaling in nonlinear slack recovery (`main.tex:577`)**
   - *Source discrepancy*: `main.tex:577` writes `Δw = W⁻¹ Y (γ - Δy)`, which contradicts the
     symmetrized second block row `-W⁻¹ Y Δw - Δy = -γ` (`main.tex:554`) and the reduced Schur
     complement `W Y⁻¹` (`main.tex:585, 594`).
   - *Counterexample & repair*:
     `Papers.arxiv_2410_03720.erratum_symNewton_slack_recovery_main_tex_577` shows that
     `W⁻¹ Y (γ - Δy)` fails `IsNLPSymNewtonSystem` while `W Y⁻¹ (γ - Δy)` satisfies it
     (`isNLPSymNewtonSystem_iff_isNLPReducedKKT`).

5. **Reversed QP constraint inequality direction (`main.tex:627`)**
   - *Source discrepancy*: The coordinatewise QP formulation at `main.tex:627` writes
     `Aⱼ x ≤ bⱼ`, reversing the standard `A x ≥ b` convention used throughout `main.tex:617` and
     the barrier slack formulation `A x - w = b, w ≥ 0` (`main.tex:641`).
   - *Counterexample & repair*:
     `Papers.arxiv_2410_03720.erratum_qp_constraint_sign_main_tex_627` demonstrates a `1 × 1`
     instance where `A x ≤ b` holds at `![0]` while `QPInstance.IsFeasible` (`A x ≥ b`) and
     `I.toQCQP.IsContFeasible` both fail at `![0]` and both hold at `![1]`.

6. **Transposed matrix `-Qᵀ y` in alternative primal RHS (`main.tex:719`)**
   - *Source discrepancy*: Eq. (26) (`main.tex:719`) prints `-Qᵀ y` instead of `-Aᵀ y` in the
     alternative primal right-hand side after eliminating `Δy`.
   - *Counterexample & repair*:
     `Papers.arxiv_2410_03720.erratum_altPrimalRhs_main_tex_719` exhibits a `1 × 1` interior QP
     where the literal `-Qᵀ y` expression gives a distinct RHS whose primal solve fails
     `IsQPReducedKKT`, whereas the repaired `qpAltPrimalRhs` (`-Aᵀ y`) satisfies
     `isQPReducedKKT_iff_altPrimal`.

7. **Permuted iterate-direction pairing in QP IPM updates (`main.tex:725, 738, 785`)**
   - *Source discrepancy*: Eqs. (27) and (29) (`main.tex:725, 738`) and Line 8 of Algorithm 2
     (`main.tex:785`) update `(x, w, y, z) ← (x, w, y, z) + (0.99) α (Δx, Δy, Δz, Δw)`,
     pairing `w` with `Δy`, `y` with `Δz`, and `z` with `Δw`.
   - *Counterexample & repair*:
     `Papers.arxiv_2410_03720.erratum_ipm_permuted_direction_main_tex_725` verifies that
     `y + α Δz` disagrees with `y + α Δy` for every `α ≠ 0` on a concrete `1 × 1` convex QP.
     `qpIPMStepWithMu` updates each variable along its matching Newton component (consistent with
     `main.tex:867`).

8. **Omitted item summation in QMKP knapsack constraint (`main.tex:891`)**
   - *Source discrepancy*: Appendix C.1 (`main.tex:891`) displays the knapsack inequality as
     `aᵢᵏ xᵢ ≤ bᵏ` without summing over `i ∈ N`, which is weaker than the multidimensional
     knapsack constraint `∑_{i ∈ N} aᵢᵏ xᵢ ≤ bᵏ` paired with `bᵏ = (1/2) ∑_{i ∈ N} aᵢᵏ`
     (`main.tex:896`).
   - *Counterexample & repair*:
     `Papers.arxiv_2410_03720.erratum_qmkp_unsummmed_constraint_main_tex_891` shows `x = [1, 1]`
     satisfies every termwise inequality `aᵢᵏ xᵢ ≤ bᵏ` while violating the summed constraint of
     `qmkpQCQP`.

9. **Natural-number floor division vanishes and swapped loop indices in ACP partition (`main.tex:1258, 1264, 1271, 1277`)**
   - *Source discrepancy*: Algorithm 4 sets
     `l ← num_all \ s_max` (`main.tex:1264`), which evaluates to `0` whenever
     `0 < num_all < s_max` (and lines `1258, 1271, 1277` index variable `i` / `j` inconsistently
     when constructing `var_list_i` and `N_ID`).
   - *Counterexample & repair*:
     `Papers.arxiv_2410_03720.erratum_acp_nat_floor_div_zero_main_tex_1264` exhibits a `1 × 2`
     QCQP with `I.totalVarIncidences = 2`, contrasting `I.totalVarIncidences / 5 = 0` against
     `(I.totalVarIncidences + 5 - 1) / 5 = 1`, and verifies that `QCQP.acpPartition` emits a
     nonempty partition (`length ≥ 1`, block cardinality `≤ 5`) covering active variable `0`.

10. **Omitted positive-semidefiniteness, symmetry, and strict interiority hypotheses in Lemma 1 and Theorem 2 (`main.tex:261, 266`)**
    - *Source discrepancy*: `main.tex:261` and `main.tex:266` state Lemma 1 and
      Theorem 2 *"for any QP instance I = (Q, c, A, b)"* without stating
      convexity (`Q ≽ 0`) or symmetry (`Q = Qᵀ`), and `main.tex:266` omits initial strict
      interiority (`(x₀, y₀, z₀, w₀) > 0`).
    - *Counterexample & repair*:
      `Papers.arxiv_2410_03720.erratum_lemmaCG_thmIPM_omitted_hypotheses_main_tex_261_266`
      establishes necessity of all three hypotheses:
      (a) for symmetric non-PSD `Q = !![-2]` on a `1 × 1` QP, `qpSchurMatrix = 0` (`¬ PosDef`) and
      `IsQPReducedKKT` has no solution;
      (b) two skew-symmetric `2 × 1` QPs `I₁`, `I₂` with `Q₂ = -Q₁` share identical
      `varRelHypergraph`, `vrhInitVertexFeat`, and `vrhEdgeWeight` (so every `UniEGNNNet` maps
      them identically), yet have distinct `qpCGOutput` (`1 / 3 ≠ -1`) and `Q *ᵥ ![1, 1]`;
      (c) at a boundary iterate (`x₀ = 0`), `IsQPLinearizedNewton` holds while `IsQPReducedKKT`
      and `qpDeltaZ` fail.
      All CG, IPM, and `UniEGNN`/`MPNN` simulation theorems explicitly require `I.Q.PosSemidef`
      (which implies `I.Q.IsSymm`) and `it₀.IsInterior`.

## Source & Attribution

- **Title**: *NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs*
- **Author(s)**: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua Xu
- **Copyright**: Copyright © 2024 Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03720 (`arXiv:2410.03720`, formalized version `arXiv:2410.03720v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

All mathematical definitions, constructions, intermediate lemmas, algorithms, main theorems,
and formalization notes counterexamples in [`Papers/arxiv-2410.03720.lean`](Papers/arxiv_2410_03720/),
[`Papers/arxiv-2410.03720/`](.), and the two reusable domain leaves added for this work
([`PaperLib/Optimization/Convex/McCormickEnvelope.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/McCormickEnvelope.lean)
and
[`PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/ThreeTermCG.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/ThreeTermCG.lean))
are formalized and proved with zero `sorry`s **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or `megatheorem`s.

- **Deductive vs. empirical sections**: Sections 5, C.3, D.1, D.4, and E of `arXiv:2410.03720v1`
  report empirical solver benchmarks (SCIP/Gurobi objective values, wall-clock runtimes, training
  hyperparameters, and convergence plots), which are experimental evaluations rather than deductive
  claims.
- **Extended QCQP box bounds & canonical upstream carriers**: `QCQP` represents variable bounds
  via `WithBot ℝ` / `WithTop ℝ` (`l = ⊥` or `u = ⊤` for unbounded variables), so
  `QPInstance.toQCQP` encodes `x ≥ 0` faithfully (`u = ⊤`, `I.toQCQP.IsFeasible x ↔ I.IsFeasible x`),
  while McCormick relaxation and `Q-REPAIR` require `I.HasFiniteBox`. Binary cross-entropy reuses
  `Real.sigmoid` (`Mathlib.Analysis.SpecialFunctions.Sigmoid`) and
  `Optimization.CrossEntropy.bernoulliCoordLogLik` (`PaperLib.Optimization.CrossEntropy.Bernoulli`).
- **Equivalence hypotheses, fixed dimensions, and `UniEGNNNet` realization (`Lemma 1`, `Theorem 2`)**:
  As documented with counterexamples in `## Formalization Notes` (`Item 10` and `Item 2`), Lemma 1
  (`exists_uniEGNNNet_eq_qpCGOutput`, `exists_mpnnNet_eq_qpCGOutput`) and Theorem 2
  (`exists_uniEGNNNet_eq_qpIPMStep`, `exists_mpnnNet_eq_qpIPMStep`,
  `exists_uniEGNNNet_eq_qpIPMIter`, `exists_mpnnNet_eq_qpIPMIter`) explicitly require
  `[NeZero n] [NeZero m]`, `I.Q.PosSemidef` (implying `I.Q.IsSymm`), and strict interiority
  `it₀.IsInterior`, operate on the structural `3`-uniform hypergraph `fullVarRelHypergraph n m`
  (reading `Δy` on `.constraint` nodes), and instantiate `UniEGNNNet` using general real-valued
  `SUM`+`MEAN` update maps (`uniEGNNSumMeanLayer`) and bounded-cardinality power-sum minimum
  decoding (`decodeMultisetInf`, matching Appendix B.3's exact inversion/division/`min` node
  operations rather than finite-width LeakyReLU `uniEGNNMLPLayer` MLPs). In all of these
  theorems, the problem dimensions `(n, m)` (and the iteration count `t` in
  `exists_uniEGNNNet_eq_qpIPMIter` and `exists_mpnnNet_eq_qpIPMIter`) are fixed outside the
  existential quantifier (`∃ net` / `∃ mpnn`), so the hidden dimension `vrhHiddenDim n m 12` and
  the network depth depend on `n`, `m`, and `t`.
- **Subproblem solver contract (`PNO`)**: The small-scale neighborhood subproblem solver `SEARCH` in
  Algorithms 5–6 is modeled contractually via `IsImprovingSubproblemSolver`, which requires
  subproblem feasibility whenever `(Uᶜ, x)` is nonempty (including repaired infeasible crossover
  candidates) and non-worsening objective when `x` is feasible (`exists_improvingSubproblemSolver`,
  with a computable binary coupling witness in `exists_crossoverAndRepair_and_pnoRound_witness`).

## Module Architecture

### Reusable Mathematical Foundations (`PaperLib/`)

- [`PaperLib/Optimization/Convex/McCormickEnvelope.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/McCormickEnvelope.lean):
  bilinear McCormick envelope bounds (`Optimization.IsMcCormickProduct`,
  `Optimization.mccormickBoxMin`, `Optimization.mccormickBoxMax`), box-monotonicity lemmas,
  Al-Khayyal–Falk convex-hull equivalence, and tightness witnesses.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/ThreeTermCG.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/ThreeTermCG.lean):
  negative-residual Hestenes–Stiefel conjugate gradient (`Matrix.hestenesStiefelNegResIter`),
  Krylov subspace orthogonality and residual characterization, finite-step convergence on positive
  definite matrices (`Matrix.mulVec_hestenesStiefelIter_x_of_card_le`), and a non-diagonal `2 × 2`
  witness.

Reused upstream canonical carriers: `Mathlib.Analysis.SpecialFunctions.Sigmoid` (`Real.sigmoid`),
`PaperLib.Optimization.CrossEntropy.Bernoulli`
(`Optimization.CrossEntropy.bernoulliCoordLogLik`), `PaperLib.Combinatorics.Hypergraph.Defs`
(`Hypergraph`, `Hypergraph.leviGraph`), `PaperLib.Optimization.IntegerProgramming.BlockFixing`
(`IsBinary`, `IsBinaryVec`), `PaperLib.Optimization.InteriorPoint.StandardFormQP`
(`ipmScalingDiag`, `ipmScalingInvDiag`, `stepToBoundary`),
`PaperLib.NumericalAnalysis.NeuralNetwork.Defs` (`NeuralNetwork.ANN`), and
`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient` (`Matrix.cgIterate`).

### Paper Modules (`Papers/arxiv-2410.03720/`)

- [`Defs.lean`](Papers/arxiv_2410_03720/Defs.lean): `ObjectiveSense`, `QCQP` (`WithBot ℝ` / `WithTop ℝ` box bounds,
  `HasFiniteBox`, `lowerVal`, `upperVal`), `QPInstance`, `QPInstance.toQCQP`, benchmark families
  `qmkpQCQP` and `randQCP`, binary cross-entropy loss `bceWithLogitsLoss` (via `Real.sigmoid` and
  `bernoulliCoordLogLik`), hypergraph `incidenceMatrix`, `IsBipartiteHypergraph`,
  `interNeighborRel`, `hyperedgeNeighborhood`, `vertexNeighborhood`, and star expansion
  (`Hypergraph.leviGraph`).
- [`HypergraphRep.lean`](Papers/arxiv_2410_03720/HypergraphRep.lean): variable relational hypergraphs (`VRHVertex`,
  `voHyperedges`, `vcHyperedges`, `varRelHypergraph`, `fullVarRelHypergraph`), `3`-uniformity,
  bipartiteness, edge weights, 6-dimensional initial node features `vrhInitVertexFeat`, and
  lossless injectivity on symmetric QCQPs (`varRelHypergraph_injective_of_isSymmetric`).
- [`NeighborhoodOptimization.lean`](Papers/arxiv_2410_03720/NeighborhoodOptimization.lean): fixed-variable subproblems,
  McCormick relaxation soundness on `HasFiniteBox`, `Q-REPAIR` bounds (`qRepairConstraintLB`,
  `qRepairSignedConstraintLB`, `qRepairLoop` over linear `{j}` and quadratic `{j, k}` supports),
  dense/`ACP`/adaptive partitions (`denseVarPartition`, `QCQP.acpPartition`,
  `QCQP.adaptivePartition`), `crossoverCandidate`, feasibility-restoring `crossoverAndRepair`, and
  Parallel Neighborhood Optimization (`pnoRound`, `pnoIter`).
- [`InteriorPoint.lean`](Papers/arxiv_2410_03720/InteriorPoint.lean): nonlinear and QP logarithmic-barrier KKT and
  Newton reductions (`IsNLPBarrierKKT`, `IsNLPNewtonSystem`, `IsNLPReducedKKT`, `IsQPBarrierKKT`,
  `IsQPReducedKKT`), Schur-complement CG (`qpCGIter`, `qpCGOutput`,
  `qpCGOutput_solves_reducedKKT`), positivity step `qpPositivityStep`, and damped IPM trajectory
  (`qpIPMIter`, `isInterior_qpIPMIter`, `qpIPMIter_solves_reducedKKT`).
- [`UniEGNN.lean`](Papers/arxiv_2410_03720/UniEGNN.lean): `UniGNNLayer`, `UniEGNNLayer`, `uniEGNNSumMeanLayer`,
  `uniEGNNMLPLayer`, `UniEGNNNet`, `MPNNLayer`, `MPNNNet`, isolated-vertex invariance, and
  bipartite star-expansion MPNN simulation (`exists_leviGraph_mpnnNet_eq_uniEGNNNet`).
- [`VRHWorkspace.lean`](Papers/arxiv_2410_03720/VRHWorkspace.lean): bounded-cardinality power-sum multiset decoding
  (`multiset_eq_of_pow_sum_eq`, `decodeMultisetInf`), role-degree uniformity on
  `fullVarRelHypergraph`, `VRHWorkspace`, and the `VRHSimulates` register-machine abstraction.
- [`VRHSimulation.lean`](Papers/arxiv_2410_03720/VRHSimulation.lean): primitive `SUM`+`MEAN` `UniEGNNLayer` implementations
  for local updates, `A *ᵥ`, `Aᵀ *ᵥ`, `c`, `Q *ᵥ`, global inner products, minima, and
  broadcasts on `fullVarRelHypergraph`.
- [`EquivalenceProofs.lean`](Papers/arxiv_2410_03720/EquivalenceProofs.lean): finite-depth `SUM`+`MEAN` `UniEGNNNet` and
  Levi-graph `MPNNNet` realizations of conjugate gradient (`exists_uniEGNNNet_eq_qpCGOutput`,
  `exists_mpnnNet_eq_qpCGOutput`), single-step IPM (`exists_uniEGNNNet_eq_qpIPMStep`), full
  `t`-step IPM (`exists_uniEGNNNet_eq_qpIPMIter`, `exists_mpnnNet_eq_qpIPMIter`), and a concrete
  non-diagonal `2 × 2` witness (`exists_nondiag_qpIPMIter_uniEGNNNet_witness`).
- [`Errata.lean`](Papers/arxiv_2410_03720/Errata.lean) & `## Formalization Notes`: formal counterexamples and repairs for
  source statement discrepancies in `arXiv:2410.03720v1`.

## Source-to-Lean Correspondence

| Paper Location | Mathematical Subject | Lean Declaration(s) |
|:--- |:--- |:--- |
| Sec. 2.1, App. A (`eq:qp`) | QCQP formulation (`WithBot`/`WithTop` box bounds), PSD convexity, MIQCP/BQCP | `QCQP`, `QCQP.convexOn_evalObj_of_posSemidef`, `QCQP.convex_contFeasibleSet_of_posSemidef`, `QCQP.IsMIQCP`, `QCQP.IsBQCP` |
| Sec. 2.3 (`eq:McCormick`) | Bilinear McCormick relaxation & convex hull | `Optimization.IsMcCormickProduct`, `Optimization.mccormickPolyhedron_eq_convexHull`, `Optimization.mccormickBoxMin`, `Optimization.mccormickBoxMax` |
| Sec. 2.4 (`Defs. 1–3`, `eq:UniGNN`) | Inter-neighbor relation, neighborhoods, Levi star expansion, `UniGNN` | `incidenceMatrix`, `IsBipartiteHypergraph`, `interNeighborRel`, `hyperedgeNeighborhood`, `vertexNeighborhood`, `leviGraph_adj_inl_inr_iff_mem_interNeighborRel`, `UniGNNLayer` |
| Sec. 3.1 (`Defs. 4–8`) | Variable relational hypergraph & lossless injectivity | `VRHVertex`, `voHyperedges`, `vcHyperedges`, `varRelHypergraph`, `fullVarRelHypergraph`, `vrhInitVertexFeat`, `varRelHypergraph_injective_of_isSymmetric` |
| Sec. 3.2 (`eq:UniEGNN`, `Lemma 1`, `Theorem 2`) | `UniEGNN` (`SUM`+`MEAN`), star-expansion `MPNN`, CG & IPM equivalence (under `Q.PosSemidef`, `it₀.IsInterior`, `fullVarRelHypergraph`) | `UniEGNNNet`, `MPNNNet`, `exists_leviGraph_mpnnNet_eq_uniEGNNNet`, `exists_uniEGNNNet_eq_qpCGOutput`, `exists_mpnnNet_eq_qpCGOutput`, `exists_uniEGNNNet_eq_qpIPMIter`, `exists_mpnnNet_eq_qpIPMIter` |
| Sec. 4.2, App. F (`eq:qrepair`, `Algs. 3–6`) | `Q-REPAIR`, dense/`ACP`/adaptive partitions, crossover, `PNO` | `qRepairConstraintLB`, `qRepairSignedConstraintLB`, `constraintTermSupports`, `qRepairLoop`, `qRepairSignedConstraintLB_qRepairLoop_le`, `denseVarPartition`, `QCQP.acpPartition`, `QCQP.adaptivePartition`, `crossoverPoint`, `crossoverCandidate`, `crossoverAndRepair`, `isFeasible_crossoverAndRepair`, `pnoRound`, `pnoIter`, `pnoRound_sound`, `isBetterOrEqual_pnoIter_of_le` |
| App. B.1–B.2 (`Eqs. 5–26`, `Algs. 1–2`) | Barrier KKT, Schur-complement CG, boundary stepsize, damped IPM | `IsNLPBarrierKKT`, `IsNLPReducedKKT`, `QPIterate`, `IsQPReducedKKT`, `qpSchurMatrix`, `isQPReducedKKT_iff_schur`, `qpCGOutput_solves_reducedKKT`, `qpPositivityStep`, `qpIPMIter`, `isInterior_qpIPMIter`, `qpIPMIter_solves_reducedKKT` |
| App. B.3 | `UniEGNN` simulation proofs | `multiset_eq_of_pow_sum_eq`, `decodeMultisetInf`, `VRHSimulates`, `vrhSimulates_local`, `vrhSimulates_mulVecA`, `vrhSimulates_mulVecAT`, `vrhSimulates_mulVecQ`, `exists_nondiag_qpIPMIter_uniEGNNNet_witness` |
| App. C.1–C.2, D.2–D.3 | QMKP, RandQCP, BCEWithLogits, LeakyReLU MLP | `qmkpQCQP`, `qmkpBalancedRhs`, `randQCP`, `isFeasible_zero_qmkpQCQP_balanced`, `isFeasible_single_randQCP`, `bceWithLogitsLoss`, `leakyReLU`, `uniEGNNMLPLayer` |
