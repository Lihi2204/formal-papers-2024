# Recurrence and Transience for Non-Archimedean and Directed Graphs (`arXiv:2406.17344`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Matthias Keller and Anna Muranova's paper on non-Archimedean weighted graphs, their associated directed real random walks, and recurrence/transience characterizations via normalized capacity reciprocals.

## Formalization Notes

All items below concern compiled mathematical statements in `main.tex` (`arXiv:2406.17344`, Matthias Keller and Anna Muranova, *"Recurrence and transience for non-Archimedean and directed graphs"*). Each note documents a case where the literal statement in `main.tex` admits a counterexample under the paper's stated hypotheses, gives the compiling Lean counterexample constructed inside `namespace Papers.arxiv_2406_17344`, and identifies the sharpened hypothesis under which the intended statement holds.

### 1. Renormalized Dirichlet Problem on Full Finite Graphs (Section 2.1, Lemma 2.4)

- **Source location**: `main.tex`, Lemma 2.4 (`\label{lem:RenDP}`, lines 260–267; paper cites Fischer–Keller–Muranova–Nicolussi, Lemma 2.5 and 4.5).
- **Note**: Under the standing assumption in Section 2.1 (line 175) that $V$ is at most countable, finite graphs $V$ are permitted, and Lemma 2.4 assumes only that $K \subseteq V$ is finite and connected with $a \in K$. When $K = V$, the exterior boundary $V \setminus K$ is empty: the constant function $v \equiv 1$ solves `(DP)` with $\Delta v(a) = 0$ (so $\Delta_K 1 = 0$), and the divergence theorem gives $\sum_{x \in V} b(x)\Delta_K f(x) = 0$ for all $f$, so $\Delta_K \widetilde{v} = 1_a$ has no solution and $\Delta_K$ is not invertible.
- **Lean counterexamples** (`Papers/arxiv_2406_17344/DirichletProblem.lean`):
  - `not_bijective_restrictLaplacian_univ_fin2` and `not_exists_renormDirichlet_univ_fin2` on the connected unit-weight 2-vertex graph `fin2UnitGraph : Fin 2 → Fin 2 → ℝ` with `Kset = Set.univ`.
- **Amended formalization**: `dirichletSol_laplacian_pos`, `restrictLaplacian_bijective`, `restrictLaplacianLinearEquiv`, `existsUnique_renormDirichlet`, and `renormDirichletSol_eq_symm` include the proper-subset hypothesis `Kset ≠ Set.univ` (automatically satisfied on infinite graphs).

### 2. Vertex-Independence of Effective Capacity over Order-Incomplete Fields (Section 2.1, Theorem 2.9)

- **Source location**: `main.tex`, Theorem 2.9 (`\label{Thm::ind}`, lines 319–321; paper cites Fischer–Keller–Muranova–Nicolussi, Theorem 2.9).
- **Note**: Theorem 2.9 asserts over any ordered field $\mathbb{K}$ that if $\mathrm{cap}(a)$ exists for some $a \in V$, then $\mathrm{cap}(x)$ exists for all $x \in V$. When $\mathbb{K}$ is not order-/Cauchy-complete (such as $\mathbb{K} = \mathbb{Q}$), monotonicity and boundedness of $(\mathrm{cap}_{K_n}(x))$ preserve the Cauchy property across vertices, but limits in $\mathbb{K}$ may exist at one vertex and fail to exist at another. Choosing edge resistances on $V = \mathbb{Z}$ over $\mathbb{Q}$ so that the left and right series resistances from $0$ converge in $\mathbb{R}$ to $2 - \sqrt{2}$ and $2 + \sqrt{2}$ yields $\mathrm{cap}_{K_n}(0) \to 2 \in \mathbb{Q}$ while $\mathrm{cap}_{K_n}(1) \to (-4 + 8\sqrt{2})/7 \notin \mathbb{Q}$ along $K_n = [-(n+1), n+2] \cap \mathbb{Z}$.
- **Lean counterexample** (`Papers/arxiv_2406_17344/RatCounterexample.lean`):
  - `exists_rat_graph_hasEffectiveCapacity_not_forall`.
- **Repaired formalization** (`Papers/arxiv_2406_17344/Capacity.lean`):
  - `hasEffectiveCapacity_and_eq_zero_of_eq_zero` proves unconditional transfer when $\mathrm{cap}(a) = 0$;
  - `isCauchy_capFin_of_hasEffectiveCapacity` proves Cauchy transfer over arbitrary ordered fields;
  - `hasEffectiveCapacity_of_hasEffectiveCapacity` proves full limit transfer under `[CompleteSpace K]`.

### 3. Eventual Constancy of `ρ` along Convergent Sequences on Archimedean Fields (Section 3.1, Lemma 3.3(4))

- **Source location**: `main.tex`, Lemma 3.3(4) (`\label{lem::mapProp}`, lines 470–481).
- **Note**: Section 2.1 introduces arbitrary ordered fields $\mathbb{K}$ (and line 500 explicitly considers $\mathbb{K} = \mathbb{R}$), while Lemma 3.3(4) states that if $(k_n)$ converges to $k$ in $\mathbb{K}$, then $(\rho(k_n))$ is eventually constant in $\mathbb{R}$. Over an Archimedean field such as $\mathbb{K} = \mathbb{R}$, $\rho$ is the identity on $\mathbb{R}$, so $k_n = (n+1)^{-1} \to 0$ has $\rho(k_n) = (n+1)^{-1} \neq 0$ for all $n$.
- **Lean counterexamples**:
  - `exists_real_tendsto_not_eventually_realPart_eq` (`Papers/arxiv_2406_17344/RealTransitionMatrix.lean`);
  - `ValuationSubring.exists_tendsto_real_not_eventually_standardPartHom_eq` (`PaperLib/FieldTheory/RealClosure/OrderConvexValuation/StandardPart.lean`).
- **Amended formalization**: `tendsto_realPart` (`ValuationSubring.tendsto_standardPartHom`) proves continuity of $\rho$ for all ordered fields, while `eventually_realPart_eq_of_not_archimedean` (`ValuationSubring.eventually_standardPartHom_eq_of_not_archimedean`) proves eventual constancy under `¬ Archimedean K`.

### 4. Intermediate-Vertex Weight Condition in Path Equivalence and Strongly Connected Components (Section 3.2, Theorem 3.9(c), Definition 3.11, Corollary 3.12)

- **Source location**: `main.tex`, Theorem 3.9(c) (`\label{thm::bxby}`, lines 607–610), Definition 3.11 (`\label{def::StronglyCCGr}`, lines 666–672), and Corollary 3.12 (`\label{Corollary:classesb(x)}`, lines 674–676).
- **Note**: Theorem 3.9(c) writes $b(x_i, x_{i+1}) \simeq b(x)$ (comparing every edge along the path to the endpoint vertex weight $b(x)$ rather than to the local intermediate vertex weight $b(x_i)$), and Definition 3.11 / Corollary 3.12 write $b(x) \simeq b(x_i, x_{i+1}) \simeq b(y)$ without bounding intermediate vertex weights $b(x_i)$. If an intermediate vertex $x_i$ carries an incident edge of infinitely larger weight ($b(x_i) \gg b(x)$), then $b(x_i, x_{i+1}) \simeq b(x) \simeq b(y)$ holds while $\pi_U^b(x_i, x_{i+1}) = 0$, so $x \not\to y$. For instance, on $V = \{0,1,2,3\}$ over `Hyperreal` with $U = V$, $b(0,1) = b(1,2) = 1$, and $b(1,3) = \varepsilon^{-1}$, we have $b(0) = b(2) = 1$, the path $(0,1,2)$ satisfies $b(x_i, x_{i+1}) = 1 \simeq b(0) \simeq b(2)$, yet $\pi_V^b(1,2) = 0$ so $0 \not\to 2$ and $\{0,2\}$ is maximal for the unguarded endpoint-only path relation without being an irreducible class of $\pi_V^b$.
- **Lean counterexample** (`Papers/arxiv_2406_17344/GraphComponents.lean`):
  - `exists_nonarchimedean_path_asympEq_not_communicates`.
- **Repaired formalization** (`Papers/arxiv_2406_17344/GraphComponents.lean`):
  - `communicates_realTransMat_iff_exists_graphPath`, `IsStronglyConnectedComponent`, and `isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset` require $b(x) \simeq b(y)$ together with `b (γ i.castSucc) (γ i.succ) ≃ vertexWeight b (γ i.castSucc)` at every step (equivalently `b(x_i) ≃ b(x_i, x_{i+1}) ≃ b(y)` along the path).

### 5. Boundary Escape from Internal Essential Components when `U ≠ V` (Section 3.2, Definition 3.13, Corollary 3.14, Theorem 3.15)

- **Source location**: `main.tex`, Definition 3.13 (lines 680–687), Corollary 3.14 (`\label{Corollary:essentialclasses}`, lines 691–693), and Theorem 3.15 (`\label{thm:rectranscomponent}`, lines 699–703).
- **Note**: Line 692 in Corollary 3.14 omits the word *"essential"* before *"components of $b$ restricted to $U$"*. More substantially, Definition 3.13 defines an essential component $C \subseteq U$ with respect to $U$ using only paths $x = x_0 \sim \dots \sim x_n = y$ remaining inside $U$. When $U \subsetneq V$ is a proper subset, the transition matrix $\pi_U^b$ also admits transitions from $x \in C \subseteq U$ directly out into absorbing boundary states $y \in V \setminus U$. On the unit-weight 3-vertex path $0 - 1 - 2$ over `Hyperreal` with $U = C = \{0,1\}$, no path inside $U$ has $b(y) \gg b(x)$, so $C$ satisfies Definition 3.13 (`IsInternalEssentialComponent`), yet $\pi_U^b(1,2) = 1/2 > 0$ escapes to the absorbing state $2 \notin U$; thus $C$ is not an essential class of $\pi_U^b$ and every vertex in $C$ is transient.
- **Lean counterexample** (`Papers/arxiv_2406_17344/GraphComponents.lean`):
  - `exists_nonarchimedean_internalEssential_not_essentialClass_and_transient`.
- **Repaired formalization** (`Papers/arxiv_2406_17344/GraphComponents.lean`):
  - Distinguishes `IsInternalEssentialComponent` (Definition 3.13 restricted to paths inside `U`) from `IsEssentialComponent` (requiring paths with intermediate steps in `U` and endpoint `y : V` in all of `V` to stay in `U` with `b(y) ≃ b(x)`), proves they agree when `U = Set.univ` (`isEssentialComponent_univ_iff`), and proves `isEssentialComponent_iff_isEssentialClass_and_subset`, `IsEssentialComponent.isRecurrentVertex_of_finite`, and `isTransientVertex_of_not_mem_isEssentialComponent`.

### 6. Finite In-Degrees in Countable Graph Realization (Section 3.3, Theorem 3.22)

- **Source location**: `main.tex`, Theorem 3.22 (`\label{thm:infinitevsdirected}`, lines 881–887).
- **Note**: Section 2.2 (line 357) defines a transition matrix $\pi$ to be locally finite via finite *out*-neighborhoods ($\#\{y \in V \mid \pi(x,y) \neq 0\} < \infty$ for all $x$), whereas every weighted graph $b$ in Section 2.1 (line 175) is symmetric and locally finite, forcing every induced $\pi_U^b$ to have finite *in*-neighborhoods as well (`finite_inNeighborhood_realTransMat`: $\{x \in V \mid \pi_U^b(x,y) \neq 0\}$ is finite for all $y \in V$). On $V = \mathbb{N}$, setting $\pi(0,1) = 1$ and $\pi(n+1, 0) = 1$ (and $0$ elsewhere) with $\beta \equiv 1$ satisfies `IsTransitionMatrix`, out-local finiteness, classwise reversibility, and $\pi(x,x) = 0$ everywhere, yet state $0$ has infinite in-degree $\{1, 2, \dots\}$, preventing realization as $\pi_U^b$ for any locally finite weighted graph $b$ over any ordered field.
- **Lean counterexample** (`Papers/arxiv_2406_17344/RealizableRandomWalks.lean`):
  - `exists_locallyFiniteTransMatrix_not_realizable_infinite_indegree`.
- **Repaired formalization** (`Papers/arxiv_2406_17344/RealizableRandomWalks.lean`):
  - `exists_orderedFieldGraph_eq_realTransMat_of_countable`, `exists_realClosed_nonarchimedean_graph_eq_realTransMat_countable_iff`, and `exists_realClosed_nonarchimedean_weightedGraph_eq_realTransMat_countable_iff` include the finite in-degree condition `∀ y : V, {x : V | π x y ≠ 0}.Finite`.

## Source & Attribution

- **Title**: *Recurrence and transience for non-Archimedean and directed graphs*
- **Author(s)**: Matthias Keller, Anna Muranova
- **Copyright**: Copyright © 2024 Matthias Keller, Anna Muranova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17344 (`arXiv:2406.17344v1`); DOI: https://doi.org/10.1002/mana.70040; Mathematische Nachrichten. Volume 298, Issue 10, pp. 3307-3330 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, intermediate lemmas, propositions, theorems, corollaries, and examples from `main.tex` (`arXiv:2406.17344`, lines 1–1376), strictly inside `namespace Papers.arxiv_2406_17344`, exported via `Papers/arxiv_2406_17344.lean`.
- **Shared Canonical Carriers**: Reuses `ValuationSubring.archimedean`, `ValuationSubring.standardPartHom` (`PaperLib/FieldTheory/RealClosure/OrderConvexValuation/StandardPart.lean`), `IsRealClosed` (`PaperLib/FieldTheory/IsRealClosed/Basic.lean`), `Hyperreal` (`Mathlib.Analysis.Real.Hyperreal`, `PaperLib/FieldTheory/IsRealClosed/Ultraproduct.lean`), and discrete-time Markov chain laws `TauCeti.Probability.markovChainLaw` and `ProbabilityTheory.Kernel.{Reaches,Communicates,IsRecurrent,IsTransient}` (`TauCeti/Probability/MarkovChain/ClosedClass.lean`).
- **Source Discrepancies**: Six compiled-source statement discrepancies requiring sharpened hypotheses are documented alongside compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map & Paper Correspondence

1. **`Papers/arxiv_2406_17344/OrderedFieldGraph.lean`** (Section 2.1): ordered-field asymptotic relations (`IsInfinitesimal`, `IsInfinitelyLarge`, `IsAtMostFinite`, `AsympLt`, `AsympLe`, `AsympEq`), symmetric zero-diagonal weighted graphs (`IsWeightedGraph`), undirected paths, connectivity (`IsConnectedGraph`, `IsConnectedSubset`), local finiteness (`IsLocallyFiniteGraph`), `IsOrderedFieldGraph`, vertex/set weights, and subset restriction operators.
2. **`Papers/arxiv_2406_17344/GraphOperators.lean`** (Section 2.1): normalized edge weights (`normWeight`), transition operators (`transOp`), multi-step weights (`normWeightPow`), restricted transition operators (`restrictTransOp`, `restrictNormWeightPow`), Chapman–Kolmogorov identities, detailed balance, path sums, and boundary row-sum bounds.
3. **`Papers/arxiv_2406_17344/GraphEnergy.lean`** (Section 2.1): normalized/restricted Laplacians (`graphLaplacian`, `restrictLaplacian`), energy bilinear and quadratic forms (`energyBilin`, `energyForm`), finite connected exhaustions (`IsExhaustion`, `exists_isExhaustion`), Green's formula, divergence theorem, Cauchy–Schwarz, Young's inequality, and Markov contraction.
4. **`Papers/arxiv_2406_17344/DirichletProblem.lean`** (Section 2.1): Dirichlet problem `(DP)` (`IsDirichletSolution`, `dirichletSol`), maximum principle and energy minimization, invertible Dirichlet Laplacian `restrictLaplacianLinearEquiv` and renormalized `(DP)` for proper subsets `Kset ≠ Set.univ`, plus `Fin 2` full-graph counterexamples (`not_bijective_restrictLaplacian_univ_fin2`, `not_exists_renormDirichlet_univ_fin2`).
5. **`Papers/arxiv_2406_17344/Capacity.lean`** (Section 2.1): finite-subset capacity `capFin`, reciprocity, monotonicity, effective capacity (`HasEffectiveCapacity`, `effectiveCap`), exhaustion-independence, null-capacity and Cauchy transfer, completeness-based transfer, and capacity trichotomy.
6. **`Papers/arxiv_2406_17344/RatCounterexample.lean`** (Section 2.1): weighted path graph `intPathGraph` on `ℤ` over `ℚ` proving `exists_rat_graph_hasEffectiveCapacity_not_forall` (counterexample to vertex-independence of effective capacity existence over order-incomplete fields).
7. **`Papers/arxiv_2406_17344/DirectedGraphPoset.lean`** (Section 2.2): transition matrices (`IsTransitionMatrix`), powers (`transMatPow`), finite out-neighborhoods (`IsLocallyFiniteTransMatrix`), one-step adjacency (`AdjStep`), directed paths (`IsDirectedPath`), reachability/communication (`Reaches`, `Communicates`), irreducible-class poset (`IrreducibleClass`, `ClassReaches`), essential classes (`IsEssentialClass`), closed sets (`IsClosedStateSet`), and absorbing states (`IsAbsorbingState`).
8. **`Papers/arxiv_2406_17344/DirectedRandomWalk.lean`** (Section 2.2): transition operator `transRealOp`, discrete kernel `transitionKernel`, canonical walk law `randomWalkLaw`, recurrence/transience (`IsRecurrentState`, `IsTransientState`, `IsRecurrentClass`, `IsTransientClass`), zero-one law, Green-series criteria, class invariance, essential-class vs. finite recurrence theorems, and finite-state corollary.
9. **`Papers/arxiv_2406_17344/PosetHeightAndPowers.lean`** (Section 3.3): poset chains (`IsPosetChain`), strict monotonicity of finite poset height (`posetHeight_strictMono`), inductive countable poset `ℚ`-embedding (`exists_strictOrderHom_rat`), and real-closed rational powers (`rcRatPow`, `asympLt_rcRatPow_of_lt`).
10. **`Papers/arxiv_2406_17344/RealTransitionMatrix.lean`** (Sections 3.1–3.2): real part map `realPart`, `ℝ` eventual-constancy counterexample (`exists_real_tendsto_not_eventually_realPart_eq`), real transition matrix `realTransMat`, vertex recurrence/transience, `n`-step power identity, and step/path characterizations.
11. **`Papers/arxiv_2406_17344/GraphComponents.lean`** (Section 3.2): weighted-graph path characterization of `x → y` and `x ↔ y`, path reversal, strongly connected and essential components (`IsStronglyConnectedComponent`, `IsEssentialComponent`, `IsInternalEssentialComponent`), recurrence/transience component criterion, and Section 3.2 counterexamples (`exists_nonarchimedean_path_asympEq_not_communicates`, `exists_nonarchimedean_internalEssential_not_essentialClass_and_transient`).
12. **`Papers/arxiv_2406_17344/DirectedCycleAndNeighbours.lean`** (Section 3.3): shortest directed path length `directedDist` and symmetry, reversal of all directed cycles and exclusion of the directed `4`-cycle, and mutually exclusive neighbour/reachability trichotomies.
13. **`Papers/arxiv_2406_17344/RealizableRandomWalks.lean`** (Section 3.3): classwise detailed balance `IsClassReversible`, normalization necessity, finite non-Archimedean realization equivalence via `Hyperreal`, infinite-indegree counterexample (`exists_locallyFiniteTransMatrix_not_realizable_infinite_indegree`), and countable bi-locally-finite realization equivalence over real closed non-Archimedean ordered fields.
14. **`Papers/arxiv_2406_17344/NormalizedCapacityReciprocal.lean`** (Section 4): normalized capacity bounds, finite/limiting reciprocals `greenFin` and `greenLim`, exhaustion-independence, effective-capacity formula, uniform local Harnack inequality, component invariance of finiteness, and real-part constancy of Dirichlet solutions on heavier irreducible classes.
15. **`Papers/arxiv_2406_17344/RecurrenceCharacterization.lean`** (Section 5): Green-series upper bounds by `greenFin` and `greenLim`, universal transience criterion, symmetric real component graph `componentEdgeWeight`, Laplacian `componentLaplacian`, Green's function `componentGreen`, equality `greenLim b Kseq a = componentGreen b C a ⟨a, ha⟩ ⟨a, ha⟩`, and full recurrence/transience characterizations on essential and strongly connected components.
16. **`Papers/arxiv_2406_17344/PathExamples.lean`** (Section 5): finite boundary path (`ex1PathGraph`), infinite half-line ray examples (`ex2RayGraph`) realizing transient vertices with both `greenLim = 2` and `greenLim = ⊤`, and joint intended-domain witnesses (`exists_infinite_essential_recurrent_and_transient_witness`) on `ℕ` over `Hyperreal`.
17. **Shared Horizon Foundation** (`PaperLib/FieldTheory/RealClosure/OrderConvexValuation/StandardPart.lean`): standard part ordered ring homomorphism `ValuationSubring.standardPartHom : archimedean F →+*o ℝ`, uniqueness, algebraic/order-reflection properties, Dedekind-cut formulas, extension invariance, and non-Archimedean eventual constancy.
