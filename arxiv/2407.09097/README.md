# Limitations of Affine Integer Relaxations for Solving Constraint Satisfaction Problems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Moritz Lichter and Benedikt Pago, *Limitations of Affine Integer Relaxations for Solving Constraint Satisfaction Problems* (`arXiv:2407.09097`).

## Source & Attribution

- **Title**: *Limitations of Affine Integer Relaxations for Solving Constraint Satisfaction Problems*
- **Author(s)**: Moritz Lichter, Benedikt Pago
- **Copyright**: Copyright © 2026 Moritz Lichter, Benedikt Pago (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.09097 (`arXiv:2407.09097v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Root module**: `Papers.arxiv_2407_09097` (`Papers/arxiv_2407_09097.lean`, re-exporting 33 submodules in `Papers/arxiv_2407_09097/`), with every declaration in `namespace Papers.arxiv_2407_09097`.
- **Coverage**: All sound theorems, lemmas, propositions, corollaries, and definitions of Sections 1–6 of `journalVersion.tex` (`arXiv:2407.09097`) are proved unconditionally without `sorry`, including:
  - **Theorem 1.1** (`thm_mainResultInformal`), **Theorems 5.2, 5.5, 5.7**, and the unconditional refutation of **Conjecture 5.1** (`not_dalmauOprsalConjecture`, including a full zero-axiom formalization of **Lemma 5.3** via characteristic-$P$ rank logic `FPR_P`, $\mathbb{Z}_p$-CFI indistinguishability, and an explicit Datalog$^\cup$-reduction from $\mathrm{CSP}(\mathbb{Z}_5^{[3]})$ to `Cslib.Logic.FO.graph.ThreeColorable`).
  - **Theorem 1.2** (`thm_mainPowerOnGroupCSPs`) and **Theorems 6.1, 6.2, 6.3** (full classification of Abelian, odd-order $2$-nilpotent, and symmetric-group $S_d^{[2]}$ ($d \ge 18$) coset-CSPs, with explicit order-27 witness `SemidirectZ9Z3`).
  - **Theorem 1.3 (first sentence)** (`thm_mainPowerOfCohomology_part1`) and **Theorem 5.8** (`thm_cohomologySolvesCounterexample`).
  - The `NP`-completeness half of **Theorem 5.9** (`orNPC_Z2_Z3_npComplete`, using Lemmas 3.18–3.19 and explicit 3-element minimal no-instances `minNoInstZMod`).
  - A verified disproof (`not_cohomAccepts_orNPC_of_abelian`) of the `OR_NPC` cohomological $k$-consistency claim in **Theorem 5.9** (see `## Formalization Notes` below); downstream claims depending on that construction are omitted.

## Formalization Notes

Three minor edge-case boundary conditions in `journalVersion.tex` (`arXiv:2407.09097`) were tightened with explicit counterexample witnesses and sharp repaired theorems, and the `OR_NPC` cohomological $k$-consistency claim in Theorem 5.9 is negated:

1. **Lemma 2.4 (`journalVersion.tex:644-652`, `arXiv:2407.09097`)**: The converse characterization of coset relations via the group Maltsev operation $x y^{-1} z$ fails when a relation is empty (since the empty set is preserved by every operation but is not a coset). `lem_group_csp_maltsev_empty_counterexample` (`Defs.lean`) witnesses this edge case, and `lem_group_csp_maltsev` formalizes the exact statement for nonempty coset relations.
2. **Lemma 3.13 (`journalVersion.tex:1341-1351`, `arXiv:2407.09097`)**: When $Z = \emptyset$, the hypothesis $\Phi(x_{Z, f}) = 0$ for all $f$ mapping some element of $Z$ to $c_i$ holds vacuously and does not force $\Phi$ to vanish on partial homomorphisms containing $c_i$ (`lem_fixingIntegerSolutionInOr_empty_counterexample` in `HomOrTractable.lean`). Adding the intended hypothesis `Z.Nonempty` yields the repaired theorems `lem_fixingIntegerSolutionInOr_left` and `lem_fixingIntegerSolutionInOr_right`.
3. **Lemma 4.4 (`journalVersion.tex:1716-1719`, `arXiv:2407.09097`)**: Unbounded-degree families of $2$-connected expanders (such as wheel graphs $W_n$) need not be $c$-closed for any constant $c$ (`lem_expanderKeyProperty_unbounded_degree_counterexample` in `ExpanderClosure.lean`). Adding the intended bounded-degree hypothesis `HasBoundedDegree G Δ` (satisfied by the $3$-regular expanders of Lemma 4.2) yields the repaired theorem `lem_expanderKeyProperty`.
4. **Theorem 5.9 `OR_NPC` construction (`journalVersion.tex:2339,2427-2478`, `arXiv:2407.09097`)**: The literal statement as formalized is negated in `Papers.arxiv_2407_09097.not_cohomAccepts_orNPC_of_abelian` (paired with unconditional non-degenerate witness `Papers.arxiv_2407_09097.not_cohomAccepts_orNPC_of_abelian_nonvacuous`, in `CohomologyRefutation.lean`). The proof of Theorem 5.9 sets $\mathbf{A} := \mathbf{OR}_{\mathrm{NPC}}[\mathbb{Z}_2^{[3]}, \mathbb{Z}_3^{[3]}]$ and $\mathbf{B} := \mathbf{OR}[\mathbf{B}_1, \mathbf{B}_2]$ and asserts (`journalVersion.tex:2457-2463`) that every partial homomorphism $f \in \mathcal{H}(X)$ extends to a solution of Step 2(b) of cohomological $k$-consistency (`journalVersion.tex:2328`). However, Step 2(b) requires an **integral** solution (over $\mathbb{Z}$) fixing $x_{X, f} = 1$, whereas Corollary 4.13 and Lemma 3.16 only produce $p_i$-solutions over $\mathbb{Q}$. More fundamentally, on **any** finite Abelian groups $\Gamma_1, \Gamma_2$, width $k \ge \max(2, r_1 + 1, r_2 + 1)$, and finite nonempty unsatisfiable instances $\mathbf{B}_1 \notin \mathrm{CSP}(\Gamma_1^{[r_1]})$, $\mathbf{B}_2 \notin \mathrm{CSP}(\Gamma_2^{[r_2]})$, fixing $x_{\{b_1\}, b_1 \mapsto c_1} = 1$ in an integral solution forces every $b_2 \in B_2$ strictly into $\Gamma_2$ via the separator relation $S$ and yields an AIP solution for $\mathbf{B}_2$, contradicting Theorem 6.1. Consequently, every map sending $b_1 \mapsto c_1$ is eliminated in Round 1, after which every surviving partial homomorphism on $B_1$ maps strictly into $\Gamma_1$, so Round 2 yields an AIP solution for $\mathbf{B}_1$ and cohomological $k$-consistency rejects $\mathbf{OR}[\mathbf{B}_1, \mathbf{B}_2]$. Downstream results not formalized (depend on Theorem 5.9): Theorem 5.9 (`journalVersion.tex:2427-2478`, failure of cohomological $k$-consistency on $\mathbf{OR}_{\mathrm{NPC}}[\mathbb{Z}_2^{[3]}, \mathbb{Z}_3^{[3]}]$) and Theorem 1.3 (second sentence, `journalVersion.tex:384`). Note that the paper separately cites Chan and Ng for an independent proof of the existential statement via random hypergraph-coloring instances, and the `NP`-completeness of $\mathrm{CSP}(\mathbf{OR}_{\mathrm{NPC}}[\mathbb{Z}_2^{[3]}, \mathbb{Z}_3^{[3]}])$ itself holds and is proved in `Papers.arxiv_2407_09097.orNPC_Z2_Z3_npComplete`.

## Upstream Libraries Reused

The formalization directly builds on canonical carriers and theorems from `Mathlib`, `TauCeti`, and `CslibFrontier`, including:
- `CslibFrontier.Foundations.Combinatorics.Expander.{Existence,Cheeger}` and `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger` (`Cslib.RotationMap.expander`, `SimpleGraph.isoperimetricNum`)
- `CslibFrontier.Logics.Polymorphism` (`HasMaltsevPolymorphism`, `IsMaltsev`, `IsStructurePolymorphism`)
- `CslibFrontier.Logics.FirstOrder.Operator.{Basic,Definability.Finite,Definability.Polarity,LeastFixedPoint.Definability}` (`Operator.Formula`, `Operator.Interpretation`)
- `CslibFrontier.Logics.FirstOrder.Ordered.{LeastFixedPoint,Problems.Coloring,Projection.Tagged}` and `CslibFrontier.Logics.FirstOrder.Problems.Coloring` (`Cslib.Logic.FO.graph.ThreeColorable`)
- `CslibFrontier.Computability.Complexity.{Reduction,Fagin.Ordered,ImmermanVardi,Classes.LogSpace.FirstOrder.Ordered.Reduction}` (`NPComplete`, `LogSpaceReducible`, `PolyTimeReducible`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank`
- `TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity` (`SimpleGraph.IsVertexConnected`)
- `TauCeti.LinearAlgebra.Dimension.DirectSum` (`TauCeti.finrank_eq_sum_finrank_of_isInternal`)

## Theorem Map

| Paper item (`journalVersion.tex`) | Lean declaration (`Papers.arxiv_2407_09097.*`) | Module |
|---|---|---|
| Theorem 1.1 (`thm:mainResultInformal`) | `thm_mainResultInformal` | `AffineLimits.lean` |
| Theorem 1.2 (`thm:mainPowerOnGroupCSPs`) | `thm_mainPowerOnGroupCSPs` | `CosetCSPMain.lean` |
| Theorem 1.3 part 1 (`thm:mainPowerOfCohomology`) | `thm_mainPowerOfCohomology_part1` | `CohomologyPositive.lean` |
| Theorem 1.3 part 2 / Theorem 5.9 (`OR_NPC`) | Refuted: `not_cohomAccepts_orNPC_of_abelian` (+ `orNPC_Z2_Z3_npComplete`) | `CohomologyRefutation.lean` |
| Lemma 2.2 (`lem:p-q-solution-implies-integral`) | `lem_p_q_solution_implies_integral` | `Defs.lean` |
| Lemma 2.3 (`lem:csp-iso-subsets`) | `lem_csp_iso_subsets`, `lem_csp_iso_sum_eq_one` | `Defs.lean` |
| Lemma 2.4 (`lem:group-csp-maltsev`) | `lem_group_csp_maltsev` (+ counterexample) | `Defs.lean` |
| Lemma 2.5 (`lem:ZpcosetsAreEquations`) | `lem_ZpcosetsAreEquations` | `LinearSystems.lean` |
| Lemmas 3.1–3.6 (`lem:hom-or-*`, `cor:hom-or-compose-simple`) | `lem_hom_or_construction_correct`, `cor_hom_or_compose_simple_left`/`_right`, `lem_hom_or_k_consistency` | `HomOr.lean` |
| Lemmas 3.7–3.10 (`lem:hom-or-solution`, `tractable-*`, `maltsev*`) | `lem_hom_or_solution_left`/`_right`, `lem_hom_or_tractable_*`, `lem_maltsevForOrConstruction` | `HomOrLift.lean` |
| Lemma 3.11 & Corollary 3.12 (`lem:hom-or-tractable`, `cor:hom-or-definable`) | `orTractable_inCSP_iff_components`, `lem_hom_or_tractable`, `cor_hom_or_definable` | `HomOrTractable.lean`, `HomOrDefinability.lean` |
| Lemma 3.13 & Claims A–C (`lem:fixingIntegerSolutionInOr`) | `clm_fixingIntegerSolutionInOr_*`, `lem_fixingIntegerSolutionInOr_left`/`_right` | `HomOrTractable.lean` |
| Lemma 3.14 (`lem:integerSolutionWithLocalFixingSolvesBi`) | `lem_integerSolutionWithLocalFixingSolvesBi_left`/`_right` | `HomOrFixing.lean` |
| Lemmas 3.15–3.17 (`lem:hom-or-intractable-*`) | `lem_hom_or_intractable_compose`, `lem_hom_or_intractable_k_consistency_*`, `lem_hom_or_intractable_solution_*` | `HomOrIntractable.lean` |
| Lemmas 3.18–3.19 (`lem:intractable-or-NPC-*`) | `lem_intractable_or_NPC_basic`, `lem_intractable_or_NPC_reduce`, `cor_intractable_or_NPC_complete` | `HomOrNPC.lean` |
| Lemma 4.2 (`lem:existenceOfExpanders`) | `lem_existenceOfExpanders` | `Expanders.lean` |
| Lemmas 4.4–4.5 (`lem:expanderKeyProperty`, `lem:expandersRobust`) | `lem_expanderKeyProperty` (+ counterexample), `lem_expandersRobust` | `ExpanderClosure.lean` |
| Lemmas 4.7–4.11 & Corollary 4.9 (`sec:tseitin`) | `lem_robustly_consistent_for_all_small_contexts`, `lem_robustlyConsistentSurviveKconsistency`, `cor_kConsistencyFails`, `lem_group_csp_p_solution`, `lem_fHatCanBeExtended` | `TseitinSolutions.lean` |
| Lemma 4.12 & Corollary 4.13 | `lem_piecingTogetherPhiAndSolution`, `cor_group_csp_p_solution_with_fixed_assignment` | `TseitinLifting.lean` |
| Conjecture 5.1 (`con:s3-or-Z`) | `DalmauOprsalConjecture`, `not_dalmauOprsalConjecture` | `DatalogLinear.lean`, `AffineLimits.lean` |
| Theorem 5.2 (`thm:z-affine-does-not-solve-bounded-color-class`) | `thm_z_affine_does_not_solve_bounded_color_class` | `AffineLimits.lean` |
| Lemma 5.3 (`lem:not-datalog-reducible`) | `lem_not_datalog_reducible` (`not_fprDefinable_cosetCSP_zmod` in `RankLogicCFI.lean`) | `DatalogThreeCol.lean` |
| Lemma 5.4 (`lem:cspiso-implies-aip`) | `lem_cspiso_implies_aip` | `Algorithms.lean` |
| Theorem 5.5 (`thm:BLP-does-not-solve-bounded-color-class`) | `thm_BLP_does_not_solve_bounded_color_class` | `AffineLimits.lean` |
| Lemma 5.6 (`lem:clap-iff-weak`) | `lem_clap_iff_weak` | `Algorithms.lean` |
| Theorem 5.7 (`thm:clap-does-not-solve-all`) | `thm_clap_does_not_solve_all` | `AffineLimits.lean` |
| Theorem 5.8 (`thm:cohomologySolvesCounterexample`) | `thm_cohomologySolvesCounterexample` | `CohomologyPositive.lean` |
| Theorem 6.1 (`thm:abelianSolvedByAIP`) | `thm_abelianSolvedByAIP` | `CosetAIP.lean` |
| Theorem 6.2 (`thm:AIPsolvesOdd2nilpotent`) | `thm_AIPsolvesOdd2nilpotent`, `semidirectZ9Z3_witness` | `CosetAIP.lean` |
| Theorem 6.3 (`thm:counterexampleSymmetricGroup`) | `thm_counterexampleSymmetricGroup` | `CosetCSPMain.lean` |
| Lemmas 6.4–6.5 (`lem:cfi-basics`, `lem:iso-system-correct`) | `lem_cfi_basics`, `lem_iso_system_correct` | `CosetCSP.lean` |
| Lemma 6.6 (`lem:or-construction-basics`) | `lem_or_construction_basics` | `IsoOR.lean` |
| Lemmas 6.7–6.10 (`lem:cfi-*`, `lem:or-construction-*`) | `lem_cfi_p_solution`, `lem_cfi_k_consistency`, `lem_or_construction_p_solution`, `lem_or_construction_k_consistency` | `CosetCSPLifting.lean` |
