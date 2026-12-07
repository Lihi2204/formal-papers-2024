# Model-Checking Positive Equality-Free Logic on a Fixed Structure (Direttissima)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Manuel Bodirsky, Marcin Kozik, Florent Madelaine, Barnaby Martin, and Michał Wrona, *Model-checking positive equality free logic on a fixed structure (direttissima)* (`arXiv:2408.13840v1`).

Every definition, lemma, proposition, theorem, corollary, and remark in the compiled LaTeX source `main.tex` is formalized under `namespace Papers.arxiv_2408_13840` and exported through `Papers/arxiv_2408_13840.lean`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero new axioms, and zero megatheorems. Two subtle discrepancies in intermediate appendix statements (Lemma 13 and the literal all-different wording of Corollary 5 and Lemma 17) are documented in `## Formalization Notes` together with compiling Lean counterexamples and sharp repairs from which all downstream results follow verbatim.

## Source & Attribution

- **Title**: *Model-checking positive equality free logic on a fixed structure (direttissima)*
- **Author(s)**: Manuel Bodirsky, Marcin Kozik, Florent Madelaine, Barnaby Martin, Michał Wrona
- **Copyright**: M. Bodirsky et al.
- **Source**: https://arxiv.org/abs/2408.13840 (`arXiv:2408.13840v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results

The paper gives a direct ("direttissima") relational proof — avoiding universal algebra and $U$-$X$-cores — of the $\mathrm{L}$ / $\mathrm{NP}$-complete / $\mathrm{coNP}$-complete / $\mathrm{PSPACE}$-complete tetrachotomy for model-checking positive equality-free (PEF) first-order logic $\mathrm{MC}(\mathcal{B})$ on fixed structures $\mathcal{B}$ of finite relational signature:

1. **General hardness & $\mathrm{L}$ tractability**: Breaking $\wedge$ implies $\mathrm{NP}$-hardness, breaking $\vee$ implies $\mathrm{coNP}$-hardness, breaking both implies $\mathrm{PSPACE}$-hardness (Lemma 3), and breaking neither puts $\mathrm{MC}(\mathcal{B}) \in \mathrm{L}$ for arbitrary (possibly infinite) relational structures (Lemma 4).
2. **General $\mathrm{PSPACE}$ membership**: $\mathrm{MC}(\mathcal{B}) \in \mathrm{PSPACE}$ for finite structures (Lemma 1) and, more generally, for every first-order reduct of a finitely bounded homogeneous structure (Proposition 1).
3. **Four tetrachotomies**: Full $\mathrm{L}$ / $\mathrm{NP}$-complete / $\mathrm{coNP}$-complete / $\mathrm{PSPACE}$-complete tetrachotomies for:
   - all finite relational structures (`FiniteCase.lean`, Corollary 1),
   - all equality languages, i.e., first-order reducts of $(\mathbb{Q}; =)$ (`Equality.lean`, Theorem 1),
   - all temporal languages, i.e., first-order reducts of $(\mathbb{Q}; <)$ (`Temporal.lean`, Theorem 2), together with Proposition 2 (the Temporal Collapse Proposition) showing that no new tractable cases arise beyond equality languages, and
   - all first-order expansions of the Random Graph $(V; E)$ (`RandomGraph.lean`, Theorem 3), together with $\mathrm{MC}(V; E) \in \mathrm{L}$, the Ramsey reduct $(V; S_\ell)$, and the non-existence of a $\forall\exists$-she on $(V; E)$.
4. **Promise model-checking**: Promise hardness under shared $\wedge$/$\vee$-breaking formulas (Lemma 18), $\mathrm{PSPACE}$-completeness of $\mathrm{PMC}(\mathcal{A}_1, \mathcal{B}_1)$ (Corollary 7), and the triple-breaking and complementation properties of the open template $(\mathcal{A}_2, \mathcal{B}_2)$ (`Promise.lean`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2408_13840.lean` | Umbrella module re-exporting all 24 submodules |
| `Papers/arxiv_2408_13840/Defs.lean` | PEF formulas/sentences, finite relational vocabularies, `MC`, `BreaksAnd`/`BreaksOr`, duality, FO reducts/expansions, finite boundedness, token encodings |
| `Papers/arxiv_2408_13840/Duality.lean` | Logspace/polytime duality reductions and complexity-class equivalences (Lemma 2) |
| `Papers/arxiv_2408_13840/Gadgets.lean` | $\wedge$/$\vee$-breaking variable gadgets and quantified Boolean formula compilation |
| `Papers/arxiv_2408_13840/Hardness.lean` | Polynomial-time reductions from `SAT` and `TQBFCNF` (Lemma 3) |
| `Papers/arxiv_2408_13840/Prenex.lean` | Polynomial-time prenex normal form and quantifier-free token evaluator |
| `Papers/arxiv_2408_13840/PSpaceFinite.lean` | Reduction from finite-domain `MC` to `TQBF` (Lemma 1) |
| `Papers/arxiv_2408_13840/PSpaceTypes.lean` | Atomic types, tuple codes, and QBF variable indexing for finitely bounded structures |
| `Papers/arxiv_2408_13840/PSpaceValid.lean` | Finitely bounded validity/extension QBF formulas and polynomial-time computability |
| `Papers/arxiv_2408_13840/PSpace.lean` | $\mathrm{PSPACE}$ membership for FO reducts of finitely bounded homogeneous structures (Proposition 1) |
| `Papers/arxiv_2408_13840/LogSpaceTable.lean` | Semantic quantifier pushdown (`canonicalEval`), `AtomSig` invariance, and finite lookup table (`atomTruthTable`) |
| `Papers/arxiv_2408_13840/LogSpaceMachine.lean` | Multi-tape logspace query machine (`logMachine`), register bounds, space certificates, and step lemmas |
| `Papers/arxiv_2408_13840/LogSpaceSubroutines.lean` | Token-offset arithmetic, framing lemmas, and logspace subroutine reachability |
| `Papers/arxiv_2408_13840/LogSpaceNav.lean` | Tree-context zipper and ancestor-quantifier traversal in logarithmic space |
| `Papers/arxiv_2408_13840/LogSpace.lean` | End-to-end proof that `¬ BreaksAnd ∧ ¬ BreaksOr → MC(B) ∈ L` (Lemma 4) |
| `Papers/arxiv_2408_13840/FiniteCase.lean` | Quantifier swapping, `NP`/`coNP` membership, and finite tetrachotomy (Lemmas 5–6, Corollary 1) |
| `Papers/arxiv_2408_13840/SymmetryTools.lean` | Disjunction splitting (Lemma 14), symmetry-breaking for `=`/`≠` (Lemma 15), and rational automorphism extensions |
| `Papers/arxiv_2408_13840/Equality.lean` | All-different strategy, Lemmas 7–9, Corollaries 2–3, and equality tetrachotomy (Theorem 1) |
| `Papers/arxiv_2408_13840/TemporalCore.lean` | Strictly-less strategy, Lemma 16, `strictlyLessOptimal_iff_not_breaksOr`, and Lemma 13 counterexample + sharp repairs |
| `Papers/arxiv_2408_13840/Temporal.lean` | Temporal `NP` algorithm (repaired Lemma 17), Corollary 6, Theorem 2, Proposition 2 (Temporal Collapse), and $(\mathbb{Q}; \le)$ counterexample to literal all-different wording (Corollary 5) |
| `Papers/arxiv_2408_13840/RandomGraphCore.lean` | Rado graph homogeneity/finite-boundedness, all-$N$/all-$E$/exists-$E$ strategies, Lemmas 10–11 |
| `Papers/arxiv_2408_13840/RandomGraphNP.lean` | Unified polynomial-time verifier for `allTargetOptimal` (`all-N`, `all-E`) and dual `exists-E` $\mathrm{coNP}$ membership (Lemma 12) |
| `Papers/arxiv_2408_13840/RandomGraph.lean` | Corollary 4, Random Graph tetrachotomy (Theorem 3), `MC(ℕ; E) ∈ L`, Ramsey reduct $(V; S_\ell)$, and non-existence of a $\forall\exists$-she |
| `Papers/arxiv_2408_13840/Promise.lean` | Promise model-checking `PMC(A, B)`, Lemma 18, `PSPACE`-completeness of `(A₁, B₁)` (Corollary 7), and `(A₂, B₂)` remarks |
| `Papers/arxiv_2408_13840/Witnesses.lean` | Concrete non-degenerate joint-hypothesis witnesses across all four complexity regimes and template classes |

## Coverage Map (`main.tex`)

All declarations below live in `namespace Papers.arxiv_2408_13840`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Preliminaries: PEF logic, $\mathrm{MC}(\mathcal{B})$, FO reducts/expansions, finite boundedness (`main.tex:159-175`) | `PEFFormula`, `PEFSentence`, `MC`, `IsFOReduct`, `IsFOExpansion`, `IsFinitelyBounded` | `Defs.lean` |
| Lemma 1 (`main.tex:177-180`) | `mem_PSPACE_MC_of_finite` | `PSpaceFinite.lean` |
| Proposition 1 (`main.tex:186-192`) | `mem_PSPACE_MC_of_isFOReduct_finitelyBounded_homogeneous` | `PSpace.lean` |
| Lemma 2 (`main.tex:197-206`) | `mem_MC_dual_iff`, `mem_L_MC_dual_iff`, `mem_NP_MC_iff_mem_coNP_dual`, `npComplete_MC_iff_coNPComplete_dual`, `coNPComplete_MC_iff_npComplete_dual`, `mem_PSPACE_MC_dual_iff` | `Defs.lean`, `Duality.lean` |
| §3 Hardness: breaking $\wedge$ and breaking $\vee$ (`main.tex:213-221`) | `FormulaBreaksAnd`, `FormulaBreaksOr`, `BreaksAnd`, `BreaksOr`, `models_applyPrefix_and_iff`, `models_applyPrefix_or_iff` | `Defs.lean` |
| Lemma 3 (`main.tex:225-233`) | `npHard_MC_of_breaksAnd`, `coNPHard_MC_of_breaksOr`, `pspaceHard_MC_of_breaksAnd_breaksOr` | `Hardness.lean` |
| Lemma 4 (`main.tex:287-291`) | `mem_L_MC_of_not_breaksAnd_not_breaksOr` | `LogSpace.lean` |
| Lemma 5 (`main.tex:300-303`) | `mem_NP_MC_of_finite_not_breaksOr` | `FiniteCase.lean` |
| Lemma 6 (`main.tex:310-313`) | `mem_coNP_MC_of_finite_not_breaksAnd` | `FiniteCase.lean` |
| Corollary 1: Finite Tetrachotomy (`main.tex:317-325`) | `finite_tetrachotomy`, `finite_tetrachotomy_or` | `FiniteCase.lean` |
| Lemma 7 (`main.tex:344-356`) | `breaksOr_of_all_ne_allDiff_single` | `Equality.lean` |
| Lemma 8 (`main.tex:391-394`, `716-747`) | `breaksOr_of_prefix_ne_allDiff` | `Equality.lean` |
| Corollary 2: Equality Optimal-Strategy (`main.tex:401-403`) | `allDiffOptimal_iff_not_breaksOr` | `Equality.lean` |
| Lemma 9: Equality NP (`main.tex:405-407`) | `mem_NP_MC_of_isEqualityLanguage_allDiffOptimal` | `Equality.lean` |
| Corollary 3 (`main.tex:412-415`) | `equality_not_breaksOr_NP_or_coNPHard` | `Equality.lean` |
| Theorem 1: Equality Tetrachotomy (`main.tex:417-419`) | `equality_tetrachotomy`, `equality_tetrachotomy_or` | `Equality.lean` |
| Lemma 13 (`main.tex:756-759`, see Formalization Notes) | `temporalDisjunction_counterexample`, `temporalDisjunction_sharp_inj`, `temporalDisjunction_sharp_le_two` | `TemporalCore.lean` |
| Lemma 14 (`main.tex:765-769`) | `breaksOr_of_forall_disj_false_each` | `SymmetryTools.lean` |
| Lemma 15 (`main.tex:774-777`) | `pef_eq_or_ne_definable_of_orderIso_invariant` | `SymmetryTools.lean` |
| Lemma 16 (`main.tex:786-799`) | `breaksOr_of_all_ne_lt_single`, `breaksOr_of_prefix_ne_lt` | `TemporalCore.lean` |
| Corollary 5: Temporal Optimal-Strategy (`main.tex:817-819`, see Formalization Notes) | `allDiff_optimal_ratLe_and_breaksOr`, `strictlyLessOptimal_iff_not_breaksOr` | `Temporal.lean`, `TemporalCore.lean` |
| Lemma 17: Temporal NP (`main.tex:821-826`, see Formalization Notes) | `pspaceComplete_MC_ratLe`, `mem_NP_MC_of_isTemporalLanguage_strictlyLessOptimal` | `Temporal.lean` |
| Corollary 6 (`main.tex:828-831`) | `temporal_not_breaksOr_NP_or_coNPHard` | `Temporal.lean` |
| Theorem 2: Temporal Tetrachotomy (`main.tex:430-433`, `835-837`) | `temporal_tetrachotomy`, `temporal_tetrachotomy_or` | `Temporal.lean` |
| Proposition 2: Temporal Collapse (`main.tex:841-843`) | `isEqualityLanguage_of_strictlyLessOptimal` | `Temporal.lean` |
| Lemma 10 (`main.tex:445-448`) | `breaksAnd_of_not_existsEOptimal` | `RandomGraphCore.lean` |
| Lemma 11 (`main.tex:462-465`) | `breaksOr_of_not_allNOptimal` | `RandomGraphCore.lean` |
| Lemma 12: Random Graph NP/coNP (`main.tex:483-485`, see Formalization Notes) | `mem_NP_MC_of_isFOReductOfRandomGraph_allTargetOptimal`, `mem_NP_MC_of_isFOReductOfRandomGraph_allNOptimal`, `mem_NP_MC_of_isFOReductOfRandomGraph_allEOptimal`, `mem_coNP_MC_of_isFOReductOfRandomGraph_existsEOptimal` | `RandomGraphNP.lean` |
| Corollary 4 (`main.tex:489-492`) | `randomGraph_not_breaksOr_NP_or_coNPHard`, `randomGraph_not_breaksAnd_coNP_or_NPHard` | `RandomGraph.lean` |
| Theorem 3: Random Graph Tetrachotomy (`main.tex:494-496`) | `randomGraph_tetrachotomy`, `randomGraph_tetrachotomy_or` | `RandomGraph.lean` |
| Random Graph $(V; E)$ Logspace remark (`main.tex:498`) | `allNOptimal_radoGraph`, `existsEOptimal_radoGraph`, `mem_L_MC_radoGraph` | `RandomGraph.lean` |
| §5 Final remarks: Ramsey reduct $(V; S_\ell)$ (`main.tex:518-522`) | `ramseyStruct`, `not_foDefinable_adj_in_ramseyStruct`, `breaksOr_ramseyStruct` | `RandomGraph.lean` |
| §5 Final remarks: no $\forall\exists$-she on $(V; E)$ (`main.tex:524`) | `IsShop`, `IsSurjectiveHyperEndo`, `IsForallExistsShop`, `IsForallExistsShe`, `not_exists_forallExistsShe_radoGraph` | `RandomGraph.lean` |
| Lemma 18: Promise Hardness (`main.tex:860-868`) | `PMC`, `promiseNPHard_PMC_of_breaksAnd`, `promiseCoNPHard_PMC_of_breaksOr`, `promisePSPACEHard_PMC_of_breaksAnd_breaksOr` | `Promise.lean` |
| Corollary 7: Promise Template $(\mathcal{A}_1, \mathcal{B}_1)$ (`main.tex:870-882`) | `structA1`, `structB1`, `mc_structA1_subset_structB1`, `breaksAnd_template1`, `breaksOr_template1`, `pspaceComplete_PMC_template1` | `Promise.lean` |
| Appendix Open Template $(\mathcal{A}_2, \mathcal{B}_2)$ remarks (`main.tex:885-894`) | `structA2`, `structB2`, `mc_structA2_subset_structB2`, `structA2_structB2_compl`, `template2_triple_breaking`, `template2_pair_breaksAnd_B2_not_A2` | `Promise.lean` |

## Non-Degenerate Joint-Hypothesis Witnesses

`Papers/arxiv_2408_13840/Witnesses.lean` provides concrete, non-degenerate structures satisfying all standing hypotheses for each major complexity regime and template family:

- **Finite structures**: `witness_finite_L` (`Fin 2`), `witness_finite_NPComplete` (`Fin 3`), `witness_finite_coNPComplete` (`Fin 3`), and `witness_finite_PSPACEComplete` (`Fin 4` via `structA1`).
- **Equality languages**: `witness_equality_eq_NPComplete` on $(\mathbb{Q}; =)$ and `witness_equality_neq_coNPComplete` on $(\mathbb{Q}; \neq)$.
- **Temporal languages**: `allDiff_optimal_ratLe_and_breaksOr` and `pspaceComplete_MC_ratLe` on $(\mathbb{Q}; \le)$ (`Temporal.lean`), plus $(\mathbb{Q}; =)$ via `isEqualityLanguage_of_strictlyLessOptimal`.
- **Random Graph expansions**: `witness_randomGraph_L` on the Rado graph $(\mathbb{N}; E)$.
- **Promise templates**: `pspaceComplete_PMC_template1` on $(\mathcal{A}_1, \mathcal{B}_1)$ (`Promise.lean`).

## Upstream Libraries Reused

- **`Mathlib`**: `FirstOrder.Language`, `Structure`, `Formula`, `BoundedFormula`, `IsRelational`, `IsUltrahomogeneous`, `Language.empty`, `Language.order`, `Language.orderStructure`, `Language.dlo`, `Language.isFraisseLimit_of_countable_nonempty_dlo`, `Language.graph`, `SimpleGraph.structure`, `StrongHomClass.realize_formula`.
- **`TauCeti`**: `TauCeti.radoGraph`, `TauCeti.hasExtensionProperty_radoGraph`, `SimpleGraph.HasExtensionProperty.isExtensionPair`, `TauCeti.nonempty_iso_radoGraph_iff`.
- **`CslibFrontier`**: `Cslib.Complexity.{L, NP, coNP, PSPACE, NPHard, coNPHard, PSPACEHard, NPComplete, coNPComplete, PSPACEComplete}`, `CookLevin.SAT_npHard`, `SAT`, `CNF`, `TQBFCNF`, `TQBFCNF_pspaceHard`, `TQBF`, `TQBF_mem_PSPACE`, `PromiseProblem`, `promiseClass`, multi-tape Turing machine complexity (`ComputableInPolyTime`, `ComputableInLogSpace`, `QueryMachine`, `mem_NP_of_check`, encodings), `Vocabulary`, `PrefixParser`, and Ramsey's theorem (`SimpleGraph.ramseyNumber`, `exists_isNClique_or_isNIndepSet`).

## Formalization Notes

During formalization of `arXiv:2408.13840v1`, we identified two mathematical discrepancies in intermediate appendix statements (each paired below with a compiling counterexample and sharp repair under standard Lean axioms) and one minor editorial typo:

1. **Symmetrized disjunction of a temporal relation (Lemma 13, `main.tex:756-759`, `arXiv:2408.13840v1`)**:
   The appendix lemma states that for any first-order relation $\psi(v_1, \ldots, v_n)$ over $(\mathbb{Q}; <)$, the symmetrized disjunction $\bigvee_{\pi \in S_n} \psi(v_{\pi(1)}, \ldots, v_{\pi(n)})$ is first-order definable over $(\mathbb{Q}; =)$. In the proof (`main.tex:762`), the step assuming $a_1 < \cdots < a_n$ by removing duplicates holds only when coordinates are pairwise distinct. For $n = 3$ and $\psi(v_1, v_2, v_3) := (v_1 < v_2 \wedge v_2 = v_3)$, the symmetrized disjunction holds on $(0, 1, 1)$ yet fails on $(1, 0, 0)$, even though $(0, 1, 1)$ and $(1, 0, 0)$ lie in the same $\mathrm{Sym}(\mathbb{Q})$-orbit; hence the symmetrized disjunction is not definable over $(\mathbb{Q}; =)$.
   - **Disproof**: `Papers.arxiv_2408_13840.temporalDisjunction_counterexample` (`TemporalCore.lean`).
   - **Sharp repairs**: The statement holds on all injective tuples (`Papers.arxiv_2408_13840.temporalDisjunction_sharp_inj`) and unconditionally for $n \le 2$ (`Papers.arxiv_2408_13840.temporalDisjunction_sharp_le_two`). Downstream temporal proofs (Lemma 16, Corollary 6, Theorem 2, and Proposition 2) require only the injective-tuple property and hold without change.

2. **All-different vs. strictly-less strategy in Corollary 5 and Lemma 17 (`main.tex:817-826`, `arXiv:2408.13840v1`)**:
   Following Lemma 16 (which characterizes the strictly-less quantifier $\stackrel{<}{\forall}$), Corollary 5 (`main.tex:817-819`) and Lemma 17 (`main.tex:821-823`) state that for a first-order reduct $\mathcal{B}$ of $(\mathbb{Q}; <)$, the *all-different* strategy ($\stackrel{\neq}{\forall}$) is optimal for Universal iff $\vee$ does not break on $\mathcal{B}$, and implies $\mathrm{MC}(\mathcal{B}) \in \mathrm{NP}$ — while the accompanying proof (`main.tex:825`) actually uses the *strictly-less* strategy ($\stackrel{<}{\forall}$). Literally, the all-different statement fails on $(\mathbb{Q}; \le)$: because $\le$ is reflexive and every non-constant choice is witnessed by a fresh rational, the all-different strategy is optimal for Universal on $(\mathbb{Q}; \le)$, yet $\vee$ breaks via $\forall x \forall y\, (x \le y \vee y \le x)$ and $\mathrm{MC}(\mathbb{Q}; \le)$ is $\mathrm{PSPACE}$-complete.
   - **Disproof**: `Papers.arxiv_2408_13840.allDiff_optimal_ratLe_and_breaksOr` and `Papers.arxiv_2408_13840.pspaceComplete_MC_ratLe` (`Temporal.lean`).
   - **Sharp repairs**: Replacing the all-different strategy by the strictly-less strategy ($\stackrel{<}{\forall}$, `StrictlyLessOptimal`) yields `Papers.arxiv_2408_13840.strictlyLessOptimal_iff_not_breaksOr` (`TemporalCore.lean`) and `Papers.arxiv_2408_13840.mem_NP_MC_of_isTemporalLanguage_strictlyLessOptimal` (`Temporal.lean`), recovering Corollary 6, Theorem 2, and Proposition 2 verbatim.

3. **Editorial wording in Lemma 12 (`main.tex:483-485`, `arXiv:2408.13840v1`)**:
   The statement at `main.tex:484` writes "all-$E$ strategy is optimal for Universal" (whereas Lemma 11 establishes optimality of the all-$N$ strategy for Universal) and "exists-$E$ strategy is optimal for Universal" (whereas Lemma 10 establishes optimality of the exists-$E$ strategy for Existential). Both `all-N` and `all-E` yield $\mathrm{NP}$ membership as special cases of `Papers.arxiv_2408_13840.mem_NP_MC_of_isFOReductOfRandomGraph_allTargetOptimal` (`mem_NP_MC_of_isFOReductOfRandomGraph_allNOptimal` and `mem_NP_MC_of_isFOReductOfRandomGraph_allEOptimal`), and Existential's `exists-E` optimality yields $\mathrm{coNP}$ membership via `Papers.arxiv_2408_13840.mem_coNP_MC_of_isFOReductOfRandomGraph_existsEOptimal` (`RandomGraphNP.lean`).
