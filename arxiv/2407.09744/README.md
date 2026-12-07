# On Lower Bounding Minimal Model Count (`arXiv:2407.09744`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

- **Mohimenul Kabir and Kuldeep S Meel**, *On Lower Bounding Minimal Model Count*, `arXiv:2407.09744` (2024).

All definitions, algorithms, examples, lemmas, and theorems from `main.tex` are formalized under `namespace Papers.arxiv_2407_09744` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorems. In Lemma 1 (`lemma:minimal_model_to_minimal_generator`), the literal English reverse implication omits the transaction-cover condition used in the source proof; see [Formalization Notes](#formalization-notes) for the compiling counterexample and exact repaired characterization.

## Module Structure

- `Papers/arxiv_2407_09744.lean`: Top-level export module importing all six submodules.
- `Papers/arxiv_2407_09744/MinimalModel.lean`: Propositional models and minimal models over `Cslib.Logic.PL.CNF`, variable projections, blocking clauses, justified assignments `τ★`, unit-propagation minimal-model bijection (`main.tex:370-377`), positive CNF existence (`main.tex:147`), justification property (`main.tex:236-238`), and Example 1 (`example:example1`).
- `Papers/arxiv_2407_09744/ASP.lean`: Propositional disjunctive Answer Set Programs, Gelfond–Lifschitz reduct `P^M`, answer sets `AS(P)`, the clause-to-rule translation `DLP(F)`, and the Appendix A Lemma (`σ ∈ MinModels(F) ↔ σ ∈ AS(DLP(F))`).
- `Papers/arxiv_2407_09744/MinimalGenerator.lean`: Transaction databases, itemset covers `C(J, D)`, minimal generators, the CNF encoding `MG(D)`, the exact minimal-model characterization and bijection for Lemma 1 (`lemma:minimal_model_to_minimal_generator`), and a concrete counterexample to the literal unconstrained reverse implication.
- `Papers/arxiv_2407_09744/Decomposition.lean`: Disjoint-component decompositions, Lemma 2 (`theorem:decomposition`), computable connected-component decomposition `cnfComponents`, Lemma 4 (`lemma:proof_of_enumproj`), and Algorithm 1 (`Proj-Enum`, both exact without threshold and lower-bound sound under any threshold).
- `Papers/arxiv_2407_09744/HashCount.lean`: Independent support, uniform random XOR constraints over `ZMod 2` via `Cslib.Probability.affineHash`, Lemma 5 (`lemma:prob_of_each_s`), Algorithm 2 (`HashCount` with optional timeout budget), and Lemma 6 (`lemma:guarantee_minimum`).
- `Papers/arxiv_2407_09744/MinLB.lean`: Algorithm 3 (`MinLB`), Theorem 1 (`thm:main_theorem`), Section 4 evaluation metrics (`TQP` and `relativeQuality`), and concrete non-degenerate witnesses covering both branches of `MinLB`, disjoint-component decomposition, independent support, minimal generators, and disjunctive ASP programs.

### Upstream Reuse

The formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier` carriers rather than re-defining propositional logic or finite probability spaces:

- `Cslib.Logic.PL.{Literal, Clause, CNF}` and `CslibFrontier.Logics.Propositional.CNF.{ModelCount, Restrict, UnitPropagation}` (`CNF.eval`, `CNF.vars`, `CNF.Satisfiable`, `CNF.extendAssignment`, `CNF.modelCount`, `CNF.restrictBy`, `CNF.unitPropagate`, `CNF.eval_unitPropagate_iff`).
- `Cslib.Probability.PMF.uniformOfFintype` and `CslibFrontier.Probability.PMF.{Uniform, Event, Map}` (`toOuterMeasure_uniformOfFintype_toReal`, `toOuterMeasure_toReal_add_compl`, `uniformOfFintype_pi_map_comp_embedding`).
- `CslibFrontier.Probability.PairwiseIndependentHash.Affine` (`Cslib.Probability.affineHash`, `isPairwiseIndependentHash_affineHash`, `IsPairwiseIndependentHash.dens_filter_apply_eq`, `IsPairwiseIndependentHash.dens_filter_mem_image_le`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2407_09744` | Notes |
| :--- | :--- | :--- |
| Positive CNF minimal-model existence (`main.tex:147`) | `IsPositiveCNF`, `minModels_nonempty_of_isPositiveCNF` | Every positive CNF formula has at least one minimal model. |
| Minimal-model justification property (`main.tex:236-238`) | `exists_unsat_clause_of_isMinimalModel` | Flipping any `true` variable in a minimal model falsifies some clause. |
| Disjunctive ASP & `DLP(F)` (`main.tex:240-263`) | `AspRule`, `AspProgram`, `AspProgram.reduct`, `AspProgram.answerSets`, `dlp` | Full Gelfond–Lifschitz semantics and negation-free translation. |
| Lemma 1 (`lemma:minimal_model_to_minimal_generator`, `main.tex:284-287`, `727-747`) | `mem_minModels_mgCNF_iff`, `minModelsMgCNFEquivMinimalGenerators`, `card_minModels_mgCNF`, `lemma1_literal_counterexample` | Repaired exact characterization & bijection; see [Formalization Notes](#formalization-notes). |
| Example 1 (`example:example1`, `main.tex:353-362`) | `example1Formula`, `example1_part1`, `example1_part2` | Both parts verified on the exact 5-variable, 4-clause CNF formula. |
| Justified assignment & unit propagation (`main.tex:370-377`) | `justifiedAssign`, `unitPropBy`, `minModelsUnitPropEquiv` | Bijection between `MinModels(F|_{τ★})` and `MinModels(F)` agreeing with `τ★`. |
| Lemma 2 (`theorem:decomposition`, `main.tex:384-389`, `771-781`) | `IsDecomposition`, `minModelsDecompEquiv`, `card_minModels_eq_prod_proj` | Product formula over pairwise variable-disjoint components. |
| Algorithm 1 (`alg:projected_enumeration`, `main.tex:410-429`) | `cnfComponents`, `projEnumWithPicker`, `projEnum`, `projEnum_eq_card_minModels`, `projEnum_le_card_minModels` | Exact without threshold; sound lower bound for any threshold. |
| Algorithm 2 (`alg:lower_bound_on_minimal_models_counting`, `main.tex:455-495`) | `XORConstraint`, `minModelsXOR`, `hashCountSearch`, `hashCountSearch_spec`, `hashCountPivot`, `hashCountVal`, `hashCountDist` | Faithfully models doubling/binary search and optional timeout budget. |
| Algorithm 3 (`alg:hybrid_algorithm`, `main.tex:505-517`) | `minLB`, `minLBWith`, `minLB_prob_eq_one_of_unsat_or_small_cut` | Exact 3-way dispatch: unsat (`0`), `\|cut\| ≤ 50` (`Proj-Enum`), else `HashCount`. |
| Theorem 1 (`thm:main_theorem`, `main.tex:522-525`, `832-839`) | `minLB_lower_bound_prob`, `minLBWith_lower_bound_prob` | `Pr[MinLB(F, δ) ≤ \|MinModels(F)\|] ≥ 1 - δ` for all `F` and `δ > 0`. |
| Evaluation metrics (`main.tex:551-561`, `675-680`) | `tqpScore`, `tqpScore_mono_time`, `tqpScore_anti_bound`, `relativeQuality`, `relativeQuality_gt_one_iff` | Monotonicity of `TQP` and comparison property of `r_{AB}`. |
| Appendix A Lemma (`main.tex:749-768`) | `mem_minModels_iff_mem_answerSets_dlp`, `minModelsEquivAnswerSetsDlp`, `card_minModels_eq_card_answerSets_dlp` | `σ ∈ MinModels(F) ↔ trueVars F σ ∈ AS(DLP(F))`. |
| Lemma 4 (`lemma:proof_of_enumproj`, `main.tex:783-793`) | `IsCut`, `minModels_eq_biUnion_condProj`, `card_condMinModels_eq_prod_components` | Disjoint union over cut assignments and component product formula. |
| Lemma 5 (`lemma:prob_of_each_s`, `main.tex:801-815`) | `prob_single_model_satisfies_xor`, `prob_minModelsXOR_nonempty_le`, `prob_minModelsXOR_nonempty_le_sStar` | `Pr[\|MinModels(F^s)\| ≥ 1] ≤ \|MinModels(F)\| / 2^s = 2^{s★} / 2^s`. |
| Lemma 6 (`lemma:guarantee_minimum`, `main.tex:816-831`) | `hashCount_lower_bound_prob` | `Pr[HashCount(F, X, δ) ≤ \|MinModels(F)\|] ≥ 1 - δ` (for satisfiable `F` and `δ > 0`). |

## Formalization Notes

- **Lemma 1 (`lemma:minimal_model_to_minimal_generator`, `main.tex:284-287`, `arXiv:2407.09744`)**: The prose statement writes that $\sigma$ is a minimal model of $\mathsf{MG}(D)$ if and only if $I_\sigma = \{a \mid p_a \in \sigma\}$ is a minimal generator of $D$, without specifying the assignment to the transaction variables $q_i$. As stated literally, the reverse ("if") implication fails whenever an assignment $\sigma$ sets an extra transaction variable $q_i = \mathsf{true}$ for some $i \notin \mathcal{C}(I_\sigma, D)$. The theorem `Papers.arxiv_2407_09744.lemma1_literal_counterexample` proves this on the two-item, two-nonempty-transaction database $D(0) = \{0\}$, $D(1) = \{1\}$ with $\sigma$ assigning $p_0 = \mathsf{true}$, $p_1 = \mathsf{false}$, $q_0 = q_1 = \mathsf{true}$: here $I_\sigma = \{0\}$ is a minimal generator with nonempty cover $\{0\}$ and $\sigma \models \mathsf{MG}(D)$, yet $\sigma \notin \mathsf{MinModels}(\mathsf{MG}(D))$ because $q_1$ can be lowered to $\mathsf{false}$. The source proof in Appendix A (`main.tex:729-730`) explicitly constructs $\sigma$ by setting $\{i \mid q_i \in \sigma\} = \mathcal{C}(I_\sigma, D)$. Restoring this exact condition yields the repaired equivalence `Papers.arxiv_2407_09744.mem_minModels_mgCNF_iff`, the one-to-one correspondence `Papers.arxiv_2407_09744.minModelsMgCNFEquivMinimalGenerators`, and the cardinality identity `Papers.arxiv_2407_09744.card_minModels_mgCNF`.

## Source & Attribution

- **Title**: *On Lower Bounding Minimal Model Count*
- **Author(s)**: Mohimenul Kabir, Kuldeep S Meel
- **Copyright**: Copyright © 2024 Mohimenul Kabir, Kuldeep S Meel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.09744 (`arXiv:2407.09744v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
