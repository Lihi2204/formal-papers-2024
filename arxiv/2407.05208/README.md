# A Higher-Order Vampire (Short Paper) (`arXiv:2407.05208`)

Lean 4 formalization of the mathematical content of *A Higher-Order Vampire (Short Paper)* by Ahmed Bhayat and Martin Suda (`arXiv:2407.05208v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Higher-Order Vampire (Short Paper)*
- **Author(s)**: Ahmed Bhayat, Martin Suda
- **Copyright**: Copyright © 2024 Ahmed Bhayat, Martin Suda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05208v1 (`arXiv:2407.05208v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical components in `arXiv:2407.05208v1`:

1. **Rank-1 polymorphic higher-order syntax & Henkin semantics** (Sections 2–3, `main.tex:130-226`): monomorphic and rank-1 polymorphic types over `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty`, De Bruijn λ-terms, substitutions, β-reduction, first-order subterm contexts, literals, clauses, flex-flex literals, general extensional combinatory-complete Henkin models, and the canonical full Henkin model.
2. **Depth-bounded constrained preunification** (Section 2, `main.tex:149-197`, Figure 1): Huet-style preunification steps (`Delete`, `Decompose`, `Orient`, `Elim`, `Imitate`, `Project`, `Beta`), constrained unifiers `U_n(s, t)`, soundness under general Henkin models, finiteness and exponential branching-factor bounds on bounded-depth trees, and the worked Figure 1 unification tree.
3. **Higher-order superposition calculus with unification constraints** (Section 3, `main.tex:199-373`, Examples 1–2): all seven inference rules (`Sup`, `EqFact`, `EqRes`, `ArgCong`, `FlexFlexSimp`, and depth-0 `Imitate` and `Project`) together with β-normalization, expressed via `Cslib.Logic.PL.LineRule` / `LineProof`, proved sound and refutationally sound over all Henkin models, plus complete formal `LineProof` refutations for Examples 1 and 2 and an explicit non-vacuity witness.
4. **Applicative De Bruijn encoding** (Section 4, `main.tex:381-402`): rank-1 polymorphic first-order logic distinguishing `↦` from `→`, the applicative signature (`app`, `lam`, `d_i`), computable type-guided encoding and left-inverse decoding, bidirectional typing soundness under De Bruijn scoping, type erasure, and the two concrete encoding examples.
5. **Deterministic and probabilistic greedy schedule building** (Section 5, `main.tex:448-465`; Appendix A, `main.tex:663-723`, Table 3): Chvátal's weighted set-cover greedy formulation (via `Cslib.Algorithms.Lean.SetCover.greedy`) including coverage, harmonic/`(1 + log d)` time bounds, and a suboptimality counterexample; the right-censored runtime probability estimator with monotonicity theorems and exact verification of all five intervals in Table 3; and independent-strategy expected coverage proved monotone and submodular (via `Cslib.Algorithms.Lean.Submodular`), yielding the `(1 - e⁻¹)` greedy approximation guarantee and exact verification of the Appendix A numerical example.

**Empirical and conjectural scope notes:**
- Section 5 benchmark statistics and solver evaluations (Tables 1–2, `main.tex:427-447, 471-600`) and Appendix A's experimental cactus plot (Figure 2, `main.tex:724-772`) report empirical TPTP/Sledgehammer measurements rather than mathematical theorems and are outside the scope of proof formalization.
- The authors' open conjecture that the depth-0 calculus with `Imitate` and `Project` is refutationally complete (`main.tex:334-341`) is formalized as the explicit predicate `Papers.arxiv_2407_05208.DepthZeroRefutationallyComplete` (`Prop`, not an axiom).

## Module Structure

| Module | Source section (`main.tex`) | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2407_05208/Syntax.lean` | §§2–3 (`130–226`) | Polymorphic types, `Term`, `HasType`, substitutions, β-reduction, `FOCtx`, `Literal`, `Clause`, `IsFlexFlex`. |
| `Papers/arxiv_2407_05208/Semantics.lean` | §§2–3 (`130–226`) | `HenkinModel`, `fullHenkinModel`, bracket-abstraction `eval`/`evalClosed`, soundness lemmas, `not_satisfiesClause_of_allFlexFlex`. |
| `Papers/arxiv_2407_05208/Unification.lean` | §2 (`149–197`), Fig. 1 | `ConstrainedUnifier`, `PreunifyStep`, `PreunifyPath`, `UnifTree`, `depthN_finite`, `depthN_length_le`, `fig1Tree`. |
| `Papers/arxiv_2407_05208/Calculus.lean` | §3 (`199–341`) | `CalculusParams`, `HOSupStep`, `hoSupRules`, per-rule soundness, `calculus_sound`, `calculus_refutationally_sound`, `calculus_sound_nonvacuous`. |
| `Papers/arxiv_2407_05208/Examples.lean` | §3 (`344–373`), Ex. 1–2 | Formal `LineProof` refutations (`example1_refutation`, `example2_refutation`), unsatisfiability corollaries, and counterexample witnesses. |
| `Papers/arxiv_2407_05208/Encoding.lean` | §4 (`381–402`) | `FOFuncScheme`, `FOTerm`, `FOHasType`, `AppFOSym`, `encodeTerm?`, `decodeTerm`, `encodeTerm?_sound`, `hasType_of_foHasType_dbScoped`, examples. |
| `Papers/arxiv_2407_05208/Schedule.lean` | §5 (`448–465`), App. A (`663–723`) | `deterministicGreedySchedule`, `RunStatus`, `runtimeProbEstimate`, `table3_estimates`, `problemCoverage`, `expectedCoverage`, submodular greedy bound, Appendix A example. |
| `Papers/arxiv_2407_05208.lean` | All | Root re-export module for `Papers.arxiv_2407_05208`. |

## Upstream Declarations Reused

- `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty` (`Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic`): higher-order simple type carrier underlying `GroundTy` and `PolyTy`.
- `Cslib.Logic.PL.LineRule`, `Cslib.Logic.PL.LineProof`, `Cslib.Logic.PL.LineProof.holds` (`CslibFrontier.Logics.Propositional.LineProof`): abstract inference rules, multi-step proof derivations, and generic soundness induction for `hoSupRules`, `calculus_sound`, `example1_refutation`, and `example2_refutation`.
- `Cslib.Algorithms.Lean.SetCover.greedy`, `costPerUncovered`, `bestSet_spec`, `greedy_covers`, `greedy_subset`, `nodup_greedy`, `sum_greedy_le_harmonic_mul`, `sum_greedy_le_one_add_log_mul` (`CslibFrontier.Algorithms.Lean.SetCover.Greedy`): deterministic greedy weighted set-cover schedule and its Chvátal approximation bounds.
- `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `marginalGain`, `isSubmodular_iff_marginalGain_le`, `isSubmodular_sum`, `submodularGreedy`, `one_sub_exp_neg_one_mul_le_submodularGreedy` (`CslibFrontier.Algorithms.Lean.Submodular.{Basic,Greedy}`): submodularity and `(1 - e⁻¹)` greedy approximation guarantee for independent-strategy expected coverage.

## Key Formalized Results

All declarations live under `namespace Papers.arxiv_2407_05208`.

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §2–3 Typing & β-reduction (`138–226`) | `HasType.unique`, `HasType.substTy`, `HasType.subst`, `HasType.betaStep`, `FOCtx.hasType_replace` | Type uniqueness and preservation under type/term substitution, β-reduction, and FO-subterm replacement. |
| §2–3 Henkin semantics (`138–226`) | `eval_betaStep`, `eval_subst`, `evalClosed_foCtx_congr`, `not_satisfiesClause_of_allFlexFlex` | Soundness of β-equivalence, substitution, FO congruence, and non-satisfiability of all-flex-flex clauses. |
| §2 Bounded preunification (`155–183`) | `preunifyPath_sound`, `UnifTree.depthN_finite`, `UnifTree.depthN_length_le` | Semantic soundness of constrained preunifiers and finiteness (`≤ B ^ n`) of depth-`n` unifier sets `U_n(s, t)`. |
| §2 Figure 1 (`184–197`) | `fig1_depth2_count`, `fig1_depth3_count`, `fig1_depthN_ge_three`, `fig1_exactDepth_gt_three`, `fig1_depthN_sound` | Cardinalities, depth behavior, and soundness of the Figure 1 unification tree for `x a b ≟ f b a`. |
| §3 Inference rules (`228–332`) | `sup_sound`, `eqFact_sound`, `eqRes_sound`, `argCong_sound`, `flexFlexSimp_sound`, `imitate_sound`, `project_sound`, `betaSimp_sound`, `calculus_sound`, `calculus_refutationally_sound`, `calculus_sound_nonvacuous` | Soundness of all 7 calculus rules plus β-normalization, refutational soundness, and a non-degenerate 2-element model witness. |
| §3 Example 1 (`344–359`) | `example1_refutation`, `example1_unsatisfiable` | Depth-1 `LineProof` refutation of `x a b ≉ f b a ∨ x c d ≉ f b a` and semantic unsatisfiability. |
| §3 Example 2 (`361–373`) | `example2_refutation`, `example2_unsatisfiable` | Depth-0 `LineProof` refutation of `{f a ≈ c, h (y b) (y a) ≉ h (g (f b)) (g c)}` and semantic unsatisfiability. |
| §4 Applicative encoding (`381–402`) | `encodeTerm?_sound`, `decodeTerm_encodeTerm?`, `encodeTerm?_injective`, `hasType_of_foHasType_dbScoped`, `eraseTypes_encodeTerm?`, `encode_identity_example`, `encode_nested_lambda_example` | Lossless type-preserving rank-1 polymorphic FO applicative De Bruijn encoding, converse scoped soundness, and both paper examples. |
| §5 Greedy schedule (`448–465`) | `gainPerUnitTime_le_iff_costPerUncovered_le`, `deterministicGreedySchedule_covers`, `deterministicGreedySchedule_time_le_harmonic`, `deterministicGreedySchedule_time_le_one_add_log`, `deterministicGreedySchedule_not_always_optimal` | Equivalence of gain-per-unit-time to Chvátal's cost-per-uncovered, coverage, harmonic/`(1 + log d)` bounds, and suboptimality witness. |
| App. A Table 3 (`684–710`) | `runtimeProbEstimate_nonneg`, `runtimeProbEstimate_le_one`, `runtimeProbEstimate_set_gaveUp`, `runtimeProbEstimate_set_success`, `runtimeProbEstimate_set_timeout`, `table3_estimates` | Bounds, transition monotonicity, and exact values `0/4, 1/4, 1/4, 1/3, 2/3` across intervals `I₁–I₅`. |
| App. A Expected coverage (`676–679, 717–723`) | `problemCoverage_insert`, `expectedCoverage_marginalGain`, `monotone_expectedCoverage`, `isSubmodular_expectedCoverage`, `expectedCoverage_greedy_approx`, `appendixA_coverage_example`, `appendixA_coverage_example_witness` | Exact marginal-gain update, monotonicity, submodularity, `(1 - e⁻¹)` greedy bound, and the `0.6 + (1 - 0.6) * 0.8 = 0.92` example. |

## Formalization Notes

A few minor typographical and notational discrepancies in `main.tex` (`arXiv:2407.05208v1`) surfaced during formalization and are documented and resolved under standard Lean axioms as follows:

1. **Inclusive-leaf vs. exact-depth count in Figure 1 (`main.tex:171-174` vs. `main.tex:191-193`)**:
   - The definition at `main.tex:171-174` defines a depth-$n$ unifier as a node reached by a path that *"contains exactly $n$ imitation and projection steps, or reaches a leaf using fewer than $n$ such steps"*. Under this inclusive-leaf definition (`UnifTree.depthN`), the 4 depth-3 leaves of Figure 1 remain depth-$n$ unifiers for every $n \ge 3$ (`Papers.arxiv_2407_05208.fig1_depthN_ge_three`), whereas `main.tex:192-193` remarks that *"there are no depth $n$ unifiers for $n > 3$"*.
   - Under the strict exact-depth reading (`UnifTree.exactDepth`), the count is indeed `0` for all $n > 3$ (`Papers.arxiv_2407_05208.fig1_exactDepth_gt_three`). Both predicates are formalized in `Unification.lean` alongside the depth-2 count of 5 (`fig1_depth2_count`) and depth-3 count of 4 (`fig1_depth3_count`).

2. **Constraint literal typo in Figure 1 (`main.tex:191`)**:
   - Line 191 prints $C_{\sigma_1} = C_{\sigma_2} = \{x_2 \, a \, b \not\approx b\}$ for the depth-2 unifiers of $x \, a \, b \stackrel{?}{=} f \, b \, a$. After imitating $f$ and decomposing $f \, (x_1 \, a \, b) \, (x_2 \, a \, b) \stackrel{?}{=} f \, b \, a$, the two resulting pairs are $x_1 \, a \, b \stackrel{?}{=} b$ and $x_2 \, a \, b \stackrel{?}{=} a$, so solving the first pair leaves the second pair as the constraint $\{x_2 \, a \, b \not\approx a\}$.
   - The formalization uses the mathematically corrected constraint $\{x_2 \, a \, b \not\approx a\}$ in `Papers.arxiv_2407_05208.fig1Pair2` and `Papers.arxiv_2407_05208.fig1_depth2_count` (`Unification.lean`).

3. **Metavariable naming in `EqRes` (`main.tex:250,259,261`)**:
   - The `EqRes` rule displays the premise literal as $s \not\approx t'$ at `main.tex:250`, states $\sigma \in U_n(t, s)$ jointly with `EqFact` at `main.tex:259`, and refers to the eligible literal as $s \not\approx s'$ at `main.tex:261`.
   - In `Papers.arxiv_2407_05208.HOSupStep.eqRes` (`Calculus.lean`), the metavariables are standardized to $s \not\approx s'$ with initial unification pair `init s s'`, matching `main.tex:261`.

4. **Imitation term body in Example 1 (`main.tex:351` vs. `main.tex:353`)**:
   - Line 351 prints the depth-1 imitation binding as `x ↦ λ y, z. f (x₁ a b) (x₂ a b)` (constant body ignoring `y, z`) rather than `λ y, z. f (x₁ y z) (x₂ y z)`. Applying the printed constant-body binding to `x c d ≉ f b a` and β-reducing yields `f (x₁ a b) (x₂ a b) ≉ f b a` rather than `f (x₁ c d) (x₂ c d) ≉ f b a` (`Papers.arxiv_2407_05208.example1_line351_constant_body_mismatch`).
   - Using the intended Huet imitation binding `λ y, z. f (x₁ y z) (x₂ y z)` produces clause $C_1$ on line 353 verbatim and completes the full depth-1 refutation (`Papers.arxiv_2407_05208.example1_refutation`).

5. **`Imitate` vs. `Project` in the final step of Example 2 (`main.tex:371`)**:
   - Line 371 writes that `⊥` is derived from `C₇ = x b ≉ b ∨ c ≉ c ∨ x a ≉ a` by applying `Imitate` to the first or third literal. Applying `Imitate` to `x b ≉ b` binds `x ↦ λ w. b`, yielding `b ≉ b ∨ c ≉ c ∨ b ≉ a`, which is jointly satisfiable with `C₁ = f a ≈ c` in a 2-element Henkin model where `a ≠ b` (`Papers.arxiv_2407_05208.example2_imitate_c7_satisfiable`), so `⊥` cannot be derived from it by any sound rule.
   - Applying `Project` (`x ↦ λ w. w`) instead yields `b ≉ b ∨ c ≉ c ∨ a ≉ a`, from which three depth-0 `EqRes` deletions derive `⊥` (`Papers.arxiv_2407_05208.example2_refutation`).
