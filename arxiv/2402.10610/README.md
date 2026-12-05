# Spanning Matrices via Satisfiability Solving (`arXiv:2402.10610`)

Lean 4 (`v4.36.0`) formalization of Clemens Eisenhofer, Michael Rawson, and Laura Kovács,
*Spanning Matrices via Satisfiability Solving* (`arXiv:2402.10610`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem
axioms.

Every compiled theorem, lemma, corollary, SAT encoding, and worked example in
`main.tex` is formalized in `namespace Papers.arxiv_2402_10610`
and exported by `Papers/arxiv_2402_10610.lean`. Section 5's unsat-core refinement encoding
$\mathcal{E}_U$ includes both a public compiling counterexample to the literal equation `(9)`
(`eq:matrixConnect2`) and a sharp overflow-sentinel repair under which Theorem 5 (Completeness of
$\mathcal{E}_U$) and Theorem 6 (EPR Decidability) hold unconditionally (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Spanning Matrices via Satisfiability Solving*
- **Author(s)**: Clemens Eisenhofer, Michael Rawson, Laura Kovács
- **Copyright**: Copyright © 2024 Clemens Eisenhofer, Michael Rawson, Laura Kovács (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10610 (`arXiv:2402.10610`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_10610.lean` | Root package exporting all submodules |
| `Papers/arxiv_2402_10610/Defs.lean` | First-order clauses, amplified matrices, paths, connections, spanning, minimality, full connectivity, start appropriateness, FO soundness |
| `Papers/arxiv_2402_10610/Tableau.lean` | Connection tableaux (Fig. 1, §2.2) and tableau SAT encoding $\mathcal{E}_T$ soundness/completeness (§3, eqs. `(1)`–`(5)`) |
| `Papers/arxiv_2402_10610/MatrixEncoding.lean` | Theorem 1 (`thm:connected`), Bibel's subsumption/duplicate-freeness, $\mathcal{E}_M$ + `Cslib.Logic.PL.CNF` equivalence, Theorem 2 (`thm:sound`), Theorem 3 (`thm:complete`/`thm:rectangular`), polynomial size bounds, Lazy Solver Termination Corollary |
| `Papers/arxiv_2402_10610/Complexity/DagUnif.lean` | Flat problem encoding `FlatFOProblem` and polynomial-size DAG unification certificate equivalence (`dagUnif_iff_unifiable`) |
| `Papers/arxiv_2402_10610/Complexity/PolyTime.lean` | Binary encodings, `MatrixEncodingLanguage`, alternating verifier `matrixSigma2Verifier`, and `Turing.MultiTapeTM.ComputableInPolyTime` proof |
| `Papers/arxiv_2402_10610/Complexity.lean` | Alternating verifier soundness/completeness and Theorem 4 (`thm:complexity`: `MatrixEncodingLanguage ∈ Cslib.Complexity.SigmaP 2 encMatrixInstance`) |
| `Papers/arxiv_2402_10610/UnsatCore.lean` | Literal eq. `(9)` counterexample (`ceProblem`), repaired sentinel encoding $\mathcal{E}_U(\mu)$, soundness, relevant unsat-core lemma, and Theorem 5 (Completeness of $\mathcal{E}_U$) |
| `Papers/arxiv_2402_10610/Symmetry.lean` | Multiplicity symmetry (§6.1), Instance Symmetry Lemma & Corollary (§6.2), `TermLt` ordering, Spanning Order Lemma (`lem:reorder`) & Substitution Symmetry Completeness Corollary (§6.3) |
| `Papers/arxiv_2402_10610/Avatar.lean` | Variable-disjoint AVATAR clause splitting (§6.5), relaxed encoding `(12)` (`eq:avatarConnect`), soundness, completeness, and exhaustion soundness |
| `Papers/arxiv_2402_10610/EPR.lean` | Bernays–Schönfinkel / EPR fragment, finite Herbrand spanning completeness, pigeonhole bound `c^v + 1`, and Theorem 6 (`thm:epr`, `epr_decidability`) |
| `Papers/arxiv_2402_10610/Examples.lean` | Worked paper examples (Figs. 2 & 3, `ex:infExt`, input-subsumption failure) |
| `Papers/arxiv_2402_10610/Witnesses.lean` | Section 6.4 Herbrand/ordering examples, Section 6.5 AVATAR connection-problem example, and joint non-vacuity witnesses for Theorems 4 and 6 and Section 6 |

## Formalization Notes

### Literal Equation `(9)` (`eq:matrixConnect2`, `main.tex:457, 475, 496-498`, `arXiv:2402.10610`)

In Section 5 (`main.tex:457`), equation `(9)` introduces a single extra copy index $k = \mu(D) + 1$
inside the connectivity disjunction via $S_D^{\mu(D)+1} \wedge \langle L \sim K \rangle$, where
$\langle L \sim K \rangle$ participates in global unification constraints. When two literals of the
currently representable submatrix require distinct copies of the same clause $D$ with incompatible
unifiers, forcing both onto the single extra copy $D^{\mu(D)+1}$ causes a global unification clash
even when all $\kappa$-assumptions are dropped, producing an empty unsatisfiable core $\emptyset$
on a refutable problem and contradicting the empty-core claim (`main.tex:475`) and case (1) of the
proof of Theorem 5 (`main.tex:496-498`).

- **Public counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2402_10610.literal_unsatCoreEncoding_empty_core_counterexample` constructs the
  2-clause EPR problem `ceProblem` ($S := P(a) \vee P(b)$ as start clause, $D := \forall x.\,\neg P(x)$)
  at initial multiplicity $\mu_0 = (1, 0)$, proves all standing hypotheses
  (`ceProblem_startAppropriate` and the 3-clause minimal spanning matrix
  `ceProblem_minimalSpanning`), and shows that `IsLiteralUnsatCoreModel ceProblem μ₀ val` has no
  propositional model even with zero $\kappa$-assumptions (empty unsat core $\emptyset$).
- **Sharp repair**: In `Papers.arxiv_2402_10610.IsUnsatCoreModel`, the overflow sentinel
  `UnsatCoreVar.overflow d` (corresponding to $S_D^{\mu(D)+1}$ and guarded by
  $\kappa_D := \neg\,\text{overflow}(d)$) acts as a fresh-copy capacity marker in `(9)` and $F_L$
  in `(10)` whenever `CanConnectFresh` holds, without introducing unification atoms on a single
  shared copy index or outgoing connection obligations, while preserving multiplicity monotonicity
  `overflow d → sel d k` for $k < \mu(d)$. Under this repair, soundness
  (`unsatCoreEncoding_sound`), relevant unsat-core inclusion (`unsatCore_contains_missing`),
  Theorem 5 (`unsatCore_fair_refinement_complete`), and Theorem 6 (`epr_search_terminates`,
  `epr_decidability`) are all proved unconditionally.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| §2.2, Fig. 1 (`main.tex:124-171`) & §3 eqs. `(1)`–`(5)` (`main.tex:266-329`) | `ClosedBranch`, `ClosedTableau`, `closedTableau_unsat_firstOrder`, `IsTableauEncodingModel`, `tableauEncoding_sound`, `tableauEncoding_complete` | Exact match: first-order clausal problem `prob : FOProblem L α`, depth budget `d : ℕ`, global substitution `σ`, and propositional valuation `val : TableauVar prob → Bool`; all typeclasses infer cleanly. | Closed connection tableau refutes `prob.Satisfiable`; `IsTableauEncodingModel prob d val` is sound and complete for `ClosedTableau prob σ d`. | `FirstOrder.Language`, `FirstOrder.Language.Term`, `FirstOrder.Language.Structure`, `FOProblem`, `ClosedBranch`, `ClosedTableau`, `IsTableauEncodingModel`. | Genuine FO syntax/semantics on Mathlib; non-vacuity witnessed on Fig. 2 by `fig2_closedTableau` and `fig2_matrixEncodingModel`; zero totalization issues. | `FAITHFUL` |
| Fig. 2 (`fig:tabvsmat`, `main.tex:191-239`) & Fig. 3 (`fig:openPath`, `main.tex:240-263`) | `fig2Problem`, `fig2_isSpanning`, `fig2_minimalSpanning`, `fig2_closedTableau`, `fig2_matrixEncodingModel`, `fig3_fullyConnected_unifiable_not_spanning` | Concrete non-EPR 2-clause signature `Fig2Lang` with unary `f` and `P`, zero extra hypotheses. | Fig. 2 `{C₀⁰, C₁⁰, C₁¹}` is minimal spanning, yields a depth-1 closed tableau and `IsMatrixEncodingModel`, and refutes `fig2Problem.Satisfiable`; Fig. 3 is fully connected and unifiable yet has the bold open path. | `FOProblem`, `IsSpanning`, `IsMinimalSpanning`, `IsFullyConnected`, `ClosedTableau`, `IsMatrixEncodingModel`. | Exact literal-by-literal reproduction of Figs. 2 and 3; proves sharpness of Theorem 1 and necessity of open-path elimination `(8)`. | `FAITHFUL` |
| Theorem (Fully Connected Matrix) (`thm:connected`, `main.tex:346-357`) | `fullyConnected_of_minimalSpanning` | Exact match: `{prob : FOProblem L α}`, `{M : prob.ClauseMatrix}`, `{σ}`, `{Con}`, `(hmin : prob.IsMinimalSpanning M)`, `(hspan : prob.IsSpanning σ M Con)`. | `prob.IsFullyConnected M Con` (every literal occurrence in `M` connects to a literal in a distinct clause of `M`). | `FOProblem.IsMinimalSpanning`, `FOProblem.IsSpanning`, `FOProblem.IsFullyConnected`. | Universe-polymorphic over arbitrary `FirstOrder.Language.{u, v}` and variable type `α : Type w`; jointly inhabited on `fig2Problem` and `ceProblem`. | `FAITHFUL` |
| Theorem (Soundness) (`thm:sound`, `main.tex:401-408`) | `matrixEncoding_sound`, `matrixEncoding_unsat_firstOrder`, `eval_matrixEncodingCNF_iff` | Exact match: `{prob : FOProblem L α}`, `{d : ℕ}`, `{val : MatrixVar prob d → Bool}`, `(hmod : IsMatrixEncodingModel prob d val)` (plus explicit `Cslib.Logic.PL.CNF` equivalence when `d` is fixed). | Yields global unifier `σ` with `prob.IsSpanning σ (selectedMatrix val) (selectedConns val)`, `(selectedMatrix val).card ≤ d`, and `¬ prob.Satisfiable`. | `IsMatrixEncodingModel`, `selectedMatrix`, `selectedConns`, `matrixEncodingCNF`, `Cslib.Logic.PL.CNF`. | Exact semantic correspondence with constraints `(6)`–`(8)` and explicit `Cslib.Logic.PL.CNF` formula; jointly inhabited by `fig2_matrixEncodingModel`. | `FAITHFUL` |
| Theorem (Completeness) (`thm:complete`, `thm:rectangular`, `main.tex:410-421`) | `matrixEncoding_complete`, `matrixEncoding_complete_exact`, `matrixEncoding_complete_of_minimal` | Matches source plus standing start-clause condition `(hstartApp : prob.StartAppropriate)` (`main.tex:163`), `{M}`, and `hspan : prob.HasSpanningConnections M` (or `hmin` with `prob.ContainsStart M`). | Produces `val : MatrixVar prob M.card → Bool` satisfying `IsMatrixEncodingModel prob M.card val` and `IsExactMatrixEncodingModel prob M.card val` (`|selectedMatrix val| = M.card`, via compaction and exact-size padding). | `FOProblem.StartAppropriate`, `FOProblem.HasSpanningConnections`, `IsMatrixEncodingModel`, `IsExactMatrixEncodingModel`. | Compacting copy indices into `0 .. M.card - 1` via `compactMatrix` and exact-size padding faithfully formalize `thm:complete` and `thm:rectangular`; witnessed by `fig2_matrixEncodingModel`. | `FAITHFUL` |
| Theorem (Complexity Bound) (`thm:complexity`, `main.tex:423-435`) | `MatrixEncodingLanguage`, `encMatrixInstance`, `matrixSigma2Verifier`, `computableInPolyTime_matrixSigma2Verifier`, `isAlternatingVerifier_matrixSigma2`, `matrixEncodingLanguage_mem_SigmaP_two`, `card_selector_vars`, `card_connection_vars`, `card_matrixVar` | Exact match: flat first-order problems `FlatFOProblem` with depth `d` encoded in unary (`encMatrixInstance`), matching the paper's measurement in input size plus proof size (`main.tex:425`). | `MatrixEncodingLanguage ∈ Cslib.Complexity.SigmaP 2 encMatrixInstance` via an explicit polynomial-time multi-tape Turing verifier (`Turing.MultiTapeTM.ComputableInPolyTime`) and DAG unification equivalence (`dagUnif_iff_unifiable`). | `Cslib.Complexity.SigmaP`, `Cslib.Complexity.IsAlternatingVerifier`, `Turing.MultiTapeTM.ComputableInPolyTime`, `IsDagUnifCert`, `MatrixEncodingLanguage`. | Uses canonical `CslibFrontier` `SigmaP 2` and multi-tape TM poly-time predicates; non-vacuity (`∈` and `∉`) proved in `matrixEncodingLanguage_nonvacuous`. | `FAITHFUL` |
| Corollary (Termination) (`main.tex:437-439`) | `LazySolverState`, `LazySolverRun`, `lazySolver_terminates`, `lazySolverRun_steps_le` | Exact match: finite problem `prob`, fixed depth `d : ℕ`, and any valid relaxation state `st : LazySolverState prob d`. | Every lazy SAT-plus-user-propagator run blocking spurious models/open paths at fixed `d` terminates in at most `2 ^ (d · c + (d · l)²)` steps, and a sound-and-complete run exists from every `st`. | `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Clause`, `LazySolverState`, `LazySolverRun`. | Proved via induction on the strictly decreasing cardinality `remainingModels` of remaining `MatrixVar prob d → Bool` valuations; zero surrogate measures. | `FAITHFUL` |
| Example (`ex:infExt`, `main.tex:477-485`) | `infExtProblem`, `infExt_fairness_example` | Concrete 3-clause problem `C := P(a)`, `D := ¬P(x) ∨ P(f(x))`, `E := ¬P(y)` over `AFLang`, zero extra hypotheses. | For every `n`, `{D, E}` is an unsat core at `μ = (1, n, 0)` containing `κ_D`; once `μ(E) ≥ 1`, `{C⁰, E⁰}` yields a `κ`-satisfying model of `IsUnsatCoreModel`. | `IsUnsatCore`, `IsUnsatCoreModel`, `SatisfiesKappa`. | Directly witnesses the fairness requirement of Section 5 on the paper's exact 3-clause input. | `FAITHFUL` |
| Theorem (Completeness of $\mathcal{E}_U$) (`main.tex:452-504`) | `literal_unsatCoreEncoding_empty_core_counterexample`, `unsatCoreEncoding_sound`, `unsatCoreEncoding_unsat_firstOrder`, `unsatCore_contains_missing`, `unsatCore_fair_refinement_complete`, `mkAllCoreSchedule` | Exact match with standing `(hstartApp : prob.StartAppropriate)`, fair schedule `(sched : RefinementSchedule prob)`, and repaired sentinel encoding `IsUnsatCoreModel` (replacing literal shared-copy unification on `k = μ(D) + 1` in `(9)`). | Disproves literal `(9)` on `ceProblem` (`∅` core at `μ₀ = (1, 0)`); under repaired `IsUnsatCoreModel`, proves soundness, missing-clause inclusion in every unsat core, and existence of step `t` admitting a `κ`-satisfying model of $\mathcal{E}_U(\mu_t)$. | `IsLiteralUnsatCoreModel`, `IsUnsatCoreModel`, `SatisfiesKappa`, `IsUnsatCore`, `RefinementSchedule`. | Counterexample proved under standard Lean axioms on genuine EPR problem `ceProblem` satisfying all standing assumptions; sharp repair restores Theorem 5 and downstream Theorem 6 unconditionally. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| §6.1 Multiplicity Symmetry (`eq:clauseIndexOrder`, `main.tex:514-524`) | `IsPrefixClosedModel`, `matrixEncoding_prefixClosed_complete` | Exact match: `(hstart : prob.StartAppropriate)`, `(hspan : prob.HasSpanningConnections M)`, `M.card ≤ d`. | Produces a model `val` of $\mathcal{E}_M$ additionally satisfying `val (.sel c (i+1)) = true → val (.sel c i) = true`. | `IsPrefixClosedModel`, `IsMatrixEncodingModel`, `compactMatrix`. | Direct proof via copy-index compaction without losing any spanning matrices; jointly witnessed with §§6.2–6.3 by `epr_and_symmetry_nonvacuous`. | `FAITHFUL` |
| §6.2 Bibel's Subsumption & Input-Subsumption Example (`main.tex:529-541`) | `spanning_erase_of_subsumed`, `subsumptionFree_of_minimalSpanning`, `duplicateFree_of_minimalSpanning`, `subProblem_subsumption_failure` | Exact match: minimal spanning matrix `M` with `(Con, σ)` for Bibel's lemma; concrete 4-clause `subProblem` for the example. | No clause in a minimal spanning matrix is subsumed by or duplicates another modulo `σ`; on `subProblem`, `{C⁰, E⁰, F⁰}` is minimal spanning, every minimal matrix using `C` uses `E`, and `σ(E⁰)` is subsumed by `D`. | `FOProblem.substClauseSet`, `FOProblem.IsMinimalSpanning`, `FOProblem.IsSpanning`. | Proves Bibel's Lemma 6.8 directly under standard Lean axioms; exact verification of `main.tex:533-541`. | `FAITHFUL` |
| Lemma (Instance Symmetry) & Corollary (Instance Symmetry Completeness) (`main.tex:543-556`) | `IsStartMinimalOrder`, `HasInstanceSymmetry`, `instance_symmetry`, `instance_symmetry_completeness` | Exact match: arbitrary linear order `ord` on input clauses, matrix `M` with spanning `(Con, σ)`, clause `D ∈ M` with `C ≺ D` and `ρ(C) = σ(D)` (no start-minimal restriction needed in the swap lemma; corollary preserves start-clause minimality via `ord`). | Swapping `D` for a fresh copy of `C` preserves spanningness and size `≤ M.card`; forbidding `HasInstanceSymmetry` retains completeness via well-founded descent on the sum of clause ranks. | `FOProblem.substClauseSet`, `HasInstanceSymmetry`, `FOProblem.IsSpanning`, `FOProblem.IsMinimalSpanning`. | Exact match to `main.tex:546-556` with universe-polymorphic `L` and `α`; witnessed by `epr_and_symmetry_nonvacuous`. | `FAITHFUL` |
| Lemma (Spanning Order, `lem:reorder`) & Corollary (Substitution Symmetry Completeness) (`main.tex:559-590`) | `TermLt`, `termLt_subst`, `termLt_trichotomous_ground`, `RespectsSubstOrder`, `spanning_order`, `substitution_symmetry_completeness`, `combined_symmetry_completeness` | Exact match: total function-symbol order `(funcOrd : LinearOrder (Σ n, L.Functions n))`, minimal (hence duplicate-free) spanning matrix `M` with copies `C^i, C^j` (`i < j`). | `TermLt` is irreflexive, transitive, substitution-stable, and trichotomous on ground terms; swapping `C^i` and `C^j` yields `¬ TermListGe funcOrd (σ'(x̄_i)) (σ'(x̄_j))`; iterated reordering preserves completeness (jointly with §§6.1–6.2). | `TermLt`, `TermListLt`, `TermListGe`, `clauseVars`, `RespectsSubstOrder`. | Exact formalization of the paper's lexicographic head-then-args term order; non-vacuity proved by `epr_and_symmetry_nonvacuous` and `herbrand_af_ordering_constraints`. | `FAITHFUL` |
| §6.4 Herbrand & Ordering Constraints (`main.tex:592-600`) | `herbrand_two_const_unsat`, `termLt_cycle_unsat`, `herbrand_af_ordering_constraints` | Exact match: two-constant Herbrand universe `{a, b}`, arbitrary linear function-symbol order for `x ≺ y ≺ z ≺ x`, and `a ≺ f` on `AFLang`. | Proves `¬ (t ≠ a ∧ t ≠ b)`, `¬ (TermLt x y ∧ TermLt y z ∧ TermLt z x)`, `¬ TermLt t a`, and `TermLt t (f(a)) → t = a` for all closed terms `t`. | `TermLt`, `TwoConstLang`, `AFLang`. | Verifies every concrete constraint example in Section 6.4 over genuine closed `FirstOrder.Language.Term Empty`. | `FAITHFUL` |
| §6.5 AVATAR Clause Splitting (`eq:avatarConnect`, `main.tex:602-646`) | `ClauseSplitting`, `AvatarModel`, `IsAvatarMatrixModel`, `avatarEncoding_sound`, `avatarEncoding_complete`, `avatar_exhaustion_unsat_firstOrder`, `avatarExample_exhaustion_unsat` | Exact match: variable-disjoint `ClauseSplitting prob`, AVATAR assignment `av : AvatarModel sp`, relaxed encoding `IsAvatarMatrixModel av d val`. | `IsAvatarMatrixModel av d val` refutes `AvatarModel.ActiveSatisfiable av`; every $\mathcal{E}_M$ model extends to `IsAvatarMatrixModel av d`; exhausting all `av` proves `¬ prob.Satisfiable`; verified on `P(x), ¬P(a) ∨ Q(a), ¬Q(x)`. | `ClauseSplitting`, `AvatarModel`, `AvatarModel.ActiveSatisfiable`, `IsAvatarMatrixModel`. | Genuine variable-disjoint component splitting and first-order realization proof; non-vacuity proved on the paper's exact 3-clause example in `avatarExample_exhaustion_unsat`. | `FAITHFUL` |
| Theorem (EPR Decidability) (`thm:epr`, `main.tex:648-671`) | `FOProblem.IsEPROver`, `eprBound`, `epr_herbrand_spanning_of_unsat`, `IsEPRUnsatCoreModel`, `epr_overflow_false_of_ge_bound`, `epr_not_mem_minimal_unsatCore`, `epr_empty_core_satisfiable`, `epr_search_terminates`, `epr_decidability` | Exact match: `[DecidableEq α]`, decidable equality on symbols, `(hepr : prob.IsEPROver H)` (finite nonempty constant set `H`), `(hstart : prob.StartAppropriate)`, and minimal-unsat-core search oracle `EPRStepResult prob H μ`. | Every clause multiplicity is bounded by `c^v + 1` via pigeonhole + duplicate elimination (`epr_not_mem_minimal_unsatCore`); proof search over $\mathcal{E}_U$ terminates in at most `eprPotential prob H (initialMultiplicity prob)` steps and decides `prob.Satisfiable`. | `FOProblem.IsEPROver`, `eprBound`, `IsEPRUnsatCoreModel`, `IsEPRMinimalUnsatCore`, `EPRStepResult`, `eprPotential`. | Unconditional finite Herbrand completeness proved directly on Mathlib's `FirstOrder.Language.Structure`; built on repaired `IsUnsatCoreModel`; jointly inhabited on `eprWitnessProblem` via `epr_and_symmetry_nonvacuous`. | `FAITHFUL` |

## Upstream Library Declarations Reused

- **Mathlib**: `FirstOrder.Language`, `FirstOrder.Language.Term`, `FirstOrder.Language.Structure`,
  `FirstOrder.Language.Constants.term`, `Polynomial`, `Finset`, `Fintype`, `LinearOrder`,
  and pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`).
- **Cslib**: `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Clause` (via
  `CslibFrontier.Logics.Propositional.CNF`).
- **CslibFrontier**: `Cslib.Complexity.SigmaP`, `Cslib.Complexity.mem_SigmaP`,
  `Cslib.Complexity.IsAlternatingVerifier`, `Cslib.Complexity.Alternation`
  (`CslibFrontier.Computability.Complexity.Classes.PH`), and
  `Turing.MultiTapeTM.ComputableInPolyTime` plus binary/unary/list/pair encodings
  (`CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime` and
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.*`).
