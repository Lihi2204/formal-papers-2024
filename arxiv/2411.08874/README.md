# A Decidable Case of Query Determinacy: Project-Select Views (`arXiv:2411.08874`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wen Zhang, Aurojit Panda, Mooly Sagiv, and Scott Shenker,
*"A Decidable Case of Query Determinacy: Project-Select Views"* (`arXiv:2411.08874`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Decidable Case of Query Determinacy: Project-Select Views*
- **Author(s)**: Wen Zhang, Aurojit Panda, Mooly Sagiv, Scott Shenker
- **Copyright**: Copyright © 2024 Wen Zhang, Aurojit Panda, Mooly Sagiv, Scott Shenker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08874v1 (`arXiv:2411.08874v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Under set semantics, a family of project-select views
$\mathbf{V} = \bigcup_{i=1}^m \{ V_{i,j} : 1 \le j \le n_i \}$ with
$V_{i,j} = \pi_{U_{i,j}} \sigma_{\theta_{i,j}} R_i$ *determines* a project-select-join query
without self-joins $Q = \pi_U \sigma_\theta (R_1 \times \cdots \times R_m)$ iff
$\mathbf{V}(\mathbf{I}) = \mathbf{V}(\mathbf{I}') \implies Q(\mathbf{I}) = Q(\mathbf{I}')$
for all database instances $\mathbf{I}, \mathbf{I}'$.

This formalization establishes:

1. **Theorem 1**: exact semantic equivalence between query determinacy
   and the logical condition $(\star)$ across all relations
   $1 \le i \le m$, together with the coincidence of finite and unrestricted determinacy, proved
   via the hybrid-tuple induction and finite counterexample construction of Appendix A.
2. **First-order formula reduction and quantifier-free negation (Section 3)**: explicit
   construction of the first-order sentences `detSentenceFor` and `detSentence` in Mathlib's
   `FirstOrder.Language.Sentence`, exact semantic equivalence in any structure `M` and over any
   first-order theory `T`, and explicit construction of the quantifier-free negated matrix
   `negDetMatrix` when all selection predicates are quantifier-free (`BoundedFormula.IsQF`).
3. **Corollary 2 and concrete decidability results**: primitive recursiveness of the translation
   `detSentence` under a general `Primcodable` coding for arbitrary first-order languages (with
   both function and relation symbols), yielding Turing decidability (`ComputablePred`) whenever
   validity in `T` (or truth in `M`, or quantifier-free satisfiability in `T` for quantifier-free
   predicates) is decidable, together with unconditional Turing decidability for pure equality
   (`FirstOrder.Language.empty`) and all finite monadic relational languages.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2411_08874`) | Summary |
| :--- | :--- | :--- |
| Section 2 (L152–205) | `ProjectSelectView`, `PSJQuery`, `Determines`, `FiniteDetermines`, `phi`, `psi`, `starCondition` | Relational setup, set-semantics evaluation, and $(\star)$ |
| Theorem 1, Step `<1>1` (L210–235, L276–395) | `determines_of_forall_star` | $(\forall i, (\star)_i) \implies \mathbf{V}$ determines $Q$ |
| Theorem 1, Step `<1>2` (L210–235, L396–523) | `exists_finite_counterexample_of_not_star` | Failure of $(\star)_k$ yields finite counterexample $\mathbf{I}, \mathbf{I}'$ |
| Theorem 1, part 1 (L210–233) | `determines_iff_forall_star`, `finiteDetermines_iff_forall_star` | Determinacy $\iff \forall i, (\star)_i$ (unrestricted and finite) |
| Theorem 1, part 2, Step `<1>3` (L234, L524–529) | `finiteDetermines_iff_determines` | Finite and unrestricted determinacy coincide |
| Section 3 reduction (L239–243) | `PSDetProblem.determinesInModel_iff_realize_detSentence`, `PSDetProblem.determinesInTheory_iff_models_detSentence` | Reduction to validity of `detSentence` in `M` / `T` |
| Corollary 2 (L245–249) | `computablePred_determinesInTheory`, `computablePred_finiteDeterminesInTheory`, `computablePred_determinesInModel`, `computablePred_determinesInModel_of_isComplete` | Turing decidability (`ComputablePred`) from decidable FO validity |
| Section 3 pure-equality example (L251) | `computablePred_determinesInTheory_empty`, `computablePred_determinesInTheory_monadic` | Unconditional decidability for pure equality and monadic FO |
| Section 3 quantifier-free reduction (L253–254) | `PSDetProblem.isQF_negDetMatrix`, `PSDetProblem.not_realize_detSentenceFor_iff_realize_negDetSentence`, `computablePred_determinesInTheory_of_qfSat` | Purely existential negation with QF matrix and QF-sat decidability |

## Module Structure

- `Papers/arxiv-2411.08874/Defs.lean`: semantic database schema, tuples, instances, project-select
  views, project-select-join queries, determinacy definitions, and $(\star)$.
- `Papers/arxiv-2411.08874/Determinacy.lean`: proof of Theorem 1 (Steps `<1>1`, `<1>2`, `<1>3`).
- `Papers/arxiv-2411.08874/FormulaReduction.lean`: first-order syntactic problem instances,
  sentence construction `detSentence`, and exact semantic equivalences in structures and theories.
- `Papers/arxiv-2411.08874/QuantifierFree.lean`: quantifier-free negated matrix `negDetMatrix`,
  purely existential negation `negDetSentence`, and quantifier-free satisfiability equivalence.
- `Papers/arxiv-2411.08874/SyntaxCoding.lean`: general `Primcodable` coding for
  `FirstOrder.Language.BoundedFormula` over arbitrary signatures with functions and relations.
- `Papers/arxiv-2411.08874/ProblemCoding.lean`: `Primcodable` coding for `PSDetProblem`,
  primitive recursive formula combinators and relabeling, and bridge to `CslibFrontier`'s
  `BoundedFormula.RawCoding`.
- `Papers/arxiv-2411.08874/Decidability.lean`: `Primrec` proof for `detSentence`, Corollary 2,
  quantifier-free satisfiability decidability, and unconditional pure-equality / monadic
  decidability.
- `Papers/arxiv-2411.08874/Examples.lean`: concrete positive and negative two-relation equijoin
  examples over `ℤ` and syntactic `FirstOrder.Language.empty` witnesses.
- `Papers/arxiv-2411.08874.lean`: root module re-exporting all submodules.

## Formalization Notes

All statements and proofs in `arXiv:2411.08874` (`main.tex`) were
formalized directly with full mathematical fidelity and no source discrepancies. For Corollary 2,
Turing decidability is formalized via Mathlib's `ComputablePred` both for validity across all
models of an arbitrary first-order theory `T` and for truth in a fixed structure `M` (including
models of complete theories). The pure-equality example on line 251 reuses `CslibFrontier`'s
monadic Ehrenfeucht–Fraïssé small-model theorem and finite-validity decision procedure to obtain
unconditional Turing decidability.
