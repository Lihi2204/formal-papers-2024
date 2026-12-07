# Field Knowledge as a Dual to Distributed Knowledge: A Characterization by Weighted Modal Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaolong Liang and Yì N. Wáng, *Field Knowledge as a Dual to Distributed Knowledge: A Characterization by Weighted Modal Logic* (`arXiv:2407.00687v1`, published in *Fourth International Workshop on Logics for New-Generation Artificial Intelligence (LNGAI 2024)*, pp. 9–31, College Publications).

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source of Xiaolong Liang and Yì N. Wáng, *Field Knowledge as a Dual to Distributed Knowledge: A Characterization by Weighted Modal Logic* (`arXiv:2407.00687v1`, `main.tex`), together with formal counterexamples and amended results in Lean 4.

### 1. Subscript Typo in Example 2.3 (`\label{ex1}`, `main.tex` line 288)

- **Compiled statement**: In Example 2.3 (`main.tex`, line 288), the second bullet lists as true at the factual state $s_1$:
  $$K_b (p \wedge r) \land \neg (K_a q \vee K_a \neg q) \quad \text{(Bob knows that } p \text{ and } r\text{, but doesn't know whether } q\text{.)}$$
- **Note**: In the model $(M, s_1)$ of Example 2.3 (`main.tex` lines 244–250), $\mathcal{C}(a) = \{\alpha, \beta\}$, $\mathcal{C}(b) = \{\alpha, \gamma\}$, $E(s_1, s_1) = \{\alpha, \beta, \gamma\}$, $E(s_1, s_3) = \{\alpha, \beta\}$, $E(s_1, s_2) = \{\alpha, \gamma\}$, and $E(s_1, s_4) = \{\alpha\}$. Hence the states $t$ satisfying $\mathcal{C}(a) \subseteq E(s_1, t)$ are precisely $s_1$ and $s_3$. Since $\nu(s_1) = \{p, r\}$ and $\nu(s_3) = \{p\}$, neither $s_1$ nor $s_3$ satisfies $q$, so $(M, s_1) \models K_a \neg q$. Consequently, $\neg(K_a q \lor K_a \neg q)$ is false at $s_1$, whereas the intended formula with subscript $b$,
  $$K_b (p \wedge r) \land \neg (K_b q \vee K_b \neg q),$$
  is true at $s_1$ (because $\mathcal{C}(b) \subseteq E(s_1, s_1)$ and $\mathcal{C}(b) \subseteq E(s_1, s_2)$ with $q \notin \nu(s_1)$ and $q \in \nu(s_2)$).
- **Formalization**:
  - Counterexample to the literal printed formula: `Papers.arxiv_2407_00687.example1_s1_not_printed_second` in [`ExamplesValidities.lean`](Papers/arxiv_2407_00687/ExamplesValidities.lean).
  - Proof of the amended statement: `Papers.arxiv_2407_00687.example1_s1_bob` in [`ExamplesValidities.lean`](Papers/arxiv_2407_00687/ExamplesValidities.lean).

### 2. Insufficient Group Closure in Definition 3.15 (`\label{def:cl}`, `main.tex` lines 681, 684) and Lemma 3.16 (`\label{lem:truthcdm}`, `main.tex` lines 694–696)

- **Compiled statement**: Definition 3.15 (`main.tex`, lines 673–686) defines the finitary closure $cl(\phi)$ with group-change clauses (6) and (9) restricted to groups $H$ syntactically occurring in $\phi$:
  - Clause (6) (`line 681`): *"For groups $G$ and $H$, if $H$ appears in $\phi$, then $D_G\psi\in cl(\phi)$ implies $D_H\psi\in cl(\phi)$."*
  - Clause (9) (`line 684`): *"For groups $G$ and $H$, if $H$ appears in $\phi$, then $F_G\psi\in cl(\phi)$ implies $F_H\psi\in cl(\phi)$."*

  Section 3.2.5 (`main.tex`, line 692) then defines canonical paths for $\mathcal{ELCDF}$ in $cl(\theta)$ as in Definition 3.12 (allowing steps indexed by arbitrary nonempty groups $I \subseteq \mathsf{Ag}$) and states Lemma 3.16 (`\label{lem:truthcdm}`, lines 694–696): for any $s \in \mathcal{W}$ and $\phi \in cl(\theta)$, $\phi \in \mathrm{tail}(s)$ iff $\mathcal{M}, s \models_{\mathcal{ELCDF}} \phi$.
- **Note**: When $|\mathsf{Ag}| \ge 2$, choose distinct agents $a \ne b$ and let $\theta = C_{\{a\}} p$. The group $\{a, b\}$ does not appear in $\theta$, so no formula of the form $D_{\{a, b\}} \chi$ lies in $cl(\theta)$. Starting from a maximal consistent subset $\Gamma_0 \subseteq cl(\theta)$ containing $\theta$ (so $C_{\{a\}} p \in \Gamma_0$) and a maximal consistent subset $\Gamma_1 \subseteq cl(\theta)$ containing $\neg p$, the canonical path $s_1 = \langle \Gamma_0, (\{a, b\}, d), \Gamma_1 \rangle$ is a valid state in the standard model $\mathcal{M}$ for $\mathcal{ELCDF}$ with respect to $cl(\theta)$. Because $\{\chi \mid D_{\{a, b\}} \chi \in \Gamma_0\} = \emptyset = \{\chi \mid D_{\{a, b\}} \chi \in \Gamma_1\}$, the transition condition between $s_0 = \langle \Gamma_0 \rangle$ and $s_1$ holds vacuously, so $\mathcal{C}(a) \subseteq \mathcal{C}(a) \cup \mathcal{C}(b) \subseteq \mathcal{E}(s_0, s_1)$. Since $\neg p \in \Gamma_1$, $\mathcal{M}, s_1 \not\models_{\mathcal{ELCDF}} p$, whence $\mathcal{M}, s_0 \not\models_{\mathcal{ELCDF}} K_a p$ and $\mathcal{M}, s_0 \not\models_{\mathcal{ELCDF}} C_{\{a\}} p$, contradicting $C_{\{a\}} p \in \mathrm{tail}(s_0) = \Gamma_0$.
- **Repair & Formalization**:
  - Counterexample to Lemma 3.16 under the literal Definition 3.15 closure: `Papers.arxiv_2407_00687.not_truth_lemma_ELCDF_literal` in [`FinitaryClosure.lean`](Papers/arxiv_2407_00687/FinitaryClosure.lean).
  - Repaired closure and completeness proofs: Removing the side condition *"if $H$ appears in $\theta$"* in clauses (6) and (9) (whenever the target logic includes $D_G$ or $F_G$, respectively) yields `Papers.arxiv_2407_00687.closedClosure` in [`FinitaryClosure.lean`](Papers/arxiv_2407_00687/FinitaryClosure.lean). For any finite agent type $\mathsf{Ag}$, `closedClosure L θ` remains finite (`finite_closedClosure`) because the set of nonempty subsets of $\mathsf{Ag}$ is finite, and both the Truth Lemma (`truth_lemma_finitary`) and Weak Completeness (`weak_completeness_finitary`, `weak_completeness_ELCDF`, `weak_completeness_ELC`, `weak_completeness_ELCD`, `weak_completeness_ELCF`) hold in [`FinitaryCompleteness.lean`](Papers/arxiv_2407_00687/FinitaryCompleteness.lean).

## Source & Attribution

- **Title**: *Field Knowledge as a Dual to Distributed Knowledge: A Characterization by Weighted Modal Logic*
- **Author(s)**: Xiaolong Liang, Yì N. Wáng
- **Copyright**: Copyright © 2024 Xiaolong Liang, Yì N. Wáng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00687 (`arXiv:2407.00687v1`); Liao et al. (eds.) Fourth International Workshop on Logics for New-Generation Artificial Intelligence (LNGAI 2024), pp. 9–31, College Publications.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, lemmas, corollaries, examples, and counterexamples in `Papers/arxiv_2407_00687/` are formalized inside `namespace Papers.arxiv_2407_00687` and proved unconditionally under standard Lean axioms.

## Module Map

- [`Papers/arxiv_2407_00687.lean`](Papers/arxiv_2407_00687/) — Root umbrella exporting all seven modules below.
- [`SyntaxSemantics.lean`](Papers/arxiv_2407_00687/SyntaxSemantics.lean) — Nonempty finite agent groups (`Group`), modal formulas (`Formula`), the eight epistemic languages `ℒ_EL` through `ℒ_ELCDF` (`Language`, `LFormula`), weighted similarity models (`SimilarityModel`), truth, satisfiability, validity, semantic entailment, and universe lifting (`SimilarityModel.ulift`).
- [`ExamplesValidities.lean`](Papers/arxiv_2407_00687/ExamplesValidities.lean) — Concrete pointed similarity models for Example 2.3 (`example1Model`, including both the repaired Bob statement and a counterexample to the printed `K_a` subscript typo) and Example 2.5 (`example2Model`), invalidities distinguishing `K_a`, `E_G`, `C_G`, `D_G`, and `F_G`, and all nine validities of Proposition 2.6.
- [`Expressivity.lean`](Papers/arxiv_2407_00687/Expressivity.lean) — Expressive power relations (`IsAtLeastAsExpressiveAs`, `IsEquallyExpressive`, `IsStrictlyLessExpressive`, `IsExpressivelyIncomparable`), the single-agent collapse (`lemma_exp1`, Lemma A.1), the two-or-more-agent non-definability separations via bisimilarity/model invariants (`lemma_exp2`, Lemma A.2), and the full expressivity hierarchy (`corollary_exp`, Corollary A.3 / Figure 3).
- [`Axiomatization.lean`](Papers/arxiv_2407_00687/Axiomatization.lean) — Hilbert-style proof systems `EL` through `ELCDF` (`Provable`, `SetProvable`), consistency and Lindenbaum extension (`exists_maxConsistentIn`), soundness (`soundness`, `set_soundness`, Theorem 3.1), strong completeness of `EL` via translation `·^ρ` from symmetric Kripke models (`SymmetricKripkeModel.toSimilarityModel`, `kripkeSatisfies_iff_toSimilarityModel`, `strong_completeness_EL_via_translation`, Definition 3.2, Lemma 3.3, Theorem 3.4, Lemma B.1), and direct canonical-model strong completeness of `EL` (`canonicalModelEL`, `truth_lemma_EL`, `strong_completeness_EL_direct`, Definition 3.5, Lemma C.1, Lemma C.2, Theorem C.3).
- [`PathCompleteness.lean`](Papers/arxiv_2407_00687/PathCompleteness.lean) — Path-based canonical models and strong completeness theorems for `ELD` (`CanonicalPathELD`, `standardModelELD`, `truth_lemma_ELD`, `strong_completeness_ELD`, Theorem 3.10), `ELF` (`CanonicalPathELF`, `standardModelELF`, `truth_lemma_ELF`, `strong_completeness_ELF`, Theorem 3.11), and `ELDF` (`CanonicalPathELDF`, `standardModelELDF`, `truth_lemma_ELDF`, `strong_completeness_ELDF`, Lemma D.1, Theorem 3.14).
- [`FinitaryClosure.lean`](Papers/arxiv_2407_00687/FinitaryClosure.lean) — Literal syntactic closure `cl(θ)` (`closureELCDF`, Definition 3.15), parameterized finitary path models (`MaxConsistentWorldIn`, `CanonicalPathELCDFIn`, `standardModelELCDFIn`), a counterexample (`not_truth_lemma_ELCDF_literal`) showing that Lemma 3.16 fails under the literal `H appears in θ` closure when `2 ≤ |Ag|`, and the repaired group-closed closure (`closedClosure`) with language preservation (`closedClosure_inLanguage`) and finiteness (`finite_closedClosure`).
- [`FinitaryCompleteness.lean`](Papers/arxiv_2407_00687/FinitaryCompleteness.lean) — Repaired Truth Lemma (`truth_lemma_finitary`, Lemma 3.16 / Appendix E), weak completeness over finite agent sets for `ELCDF` (`weak_completeness_ELCDF`, Theorem 3.17) as well as `ELC`, `ELCD`, and `ELCF` (`weak_completeness_finitary`, `weak_completeness_ELC`, `weak_completeness_ELCD`, `weak_completeness_ELCF`, Section 3.2.5), and non-compactness of common knowledge (`not_compact_common_knowledge`, Section 1 & Section 3.2.5).

## Result Correspondence

| Paper Reference | Formalized Declaration(s) | Module |
|:--- |:--- |:--- |
| Definition 2.1 (Formal languages) | `Language`, `LFormula`, `langEL`–`langELCDF` | `SyntaxSemantics.lean` |
| Definition 2.2 (Similarity models) | `SimilarityModel` | `SyntaxSemantics.lean` |
| Example 2.3 (Alice & Bob model) | `example1Model`, `example1_s1_alice`, `example1_s1_bob`, `example1_s1_not_printed_second`, `example1_s1_dist`, `example1_s1_field` | `ExamplesValidities.lean` |
| Definition 2.4 (Semantics & validity) | `SimilarityModel.Satisfies`, `IsSatisfiable`, `IsSetSatisfiable`, `IsValid`, `SemanticallyEntails` | `SyntaxSemantics.lean` |
| Example 2.5 (Countermodels & validities) | `example2Model`, `example2_s2_first`, `example2_s2_second`, `example2_s3_third`, `not_valid_*`, `valid_everyone_imp_dist`, `valid_common_imp_dist` | `ExamplesValidities.lean` |
| Proposition 2.6 (Group knowledge validities) | `valid_know_imp`, `valid_common_imp`, `valid_dist_imp`, `valid_field_imp`, `valid_common_sub`, `valid_dist_sub`, `valid_field_sub`, `valid_common_everyone`, `valid_common_iterEveryone` | `ExamplesValidities.lean` |
| Section 2.3, Figure 3, Lemmas A.1–A.2, Corollary A.3 | `IsAtLeastAsExpressiveAs`, `IsEquallyExpressive`, `IsStrictlyLessExpressive`, `IsExpressivelyIncomparable`, `lemma_exp1`, `lemma_exp2`, `corollary_exp` | `Expressivity.lean` |
| Section 3.1, Theorem 3.1 (Soundness) | `Provable`, `SetProvable`, `soundness`, `set_soundness` | `Axiomatization.lean` |
| Definition 3.2, Lemma 3.3, Lemma B.1, Theorem 3.4 | `SymmetricKripkeModel.toSimilarityModel`, `kripkeSatisfies_iff_toSimilarityModel`, `strong_completeness_EL_via_translation` | `Axiomatization.lean` |
| Definition 3.5, Lemmas C.1–C.2, Theorem C.3 | `canonicalModelEL`, `truth_lemma_EL`, `strong_completeness_EL_direct` | `Axiomatization.lean` |
| Definitions 3.6–3.8, Lemma 3.9, Theorems 3.10–3.11 | `CanonicalPathELD`, `standardModelELD`, `truth_lemma_ELD`, `strong_completeness_ELD`, `CanonicalPathELF`, `standardModelELF`, `truth_lemma_ELF`, `strong_completeness_ELF` | `PathCompleteness.lean` |
| Definitions 3.12–3.13, Lemma D.1, Theorem 3.14 | `CanonicalPathELDF`, `standardModelELDF`, `truth_lemma_ELDF`, `strong_completeness_ELDF` | `PathCompleteness.lean` |
| Definition 3.15, Lemma 3.16, Theorem 3.17, Section 3.2.5, Appendix E | `closureELCDF`, `not_truth_lemma_ELCDF_literal`, `closedClosure`, `finite_closedClosure`, `truth_lemma_finitary`, `weak_completeness_finitary`, `weak_completeness_ELCDF`, `weak_completeness_ELC`, `weak_completeness_ELCD`, `weak_completeness_ELCF`, `not_compact_common_knowledge` | `FinitaryClosure.lean`, `FinitaryCompleteness.lean` |
