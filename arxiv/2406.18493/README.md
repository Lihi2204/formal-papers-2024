# A Weakly Monotonic, Logically Constrained, HORPO-Variant

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cynthia Kop, *A weakly monotonic, logically constrained, HORPO-variant* (`arXiv:2406.18493`).

All definitions, lemmas, corollaries, and the concluding constrained reduction pair theorem of the paper are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a non-degenerate multi-sorted higher-order LCSTRS witness and compiling counterexamples for the minor source discrepancies documented below.

## Source & Attribution

- **Title**: *A weakly monotonic, logically constrained, HORPO-variant*
- **Author(s)**: Cynthia Kop
- **Copyright**: \Copyright{Liye Guo and Cynthia Kop}
- **Source**: https://arxiv.org/abs/2406.18493 (`arXiv:2406.18493v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization directly reuses upstream `Cslib` definitions and theorems rather than re-implementing them:

- `Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic`: `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty` (re-exported via `Papers.arxiv_2406_18493.SimpleType` and `TypeStruct := SimpleType PUnit`).
- `Cslib.Foundations.Relation.Termination`: `Relation.SN`, `Relation.Terminating`, and `Relation.SN.iff_isEmpty_chain` for terminating terms (Definition 2), well-foundedness of unconstrained HORPO `⊐` (Corollary 2), and termination of calculation reduction `→_κ`.
- `Cslib.Foundations.Relation.Confluence`: `Relation.LocallyConfluent`, `Relation.Confluent`, `Relation.Convergent`, `Relation.LocallyConfluent.terminating_toConfluent` (Newman's Lemma), and `Relation.Convergent.unique_normal` for confluence and canonical calculation normal forms `↓_κ`.

## Modules

- `Papers/arxiv_2406_18493.lean`: root entrypoint importing all submodules.
- `Papers/arxiv_2406_18493/Syntax.lean`: simple types, collapsed type structures (`eraseType`), curried applicative terms (`RawTerm`), typing (`HasType`, `TypedTerm`), substitutions, and single-hole contexts (`RawContext`, `HasContextType`).
- `Papers/arxiv_2406_18493/Unconstrained.lean`: unconstrained HORPO systems (`HORPOSystem`), equivalence `≈` (`EqRel`), decrease relations `(⊒, ⊐, ⊐⊐)` (`DecRel`, `Ge`, `Gt`, `Rpo`), Lemmas 1–5, and Corollary 1.
- `Papers/arxiv_2406_18493/Termination.lean`: filtered lexicographic order (`filterArgs`, `LexRel`), computability (Definition 2: `TerminatingTerm`, `ComputableAt`, `Computable`), Lemmas 6–8, and well-foundedness of `⊐` (Corollary 2).
- `Papers/arxiv_2406_18493/LCSTRS.lean`: LCSTRS signatures (`LCSTRS`), calculation reduction `→_κ` (`CalcStep`), termination/confluence/convergence and unique calculation normal forms `↓_κ` (`calcNF`), constraint satisfaction (`Respects`), and constrained reduction pairs (Definition 1: `ConstrainedRel`, `Covers`, `IsConstrainedReductionPair`, `IsStronglyMonotonicConstrainedReductionPair`).
- `Papers/arxiv_2406_18493/Constrained.lean`: constrained HORPO ingredients (`ConstrainedHORPOData`), extended value precedence (`extPrecLe`, `toHORPOSystem`), `→_κ ⊆ ⊒` (`calcStep_sub_ge`), constrained relations `(⪰_φ^L, ≻_φ^L, ≻≻_φ^L)` (`ConstrainedDecRel`, `ConstrainedGe`, `ConstrainedGt`, `ConstrainedRpo`, `ConstrainedGeSameType`, `ConstrainedGtSameType`), Coverage (Lemma 9), and the concluding constrained reduction pair theorem.
- `Papers/arxiv_2406_18493/Examples.lean`: non-degenerate multi-sorted higher-order LCSTRS joint witness (`demo_witness`) and compiling counterexamples for the formalization notes below.

## Formalized Results

Every compiled statement in `main.tex` (`arXiv:2406.18493`) is formalized in `namespace Papers.arxiv_2406_18493`:

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Definition 1 (`def:redpair`, L95–118) | `ConstrainedRel`, `Covers`, `IsConstrainedReductionPair`, `IsStronglyMonotonicConstrainedReductionPair` | Constrained relations, coverage, and (strongly monotonic) constrained reduction pairs |
| Lemma 1 (`lem:ismain`, L171–173) | `EqRel.refl`, `EqRel.symm`, `EqRel.trans`, `EqRel.stable`, `EqRel.app_mono`, `EqRel.context_mono` | Equivalence, stability, and monotonicity of `≈` |
| Lemma 2 (`lem:compatibility`, L249–251) | `EqRel.comp_decRel`, `EqRel.comp_ge`, `EqRel.comp_gt`, `EqRel.comp_rpo` | Left compatibility of `≈` with `≈`, `⊒`, `⊐`, `⊐⊐` |
| Corollary 1 (`cor:compatibility`, L301–303) | `ge_gt_transGen` | `s ⊒ t ∧ t ⊐ u → s ⊐⁺ u` |
| Lemma 3 (`lem:reflexive`, L305–307) | `Ge.refl` | Reflexivity of `⊒` on well-typed terms |
| Lemma 4 (`lem:leftmono`, L313–316) | `Gt.leftmono` | Left-monotonicity `s ⊐ t ∧ u ⊒ v → s u ⊐ t v` |
| Lemma 5 (`lem:monotonic`, L334–336) | `Ge.app_mono`, `Ge.context_mono` | Monotonicity of `⊒` |
| Definition 2 (L363–369) | `TerminatingTerm`, `terminatingTerm_iff_no_chain`, `ComputableAt`, `Computable` | Terminating terms and computability on types |
| Lemma 6 (`lem:computability:basics`, L371–380) | `computable_var`, `Computable.terminating`, `Computable.of_ge` | Variables computable, computable implies terminating, downward closure under `⊒` |
| Lemma 7 (`lem:wellfounded:induction`, L429–438) | `computable_of_rpo`, `wellfounded_induction` | Strengthened RPO computability step and literal Lemma 7 corollary |
| Lemma 8 (`lem:functionscomputable`, L471–473) | `functions_computable`, `all_wellTyped_computable` | Every function symbol (and every well-typed term) is computable |
| Corollary 2 (L495–497) | `gt_terminating`, `gt_terminating_typed` | Well-foundedness (`Relation.Terminating`) of `⊐` |
| Lemma 9 (Coverage, L592–600) | `constrained_coverage`, `constrainedGe_covered`, `constrainedGt_covered`, `constrainedRpo_covered` | Mutual coverage of `⪰_φ^L`, `≻_φ^L`, `≻≻_φ^L` by `⊒`, `⊐`, `⊐⊐` |
| Concluding claim (L667) | `constrainedHORPO_isConstrainedReductionPair`, `constrainedHORPO_sameType_isConstrainedReductionPair` | Constrained HORPO `(⪰, ≻)` forms a constrained reduction pair |
| Joint non-vacuity witness | `demo_witness` | Non-degenerate 2-sort higher-order LCSTRS inhabiting `ConstrainedHORPOData` with non-trivial `→_κ`, `≈`, and `≻_φ^L` steps |

## Formalization Notes

During formalization of `arXiv:2406.18493` (`main.tex`), three minor discrepancies in the literal clauses of `main.tex` were identified, each confirmed by a compiling counterexample theorem under standard Lean axioms in `Papers/arxiv_2406_18493/Examples.lean` and resolved cleanly without altering the paper's proof architecture:

1. **Lower index bound in `(Rpo-appl)` (`main.tex:230`) and `(\rpo Appl)` (`main.tex:562`)**:
   The clause `(Rpo-appl)` at `main.tex:230` states "$t = t_0\ t_1 \cdots t_m$ and $s \sqsupset\!\!\sqsupset t_i$ for $1 \leq i \leq m$" (omitting $i = 0$); similarly `main.tex:562` states "$t = t_0\ t_1 \cdots t_m$ and $s \succ_\varphi^L t_i$ for $1 \leq i \leq m$" (omitting $i = 0$ and writing $\succ_\varphi^L$ in place of $\succ\!\!\!\succ_\varphi^L$). Without the $i = 0$ premise on $t_0$ (even restricting to $m \geq 1$), one can derive a self-loop $g\ c \sqsupset g\ c$, contradicting Corollary 2 (`main.tex:495-497`). This is witnessed under standard Lean axioms by `Papers.arxiv_2406_18493.literal_rpo_appl_not_terminating` (using the literal clause `DecRelLit.rpo_appl` with $m \geq 1$ and $1 \leq i \leq m$). The paper's own proofs at `main.tex:281`, `main.tex:322-324`, and `main.tex:446-447` treat $i = 0$ uniformly with $1 \leq i \leq m$ (requiring $s \sqsupset\!\!\sqsupset t_i$ for all $0 \leq i \leq m$, with $m \geq 1$). Our repaired `DecRel.rpo_appl` and `ConstrainedDecRel.rpo_appl` require the premise for all $0 \leq i \leq m$ (with $s \succ\!\!\!\succ_\varphi^L t_i$ in `ConstrainedDecRel.rpo_appl`), under which Lemmas 2–9 and Corollaries 1–2 hold in full.

2. **Missing tail-filter condition $\{n+1, \dots, m\} \subseteq \pi(f)$ on constrained $\succ\!\!\!\succ_\varphi^L$ (`main.tex:557-559`)**:
   In Section 2 (`main.tex:225-226`), $s \sqsupset\!\!\sqsupset t$ requires that for $s = f\ s_1 \cdots s_n$ with $f :: \sigma_1 \Rightarrow \dots \Rightarrow \sigma_m \Rightarrow \iota$, all unapplied argument indices $\{n+1, \dots, m\}$ belong to $\pi(f)$. Section 3.2 (`main.tex:557-559`) omits this condition from the preamble of $s \succ\!\!\!\succ_\varphi^L t$. Without it, for a partially applied symbol $f :: \mathrm{int} \Rightarrow \mathrm{int} \Rightarrow \mathrm{int}$ with $\pi(f) = \{1\}$ (0-indexed `{0}`) and $f \rhd g$, one obtains $f\ c \succ_{\mathrm{true}}^\emptyset g$ via `(\rpo Copy)` while $(f\ c)\downarrow_\kappa \not\sqsupset g\downarrow_\kappa$, contradicting Lemma 9 (Coverage, `main.tex:592-600`). This is witnessed under standard Lean axioms by `Papers.arxiv_2406_18493.literal_constrained_rpo_missing_filter_not_covered`. Adding the corresponding tail-filter precondition $\{n+1, \dots, m\} \subseteq \pi(f)$ to `ConstrainedDecRel.rpo_*` restores Lemma 9 and the constrained reduction pair theorem verbatim.

3. **Transitivity of the extended value precedence in Section 3.3 (`main.tex:584`)**:
   In Section 3.3 (`main.tex:584`), the proof of Coverage extends $\unrhd$ to value symbols by setting "$v_1 \unrhd v_2$ if $v_1 \blacktriangleright v_2$ or $v_1 = v_2$ or both $v_1$ and $v_2$ are minimal wrt $\blacktriangleright$." On a multi-sorted LCSTRS with minimal values of distinct sorts (e.g., $0 :: \mathrm{int}$ and $\mathrm{true} :: \mathrm{bool}$, where $1 \blacktriangleright_{\mathrm{int}} 0$ and both $0$ and $\mathrm{true}$ are minimal), this relation satisfies $1 \unrhd_{\mathrm{lit}} 0$ and $0 \unrhd_{\mathrm{lit}} \mathrm{true}$ yet not $1 \unrhd_{\mathrm{lit}} \mathrm{true}$, failing transitivity (required for a quasi-ordering in Section 2). This is witnessed under standard Lean axioms by `Papers.arxiv_2406_18493.literal_value_prec_not_transitive`. Replacing the value-value clause inside the Section 3.3 proof by "$v_1 \unrhd v_2$ iff $v_2$ is minimal wrt $\blacktriangleright$, or $v_1 \blacktriangleright v_2$, or $v_1 = v_2$" (`ConstrainedHORPOData.extPrecLe`) yields a well-founded quasi-ordering on arbitrary multi-sorted value domains that preserves all properties required in Section 3.3 (`extPrecGt_of_valGt`, `extPrec_of_valGe`, `extPrecGt_nonValue_value`) and proves Lemma 9 and the concluding theorem with zero changes to the theorem statements.

4. **Minor editorial details in Section 3.2**:
   - In `(\succeq Mono)` (`main.tex:533`), "$t = x\ s_1 \cdots s_n$" is an evident typographical slip for "$t = x\ t_1 \cdots t_n$" (as used in the paper's proof at `main.tex:635`); formalized as `ConstrainedDecRel.ge_mono` with $t = x\ t_1 \cdots t_n$.
   - In `(\rpo Select)` (`main.tex:561`), the text writes "$s_i \succ_\varphi^L t$"; our `ConstrainedDecRel.rpo_select` uses the slightly stronger (more permissive) premise $s_i \succeq_\varphi^L t$ matching `(Rpo-select)` at `main.tex:229`, which subsumes $s_i \succ_\varphi^L t$ via `(\succeq Greater)` and still satisfies Lemma 9 (Coverage).
