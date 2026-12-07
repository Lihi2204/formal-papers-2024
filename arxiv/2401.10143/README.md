# Formalization of `arXiv:2401.10143v1` (*Labelled calculi for the logics of rough concepts*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source of `arXiv:2401.10143v1` (2024-01-18): `main.tex` (up to `\end{document}`) and the active section of `kent_calculus.tex` (lines 110–315). Uncompiled draft text (`calculus.tex`, `kent_calculus.tex` lines 1–109 inside `\begin{comment}`, and `main.tex` lines 1133–1334 inside `\iffalse`) is ignored.

1. **Premise orientation of the second $S_{a\Box x}$ switch rule** (`main.tex` lines 549–552, `arXiv:2401.10143v1`):
   - *Printed text*: The second rule labelled $S_{a\Box x}$ prints premise $\Gamma, a : A \vdash a R_\Box x, \Delta$ (duplicating the premise of the first $S_{a\Box x}$ rule at lines 529–532) above conclusion $\Gamma, y :: A \vdash b R_\Box x \Rightarrow b I y, \Delta$.
   - *Adjustment*: To be sound and inverse to the dual $S_{x\Box a}$ rule (`main.tex` lines 554–557), the premise must be $\Gamma, a R_\Box x \vdash a : A, \Delta$. `RLDerives.switchBox2` and `RLRhoDerives.swBox4` use this repaired premise.
   - *Counterexample*: `exists_counterexample_printed_switchBox2` constructs a two-element `EnrichedContext` on `Fin 2` where the printed premise is valid and `0` is object-fresh, while the conclusion fails.

2. **Eigenvariable side conditions vs. active conclusion parameters and label names** (`main.tex` lines 590, 610, 660, 893–894, `arXiv:2401.10143v1`):
   - *Printed text*:
     - The switch-rule footnote (`main.tex` line 590) states only that premise formula labels do not occur in $\Gamma, \Delta$, without forbidding equality with the remaining parametric active labels of the conclusion.
     - The pure-structure switch footnote (`main.tex` line 660) states only that $x$ (resp. $a$) does not occur in $\Gamma, \Delta$, omitting non-occurrence in the parametric label slots $u, v$.
     - The approximation-rule footnote (`main.tex` line 610) mentions variables $x, y$ instead of $x$ (in `approx_x`) and $a$ (in `approx_a`).
     - The $\mathbf{R.L}\rho$ switch footnote (`main.tex` lines 893–894) similarly lists non-occurrence in $\Gamma, \Delta$ only.
   - *Adjustment*: Following standard sequent-calculus eigenvariable hygiene (as applied in `main.tex` lines 960–995 and `kent_calculus.tex` lines 179, 218), `RLDerives` and `RLRhoDerives` enforce distinctness from parametric active labels (`b ≠ a`, `y ≠ x`, `c ≠ a`, `a ≠ c`, `¬ PolaritySort.hasFeatLbl`, `¬ PolaritySort.hasObjLbl`) alongside `ObjFresh`/`FeatFresh` in `Γ, Δ`, and enforce `Sequent.FeatFresh x Γ Δ` for `approxX` and `Sequent.ObjFresh a Γ Δ` for `approxA`.
   - *Counterexamples*: `exists_counterexample_printed_switchDia1_same_label` refutes $S_{a\Diamond x}$ (`main.tex` line 524) at `b = a = 0`, `Γ = Δ = 0`; `exists_counterexample_printed_psCompI_shared_label` refutes $S(I;S)$ (`main.tex` line 620) when `x` occurs in `v` (`v = x = 0`) with `Γ = Δ = 0`.

3. **Orientation of the $\Diamond$-transitivity axiom in Table 1** (`main.tex` line 833, `arXiv:2401.10143v1`):
   - *Printed text*: Table 1 prints $\Diamond p \vdash \Diamond\Diamond p$ in the row for the rule $\Gamma \vdash x R_\Diamond a, \Delta \implies \Gamma, y R_\Diamond a \Rightarrow b I y \vdash x R_\Diamond b, \Delta$.
   - *Adjustment*: Consistent with Proposition 1 (`main.tex` line 340) and the axiom table in Section 2.1 (`main.tex` line 111), the first-order condition $R_\Diamond \subseteq R_\Diamond ; R_\Diamond$ and this structural rule correspond to $\Diamond\Diamond p \vdash \Diamond p$ (`ExtensionAxiom.diaTrans`, `RLDerives.extDiaTrans`).
   - *Counterexample*: `exists_counterexample_table1_diaTrans_reversed` exhibits a two-element `EnrichedContext` satisfying `SatisfiesExtAxiom .diaTrans` (and validating $\Diamond\Diamond p \vdash \Diamond p$) on which $\Diamond p \vdash \Diamond\Diamond p$ fails.

4. **Object label typo in `swES` and `swESi`** (`main.tex` lines 873–881, `arXiv:2401.10143v1`):
   - *Printed text*: Both `swES` and `swESi` print $y S_\Diamondblack a$ in the sequent paired with $a E c \vdash a S_\Box x$ (reusing the quantified label $a$ instead of the fixed parameter $c$).
   - *Adjustment*: `RLRhoDerives.swES`, `RLRhoDerives.swESi`, `CompatibleRoughContext.validOn_swES`, and `CompatibleRoughContext.validOn_swESi` use $y S_\Diamondblack c$.
   - *Counterexamples*: `exists_counterexample_printed_swES` (on `eqRoughContext (Fin 2)`) and `counterexample_witnessRoughContext_printed_swES` (on `witnessRoughContext`) satisfy all side conditions (`ObjFresh`, `FeatFresh`, distinct labels) and validate the printed `swES` premise while giving a counterexample to its printed conclusion.

5. **Unnecessary side condition on `curryS`** (`main.tex` lines 883–886, 894 and `kent_calculus.tex` line 278, `arXiv:2401.10143v1`):
   - *Printed text*: `curryS` carries footnote `**` requiring $b$ not to occur in $\Gamma, \Delta$, yet the derivation of $\Box p \vdash p$ (`kent_calculus.tex` line 278) applies `curry` to derive $b : \Box p, x :: p, b E b \vdash b I x$ with $b$ already present in $\Gamma$.
   - *Adjustment*: Soundness of `curryS` requires no freshness assumption on `b` (`CompatibleRoughContext.validOn_curryS`); `RLRhoDerives.curryS` omits this unnecessary side condition so the derivation of `derives_boxRefl` proceeds directly as in `kent_calculus.tex`.

6. **Turnstile placement of `trans` for $E$** (`main.tex` lines 909–911 and `kent_calculus.tex` line 291, `arXiv:2401.10143v1`):
   - *Printed text*: `main.tex` prints `trans` on the right of the turnstile ($\Gamma \vdash a E b, b E c, \Delta \implies \Gamma \vdash a E c, \Delta$, also omitting a comma before $\Delta$), whereas the derivation of $\Box p \vdash \Box\Box p$ (`kent_calculus.tex` line 291) uses left-hand transitivity $\Gamma, b E a \vdash \Delta \implies \Gamma, b E c, c E a \vdash \Delta$.
   - *Adjustment*: `RLRhoDerives.transE` and `CompatibleRoughContext.validOn_transE` formalize the left-hand rule used in the completeness proof.
   - *Counterexamples*: `exists_counterexample_printed_transE` (on `eqRoughContext (Fin 2)`) and `counterexample_witnessRoughContext_printed_transE` (on `witnessRoughContext`) refute the printed right-hand form with distinct labels `0, 1, 2`.

7. **Semantic interpretation table entries for $a R_{\rhd} b$ and $a R_\blacktriangleright b$** (`kent_calculus.tex` lines 127–128, `arXiv:2401.10143v1`):
   - *Printed text*: The table for $\iota_{(V,\alpha,\chi)}$ prints $\alpha(a) R_\Diamond \alpha(b)$ and $\alpha(a) R_\Diamondblack \alpha(b)$ in the rows for $a R_{\rhd} b$ and $a R_\blacktriangleright b$ (where $R_\Diamond, R_\Diamondblack \subseteq X \times A$ while $\alpha(a), \alpha(b) \in A$).
   - *Adjustment*: `RelExpr.eval` and `SeqItem.Sat` interpret `.rRhd` and `.rBlackRhd` via `F.RRhd` and `F.RBlackRhd` on $A \times A$, matching the forcing and adjunction clauses in `main.tex`.

8. **Minor typographical slips in Appendix B sample derivations** (`main.tex` lines 1049–1116, `arXiv:2401.10143v1`):
   - *Printed text*: A few sample proof trees in Appendix B omit double colons or the final polarity-switch step (`x : \bot` at line 1055, `x : p, x : q` / `x : p` at lines 1071–1073, `x : \Diamond p` / `x : p` at lines 1094–1096), swap object/feature argument order (`a R_\Diamond x` at lines 1090–1092), or write `-S(J;S)^*` (`main.tex` line 1113) in place of `-S(J;T)`.
   - *Adjustment*: `RelationalCompleteness.lean` formalizes every case of syntactic completeness directly using the well-typed sorted calculi `RLDerives`.

## Source & Attribution

- **Title**: *Labelled calculi for the logics of rough concepts*
- **Author(s)**: Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar (listed in source metadata as Krishna Manoorkar), Alessandra Palmigiano, and Mattia Panettiere
- **Copyright**: Copyright © 2024 Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna Manoorkar, Alessandra Palmigiano, and Mattia Panettiere (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10143 (`arXiv:2401.10143v1`, staged 2024-01-18 source; arXiv `math.LO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Staged version**: `arXiv:2401.10143v1` (2024-01-18 LaTeX source; `arxiv_metadata.json` is not present locally, so version metadata is taken directly from `SOURCE_LICENSE.txt` and `main.tex`).
- **Canonical carriers**: Concept lattices and polarity Galois connections reuse `Mathlib.Order.Concept` (`Concept`, `upperPolar`, `lowerPolar`, `Order.IsExtent`, `Order.IsIntent`), and classical modal definability / bounded morphisms reuse `PaperLib.Logic.Modal.Correspondence` (`ModalFormula`, `SetRel.IsFrameBoundedMorphism`, `SetRel.disjUnion`).
- **Compiled TeX scope**: The formalization covers all definitions, lemmas, proposition, remarks, calculi, soundness theorems, syntactic completeness theorems, and non-definability results in the compiled LaTeX source (`main.tex` up to `\end{document}` and lines 110–315 of `kent_calculus.tex`). Uncompiled draft material (`calculus.tex`, the `\begin{comment}` block in `kent_calculus.tex`, the `\iffalse` block in `main.tex`, and `%`-commented lines) is excluded.

## Formalization Coverage

Every formalizable result from `arXiv:2401.10143v1` is formalized inside `namespace Papers.arxiv_2401_10143`:

1. [`Papers/arxiv_2401_10143/BasicLogic.lean`](Papers/arxiv_2401_10143/BasicLogic.lean): Formula syntax `Formula` ($\mathcal{L}$) and $\{\Box, \Diamond\}$-free fragment `RhdFormula` ($\mathcal{L}_{\rhd}$), simultaneous/single substitutions, the seven Table 1 schemas `ExtensionAxiom` and `roughAxioms`, and the Hilbert calculi `Derives` ($\mathbf{L}$) and `DerivesExt` ($\mathbf{L}.\Sigma$).
2. [`Papers/arxiv_2401_10143/EnrichedContext.lean`](Papers/arxiv_2401_10143/EnrichedContext.lean): Polarity identities (`Lemma 1` / `\label{lemma: basic}`), relational composition `relComp`, $I$-compatibility (`IsICompatAX`, `IsICompatXA`, `IsICompatAA`), $I$-composition (`iCompAX`, `iCompXA`), enriched formal contexts `EnrichedContext`, evaluation `eval`, forcing/co-forcing, and model/frame validity.
3. [`Papers/arxiv_2401_10143/Correspondence.lean`](Papers/arxiv_2401_10143/Correspondence.lean): Soundness of $\mathbf{L}$ and $\mathbf{L}.\Sigma$, first-order modal frame correspondence for all seven schemas (`Proposition 1` / `\label{lemma:correspondences}`), conceptual approximation spaces, and a concrete non-distributive diamond-$M_3$ witness context `witnessContext`.
4. [`Papers/arxiv_2401_10143/ModalUndefinability.lean`](Papers/arxiv_2401_10143/ModalUndefinability.lean): Classical modal non-definability of irreflexivity and complement-transitivity, Kripke-to-polarity lifting `neRel`/`complRel`, rough approximation operators `laxApprox`/`strictApprox`/`strictApproxConv`, and Remark `remark:technical_approxm`.
5. [`Papers/arxiv_2401_10143/RoughContext.lean`](Papers/arxiv_2401_10143/RoughContext.lean): Kent's rough formal contexts `RoughContext`, identity $S_{\Diamondblack} = J ; E$, first-order rewritings of reflexivity and transitivity with footnote 3 independence counterexamples, and compatible rough formal contexts `CompatibleRoughContext` with non-degenerate witness `witnessRoughContext`.
6. [`Papers/arxiv_2401_10143/RhdUndefinability.lean`](Papers/arxiv_2401_10143/RhdUndefinability.lean): Semantics of $\mathcal{L}_{\rhd}$, truth-preserving translation $\tau : \mathcal{L}_{\rhd} \to \mathcal{L}_{\sim,\Box,\Diamond}$ (`RhdFormula.toModalFormula`), and modal non-definability of reflexivity and transitivity of $R_{\rhd}$.
7. [`Papers/arxiv_2401_10143/LabelledSyntax.lean`](Papers/arxiv_2401_10143/LabelledSyntax.lean): Sorted polarity labels, relational expressions `RelExpr`, pure-structure/switch predicates, sequent items `SeqItem`, multiset sequents `Sequent`, and freshness over infinite label types.
8. [`Papers/arxiv_2401_10143/SequentValidity.lean`](Papers/arxiv_2401_10143/SequentValidity.lean): Relational evaluation `RelExpr.eval`, semantic interpretation `SeqItem.Sat` ($\iota_{(V,\alpha,\chi)}$), sequent validity `Sequent.ValidOn`, eigenvariable extraction, and singleton-sequent frame bridges.
9. [`Papers/arxiv_2401_10143/RelationalCalculus.lean`](Papers/arxiv_2401_10143/RelationalCalculus.lean): Inductive derivability `RLDerives` ($\mathbf{R.L}\Sigma$) and `RLBasicDerives` ($\mathbf{R.L}$) with monotonicity.
10. [`Papers/arxiv_2401_10143/RelationalSoundness.lean`](Papers/arxiv_2401_10143/RelationalSoundness.lean): Soundness of $\mathbf{R.L}$ and $\mathbf{R.L}\Sigma$, together with the converse characterization of $I$-compatibility via $\Box$-switch schemas.
11. [`Papers/arxiv_2401_10143/RelationalCompleteness.lean`](Papers/arxiv_2401_10143/RelationalCompleteness.lean): Identity admissibility, substitution admissibility, and full syntactic completeness of $\mathbf{R.L}$ and $\mathbf{R.L}\Sigma$ for $\mathbf{L}$ and $\mathbf{L}.\Sigma$.
12. [`Papers/arxiv_2401_10143/RoughCalculus.lean`](Papers/arxiv_2401_10143/RoughCalculus.lean): Rough relational atoms, the labelled calculus `RLRhoDerives` ($\mathbf{R.L}\rho$), multiset monotonicity, and conservative embedding of $\mathbf{R.L}$ into $\mathbf{R.L}\rho$.
13. [`Papers/arxiv_2401_10143/RoughSoundness.lean`](Papers/arxiv_2401_10143/RoughSoundness.lean): Standalone soundness of each interdefinability and equivalence rule (`validOn_swSf` through `validOn_transE`) and full soundness of $\mathbf{R.L}\rho$ over compatible rough formal contexts.
14. [`Papers/arxiv_2401_10143/RoughCompleteness.lean`](Papers/arxiv_2401_10143/RoughCompleteness.lean): Identity and substitution admissibility, explicit derivations of `boxRefl`, `boxTrans`, and `rhdSymm`, and syntactic completeness of $\mathbf{R.L}\rho$ for $\mathbf{L}.\rho$.
15. [`Papers/arxiv_2401_10143/PrintedRuleCounterexamples.lean`](Papers/arxiv_2401_10143/PrintedRuleCounterexamples.lean): Explicit finite counterexamples on `EnrichedContext` and `CompatibleRoughContext` refuting the unmodified printed forms discussed in `## Formalization Notes`.

## Build & Verification

To build the complete formalization from the repository root:

```bash
lake build
```
