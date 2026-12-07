# Formalization of arXiv:2402.11249

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of:

> Daniil Kozhemiachenko and Liubov Vashentseva, *"Non-contingency in a paraconsistent setting"*, `main.tex`.

## Formalization Notes

None.

All formalizable definitions, semantics, proof-system rules, expressivity theorems, correspondence theorems, and examples in `main.tex` (*"Non-contingency in a paraconsistent setting"* by Daniil Kozhemiachenko and Liubov Vashentseva) hold as stated and are formalized faithfully without source-level repairs or added hypotheses. In particular, in Section 5 (Theorem 6), $\mathbf{Ver}$ ($R = \varnothing$) is characterized both by formula validity of $\blacktriangle p$ (`Papers.arxiv_2402_11249.ParaconsistentModal.afde_correspondence_formula_ver`) and, under the source paper's countably infinite propositional variable alphabet $\mathsf{Var} = \{p, q, r, \ldots\}$, by the two-variable sequent $\{q \vdash \blacktriangle p\}$ (`Papers.arxiv_2402_11249.ParaconsistentModal.afde_correspondence` / `definesFrameClass_isEmpty_twoVar`), while `not_definesFrameClass_isEmpty_of_subsingleton` explicitly documents that single-variable or empty alphabets cannot sequent-define $\mathbf{Ver}$.

## Source & Attribution

- **Title**: *Non-contingecy in a paraconsistent setting*
- **Author(s)**: Daniil Kozhemiachenko and Liubov Vashentseva
- **Source**: [https://arxiv.org/abs/2402.11249](https://arxiv.org/abs/2402.11249) (latest arXiv record: [`arXiv:2402.11249v1`](https://arxiv.org/abs/2402.11249v1), 2024-02-17); DOI: [10.1093/jigpal/jzac081](https://doi.org/10.1093/jigpal/jzac081)
- **Copyright**: Copyright © 2024 Daniil Kozhemiachenko and Liubov Vashentseva (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2402.11249.lean` and `Papers/arxiv-2402.11249/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Layer 3 Reuse (`PaperLib`)

- `PaperLib.Logic.Modal.Correspondence`: `SetRel` frame properties (`SetRel.IsRefl`, `SetRel.IsSymm`, `SetRel.IsTrans`, `SetRel.IsEuclidean`, `SetRel.isEuclidean_iff`, etc.).
- `PaperLib.Order.Lattice.BelnapBilattice`: four-valued Belnap–Dunn bilattice carrier `BelnapFour` ($\mathbf{t}, \mathbf{b}, \mathbf{n}, \mathbf{f}$) and boolean pair encoding `toBoolPair` / `ofBool`.

## Module Structure

- [Papers/arxiv-2402.11249.lean](Papers/arxiv_2402_11249/): umbrella module re-exporting all submodules.
- [Defs.lean](Papers/arxiv_2402_11249/Defs.lean): $\mathcal{L}_\blacktriangle$ and $\mathcal{L}_\Box$ syntax, support of truth/falsity, `BelnapFour` evaluation, dual valuations, frame/sequent/formula validity, definability predicates, relational conditions (`IsPartialFunctional`, `IsCoreflexive`, `isEquiv_iff_isRefl_isEuclidean`), analytic cut calculus $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$, and canonical branch models.
- [Semantics.lean](Papers/arxiv_2402_11249/Semantics.lean): Section 2 four-case Belnapian characterization of $\blacktriangle \varphi$, absence of valid or non-falsifiable formulas, benchmark models (`fig:trueandfalse`, `ex:witnesses`, `ex:Belnapnetwork`, `fig:BandNfortriangle`), dual valuations lemma, contraposition and non-falsity preservation, and $(\mathbb{Z}, \le)$ non-vacuity witness.
- [Soundness.lean](Papers/arxiv_2402_11249/Soundness.lean): rule soundness and global soundness of $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$, downward subformula property, canonical branch model realisation for complete open branches, world-label renaming invariance, and worked proof-tree / countermodel examples (`fig:goodproof`, `fig:badproof`, `fig:badproofexample`).
- [Completeness.lean](Papers/arxiv_2402_11249/Completeness.lean): countable fair rule saturation over subformulas, complete open branch extension, completeness and soundness-completeness equivalence for $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$, cut-calculus contraposition (`KEtheorem:AFDEcontraposition`), and $(\mathbb{Z}, \le)$ joint non-vacuity witness.
- [Expressivity.lean](Papers/arxiv_2402_11249/Expressivity.lean): Section 4 mutual undefinability theorems showing neither $\blacktriangle a$ is definable in $\mathcal{L}_\Box$ nor $\Box a$ is definable in $\mathcal{L}_\blacktriangle$ on all, reflexive, transitive, symmetric, and Euclidean frames, plus counterexamples for $\Box a \lor \Box \neg a$ and $a \land \blacktriangle a$.
- [FrameDefinability.lean](Papers/arxiv_2402_11249/FrameDefinability.lean): Section 5 distinguishability of partial-functional frames, frame correspondence for $\mathbf{T}$, $\mathbf{S4}$, $\mathbf{S5}$, $\mathbf{F}$, $\mathbf{Ver}$, and $\mathbf{1}$, counterexamples for transitivity and Euclideanness, comparison with $\mathit{LET}_F$ on partially ordered frames, and infinite `ℤ` non-vacuity witnesses.

## Build & Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2402_11249'
lake exe module-system PaperLib Papers
```
