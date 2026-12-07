# G-Drazin Inverse Combined with Inner Inverse (`arXiv:2402.09699v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of G. Maharana, J. K. Sahoo, and Néstor Thome, *G-Drazin inverse combined with inner inverse* (`arXiv:2402.09699v1`, compiled source `Manuscript_LAMA-2023-0455.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies in the compiled source manuscript
`Manuscript_LAMA-2023-0455.tex` (`arXiv:2402.09699v1`) were identified
and verified during formalization, with concrete compiling counterexamples in Lean 4:

1. **Theorem 2.16 (lines 494–504 and 523)**:
   The `(2, 2)` block of $A^{\mathrm{GD}1}$ is displayed as
   $N^- N N^- + L N_{\ell}^- - N_{\ell}^- N_{\ell} L N_r$, using $L N_{\ell}^-$ instead of $L N_r$.
   Replacing $L N_{\ell}^-$ by $L N_r$ gives the exact block representation proved in
   `Papers.arxiv_2402_09699.exists_gdOneInverse_block_eq_of_isInnerInverse`,
   `Papers.arxiv_2402_09699.exists_isInnerInverse_gdOneInverse_eq_block`, and
   `Papers.arxiv_2402_09699.exists_isInnerInverse_eq_gdOneInverse_iff_exists_block`
   (`Papers/arxiv_2402_09699/GD1BlockDecomp.lean`), while
   `Papers.arxiv_2402_09699.counterexample_thm216_literal_formula` provides a `3 × 3` complex
   matrix witnessing failure of both directions for the literal displayed formula.

2. **Corollary 2.17(ii) (line 530)**:
   The display states $A^{\mathrm{GD}1} = A^{\mathrm{GD}}$ if and only if $V(I - N N^-) = 0$,
   whereas the preceding remark (line 523) proves the membership equivalence
   $A^{\mathrm{GD}1} \in A\{\mathrm{GD}\} \iff V(I - N N^-) = 0$. Both exact characterizations are
   proved in `Papers.arxiv_2402_09699.isGDrazinInverse_gdOneInverse_iff` and
   `Papers.arxiv_2402_09699.gdOneInverse_eq_gd_iff` (`Papers/arxiv_2402_09699/GD1BlockDecomp.lean`),
   and `Papers.arxiv_2402_09699.counterexample_cor217_ii_eq_gd` constructs a `3 × 3` complex
   matrix satisfying $V(I - N N^-) = 0$ and $A^{\mathrm{GD}1} \in A\{\mathrm{GD}\}$ with
   $A^{\mathrm{GD}1} \neq A^{\mathrm{GD}}$.

3. **Corollary 2.17(iii) (lines 531–533)**:
   Holding $N^- \in N\{1\}$ fixed on the right-hand side parametrizes the subset of
   $A\{\mathrm{GD}\} \cap A\{\mathrm{GD}1\}$ realized via the fixed $A^{\mathrm{GD}}$
   (`Papers.arxiv_2402_09699.set_isGDrazinInverse_and_gdOneInverse_eq_of_decomp`), whereas the
   full intersection $A\{\mathrm{GD}\} \cap A\{\mathrm{GD}1\}$ is the union over all $N^- \in N\{1\}$
   (`Papers.arxiv_2402_09699.set_isGDrazinInverse_inter_isGDOneInverse_eq_of_decomp`).
   `Papers.arxiv_2402_09699.counterexample_cor217_iii_fixed_Nin` exhibits a `3 × 3` element of
   $A\{\mathrm{GD}\} \cap A\{\mathrm{GD}1\}$ not obtainable from a fixed $N^-$.

4. **Corollary 2.18 (lines 538–546)**:
   Condition `(ii)` characterizes the alignment equations $A A^{\mathrm{GD}1} = B A^{\mathrm{GD}1}$
   and $A^{\mathrm{GD}1} A = A^{\mathrm{GD}1} B$ for the *fixed* witness $A^{\mathrm{GD}1}$
   (`Papers.arxiv_2402_09699.gdOneInverse_alignment_iff_block`), whereas $A \leq^{\mathrm{GD}1} B$
   quantifies existentially over $X \in A\{\mathrm{GD}1\}$
   (`Papers.arxiv_2402_09699.isGDOneLe_iff_exists_block_of_decomp`).
   `Papers.arxiv_2402_09699.counterexample_cor218_fixed_vs_existential` exhibits a `2 × 2` pair
   with $A \leq^{\mathrm{GD}1} B$ for which fixed-witness alignment fails.

5. **Example 3.2 (lines 559–583)**:
   For the specified $4 \times 4$ matrices $A$, $A^-$, and $A^{\mathrm{GD}}$, the $(4, 4)$ entry of
   $A^{1\mathrm{GD}} = A^- A A^{\mathrm{GD}}$ is $0$
   (`Papers.arxiv_2402_09699.example32_oneGDInverse_eq` in `Papers/arxiv_2402_09699/OneGDInverse.lean`),
   whereas line 581 prints $1$. `Papers.arxiv_2402_09699.example32_oneGDInverse_ne_printed` and
   `Papers.arxiv_2402_09699.example32_not_isOneGDInverse_printed` verify that the printed matrix
   differs at $(4, 4)$ and does not belong to $A\{1\mathrm{GD}\}$.

6. **Theorem 3.15 (line 675) and Theorem 3.18 (line 708)**:
   Item `(i)` prints $A <^{1\mathrm{GD}} B$ where the non-strict relation $A \leq^{1\mathrm{GD}} B$
   (Definition 3.11, line 652) is intended. `Papers.arxiv_2402_09699.tfae_isOneGDLe`
   (`Papers/arxiv_2402_09699/OneGDInverse.lean`) and
   `Papers.arxiv_2402_09699.isOneGDLe_iff_exists_fromBlocks`
   (`Papers/arxiv_2402_09699/OneGDBlockDecomp.lean`) formalize these characterizations with
   `IsOneGDLe`.

7. **Corollary 3.17(ii) (line 699)**:
   The condition $(I - N^- N) V = 0$ characterizes $A^{1\mathrm{GD}} \in A\{\mathrm{GD}\}$
   (`Papers.arxiv_2402_09699.isGDrazinInverse_oneGDInverse_iff_decomp`), rather than equality
   $A^{1\mathrm{GD}} = A^{\mathrm{GD}}$ (`Papers.arxiv_2402_09699.oneGDInverse_eq_gd_iff_decomp`).
   `Papers.arxiv_2402_09699.counterexample_cor317_ii` (`Papers/arxiv_2402_09699/OneGDBlockDecomp.lean`)
   constructs a `3 × 3` matrix with $(I - N^- N) V = 0$ and $A^{1\mathrm{GD}} \in A\{\mathrm{GD}\}$
   where $A^{1\mathrm{GD}} \neq A^{\mathrm{GD}}$.

8. **Corollary 3.17(iii) (lines 700–702)**:
   Holding $N^- \in N\{1\}$ fixed parametrizes only the fixed-$A^{\mathrm{GD}}$ slice
   (`Papers.arxiv_2402_09699.oneGDInverse_intersection_fixed_gd_eq`), whereas
   $A\{\mathrm{GD}\} \cap A\{1\mathrm{GD}\}$ is the union over all $N^- \in N\{1\}$
   (`Papers.arxiv_2402_09699.oneGDInverse_intersection_eq_union`).
   `Papers.arxiv_2402_09699.counterexample_cor317_iii_fixed_Nin`
   (`Papers/arxiv_2402_09699/OneGDBlockDecomp.lean`) exhibits a `3 × 3` matrix in
   $A\{\mathrm{GD}\} \cap A\{1\mathrm{GD}\}$ outside a fixed-$N^-$ slice.

9. **Theorem 3.18 (lines 705–713)**:
   Condition `(ii)` characterizes alignment $A A^{1\mathrm{GD}} = B A^{1\mathrm{GD}}$ and
   $A^{1\mathrm{GD}} A = A^{1\mathrm{GD}} B$ for the *fixed* witness $A^{1\mathrm{GD}}$
   (`Papers.arxiv_2402_09699.oneGDInverse_alignment_iff_block`), whereas $A \leq^{1\mathrm{GD}} B$
   quantifies existentially over $X \in A\{1\mathrm{GD}\}$
   (`Papers.arxiv_2402_09699.isOneGDLe_iff_exists_fromBlocks`).
   `Papers.arxiv_2402_09699.counterexample_thm318_fixed_vs_existential`
   (`Papers/arxiv_2402_09699/OneGDBlockDecomp.lean`) exhibits a `2 × 2` pair with
   $A \leq^{1\mathrm{GD}} B$ where fixed-witness alignment fails.

## Source & Attribution

- **Title**: *G-Drazin inverse combined with inner inverse*
- **Author(s)**: G. Maharana, J. K. Sahoo, Néstor Thome
- **Copyright**: Copyright © 2024 G. Maharana, J. K. Sahoo, Néstor Thome (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09699 (`arXiv:2402.09699v1`); DOI: https://doi.org/10.1080/03081087.2024.2316786; Published (*Linear and Multilinear Algebra*, DOI `10.1080/03081087.2024.2316786`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled definitions, examples, propositions, theorems, and corollaries in Sections 1–3 of `Manuscript_LAMA-2023-0455.tex` (`arXiv:2402.09699v1`) are formalized in `namespace Papers.arxiv_2402_09699` on canonical `Matrix` generalized-inverse carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Nine minor statement discrepancies in `arXiv:2402.09699v1` (Theorem 2.16, Corollary 2.17(ii)–(iii), Corollary 2.18, Example 3.2, Theorem 3.15, Corollary 3.17(ii)–(iii), and Theorem 3.18) are documented with exact amended theorems and compiling Lean counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2402_09699.lean` — Top-level umbrella importing all six formalization modules.
- `Papers/arxiv_2402_09699/Preliminaries.lean` — Section 1 definitions (`1MP`, `MP1`, `2MP`, `MP2`, `C2MP`, `DMP`, `MPD`, `1D`, `D1`, G-Drazin inverses `IsGDrazinInverse`, `(B, C)`-inverses `IsBCInverse`, left/right sharp partial orders on `GroupMatrix`, and the relations `≤^{D,-}`, `≤^{-,D}`).
- `Papers/arxiv_2402_09699/CoreNilpotent.lean` — Core–nilpotent block decomposition (`IsCoreNilpotentBlockDecomp`, universal existence via the Fitting splitting) and Greville linear matrix equation characterizations.
- `Papers/arxiv_2402_09699/GD1Inverse.lean` — Section 2 definition of the `GD1` inverse $A^{\mathrm{GD}1} = G_{\mathrm{gd}} A G_{\mathrm{in}}$, the `4 × 4` separation example, oblique-projector, range/kernel, outer-inverse, algebraic, rank, and `(B, C)`-inverse characterizations, and the binary relation `≤^{GD1}` coinciding with the right sharp partial order on `GroupMatrix`.
- `Papers/arxiv_2402_09699/GD1BlockDecomp.lean` — Subsection 2.2 core–nilpotent block representation of `GD1` inverses, coincidence and `≤^{GD1}` block characterizations, and counterexamples for Theorem 2.16, Corollary 2.17(ii)–(iii), and Corollary 2.18.
- `Papers/arxiv_2402_09699/OneGDInverse.lean` — Section 3 definition of the dual `1GD` inverse $A^{1\mathrm{GD}} = G_{\mathrm{in}} A G_{\mathrm{gd}}$, the `4 × 4` example, oblique-projector, range/kernel, outer-inverse, algebraic, rank, and `(B, C)`-inverse characterizations, and the binary relation `≤^{1GD}` coinciding with the left sharp partial order on `GroupMatrix`.
- `Papers/arxiv_2402_09699/OneGDBlockDecomp.lean` — Section 3 core–nilpotent block representation of `1GD` inverses, coincidence and `≤^{1GD}` block characterizations, and counterexamples for Corollary 3.17(ii)–(iii) and Theorem 3.18.
- `## Formalization Notes` — Summary of verified source discrepancies and Lean counterexamples.
