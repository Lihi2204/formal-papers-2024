# A duality for nonabelian group codes (`arXiv:2402.17597v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prairie Wentworth-Nice, *A duality for nonabelian group codes* (`arXiv:2402.17597v1`, compiled source `MacWilliamsPaper_V3.tex`).

## Scope

This formalization covers every mathematical definition, lemma, theorem, proof, and worked example in `arXiv:2402.17597v1` (Sections 2, 3, and 4) in full generality over arbitrary finite coordinate index types and finite groups (with abelian specializations over finite commutative groups and finite fields). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2402_17597.lean`](Papers/arxiv_2402_17597/) (`Papers.arxiv_2402_17597`): top-level export module.
- [`Papers/arxiv_2402_17597/Basic.lean`](Papers/arxiv_2402_17597/Basic.lean): finite group codes $\mathcal{H} \le \Gamma^\iota$, rate $r' = \log_{|\Gamma|} |\mathcal{H}|$, Hamming weight, one-variable weight enumerator $W_{\mathcal{H}}(z)$, conjugacy-class complete weight enumerator $\mathrm{cwe}_{\mathcal{H}}$, embedding of linear codes into group codes, coordinate projections $\pi_S(\mathcal{H})$ and kernels, polymatroid rank $r_{\mathcal{H}}(S) = \log_{|\Gamma|} |\pi_S(\mathcal{H})|$, and the polymatroid Tutte function $T_{P(\mathcal{H})}(x, y)$.
- [`Papers/arxiv_2402_17597/DualCode.lean`](Papers/arxiv_2402_17597/DualCode.lean): Definition 2.1's cryptomorphic duals $\mathcal{R}_1(\mathcal{H})$ (left-coset-constant functions in $\mathbb{C}[\mathcal{G}]$), $\mathcal{R}_2(\mathcal{H})$ (permutation representation on $\mathcal{G}/\mathcal{H}$), and $\mathcal{R}(\mathcal{H})$ (multiset of irreducible representations in $\widehat{\mathcal{G}}$, isomorphic to $\mathrm{Ind}_{\mathcal{H}}^{\mathcal{G}}(1)$), Frobenius reciprocity multiplicity formulas, Lemma 2.2 (Swartz Lemma 9.11), dual weight enumerators $W_{\mathcal{R}(\mathcal{H})}(z)$ and $\mathrm{cwe}_{\mathcal{R}(\mathcal{H})}$, character table matrix $T$, and left-versus-right coset witnesses for Definition 2.1.
- [`Papers/arxiv_2402_17597/Greene.lean`](Papers/arxiv_2402_17597/Greene.lean): Section 2.3's associated matroid $M[\mathcal{C}]$ of a linear code $\mathcal{C}$, double-counting expansions for $W_{\mathcal{H}}(t)$ and $W_{\mathcal{R}(\mathcal{H})}(z)$, Theorem 3.1 (Greene's theorem for linear codes), Theorem 3.2 (Xue's Greene's theorem for group codes on $(0, 1)$, integral-rank extension, and an outside-$(0, 1)$ counterexample on $A_3^1 \le S_3^1$), and Theorem 3.3 (Greene's theorem for $\mathcal{R}(\mathcal{H})$).
- [`Papers/arxiv_2402_17597/MacWilliams.lean`](Papers/arxiv_2402_17597/MacWilliams.lean): Theorem 4.1 (first MacWilliams identity for linear codes), Theorem 4.2 (first MacWilliams identity relating $W_{\mathcal{R}(\mathcal{H})}(z)$ and $W_{\mathcal{H}}(z)$), Section 2.2's abelian character-duality correspondence (`abelianDualSubgroup`), Theorem 4.3 (second MacWilliams identity for abelian group codes), and Theorem 4.4 (second MacWilliams identity relating $\mathrm{cwe}_{\mathcal{R}(\mathcal{H})}$ and $\mathrm{cwe}_{\mathcal{H}}$ via $T$).
- [`Papers/arxiv_2402_17597/Examples.lean`](Papers/arxiv_2402_17597/Examples.lean): worked calculations over $\Gamma = S_3$ for Example 2.3 ($\langle (12) \rangle \times A_3 \le S_3 \times S_3$), Example 4.5 (diagonal subgroup $\{(\sigma, \ldots, \sigma)\} \le S_3^n$ and its $n = 4$ expansion showing multiplicity $3$ for $t \otimes t \otimes t \otimes t$), and joint non-vacuity verification.

Supporting general representation-theoretic infrastructure for indexed external tensor products and classification of irreducible representations of finite product groups lives in [`PaperLib/RepresentationTheory/Tensor/ExternalPi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/Tensor/ExternalPi.lean).

## Formalization Notes

The notes below record minor discrepancies identified during formalization of Prairie Wentworth-Nice, *A duality for nonabelian group codes* (`arXiv:2402.17597v1`, `MacWilliamsPaper_V3.tex`).

1. **Left-versus-right coset terminology in Definition 2.1 (`MacWilliamsPaper_V3.tex`, Section 2.1, lines 165–169)**:
   - **Compiled text**: Definition 2.1 describes $\mathcal{R}_1(\mathcal{H})$ as elements of $\mathbb{C}[\mathcal{G}]$ whose coefficients are constant on the *right cosets* of $\mathcal{H}$ while writing the formula $c_g = c_{gh}$ for all $g \in \mathcal{G}, h \in \mathcal{H}$, and describes $\mathcal{R}_2(\mathcal{H})$ as the permutation representation on *right cosets* $\mathcal{G}/\mathcal{H}$ under the left action $g' \cdot (g\mathcal{H}) = (g'g)\mathcal{H}$.
   - **Mathematical resolution**: Both formulas ($c_g = c_{gh}$ and $g' \cdot (g\mathcal{H}) = (g'g)\mathcal{H}$) are the standard definitions for **left cosets** $g\mathcal{H}$ under the left regular action $(g' \cdot f)(x) = f(g'^{-1}x)$ and left coset multiplication. Using literal right cosets $\mathcal{H}g$ fails to be $\mathcal{G}$-invariant: in `Papers/arxiv_2402_17597/DualCode.lean`, `rightCosetConstSet_not_invariant` and `rightCoset_leftAction_not_wellDefined` exhibit explicit counterexamples for $\mathcal{H} = \langle (0\;1) \rangle \le S_3$ acted on by $(0\;1\;2)$, whereas `constOnLeftCosetsSubrepEquivCosetPermRep` proves the equivalence $\mathcal{R}_1(\mathcal{H}) \cong \mathcal{R}_2(\mathcal{H})$ for left cosets.

2. **Omitted probability-interval hypothesis $t \in (0, 1)$ in Theorem 3.2 (`MacWilliamsPaper_V3.tex`, Section 3, lines 228–232)**:
   - **Compiled text**: Theorem 3.2 states
     $$W_{\mathcal{H}}(t) = t^{n - r(E)}(1 - t)^{r(E)} T_{P(\mathcal{H})}\!\left(\frac{1 + (q - 1)t}{1 - t}, \frac{1}{t}\right)$$
     for an arbitrary finite group code $\mathcal{H}$ without restricting $t \in (0, 1)$ (whereas the preceding sentence on line 226 notes Xue's probabilistic interpretation of $t$, and Theorem 3.3 on line 238 explicitly assumes $z \in (0, 1)$).
   - **Mathematical resolution**: When the polymatroid rank $r_{\mathcal{H}}(S) = \log_{|\Gamma|} |\pi_S(\mathcal{H})|$ is not an integer, raising negative real numbers such as $1 - t$ (for $t > 1$) to fractional exponents $r_{\mathcal{H}}(S)$ is not single-valued in $\mathbb{R}$ and breaks the identity. In `Papers/arxiv_2402_17597/Greene.lean`, `greene_group_counterexample_outside_Ioo` verifies for $\mathcal{H} = A_3^1 \le S_3^1$ at $t = 2$ that $W_{\mathcal{H}}(2) = 5$ whereas the real-power Tutte expression evaluates to $5\cos^2(\pi \log_6 3) \ne 5$. Theorem 3.2 is proved for all $t \in (0, 1)$ in `greene_group` and for all $t \ne 0, 1$ whenever $r_{\mathcal{H}}(S) \in \mathbb{Z}$ in `greene_group_of_ne`.

## Source & Attribution

- **Title**: *A duality for nonabelian group codes*
- **Author(s)**: Prairie Wentworth-Nice
- **Copyright**: Copyright © 2024 Prairie Wentworth-Nice (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.17597 (`arXiv:2402.17597v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
