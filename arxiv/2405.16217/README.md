# Gröbner Bases and Final Polynomials (`arXiv:2405.16217v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All definitions, remarks, theorems, proofs, and computational examples in Peter Lundgaard
and Andreas Bøgh Poulsen, *Gröbner bases and final polynomials* (`arXiv:2405.16217v1`,
`kort.tex`) hold as stated. Note that Theorem 2.1 (`kort.tex`, lines 160–162) is quoted by the
authors from earlier papers of Sturmfels ("Bernd's conjecture") specifically to refute it in
Example 2.2 (`kort.tex`, lines 166–175); both the quoted statement
(`Papers.arxiv_2405_16217.BerndsConjecture`) and its refutation
(`Papers.arxiv_2405_16217.not_berndsConjecture_complex`,
`Papers.arxiv_2405_16217.exists_isReducedGroebnerBasis_not_isFinalPolynomial_complex`) are
formalized in `Papers.arxiv_2405_16217.BerndCounterexample`.

## Source & Attribution

- **Title**: *Gröbner bases and final polynomials*
- **Authors**: Peter Lundgaard and Andreas Bøgh Poulsen (Department of Mathematics, Aarhus University)
- **Copyright**: Copyright © 2024 Peter Lundgaard and Andreas Bøgh Poulsen, retained under CC BY 4.0
- **Source**: [https://arxiv.org/abs/2405.16217v1](https://arxiv.org/abs/2405.16217v1) (`arXiv:2405.16217v1`, submitted 25 May 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2405_16217/` and `Papers/arxiv_2405_16217.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the source preprint (`arXiv:2405.16217v1`) by translating its mathematical definitions, theorems, examples, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2405.16217v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or unproven conjecture hypotheses.

For a finite system $F = \{f_1, \dots, f_k\} \subset K[x_1, \dots, x_n]$ over a field $K$:

1. **Final polynomials and the weak Nullstellensatz (Section 1)**: A polynomial $p \in K[x_1, \dots, x_n, y_1, \dots, y_k]$ is *final* for $F$ if $p(x, f(x)) = 0$ and $p(x, 0) \in K \setminus \{0\}$. Existence of a final polynomial implies $V(F) = \emptyset$, is equivalent over any field to $1 \in \langle F \rangle$ via the Bézout construction $1 - \sum_{i=1}^k \lambda_i y_i$, and is equivalent over an algebraically closed field $K$ to $V(F) = \emptyset$ by the weak Hilbert Nullstellensatz.
2. **Counterexample to Bernd's conjecture (Section 2)**: Sturmfels conjectured ("Bernd's conjecture", Theorem 2.1) that whenever $K$ is algebraically closed and $V(F) = \emptyset$, every Gröbner basis $G$ of the graph ideal $I = \langle y_1 - f_1, \dots, y_k - f_k \rangle$ with respect to the lexicographic order $x_1 > \dots > x_n > y_1 > \dots > y_k$ contains a final polynomial for $F$. Example 2.2 refutes this claim over $\mathbb{C}$ (and over every field $K$) via $f_1 = x_2 + x_3$, $f_2 = x_2 x_3$, $f_3 = x_1 x_3 + 1$: the reduced Gröbner basis of $\langle F \rangle$ is $\{1\}$ so $V(F) = \emptyset$, while the reduced Gröbner basis of $I$ is
   $$G = \{x_1 y_2 + x_3 y_3 - x_3 - y_1 y_3 + y_1,\; x_3^2 - x_3 y_1 + y_2,\; x_2 + x_3 - y_1,\; x_1 x_3 - y_3 + 1\},$$
   whose $y = 0$ specialization $\{-x_3, x_3^2, x_2 + x_3, x_1 x_3 + 1\}$ contains no scalar constant. A two-variable, two-generator non-reduced Gröbner basis counterexample is also formalized, matching the closing remark of Example 2.2.
3. **Extended final polynomials and deformed graph ideals (Section 3)**: Adjoining an extra variable $z$ (`Option.none` in `Option (σ ⊕ ι)`), a polynomial $p \in K[z, x_1, \dots, x_n, y_1, \dots, y_k]$ is an *extended final polynomial* for $F$ (Definition 3.1) if $p(z, x, z f(x)) = 0$ and $p(z, x, 0) = c z$ for some $c \in K \setminus \{0\}$. Specializing $z = 1$ yields a final polynomial for $F$, and every extended final polynomial belongs to the deformed graph ideal $\widehat{I} = \langle y_1 - z f_1, \dots, y_k - z f_k \rangle$ (Remark 3.2). Theorem 3.3 proves that over an algebraically closed field $K$, if $V(F) = \emptyset$ and $G$ is a Gröbner basis of $\widehat{I}$ for any monomial order placing monomials in $K[z, x, y] \setminus K[x, y]$ strictly above monomials in $K[x, y]$, then $G$ contains an extended final polynomial for $F$ (and a unique one specializing to $z$ when $G$ is reduced). Example 3.4 computes the five-element reduced Gröbner basis of $\widehat{I}$ for $f_1, f_2, f_3$ under $z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$ and confirms that it contains the extended final polynomial $z + x_1^2 y_2 - x_1 x_2 y_3 + x_1 y_1 - y_3$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2405.16217v1`, `kort.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Final polynomials (`lines 118–146`, Definition 1.1, weak Nullstellensatz, Bézout equivalence) | `Papers.arxiv_2405_16217.FinalPolynomials` | `Papers.arxiv_2405_16217.IsFinalPolynomial`, `Papers.arxiv_2405_16217.finalGraphIdeal`, `Papers.arxiv_2405_16217.bezoutFinalPolynomialFinsupp`, `Papers.arxiv_2405_16217.zeroLocus_span_range_eq_empty_iff_one_mem`, `Papers.arxiv_2405_16217.exists_isFinalPolynomial_iff_zeroLocus_eq_empty` |
| Section 2: Bernd's conjecture (`lines 156–176`, Claimed Theorem 2.1, Example 2.2, non-reduced remark) | `Papers.arxiv_2405_16217.BerndCounterexample` | `Papers.arxiv_2405_16217.BerndsConjecture`, `Papers.arxiv_2405_16217.lundgaardPoulsenSystem`, `Papers.arxiv_2405_16217.lundgaardPoulsenGraphBasis`, `Papers.arxiv_2405_16217.isReducedGroebnerBasis_lundgaardPoulsenGraphBasis_complex`, `Papers.arxiv_2405_16217.not_berndsConjecture_complex`, `Papers.arxiv_2405_16217.exists_isReducedGroebnerBasis_not_isFinalPolynomial_complex`, `Papers.arxiv_2405_16217.not_berndsConjectureFor_two_two` |
| Section 3: Extended final polynomials — Definitions & Remark (`lines 184–203`, Definition 3.1, Remark 3.2) | `Papers.arxiv_2405_16217.FinalPolynomials` | `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial`, `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial.isFinalPolynomial_aeval_one`, `Papers.arxiv_2405_16217.extendedFinalGraphIdeal`, `Papers.arxiv_2405_16217.bezoutExtendedFinalPolynomialFinsupp`, `Papers.arxiv_2405_16217.IsExtendedFinalPolynomial.mem_extendedFinalGraphIdeal` |
| Section 3: Deformed Gröbner basis theorem (`lines 223–245`, Theorem 3.3) | `Papers.arxiv_2405_16217.ExtendedGroebner` | `Papers.arxiv_2405_16217.exists_isExtendedFinalPolynomial_mem_of_zeroLocus_eq_empty`, `Papers.arxiv_2405_16217.exists_isExtendedFinalPolynomial_mem_of_monomial_notMem_range`, `Papers.arxiv_2405_16217.exists_isExtendedFinalPolynomial_mem_optionLex`, `Papers.arxiv_2405_16217.existsUnique_isExtendedFinalPolynomial_of_zeroLocus_eq_empty` |
| Section 3: Deformed reduced Gröbner basis example (`lines 251–253`, Example 3.4) | `Papers.arxiv_2405_16217.ExtendedExample` | `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly`, `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedBasis`, `Papers.arxiv_2405_16217.isReducedGroebnerBasis_lundgaardPoulsenExtendedBasis_system`, `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_system_complex` |
| Paper umbrella | `Papers.arxiv_2405_16217` | Re-exports all modules above |
