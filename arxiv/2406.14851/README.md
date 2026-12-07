# Formalization of `arXiv:2406.14851v1` (*A Recursive Relation for Bipartition Numbers*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled source preprint
`bipartition.tex` (`arXiv:2406.14851v1`, *A Recursive Relation for Bipartition Numbers*, Yen-Chi Roger Lin and Shu-Yen Pan) relative to its standing definitions and claims.

### 1. Typographical Misprint in the Second Row of $\Upsilon$ (Section 3.1, line 210)

- **Location**: `bipartition.tex` (`arXiv:2406.14851v1`), Section 3.1, displayed definition of $\Upsilon$ (line 210), followed by the claims on lines 213–219 that two symbols in the same similarity class have the same image and that $\Upsilon$ defines a bijection $\Phi_{n,d} \to \mathcal{P}_2\bigl(n - \lfloor (d/2)^2 \rfloor\bigr)$.
- **Printed formula**:
  $$\binom{a_1,a_2,\ldots,a_{m_1}}{b_1,b_2,\ldots,b_{m_2}} \mapsto \sqbinom{a_1-(m_1-1),\,a_2-(m_1-2),\,\ldots,\,a_{m_1-1}-1,\,a_{m_1}}{b_1-(m_2-1),\,b_2-(m_2-1),\,\ldots,\,b_{m_2-1}-1,\,b_{m_2}}.$$
- **Note**: In the second term of the bottom row, the source prints $b_2 - (m_2 - 1)$ instead of $b_2 - (m_2 - 2)$ (analogous to $a_2 - (m_1 - 2)$ in the top row, so that the $r$-th entry in $1$-based indexing is $b_r - (m_2 - r)$). Under the literal printed expression $b_2 - (m_2 - 1)$:
  1. For $\Lambda_1 = \binom{3,2,1}{3,1,0} \in \Phi_{4,0}$ (listed in Example 3.3 and the Section 3.2 table, with $m_2 = 3$ and $b_2 = 1$), $b_2 - (m_2 - 1) = 1 - (3 - 1) = -1 < 0$, which is negative and not a valid partition part (the true part is $1 - 1 = 0$).
  2. For $\Lambda_2 = \binom{2,1}{2,1} \in \Phi_{4,0}$ ($m_2 = 2$, where the display's $(b_1 - (m_2 - 1), b_{m_2})$ yields $(1, 1)$ of sum $2$) and its similar shift $\Lambda_2^{\mathrm{shift}} = \binom{3,2,0}{3,2,0} \sim \Lambda_2$ ($m_2 = 3$, $b_2 = 2$), the literal formula $b_2 - (m_2 - 1) = 2 - 2 = 0$ produces second row $(1, 0, 0)$ of sum $1 \ne 2$, violating both similarity invariance and the total bipartition size $4$.
- **Lean witness & repair**: Formalized with the standard formula $b_r - (m_2 - 1 - r)$ in $0$-based indexing in `Papers.arxiv_2406_14851.upsilonBipartitionEquiv`, `upsilonBipartitionEquiv_snd_rowLen`, and `upsilonBipartitionEquiv_snd_parts`. Both counterexample witnesses and the invariance under `upsilonBipartitionEquiv` are proved in `Papers.arxiv_2406_14851.upsilon_snd_row_misprint_counterexample` (`Papers/arxiv_2406_14851/SpecialSymbols.lean`).

## Source & Attribution

- **Title**: *A Recursive Relation for Bipartition Numbers*
- **Author(s)**: Yen-Chi Roger Lin, Shu-Yen Pan
- **Copyright**: Copyright © 2024 Yen-Chi Roger Lin, Shu-Yen Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14851 (`arXiv:2406.14851`, version `v1`, submitted `2024-06-20`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes all proved mathematical definitions, lemmas, propositions, theorems, corollaries, concrete $n = 4$ examples, and both proofs from Yen-Chi Roger Lin and Shu-Yen Pan, *A Recursive Relation for Bipartition Numbers* (`arXiv:2406.14851v1`, `bipartition.tex`).

## Formalized Scope

All proved mathematical claims and concrete examples in the compiled preprint are formalized:

- **Section 1 & Section 2.1**: integer partition and bipartition counts (`partitionCount`, `bipartitionCount`, zero-extended `partitionCountInt`, `bipartitionCountInt`), Euler's pentagonal recurrence, bipartition transposition, degenerate bipartitions, and the bijection identifying degenerate bipartitions of $n$ with partitions of $n/2$.
- **Section 2.2 (First proof of Theorem 1.1)**: the theta-product identity (`Lemma 2.1`), proved via Jacobi's triple product and Euler's distinct/odd partition identity, the generating-series identity for `bipartitionSeries`, and the first proof of the quadratic recurrence
  $$p_2(n) = p(n/2) + \sum_{k \in \mathbb{Z} \setminus \{0\}} (-1)^{k-1} p_2(n - k^2).$$
- **Section 3.1–3.3 (Second proof of Theorem 1.1)**: the bijection $\Upsilon : \Phi_{n,d} \to \mathcal{P}_2(n - \lfloor (d/2)^2 \rfloor)$, special Lusztig symbols and unique special partners, singles subsymbols $Z_{\mathrm{I}}$, swapping operations $\Lambda_M$, symbol families $\Phi_Z$ and their disjoint decomposition of $\Phi_n$, the binomial cancellation lemma (`Lemma 3.8`), the unipotent symbol difference $|\Phi_n^+| - |\Phi_n^-| = p(n/2)$ (`Corollary 3.9`), and the second proof of Theorem 1.1.
- **Section 3.1 & 3.2 Concrete Examples**: rank-$4$ even-defect classes and cardinalities (`Example 3.3`), the table of all $9$ special symbols in $\Phi_{4,0}$ (`Example 3.5`), and the $16$-element symbol family $\Phi_{\binom{3,1}{2,0}}$ (`Example 3.6`).
- **Appendix A (`Theorem A.1`)**: Hirschhorn's $5$-dissection of the partition generating series, Ramanujan's congruence $p(5n + 4) \equiv 0 \pmod{5}$, the squared bipartition identity, the $17$-term expansion of $f(q)^2$, and the congruences $p_2(5n + 2) \equiv p_2(5n + 3) \equiv p_2(5n + 4) \equiv 0 \pmod{5}$.

## Contextual Remarks and Source Notes

- **Section 3.3, Remarks 3.10–3.11**: these two remarks interpret `Corollary 3.9` and `Theorem 1.1` in terms of unipotent characters and quadratic unipotent conjugacy classes of finite even orthogonal groups $\mathrm{O}^\epsilon_{2n}(\mathbb{F}_q)$, citing Lusztig's unipotent-character parametrization and a manuscript in preparation by the second author; they are unproved contextual pointers outside the preprint.
- **Line-210 Formula Misprint**: the second-row indexing misprint in the displayed definition of $\Upsilon$ (`b_2 - (m_2 - 1)` for `b_2 - (m_2 - 2)`) is documented with a compiling counterexample and amended formulation in `## Formalization Notes`.

## Module Map

Root export module: [`Papers/arxiv_2406_14851.lean`](Papers/arxiv_2406_14851/) (`Papers.arxiv_2406_14851`).

### Paper Modules (`Papers.arxiv_2406_14851`)

| Module | Main Contents |
|:--- |:--- |
| `Papers.arxiv_2406_14851.Basic` | Section 1 (`p(n)` pentagonal recurrence) and Section 2.1 (`p_2(n)`, transposition, degenerate bipartitions) |
| `Papers.arxiv_2406_14851.GeneratingFunction` | Section 2.2 (`bipartitionSeries`, Lemma 2.1, first proof of Theorem 1.1) |
| `Papers.arxiv_2406_14851.SpecialSymbols` | Section 3.1 ($\Upsilon$ bijection, row/part formulas, line-210 formalization note witness) and Section 3.2 (`IsSpecialSymbol`, `specialPartner`) |
| `Papers.arxiv_2406_14851.SymbolFamilies` | Section 3.2 (`singles` $Z_{\mathrm{I}}$, `symbolDegree`, `swapSubsymbol`, `symbolFamily`, pairwise disjointness) |
| `Papers.arxiv_2406_14851.SecondProof` | Section 3.3 (Lemma 3.8, Corollary 3.9, second proof of Theorem 1.1) |
| `Papers.arxiv_2406_14851.Examples` | Concrete $n = 4$ verifications (Example 3.3, $9$ special symbols table, $16$-element $\Phi_{\binom{3,1}{2,0}}$ table) |
| `Papers.arxiv_2406_14851.BipartitionCongruence` | Appendix A (Hirschhorn's partition $5$-dissection, $p(5n+4) \equiv 0 \pmod{5}$, squared bipartition identity, $17$-term $f(q)^2$, Theorem A.1) |

### Supporting Reusable Library Modules

The formalization reuses canonical carriers from `Mathlib`, `TauCeti` (`TauCeti.SymmetricFunction.Bipartition`), and `PaperLib`, including:

- `PaperLib.Combinatorics.Young.LusztigSymbol`: padded $\beta$-sets, Lusztig symbols, rank/defect/inversion identities, similarity classes, and the general $\Upsilon$ bijection.
- `PaperLib.NumberTheory.QSeries.PentagonalDissectionExt`: modular $q$-Pochhammer series, Rogers–Ramanujan $5$-dissection of the Euler pentagonal series, and Hirschhorn's $5$-dissection of the partition generating function.
