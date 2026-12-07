# A Virtually Nilpotent Group Whose Green Series Is Not D-Finite (`arXiv:2409.13395`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor algebraic discrepancies appear in the compiled LaTeX source of Corentin Bodart, *A virtually nilpotent group whose Green series is not D-finite* (`arXiv:2409.13395`). Both are local to intermediate formulas in Section 3 and do not affect the truth or overall proof strategy of the main theorems. Each discrepancy is documented below with a compiling Lean counterexample and its sharp amended form.

### 1. Per-Block Weighting in the Bartholdi–Grigorchuk Formula (Section 3.2)

- **Source location**: `Source_files/sec3_proof.tex`, line 38 (`\subsection{Reduction to paths without backtracking}`).
- **Note**: For $S = \{x, x^{-1}\} + d \cdot \{t\}$ ($d = 8$), the text states
  $$\frac{R(z)}{1 - z^2} = \frac{\Gamma\!\left(\frac{z}{1 + z^2}\right)}{1 + z^2},$$
  assigning a single factor $(1 - z^2)^{-1}$ to all $x$-reduced closed walks regardless of the number $m$ of $t$-letters. However, a reduced skeleton with $m$ occurrences of $t$ has $m + 1$ maximal $\{x, x^{-1}\}$-segments, each contributing a factor $(1 + z^2)(1 - z^2)^{-1}$ under $z \mapsto z / (1 + z^2)$, while each $t$-letter contributes $(1 + z^2)^{-1}$. Consequently, the $m$-th summand carries weight $(1 - z^2)^{-(m + 1)}$ rather than $(1 - z^2)^{-1}$.
- **Counterexample**: On $\mathrm{vH} = H_3(\mathbb{Z}) \rtimes C_2$ with $S = \{x, x^{-1}\} + 8 \cdot \{t\}$, comparing the $z^4$ coefficients gives
  $$[z^4]\left(\frac{R(z)}{1 - z^2}\right) = 4289 \neq 4417 = [z^4]\left(\frac{\Gamma_S(z / (1 + z^2))}{1 + z^2}\right)$$
  (formalized in `Papers.arxiv_2409_13395.not_totalReducedSeries_mul_invOneSubXSq_eq_subst_subX` in [`BartholdiReduction.lean`](Papers/arxiv_2409_13395/BartholdiReduction.lean)).
- **Formalization**: Grouping reduced closed walks by their number $m$ of $t$-letters gives
  $$\frac{\Gamma_S\!\left(\frac{z}{1 + z^2}\right)}{1 + z^2} = \sum_{m \ge 0} \frac{R_m(z)}{(1 - z^2)^{m + 1}}$$
  (`Papers.arxiv_2409_13395.coeff_greenSeries_subst_subX_mul_invOneAddXSq`). Multiplying both sides by $(1 - z^2)^7$ clears denominators on $m \in \{0, 2, 4, 6\}$ while leaving an $m \ge 8$ tail divisible by $8^8 = 2^{24}$ (`Papers.arxiv_2409_13395.coeff_one_sub_X_sq_pow_seven_mul_F` and `Papers.arxiv_2409_13395.two_pow_twentyFour_dvd_tail_sum`), preserving the remainder of Section 3 unchanged.

### 2. Parity of the Extraction Index $\ell$ in the Conclusion (Section 3.5)

- **Source location**: `Source_files/sec3_proof.tex`, lines 180–187 (`\subsection{Conclusion}`).
- **Note**: Substituting $\ell = 2j + 1$ (walk length $2\ell + 6 = 4j + 8$) into the Section 3.3 weight
  $$W(\ell) = \sum_{(a,b,c,d) \in S_\ell} 4\bigl(2(a + c) + 3\bigr) + \sum_{k < \ell} 24\,|S_k| = 4(\ell + 3)|S_\ell| + 24\sum_{k < \ell} |S_k|$$
  makes $\ell + 3 = 2j + 4$ even. Since $4 \mid |S_{2j+1}|$ for every $j \ge 0$, the leading term $4(2j + 4)|S_{2j+1}|$ is divisible by $32$, so after multiplying by $8^6 = 2^{18}$ the $m(2j + 1) - 1$ contribution vanishes modulo $2^{23}$:
  $$8^6 W(2j + 1) \equiv 2^{21} \cdot 3\left\lfloor \frac{j}{2} \right\rfloor \pmod{2^{23}}.$$
- **Counterexample**: At $j = 4$ ($\ell = 2j + 1 = 9$, where $m(9) = 3$),
  $$8^6 W(9) \equiv 2^{21} \cdot 6 \not\equiv 2^{21} \cdot (3 - 1 + 6) \pmod{2^{23}}$$
  (formalized in `Papers.arxiv_2409_13395.not_eight_pow_six_mul_sec35Weight_two_mul_add_one_modEq_four` in [`Diophantine.lean`](Papers/arxiv_2409_13395/Diophantine.lean)).
- **Formalization**: Evaluating instead at $\ell = 4j + 2$ (walk length $2\ell + 6 = 8j + 10$) makes $\ell + 3 = 4j + 5$ odd while preserving $m(4j + 2) = m(2j + 1)$, yielding
  $$8^6 W(4j + 2) \equiv 2^{21} j + 2^{22} \cdot \frac{m(2j + 1) - 1}{2} \pmod{2^{23}}$$
  (`Papers.arxiv_2409_13395.eight_pow_six_mul_sec35Weight_four_mul_add_two_modEq`). Subtracting the rational series $2^{21} \sum_{j \ge 0} j z^j$ and dividing by $2^{22}$ extracts $\frac{m(2j + 1) - 1}{2} \bmod 2$ cleanly (`Papers.arxiv_2409_13395.not_isIntDFinite_of_modEq_two_pow_twentyThree`).

## Source & Attribution

- **Title**: *A virtually nilpotent group whose Green series is not D-finite*
- **Author(s)**: Corentin Bodart
- **Copyright**: Copyright © 2026 Corentin Bodart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.13395v2 (`arXiv:2409.13395v2`); DOI: https://doi.org/10.1142/S0218196726500074; International Journal of Algebra and Computation, Vol. 36, No. 3, pp. 237-247 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, self-contained formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Corentin Bodart's paper *A virtually nilpotent group whose Green series is not D-finite* (`arXiv:2409.13395`). Every compiled definition, construction, intermediate lemma, main theorem, generating-set remark, and $\mathrm{SL}_3(\mathbb{Z})$ corollary in the paper is proved unconditionally from Mathlib, TauCeti, and shared `PaperLib` foundations (`PaperLib.GroupTheory.Growth.GreenSeries`, `PaperLib.RingTheory.PowerSeries.DFiniteClosure`, `PaperLib.Combinatorics.Words.MultiplicativeComplexity`, and `PaperLib.GroupTheory.Growth.Exponential`), with zero `sorry`s and zero custom axioms.

## Module Map

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Group.lean`](Papers/arxiv_2409_13395/Group.lean) | Section 0 (`sec0_intro.tex`) | Construction of $\mathrm{vH} = H_3(\mathbb{Z}) \rtimes C_2$, $2$- and $3$-generator presentations, virtual $2$-step nilpotency, non-nilpotency, non-virtual-abelianness, generating multiset $S = \{x, x^{-1}\} + 8 \cdot \{t\}$, and algebraicity of $\Gamma_{(\langle x\rangle, \{x^{\pm 1}\})}(z)$. |
| [`PathModel.lean`](Papers/arxiv_2409_13395/PathModel.lean) | Section 0 & Section 3.1 (`sec3_proof.tex`) | Lattice-path and algebraic-area model for $H_3(\mathbb{Z})$ (including Figure 1), normal forms and hyperbola identity criteria for alternating $x$-$t$ words, and faithful embedding $\mathrm{vH} \hookrightarrow \mathrm{SL}_3(\mathbb{Z})$. |
| [`SegmentSeries.lean`](Papers/arxiv_2409_13395/SegmentSeries.lean) | Section 3.2 (`sec3_proof.tex`) | Rational power series $(1 + X^2)^{-1}$, $X / (1 + X^2)$, $(1 - X^2)^{-1}$, and substitution identities for $\{x, x^{-1}\}$-segment generating functions. |
| [`BartholdiReduction.lean`](Papers/arxiv_2409_13395/BartholdiReduction.lean) | Section 3.2 & 3.3 (`sec3_proof.tex`) | Weighted Bartholdi–Grigorchuk reduction separating $m \in \{0, 2, 4, 6\}$ from the $m \ge 8$ tail divisible by $2^{24}$, plus the Section 3.2 degree-$4$ discrepancy witness. |
| [`Diophantine.lean`](Papers/arxiv_2409_13395/Diophantine.lean) | Section 3.3, 3.4 & 3.5 (`sec3_proof.tex`) | Dihedral $D_8$ orbit-stabilizer decomposition of $a + b + c + d = n$, $ab = cd$, Euler totient evaluation via $m(n)$, modulo-$8$ congruences, $2$-adic congruences along $\ell = 4j + 2$, and the Section 3.5 odd-$\ell$ discrepancy witness. |
| [`ZeroSumSeries.lean`](Papers/arxiv_2409_13395/ZeroSumSeries.lean) | Section 3.3(1) (`sec3_proof.tex`) | Rational equations and integer D-finiteness of the zero-sum $\ell^1$-norm generating series $G_1, G_2, G_3, G_4$. |
| [`LowTSkeletonSeries.lean`](Papers/arxiv_2409_13395/LowTSkeletonSeries.lean) | Section 3.3(1) (`sec3_proof.tex`) | Integer D-finiteness of $R_0, R_2, R_4$ and of the consecutive-$t$ part of $R_6$. |
| [`SixTPathBijection.lean`](Papers/arxiv_2409_13395/SixTPathBijection.lean) | Section 3.3(2) (`sec3_proof.tex`) | Bijection between non-consecutive six-$t$ reduced skeletons of length $2\ell + 6$ and lattice-rectangle configurations (Figure 2), establishing $r_{2,\mathrm{nonconsec}}(2\ell + 6) = 8^6 \cdot \mathrm{sec35Weight}(\ell)$. |
| [`MainTheorem.lean`](Papers/arxiv_2409_13395/MainTheorem.lean) | Section 0 & Section 3.5 | Main Theorem (`thm:main`) for $\mathrm{vH}$, generating-set lift to $\mathrm{vH} \times D_8$ (`bodartGeneratingSet`), and $\mathrm{SL}_3(\mathbb{Z})$ corollary (`exists_generatingMultiset_sl3_not_isDFinite`). |

## Key Declarations

All declarations live in `namespace Papers.arxiv_2409_13395`:

- `VirtHeisenberg`, `isVirtuallyTwoStepNilpotent_virtHeisenberg`, `not_isNilpotent_virtHeisenberg`, `not_exists_commutative_finiteIndex_virtHeisenberg`: structural properties of $\mathrm{vH} = H_3(\mathbb{Z}) \rtimes C_2$.
- `bodartMultiset`, `isGeneratingMultiset_bodartMultiset`: Bodart's $10$-element generating multiset $S = \{x, x^{-1}\} + 8 \cdot \{t\}$.
- `not_isIntDFinite_greenSeries_virtHeisenberg` and `not_isDFinite_greenSeries_virtHeisenberg`: Main Theorem (`thm:main`) showing that $\Gamma_{(\mathrm{vH}, S)}(z)$ is not D-finite.
- `bodartGeneratingSet`, `nodup_bodartGeneratingSet`, `isGeneratingMultiset_bodartGeneratingSet`, `greenSeries_bodartMultiset_eq_prod_lift`, `not_isDFinite_greenSeries_bodartGeneratingSet`: promotion from generating multisets to a duplicate-free generating set in $\mathrm{vH} \times D_8$.
- `virtHeisenbergToSL3`, `virtHeisenbergToSL3_injective`, `exists_generatingMultiset_sl3_not_isDFinite`: faithful matrix embedding and non-D-finite Green series in $\mathrm{SL}_3(\mathbb{Z})$.

## Source Notes

See `## Formalization Notes` for two minor algebraic discrepancies in `arXiv:2409.13395` (Sections 3.2 and 3.5), together with compiling counterexamples and adjusted formulations.
