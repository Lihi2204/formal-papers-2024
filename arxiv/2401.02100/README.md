# Multiplicative and additive compounds via Kronecker products and Kronecker sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ron Ofir and Michael Margaliot, *"Multiplicative and additive compounds via Kronecker products and Kronecker sums"* (`arXiv:2401.02100v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Verification Status

All definitions, lemmas, propositions, theorems, corollaries, remarks, and worked examples in the paper (Sections 1–4 and the Appendix) are formalized in Lean 4 inside `namespace Papers.arxiv_2401_02100` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.compound`, `Matrix.kronecker`, `Matrix.kroneckerSum`, `Matrix.kroneckerPower`, `MeasureTheory.kParallelepipedVol`, `Matrix.IsHurwitzStable`, `Fin k ↪o Fin n`, `Fin k → Fin n`) under standard Lean axioms. Two minor algebraic/typographical discrepancies in the source preprint are documented with compiling counterexamples and amended statements in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2401_02100.lean`](Papers/arxiv_2401_02100/): Root umbrella importing all six modules below.
- [`Papers/arxiv_2401_02100/LexIndex.lean`](Papers/arxiv_2401_02100/LexIndex.lean): Lexicographical index bijections $\mathrm{ind}^R_{n,k}$ and $\mathrm{ind}^Q_{n,k}$ (Section 1 setup and Appendix Lemmas 6–7, Eqs. (48)–(49) and (51)), the repaired closed-form formula `indQ_eq_sum` together with a counterexample `indQ_nonrec_counterexample` to Eq. (50), and coordinate bridges (`compoundLex`, `kroneckerLex`, `kroneckerPowerLex`, `kroneckerSumLex`, `kroneckerSumPower`, `kronVec`).
- [`Papers/arxiv_2401_02100/AdditiveCompound.lean`](Papers/arxiv_2401_02100/AdditiveCompound.lean): Section 2.1 properties of `compoundLex` (Cauchy–Binet Eq. (1), transposition, scaling, $k = 1$, $k = n$, diagonal matrices, invertibility, and multiplicative eigenvalues), $k$-parallelotope volumes (Eq. (2)), the polynomial expansion $(I_n + \varepsilon B)^{(k)} = \sum_{j=0}^k \varepsilon^j L_j$ (Eq. (5)), Definition 2 (`additiveCompoundLex`), LTV/LTI matrix and parallelotope differential equations (Eqs. (4) and (6)), similarity covariance (Eq. (7)), column action (Eq. (8)), and additive eigenvalue / Hurwitz stability characterizations.
- [`Papers/arxiv_2401_02100/KroneckerProperties.lean`](Papers/arxiv_2401_02100/KroneckerProperties.lean): Sections 2.2–2.3 Kronecker product and Kronecker sum calculus (Eq. (10)), column-stacking vectorization and Sylvester equations (Eqs. (11) and (14)), matrix exponentials of binary and $s$-fold Kronecker sums (Eqs. (12)–(13)), recurrences and complex eigenvalues of $A^{\otimes k}$ and $A^{\oplus k}$, and Examples 1–2.
- [`Papers/arxiv_2401_02100/TransformMatrices.lean`](Papers/arxiv_2401_02100/TransformMatrices.lean): Sections 3.1–3.2 definitions of $M_{n,k}$ and $L_{n,k}$ (Definition 3, Eq. (16)), canonical basis outer-product expansions (Lemma 1, Eqs. (17)–(18)), the left-inverse identity $L_{n,k} M_{n,k} = I_{\binom{n}{k}}$ (Lemma 2, Eq. (20)), concrete cases $k = 1$, $k = 2$, $k = n$, and $(n, k) = (2, 2), (3, 2)$ (Examples 3–4 and Figure 2), and vectorization / half-vectorization of skew-symmetric matrices (Remark 1, Eq. (27)).
- [`Papers/arxiv_2401_02100/KroneckerCompounds.lean`](Papers/arxiv_2401_02100/KroneckerCompounds.lean): Sections 3.3–3.4 Kronecker product representations of $[x^1 \ \dots \ x^k]^{(k)}$ (Theorem 1, Eqs. (28)–(29), and Example 5), intertwining and explicit formulas $A^{\otimes k} M_{m,k} = M_{n,k} A^{(k)}$ and $A^{(k)} = L_{n,k} A^{\otimes k} M_{m,k}$ (Theorems 2–3, Eqs. (31)–(32)), Kronecker re-derivation of Cauchy–Binet (Remark 3), Kronecker sum representations $A^{\oplus k} M_{n,k} = M_{n,k} A^{[k]}$ and $A^{[k]} = L_{n,k} A^{\oplus k} M_{n,k}$ (Theorems 4–5, Eqs. (33)–(34), Remark 4, Example 6), and reduction of skew-symmetric Lyapunov matrix ODEs $\dot{X} = AX + XA^T$ to $\dot{\operatorname{vech}}(X) = A^{[2]}\operatorname{vech}(X)$ (Remark 5, Eqs. (37)–(38)).
- [`Papers/arxiv_2401_02100/Applications.lean`](Papers/arxiv_2401_02100/Applications.lean): Section 4 applications of the Kronecker compound formulas: the three-case entrywise formula for $A^{[k]}$ (Section 4.1, Lemma 3, Eq. (39)), the second multiplicative compound of a sum $(A + B)^{(2)} = A^{(2)} + B^{(2)} + A^{[2]}B^{[2]} - (AB)^{[2]}$ and its linearization at $I_n + \varepsilon A$ (Section 4.2, Theorem 6, Eq. (41), and Example 7), the vector-insertion matrices $H_{n,k,i}(v)$ (Eq. (43)), sign-permutation identity $H_{n,k,i}(v)M_{n,k} = (-1)^{i+1} H_{n,k,1}(v)M_{n,k}$ (Lemma 4, Eq. (45)), rank-one additive compound formula (Lemma 5), and factorized decompositions of $(AB)^{[k]}$ and $(AB)^{[2]}$ (Section 4.3, Theorem 7, Eq. (44), and Corollary 1).

## Formalization Notes

The following two discrepancies between stated equations and their derivations in Ron Ofir and Michael Margaliot, *"Multiplicative and additive compounds via Kronecker products and Kronecker sums"* (`arXiv:2401.02100v1`), were identified and resolved during formalization.

### 1. Non-recursive closed form for $\mathrm{ind}^Q_{n,k}$ (Appendix, Eq. (50))

- **Compiled statement**: Following the recursive relation in Lemma 6 (Eq. (48)),
  $$\mathrm{ind}^Q_{n,k}(i_1,\dots,i_k) = \binom{n}{k} - \binom{n-i_1+1}{k} + \mathrm{ind}^Q_{n-i_1,k-1}(i_2 - i_1,\dots,i_k - i_1),$$
  Eq. (50) states
  $$\mathrm{ind}^Q_{n,k}(i_1,\dots,i_k) = i_k + \sum_{j=1}^{k-1} \left( \binom{n - \sum_{\ell=1}^{j-1} i_\ell}{k - j + 1} - \binom{n - \sum_{\ell=1}^j i_\ell + 1}{k - j + 1} - i_j \right).$$
- **Discrepancy & counterexample**: Unrolling Eq. (48) shifts the upper binomial parameter by $i_{j-1}$ at step $j$ (with $i_0 := 0$) rather than $\sum_{\ell=1}^{j-1} i_\ell$, shifts the lower binomial parameter by $i_j - 1$ rather than $\sum_{\ell=1}^j i_\ell - 1$, and subtracts $i_{k-1}$ once from $i_k$ rather than subtracting $i_j$ inside each summand. While Eq. (50) agrees with $\mathrm{ind}^Q_{n,2}$ for $k = 2$ (`Papers.arxiv_2401_02100.indQ_nonrec_two`), for $n = 4, k = 3$ and the initial sequence $(1, 2, 3) \in Q(4, 3)$ we have $\mathrm{ind}^Q_{4,3}(1, 2, 3) = 1$, whereas Eq. (50) evaluates to $2$ (verified in `Papers.arxiv_2401_02100.indQ_nonrec_counterexample`).
- **Amended formula**: Unrolling Eqs. (48) and (49) yields
  $$\mathrm{ind}^Q_{n,k}(i_1,\dots,i_k) = (i_k - i_{k-1}) + \sum_{j=1}^{k-1} \left( \binom{n - i_{j-1}}{k - j + 1} - \binom{n - i_j + 1}{k - j + 1} \right) \quad (i_0 := 0),$$
  proved for all $k \ge 2$ and $1 \le i_1 < \dots < i_k \le n$ in `Papers.arxiv_2401_02100.indQ_eq_sum` ([`Papers/arxiv_2401_02100/LexIndex.lean`](Papers/arxiv_2401_02100/LexIndex.lean)).

### 2. Factor order in the rank-one $k$-additive compound (Section 4.3, Lemma 5)

- **Compiled statement**: Lemma 5 writes
  $$(v w^T)^{[k]} = L_{n,k} \sum_{\ell=1}^k (-1)^{\ell+1} H_{n,k,\ell}(w^T) H_{n,k,1}(v) M_{n,k}.$$
- **Discrepancy & counterexample**: The proof immediately below Lemma 5 expands $(w v^T)^{[k]}$ rather than $(v w^T)^{[k]}$, and Theorem 7 (Eq. (44)) applies Lemma 5 to $A B = \sum_{i=1}^m w^i (v^i)^T$ using the exact same right-hand side. For $n = 3, k = 2$, $v = [1, 0, 0]^T$, and $w = [0, 1, 0]^T$, $(v w^T)^{[2]} \ne (w v^T)^{[2]}$ since $(v w^T)^{[2]} = ((w v^T)^{[2]})^T = -(w v^T)^{[2]} \ne 0$ (verified in `Papers.arxiv_2401_02100.lem_vw_k_add_counterexample`).
- **Amended formula**: Replacing the left-hand side by $(w v^T)^{[k]}$ gives
  $$(w v^T)^{[k]} = L_{n,k} \sum_{\ell=1}^k (-1)^{\ell+1} H_{n,k,\ell}(w^T) H_{n,k,1}(v) M_{n,k},$$
  proved in `Papers.arxiv_2401_02100.additiveCompoundLex_vecMulVec` ([`Papers/arxiv_2401_02100/Applications.lean`](Papers/arxiv_2401_02100/Applications.lean)).

## Source & Attribution

- **Title**: *Multiplicative and additive compounds via Kronecker products and Kronecker sums*
- **Author(s)**: Ron Ofir, Michael Margaliot
- **Copyright**: Copyright © 2024 Ron Ofir, Michael Margaliot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02100 (`arXiv:2401.02100v1`, manuscript dated 31 December 2023, submitted 4 January 2024); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
