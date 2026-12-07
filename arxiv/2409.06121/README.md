# Formalization of `arXiv:2409.06121v2` in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the clarified hypotheses, algebraic formalization conventions, and
discrepancies between informal statements in Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma,
*"On new minimal excludants of overpartitions related to some $q$-series of Ramanujan"*,
`arXiv:2409.06121v2` (updated 2024-12-20, `main.tex`), and the formal definitions required by the
paper's combinatorial derivations and main theorems.

---

### 1. Duplicate Overline on a Repeated Part in Section 1.1 Example 1.4 ($\pi_3$)

- **Source location**: `arXiv:2409.06121v2`, Section 1.1, Example 1.4 following Definition 1.3
  (`main.tex`, lines 131–139).
- **Note**: The example writes
  $$\pi_3 = \overline{7} + \overline{7} + 3 + 1$$
  as an overpartition of $18$ into odd parts, where the part size $7$ appears overlined twice. By
  the standard definition of an overpartition (stated in Section 1, line 82 of `main.tex`:
  *"an overpartition is a partition in which the first occurrence of a number may be overlined"*),
  at most one occurrence of each part size may be overlined, so the valid overpartition of $18$ is
  $\overline{7} + 7 + 3 + 1$.
- **Lean witness & amended statement**:
  - Under the canonical carrier `Nat.Partition.IsOddOverpartition` (where overlined parts form a
    subset `S : Finset ℕ` of distinct odd part sizes occurring in `π : Nat.Partition 18`), at most
    one copy of $7$ is overlined (`S = {7}`), and the minimal odd excludant is indeed $5$:
    `Papers.arxiv_2409_06121.omoex_pi3` (`Papers/arxiv_2409_06121/OverpartitionMex.lean`) and
    `Papers.arxiv_2409_06121.example_pi3_single_overline_seven`
    (`Papers/arxiv_2409_06121/OverpartitionMexIdentities.lean`).

---

### 2. Unrestricted vs. Restricted Domains and Odd Weight Shift in Theorems 2.5 and 2.6

- **Source locations**:
  - `arXiv:2409.06121v2`, Section 1.2 (`main.tex`, lines 184–192),
  - Section 2, Theorem 2.5 (`main.tex`, lines 254–261) and Theorem 2.6 (`main.tex`, lines 264–272),
  - Section 3.4 (proof of Theorem 2.5, `main.tex`, lines 365–376) and Section 3.5 (proof of
    Theorem 2.6, `main.tex`, lines 456–467).
- **Note**:
  1. **Sum of `omex` (Theorem 2.5)**: Section 1.2 defines
     $$\sigma\mathrm{omex}(n) = \sum_{\pi \vdash n} \mathrm{omex}(\pi), \qquad \sigma\overline{M}(q) = \sum_{n \ge 0} \sigma\mathrm{omex}(n) q^n$$
     as a sum over *all* overpartitions $\pi$ of $n$, and defines $\overline{M}(z,q)$ to count all
     overpartitions with $\mathrm{omex}(\pi) = m$. However, the bivariate generating function
     $$\overline{M}(z,q) = \sum_{n=1}^{\infty} \frac{z^n q^{1+2+\cdots+(n-1)} \prod_{m=n+1}^{\infty}(1+q^m)}{\prod_{\substack{m=1 \\ m \neq n}}^{\infty}(1-q^m)}$$
     used in Section 3.4 (`main.tex`, line 365) restricts the numerator product to $m \ge n+1$,
     thereby counting only overpartitions $\pi$ with no overlined part less than $\mathrm{omex}(\pi)$.
     At $n = 1$, the two overpartitions of $1$ are $1$ ($\mathrm{omex} = 2$) and $\overline{1}$
     ($\mathrm{omex} = 2$), giving $\sigma\mathrm{omex}(1) = 4$, whereas only $\pi = 1$ satisfies
     the no-early-overline condition, giving $\sum_{\pi \in \mathcal{A}(1)} \mathrm{omex}(\pi) = 2$
     (matching $[q^1]\,\overline{P}(q)(R(q) - 2(q)_\infty \sum_{n \ge 0} \frac{q^n}{(q)_n(1+q^n)}G_n(q)) = 2$).
  2. **Sum of `omoex` (Theorem 2.6)**: Section 1.2 similarly defines
     $$\sigma\mathrm{omoex}(n) = \sum_{\pi \vdash n} \mathrm{omoex}(\pi), \qquad \sigma\overline{M}_o(q) = \sum_{n \ge 0} \sigma\mathrm{omoex}(n) q^n$$
     over *all* odd overpartitions $\pi$ of $n$ with weight $\mathrm{omoex}(\pi)$. In Section 3.5
     (`main.tex`, line 456), the bivariate generating function
     $$\overline{M}_o(z,q) = \sum_{n=1}^{\infty} \frac{z^n q^{1+3+\cdots+(2n-3)} \prod_{m=n+1}^{\infty}(1+q^{2m-1})}{\prod_{\substack{m=1 \\ m \neq n}}^{\infty}(1-q^{2m-1})}$$
     both restricts to odd overpartitions with no overlined part less than $\mathrm{omoex}(\pi)$ and
     assigns exponent $n$ to $\mathrm{omoex}(\pi) = 2n-1$, i.e., weight $n = (\mathrm{omoex}(\pi) + 1)/2$.
     At $n = 1$, the two odd overpartitions of $1$ are $1$ ($\mathrm{omoex} = 3$) and $\overline{1}$
     ($\mathrm{omoex} = 3$), giving $\sigma\mathrm{omoex}(1) = 6$, while the unshifted restricted
     sum gives $\sum_{\pi \in \mathcal{A}_o(1)} \mathrm{omoex}(\pi) = 3$, and the restricted
     half-shifted sum gives $\sum_{\pi \in \mathcal{A}_o(1)} \frac{\mathrm{omoex}(\pi)+1}{2} = \frac{3+1}{2} = 2$
     (matching $[q^1]\,\overline{P}_o(q)(1 + q \sum_{n=1}^{\infty}(-1)^n (q^2;q^2)_n q^n H_n(q^2)) = 2$).
- **Lean counterexamples & amended theorems** (`Papers/arxiv_2409_06121/OverpartitionMexIdentities.lean`):
  - Counterexamples at $n = 1$ and in $R\llbracket X \rrbracket$:
    - `Papers.arxiv_2409_06121.sigmaOmex_one_ne_sigmaRestrictedOmex_one` ($4 \ne 2$),
    - `Papers.arxiv_2409_06121.sigmaOmexSeries_ne_sigmaRestrictedOmexSeries`,
    - `Papers.arxiv_2409_06121.sigmaOmexSeries_ne_thm2_5_rhs` and
      `Papers.arxiv_2409_06121.sigmaOmexSeries_ne_thm2_5_split_rhs` (direct refutations of the
      literal unrestricted Theorem 2.5 identity),
    - `Papers.arxiv_2409_06121.sigmaOmoex_one_ne_sigmaRestrictedHalfOmoex_one` ($6 \ne 2$),
    - `Papers.arxiv_2409_06121.sigmaOmoexSeries_ne_sigmaRestrictedHalfOmoexSeries`,
    - `Papers.arxiv_2409_06121.sigmaOmoexSeries_ne_thm2_6_rhs` (direct refutation of the literal
      unrestricted Theorem 2.6 identity) and
      `Papers.arxiv_2409_06121.sigmaRestrictedOmoexSeries_ne_thm2_6_rhs` ($3 \ne 2$, showing the
      half-shift is also required).
  - Sharp repaired generating function theorems on the restricted domains:
    - `Papers.arxiv_2409_06121.sigmaRestrictedOmexSeries_eq` and
      `Papers.arxiv_2409_06121.sigmaRestrictedOmexSeries_eq_split` (Theorem 2.5),
    - `Papers.arxiv_2409_06121.sigmaRestrictedHalfOmoexSeries_eq` (Theorem 2.6).

---

### 3. Formal Power Series Setting and Invertibility of $2$ in Theorem 2.5

- **Source locations**: `arXiv:2409.06121v2`, Section 1 (`main.tex`, lines 88–90) and Section 2,
  Theorems 2.1–2.6 (`main.tex`, lines 200–272).
- **Note**: The paper states its $q$-series identities analytically for $|q| < 1$. The Lean
  formalization works algebraically in the formal power series ring $R\llbracket X \rrbracket$
  equipped with `PowerSeries.WithPiTopology` over an arbitrary topological `T2Space` commutative
  ring $R$, matching coefficient-by-coefficient equality with the analytic identities on $|q| < 1$.
  In Theorem 2.5 (`main.tex`, line 257), the $n = 0$ summand of
  $\sum_{n=0}^{\infty} \frac{q^n}{(q)_n(1+q^n)} G_n(q)$ has constant denominator
  $(q)_0 (1 + q^0) = 2$, which is invertible in $R\llbracket X \rrbracket$ precisely when $2$ is a
  unit in $R$. Accordingly, `Papers.arxiv_2409_06121.sigmaRestrictedOmexSeries_eq` carries
  `[Invertible (2 : R)]` to express the verbatim sum from $n = 0$, while
  `Papers.arxiv_2409_06121.sigmaRestrictedOmexSeries_eq_split` establishes the equivalent
  characteristic-free identity over any commutative ring $R$ (including $\mathbb{Z}$) by
  simplifying the $n = 0$ term $2 \cdot \frac{1}{2} G_0(q) = G_0(q)$ out of the sum.

## Source & Attribution

- **Title**: *On new minimal excludants of overpartitions related to some $q$-series of Ramanujan*
- **Author(s)**: Aritram Dhar, Avi Mukhopadhyay, Rishabh Sarma
- **Copyright**: Copyright © 2024 Aritram Dhar, Avi Mukhopadhyay, Rishabh Sarma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06121 (`arXiv:2409.06121v2`, updated 2024-12-20); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory contains a complete Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of all definitions, combinatorial prefix recurrences, fiber
bijections, $q$-series transformations, and main generating function theorems in Sections 1–3 of
`arXiv:2409.06121v2`, stated over canonical integer partition, overpartition,
$q$-Pochhammer, $q$-binomial, and formal power series carriers (`Nat.Partition`,
`Nat.Partition.IsOverpartition`, `Nat.Partition.IsOddOverpartition`,
`Nat.Partition.overpartitionSeries`, `Nat.Partition.oddOverpartitionSeries`,
`PowerSeries.pentagonalSeries`, `QAnalogue.qPochhammer`, `QAnalogue.qBinom`, and `R⟦X⟧`).

All declarations reside in `namespace Papers.arxiv_2409_06121`. Compiled source discrepancies
(the repeated overline in Example 1.4 ($\pi_3$) of Section 1.1 and the restricted vs.
unrestricted domains/weights in Theorems 2.5 and 2.6) and the formal power series setting
(`[Invertible (2 : R)]` in Theorem 2.5) are documented with formal Lean counterexamples and
amended theorem statements in `## Formalization Notes`.

---

## Module & Section Correspondence

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`OverpartitionMex.lean`](Papers/arxiv_2409_06121/OverpartitionMex.lean) | Section 1 (Definitions 1.1, 1.3, 1.5, 1.7; Section 1.2) | `omex`, `omoex`, `overpartitionPartLt`, `tildeOmex`, `tildeOmoex`, `IsRestrictedOmex`, `restrictedOmexCount`, `IsRestrictedOmoex`, `restrictedOmoexCount`, `IsRestrictedTildeOmex`, `restrictedTildeOmexCount`, `IsRestrictedTildeOmoex`, `restrictedTildeOmoexCount`, `sigmaOmex`, `sigmaOmoex`, `sigmaRestrictedOmex`, `sigmaRestrictedOmoex`, `sigmaRestrictedHalfOmoex`, `omex_pi1`–`tildeOmoex_pi8` |
| [`MexPrefixes.lean`](Papers/arxiv_2409_06121/MexPrefixes.lean) | Section 3 (overline-free prefix counts $P_k(n)$ and $Q_k(n)$) | `noOverlinePrefixCount`, `noOverlinePrefixCount_eq_add`, `card_filter_noOverlinePrefix_notMem`, `noOddOverlinePrefixCount`, `noOddOverlinePrefixCount_eq_add`, `card_filter_noOddOverlinePrefix_notMem` |
| [`MexFibers.lean`](Papers/arxiv_2409_06121/MexFibers.lean) | Section 3 (fiber decompositions & bijections) | `restrictedOmexFiberCount_add_eq`, `restrictedOmoexFiberCount_add_eq`, `restrictedTildeOmexFiberCount_eq`, `restrictedTildeOmoexFiberCount_eq`, `restrictedOmexCount_three`, `restrictedOmoexCount_three`, `restrictedTildeOmexCount_three`, `restrictedTildeOmoexCount_three` |
| [`GeneratingSeries.lean`](Papers/arxiv_2409_06121/GeneratingSeries.lean) | Sections 1 & 3 (generating functions in `R⟦X⟧`) | `restrictedOmexSeries`, `restrictedOmoexSeries`, `restrictedTildeOmexSeries`, `restrictedTildeOmoexSeries`, `sigmaRestrictedOmexSeries`, `sigmaRestrictedHalfOmoexSeries`, `restrictedOmexSeries_eq_tsum`, `restrictedOmoexSeries_eq_tsum`, `restrictedTildeOmexSeries_eq_tsum`, `restrictedTildeOmoexSeries_eq_tsum`, `sigmaRestrictedOmexSeries_eq_tsum`, `sigmaRestrictedHalfOmoexSeries_eq_tsum` |
| [`QSeriesIdentities.lean`](Papers/arxiv_2409_06121/QSeriesIdentities.lean) | Sections 2 & 3 (`R(q)`, `F(q)`, `f_0(q)`, `F_1(q)`, Remark 5, Equations (3.1), (3.6), and (3.7)) | `ramanujanR1`, `ramanujanR2`, `ramanujanR3`, `companionF`, `mockThetaF0`, `mockThetaCapF1`, `qSeriesTailG`, `qHarmonicH`, `qHarmonicH_eq_sum_qBinom`, `hasSum_qBinom_series`, `hasSum_qPochhammer_sub_tprod`, `ramanujanR1_eq_ramanujanR2`, `ramanujanR1_eq_ramanujanR3` |
| [`DualSeriesHelpers.lean`](Papers/arxiv_2409_06121/DualSeriesHelpers.lean) | Sections 3.4–3.5 (algebraic $\partial/\partial z\vert_{z=1}$ over `(DualNumber R)⟦X⟧`) | `inlSeries`, `sndSeries`, `sndSeries_one_add_C_eps_pow_mul`, `one_add_C_eps_qPochhammer`, `sndSeries_tprod_one_add_C_eps_mul` |
| [`DualSeriesIdentities.lean`](Papers/arxiv_2409_06121/DualSeriesIdentities.lean) | Section 3.4 (`B(q)` in Theorem 2.5) & Section 3.5 ($q$-difference) | `hasSum_oddSq_qBinom_eq`, `sum_nat_mul_qPochhammer_neg_mul_pow_tri` |
| [`OddDualSeriesIdentities.lean`](Papers/arxiv_2409_06121/OddDualSeriesIdentities.lean) | Section 3.5 (`C(q)` and `D(q)` in Theorem 2.6) | `sum_nat_mul_qPochhammer_neg_odd_sq`, `sum_nat_mul_qPochhammer_neg_odd_sq_succ` |
| [`OverpartitionMexIdentities.lean`](Papers/arxiv_2409_06121/OverpartitionMexIdentities.lean) | Section 2, Theorems 2.1–2.6 & formalization notes witnesses | `sum_nat_mul_qPochhammer_neg_mul_pow_tri_pred`, `restrictedOmexSeries_eq`, `restrictedOmexSeries_eq_ramanujanR2`, `restrictedOmexSeries_eq_ramanujanR3`, `restrictedOmoexSeries_eq`, `restrictedOmoexSeries_eq_rescale`, `restrictedTildeOmexSeries_eq`, `restrictedTildeOmoexSeries_eq`, `restrictedTildeOmoexSeries_eq_rescale`, `sigmaRestrictedOmexSeries_eq`, `sigmaRestrictedOmexSeries_eq_split`, `sigmaRestrictedHalfOmoexSeries_eq`, `sigmaOmexSeries_ne_sigmaRestrictedOmexSeries`, `sigmaOmexSeries_ne_thm2_5_rhs`, `sigmaOmexSeries_ne_thm2_5_split_rhs`, `sigmaOmoexSeries_ne_sigmaRestrictedHalfOmoexSeries`, `sigmaOmoexSeries_ne_thm2_6_rhs`, `sigmaRestrictedOmoexSeries_ne_thm2_6_rhs`, `example_pi3_single_overline_seven` |
