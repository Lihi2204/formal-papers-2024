# On the Orthogonality of Generalized Pattern Sequences (`arXiv:2406.16411v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shuo Li, *On the Orthogonality of Generalized Pattern
Sequences* (`arXiv:2406.16411v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

All references below are to the compiled LaTeX source
`blockcounting.tex` of Shuo Li,
*On the Orthogonality of Generalized Pattern Sequences* (`arXiv:2406.16411v1`,
EPTCS 403, 2024, pp. 139–144, doi:10.4204/EPTCS.403.29).

### 1. Exponent in Theorem 5, Condition (2) (`\label{thm:sum}`, line 210)

#### Note

In `blockcounting.tex` (`arXiv:2406.16411v1`, Section 3, Theorem 5, lines
206–212), the paper states that $(a_{b,m,S}(n))_{n \in \mathbb{N}}$ satisfies the zero-mean
property $(\star)$ if and only if at least one of the following holds:

1. $b$ is not an eigenvalue of $M_{b,m,S}$;
2. $M_{b,m,S}^{b-1} A_{b,m,S}(0) = \mathbf{0}$.

When $b$ is an eigenvalue of $M_{b,m,S}$, spectral rigidity forces every phase weight
$V_s[y] = 1$ (so $M_{b,m,S}$ is the unweighted $b^l \times b^l$ de Bruijn matrix) and forces
$(a_{b,m,S}(n))_{n \in \mathbb{N}}$ to be periodic of period $b^{l-1}$, where
$l = \max\{\lvert w \rvert \mid n_{S,w} \neq 0\}$. Consequently, $(\star)$ holds in this case if
and only if $\sum_{n=0}^{b^{l-1}-1} a_{b,m,S}(n) = 0$, which is equivalent to
$M_{b,m,S}^{l-1} A_{b,m,S}(0) = \mathbf{0}$ (and equivalently $M_{b,m,S}^{k} A_{b,m,S}(0) = \mathbf{0}$
for any $k \ge l - 1$, in particular $k = l$).

When $l \le b$, the stated exponent $b - 1$ satisfies $b - 1 \ge l - 1$ and the criterion holds as
written (proved in `GeneralizedPatternSequence.hasZeroMeanProperty_iff_pow_pred_base_of_le`).
However, when $l > b$, the exponent $b - 1$ is strictly smaller than $l - 1$, and
$M_{b,m,S}^{b-1} A_{b,m,S}(0) = \mathbf{0}$ fails to capture all sequences satisfying $(\star)$.
This appears to be a typographical confusion between the base $b$ and the maximal word length $l$.

#### Lean Counterexample

Take $b = 2$, $m = 2$, and the proper finite weighted subset $S \subseteq \{0, 1\}^*$ (`errataSet`
in `Papers/arxiv_2406_16411/MatrixCriterion.lean`) assigning weight $1$ to each of the six proper
words $10, 11, 100, 101, 110, 111$ and weight $0$ to all other words (so $l = 3 > 2 = b$). This
instance satisfies every standing and local hypothesis of Theorem 5 ($b = 2 > 1$, $m = 2 > 1$,
proper finite support in $[\![2]\!]^* \setminus [\![1]\!]^*$ with $\{0, 1\}$-weights, nonempty
support):

- The sequence $(a_{2,2,S}(n))_{n \in \mathbb{N}}$ is the period-$4$ sequence
  $(1, 1, -1, -1, 1, 1, -1, -1, \ldots)$, which satisfies $(\star)$.
- Every phase vector $V_s$ is identically $1$, so $2$ is an eigenvalue of $M_{2,2,S}$ (condition
  (1) does not hold).
- For the stated exponent $b - 1 = 1$, the first coordinate of $M_{2,2,S}^{1} A_{2,2,S}(0)$ is
  $a_{2,2,S}(0) + a_{2,2,S}(1) = 1 + 1 = 2 \neq 0$, so $M_{2,2,S}^{b-1} A_{2,2,S}(0) \neq \mathbf{0}$
  (condition (2) as printed does not hold).
- With the amended exponent $l - 1 = 2$, $M_{2,2,S}^{2} A_{2,2,S}(0) = \mathbf{0}$.

This counterexample is formalized in `Papers/arxiv_2406_16411/MatrixCriterion.lean` as
`GeneralizedPatternSequence.not_iff_pow_base_pred_errataSet`.

#### Amended Statement

Replacing the exponent $b - 1$ in condition (2) with $l - 1$ (or equivalently $l$, or any
$k \ge l - 1$) yields the exact necessary and sufficient characterization for all integers $b > 1$,
$m > 1$, and nonempty valid finite weighted subsets $S$:

- `GeneralizedPatternSequence.hasZeroMeanProperty_iff` (exponent $l - 1$),
- `GeneralizedPatternSequence.hasZeroMeanProperty_iff_pow_maxWordLen` (exponent $l$),
- `GeneralizedPatternSequence.hasZeroMeanProperty_iff_pow_of_le` (any $k \ge l - 1$),
- `GeneralizedPatternSequence.hasZeroMeanProperty_iff_pow_pred_base_of_le` (exponent $b - 1$ when
  $l \le b$).

### 2. Computational and Typographical Notes on Example 6 (lines 215–284)

In Example 6 (`blockcounting.tex`, `arXiv:2406.16411v1`, lines 215–284), for $b = m = 3$ and $S$
with $n_{S,w} = 1$ for $w \in \{1, 10, 12\}$ and $n_{S,w} = 2$ for $w \in \{11, 22\}$:

- The conclusion claimed in the example — that $3$ is not an eigenvalue of $M_{3,3,S}$ and
  consequently $\lim_{N \to \infty} \frac{1}{N} \sum_{n=0}^N a_{3,3,S}(n) = 0$ — holds and is proved
  as `GeneralizedPatternSequence.not_hasEigenvalue_three_example1SetS` and
  `GeneralizedPatternSequence.hasZeroMeanProperty_example1SetS` in
  `Papers/arxiv_2406_16411/MatrixCriterion.lean`.
- In the intermediate calculation lines 257–279, several typographical/arithmetic slips occur in the
  printed formulas:
  - Line 216 prints $w \in \{0, 1\}^*$ instead of $\{0, 1, 2\}^*$, and lines 223–278 print $q$ in
    place of $m = 3$ in the denominators of the exponentials.
  - Line 259 prints $e^{2\pi i / q}$ on the middle third $\frac{1}{3}\lvert v \rvert < j \le
    \frac{2}{3}\lvert v \rvert$ for $\phi_{3,3,S_1}(v)[j]$; since both $w = 1$ (weight $1$) and
    $w = 11$ (weight $2$) act on the middle third, the combined weight is $1 + 2 = 3 \equiv 0
    \pmod{3}$, so the true factor there is $e^{6\pi i / 3} = 1$.
  - Line 268 prints $u_0 = (1, 1, 1, e^{4\pi i/3}, 1, e^{4\pi i/3}, 1, 1, e^{4\pi i/3})$; since
    $w = 1$ has weight $1$, the values at $n = 1, 4, 7$ (base-$3$ digits $1, 11, 21$) have
    exponents $e_{3,S}(1) = 1$, $e_{3,S}(4) = 4 \equiv 1 \pmod{3}$, and $e_{3,S}(7) = 1$, so
    $a_{3,3,S}(n) = e^{2\pi i/3}$ at $n \in \{1, 4, 7\}$ rather than $1$.
  - Rows 7–8 of the printed matrix $M_{3,3,S}$ (lines 276–277) show $e^{2\pi i/q}$ instead of $1$
    (from $\phi_{3,3,S_2}$ on the first two thirds of the vector, where line 265 itself gives
    multiplier $1$), and row 5 (line 274) carries over the middle-third slip from line 259.

Other minor letter-renaming typos in the source (`\exp[\![b]\!]` on line 142 for the $m$-th roots of
unity / unit circle, `n_{S,n}` on line 153 for `n_{S,w}`, `k-1` and `p-1` on lines 174 and 177 for
`b-1`, `p^l` and `p^t` on lines 188–199 for `b^l` and `b^t`, and `e_{3,3,w}` on lines 309–310 for
`e_{3,w}`) are notationally transparent and do not affect the formal statements.

## Source & Attribution

- **Title**: On the Orthogonality of Generalized Pattern Sequences
- **Author**: Shuo Li (Department of Mathematics & Statistics, The University of Winnipeg)
- **Copyright**: Copyright © 2024 Shuo Li (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2406.16411](https://arxiv.org/abs/2406.16411)
  (`arXiv:2406.16411v1`; published in EPTCS 403, 2024, pp. 139–144,
  doi:[10.4204/EPTCS.403.29](https://doi.org/10.4204/EPTCS.403.29); local LaTeX source in
  `blockcounting.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 as-is and without
  warranties of any kind (see Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2406_16411.lean` and
  `Papers/arxiv_2406_16411/` together with this `README.md` are an AI-generated
  formalization adapted from the source preprint above, translating its mathematical definitions,
  theorems, and examples into Lean 4 and supplying complete machine-checked proofs (including a
  repaired exponent in Theorem 5(2) documented in `## Formalization Notes`). No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Mathematical Scope & Module Structure

Every definition, proposition, theorem, and worked example in the compiled source
(`blockcounting.tex`, Sections 1–3) is formalized in `namespace GeneralizedPatternSequence` and
re-exported by [`Papers/arxiv_2406_16411.lean`](Papers/arxiv_2406_16411/)
(`'Papers.arxiv_2406_16411'`). Finite real-weighted subsets of $[\![b]\!]^*$ are modeled directly
on Mathlib's finitely supported functions `List (Fin b) →₀ ℝ`, and the associated transition matrix
$M_{b,m,S}$ is constructed directly as a complex matrix in
`Matrix (Fin (b ^ maxWordLen S)) (Fin (b ^ maxWordLen S)) ℂ`.

| Module | Source section (`blockcounting.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2406_16411/Defs.lean) | Section 1 (lines 118–130), Section 2 (lines 132–168, Propositions 1–2) | `wordVal`, `IsNonAllZeroWord`, `IsProperWord`, `blockCount`, `IsValidWeightedSet`, `IsProperWeightedSet`, `maxWordLen`, `digitalSeq`, `wordPatternSeq`, `patternSeq`, `AreOrthogonalRealSeq`, `AreOrthogonalSeq`, `HasZeroMeanProperty`, `alpha1`, `alpha2`, `wordWindowFun`, `windowPhase`, `windowFun`, `patternSeq_add`, `areOrthogonalSeq_patternSeq_iff_hasZeroMeanProperty`, `areOrthogonalRealSeq_patternSeq_re_iff`, `properize`, `digitalSeq_properize`, `patternSeq_properize`, `exists_isProperWeightedSet_patternSeq_eq` |
| [`DeBruijnSpectral.lean`](Papers/arxiv_2406_16411/DeBruijnSpectral.lean) | Spectral and Cesàro machinery for Section 3 (lines 182–212) | `deBruijnPhaseMatrix`, `unweightedDeBruijnMatrix`, `unweightedDeBruijnMatrix_pow_mulVec_apply`, `hasEigenvalue_deBruijnPhaseMatrix_iff_forall_eq_one`, `exists_subcritical_bound_of_not_hasEigenvalue`, `tendsto_cesaro_zero_of_adic_block_bound`, `tendsto_cesaro_periodic`, `tendsto_cesaro_periodic_iff` |
| [`Substitution.lean`](Papers/arxiv_2406_16411/Substitution.lean) | Section 2, Theorem 3 (`\label{thm:subst}`, lines 172–180) and Section 3, Example 8 (lines 308–325) | `firstDigitPart`, `patternSeq_mul_pow_add`, `windowPhase_pow_add`, `substWord`, `getElem_substWord`, `tendsto_substWord`, `exists_proper_window_substitution`, `norm_sum_Ico_patternSeq_eq_mod`, `blockCount_three_002`, `wordPatternSeq_three_002`, `example3SetP`, `example3SetQ`, `tendsto_substWord_three_002` |
| [`MatrixCriterion.lean`](Papers/arxiv_2406_16411/MatrixCriterion.lean) | Section 3, Theorems 4–5 (`\label{thm:matr}`, lines 185–212), Examples 6–7 (lines 215–306), and formalization note counterexample | `associatedPhaseWord`, `patternPhaseVec`, `patternMatrix`, `patternBlockVec`, `patternBlockVec_succ`, `patternBlockVec_eq_pow_mulVec`, `hasEigenvalue_patternMatrix_iff`, `patternSeq_periodic_of_hasEigenvalue`, `hasZeroMeanProperty_iff`, `hasZeroMeanProperty_iff_pow_maxWordLen`, `hasZeroMeanProperty_iff_pow_pred_base_of_le`, `errataSet`, `not_iff_pow_base_pred_errataSet`, `example1SetS`, `not_hasEigenvalue_three_example1SetS`, `hasZeroMeanProperty_example1SetS`, `example2SetU`, `patternMatrix_example2SetU`, `patternSeq_example2SetU`, `hasZeroMeanProperty_example2SetU`, `not_hasZeroMeanProperty_two_two_double_one` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2406_16411'
```
