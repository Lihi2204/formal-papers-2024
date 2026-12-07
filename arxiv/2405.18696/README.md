# Letter Frequency vs Factor Frequency in Pure Morphic Words

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Title**: *Letter frequency vs factor frequency in pure morphic words*
- **Author**: Shuo Li
- **Publication**: *Advances in Applied Mathematics* (2025), DOI [`10.1016/j.aam.2024.102834`](https://doi.org/10.1016/j.aam.2024.102834)
- **Source**: `arXiv:2405.18696v1` (`factorfrequency.tex`)

## Formalization Notes

Compiled source checked: `factorfrequency.tex` (`arXiv:2405.18696`, Shuo Li, *Letter frequency vs factor frequency in pure morphic words*).

### 1. Missing Positive Unbounded-Frequency Hypothesis in Section 3 Corollary

- **Source location**: Section 3, Corollary (`factorfrequency.tex`, lines 238–241, proof lines 243–252).
- **Note**: The Corollary states that for any pure morphic word $w$ over a finite alphabet $A$ whose letters have frequencies, and morphism $\phi$ with $\phi(w) = w$, every $v \in A^*$ satisfies
  $$\lim_{m \to \infty} \frac{|w[1, m]|_v}{m} = \lim_{M \to \infty} C_{v, M}, \qquad C_{v, M} := \frac{\sum_{a \in A_U} |\phi^M(a)|_v \alpha_a}{\sum_{a \in A_U} |\phi^M(a)| \alpha_a}.$$
  However, when $\alpha = \sum_{a \in A_B} \alpha_a = 1$, every unbounded letter $a \in A_U$ has frequency $\alpha_a = 0$, so the denominator $\sum_{a \in A_U} |\phi^M(a)| \alpha_a$ vanishes identically for every $M \in \mathbb{N}$ and $C_{v, M}$ is undefined (and evaluates to $0$ under totalized division).
- **Counterexample (`Papers.arxiv_2405_18696.errata_corollary_zero_unbounded_freq` in `Papers/arxiv_2405_18696/MainTheorem.lean`)**: Take $A = \{\mathrm{false}, \mathrm{true}\}$ (`Bool`), $\phi(\mathrm{false}) = [\mathrm{false}, \mathrm{true}]$, $\phi(\mathrm{true}) = [\mathrm{true}]$ (`Papers.arxiv_2405_18696.zeroOneOmegaHom`), and $w = 0 1^\omega$ (`Papers.arxiv_2405_18696.zeroOneOmegaWord`). This satisfies all hypotheses of the paper (`InfiniteWord.IsPureMorphicWith zeroOneOmegaWord zeroOneOmegaHom`, non-erasing $\phi$, letter frequencies $\alpha_{\mathrm{false}} = 0$ and $\alpha_{\mathrm{true}} = 1$, and $A_U(\phi) = \{\mathrm{false}\}$). For $v = [\mathrm{true}]$, the empirical frequency converges to `InfiniteWord.asymptoticFreq zeroOneOmegaWord [true] = 1`, whereas `Papers.arxiv_2405_18696.unboundedLetterFreqSum zeroOneOmegaHom zeroOneOmegaWord = 0` forces `Papers.arxiv_2405_18696.approxFactorFreq zeroOneOmegaHom zeroOneOmegaWord [true] M = 0` for every $M \in \mathbb{N}$, yielding `limUnder ... ≠ limUnder ...` ($1 \ne 0$).
- **Amended formalization**: `Papers.arxiv_2405_18696.pureMorphicWith_tendsto_approxFactorFreq`, `Papers.arxiv_2405_18696.pureMorphic_lim_wordFrequency_eq_lim_approxFactorFreq` (`MainTheorem.lean`), and `Papers.arxiv_2405_18696.tendsto_approxFactorFreq_of_unboundedFreq_pos` (`PreimageEstimates.lean`) include the sharp assumption `0 < unboundedLetterFreqSum φ w` (equivalently $\alpha < 1$).

### 2. Boundary Cases in the Section 3 Proof of Theorem 1

- **Source location**: Section 3, proof of Theorem `\label{main}` (`factorfrequency.tex`, lines 177–236).
- **Clarification**: Theorem 1 (`\label{main}`, lines 150–153) itself holds unconditionally without extra assumptions (`Papers.arxiv_2405_18696.pureMorphic_hasFactorFrequency`), but three steps in the Section 3 proof require separate handling at boundary values:
  1. **$\alpha = 1$ regime (lines 179, 213–215, 226–228)**: Equations (16) and (20) (labeled `\label{eq13}` and `\label{eq17}`) and the choice of $M$ divide by $(1 - \alpha)\Delta$, which vanishes when $\alpha = 1$ (for example on $0 1^\omega$, witnessed by `Papers.arxiv_2405_18696.zeroOneOmegaWord_all_factors_have_frequency`). The formalization closes the $\alpha = 1$ regime separately via `Papers.arxiv_2405_18696.exists_factorFrequency_of_unboundedFreq_zero` (`BoundedDominantCase.lean`).
  2. **$\alpha = 0$ regime (lines 179, 224–228)**: Equations (19)–(20) (labeled `\label{eq16}`–`\label{eq17}`) divide by $\alpha$ (which vanishes when $A_B = \emptyset$ or $\alpha = 0$, for example on the Fibonacci word `List.fibonacciWord`, witnessed by `Papers.arxiv_2405_18696.fibonacciWord_boundedFreqSum_zero`). The lower bound still holds in this case because $\varepsilon_1 = 0$, and `Papers.arxiv_2405_18696.eventually_abs_wordFrequency_sub_approxFactorFreq_lt` (`PreimageEstimates.lean`) separates $\alpha = 0$ from $\alpha > 0$.
  3. **Strict inequality $S_1(m) / S_2(m) < 1$ (line 233)**: Strict inequality $S_1(m) / S_2(m) < 1$ holds for $|v| \ge 2$ (`Papers.arxiv_2405_18696.approxFactorFreq_lt_one`), whereas for $|v| \le 1$ (e.g. $v = [1]$ when $w$ uses only letter $1$ on $A_U$, or $v = \varepsilon$) equality $S_1(m) / S_2(m) = 1$ can occur; the non-strict bound $S_1(m) / S_2(m) \le 1$ suffices for the estimate at line 233.

## Source & Attribution

- **Title**: *Letter frequency vs factor frequency in pure morphic words*
- **Author(s)**: Shuo Li
- **Copyright**: Copyright © 2025 Shuo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18696 (`arXiv:2405.18696`); DOI: https://doi.org/10.1016/j.aam.2024.102834; Advances in Applied Mathematics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are checked in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Main Theorem**: `Papers.arxiv_2405_18696.pureMorphic_hasFactorFrequency` and `Papers.arxiv_2405_18696.pureMorphicWith_hasFactorFrequency` prove unconditionally that if every letter in a pure morphic word $w$ over a finite alphabet has an ordinary factor frequency, then every finite word $v$ has an ordinary factor frequency in $w$.
  - The regime $\alpha < 1$ (`0 < unboundedLetterFreqSum φ w`, covering both $\alpha = 0$ and $0 < \alpha < 1$) follows the paper's preimage-block decomposition and $\Delta / 3$ sandwich argument (`Papers.arxiv_2405_18696.PreimageEstimates`).
  - The boundary regime $\alpha = 1$ (`unboundedLetterFreqSum φ w = 0`, where every unbounded letter has frequency $0$) is omitted from the paper's division-by-$(1-\alpha)$ proof and is closed unconditionally via subexponential growth, strongly connected component non-branching, eventual-polynomial rank induction, and periodic block grouping (`Papers.arxiv_2405_18696.BoundedDominantCase`).
- **Repaired Section 3 Corollary (`\label{eq23}`–`\label{lim}`)**: formalized with the sharp positivity hypothesis `0 < unboundedLetterFreqSum φ w` ($\alpha < 1$) in `Papers.arxiv_2405_18696.pureMorphicWith_tendsto_approxFactorFreq`, `Papers.arxiv_2405_18696.pureMorphic_lim_wordFrequency_eq_lim_approxFactorFreq`, and `Papers.arxiv_2405_18696.tendsto_approxFactorFreq_of_unboundedFreq_pos`; a counterexample when $\alpha = 1$ ($0 1^\omega$) is proved in `Papers.arxiv_2405_18696.errata_corollary_zero_unbounded_freq` and detailed in `## Formalization Notes`.
- **Sections 1–2 definitions**: ordinary factor and letter frequencies, free monoid morphisms (`IsNonErasing`, `IsUniformOf`, `IsUniform`, `IsCoding`, `IsPrimitive`), bounded and unbounded letters (`IsBoundedLetter`, `IsUnboundedLetter`), infinite-word substitutions, prolongable fixed points, non-erasing pure morphic, non-erasing morphic, automatic (`TauCeti.IsAutomatic`, bridged via `InfiniteWord.isAutomatic_iff_exists_isUniformOf_isPureMorphicWith`), and primitive morphic words, and the fixed-point equation $\varphi(w) = w$.
- **Section 4 (`Conclusion`, Question)**: poses an open research problem on whether factor frequencies in pure morphic words can be computed directly via the incidence matrix rather than a theorem.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `PaperLib.Combinatorics.Words.NonErasingMorphism` | Non-erasing free monoid morphisms, bounded/unbounded letter partition, infinite substitution action, prolongable fixed points, non-erasing pure morphic / morphic / primitive morphic words, and automaticity bridge |
| `PaperLib.Combinatorics.Words.FactorFrequency` | Ordinary window and logarithmic factor frequencies, equivalence with canonical `InfiniteWord.HasWordFrequency`, and block-preimage decompositions |
| `Papers/arxiv_2405_18696/LetterFrequencySums.lean` | Bounded/unbounded letter frequency sums and approximating factor frequencies $C_{v, M}$ (`approxFactorFreq`) |
| `Papers/arxiv_2405_18696/PreimageEstimates.lean` | Preimage sandwich bounds ($\Delta / 3$ estimates), factor frequency existence for $\alpha < 1$ (`0 < unboundedLetterFreqSum φ w`), and convergence of `approxFactorFreq` |
| `Papers/arxiv_2405_18696/EventualPolynomials.lean` | Factor frequencies for eventually periodic words and an eventual discrete-difference polynomial calculus |
| `Papers/arxiv_2405_18696/SubexponentialSCC.lean` | Reachability rank, subexponential growth constraints, and non-branching strongly connected component iterate decompositions |
| `Papers/arxiv_2405_18696/RankInduction.lean` | Polynomial stability closure (`IsPolyStable`) and reachability-rank induction (`isPolyStable_iterate_of_reach`) |
| `Papers/arxiv_2405_18696/BoundedDominantCase.lean` | Periodic block grouping and factor frequency existence in the bounded-dominant $\alpha = 1$ regime (`exists_factorFrequency_of_unboundedFreq_zero`) |
| `Papers/arxiv_2405_18696/MainTheorem.lean` | Unconditional main theorem (`pureMorphic_hasFactorFrequency`), amended corollary, $\alpha = 1$ corollary counterexample (`errata_corollary_zero_unbounded_freq`), and non-vacuity witnesses across $\alpha = 0$, $\alpha = 1/2$, and $\alpha = 1$ |
| `Papers/arxiv_2405_18696.lean` | Public module root exporting all paper modules and reusable `PaperLib` prerequisites |

## Section-to-Declaration Correspondence

| Paper Location (`factorfrequency.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, ordinary factor & letter frequency | `InfiniteWord.windowOccCount`, `InfiniteWord.windowFrequency`, `InfiniteWord.HasFactorFrequency`, `InfiniteWord.HasWordFrequency`, `InfiniteWord.hasFactorFrequency_iff_hasWordFrequency` |
| Section 1, Theorem 1 | `Papers.arxiv_2405_18696.pureMorphic_hasFactorFrequency`, `Papers.arxiv_2405_18696.pureMorphicWith_hasFactorFrequency` |
| Section 2, morphisms & bounded/unbounded letters | `FreeMonoid.IsNonErasing`, `FreeMonoid.IsUniformOf`, `FreeMonoid.IsUniform`, `FreeMonoid.IsCoding`, `FreeMonoid.IsPrimitive`, `FreeMonoid.IsBoundedLetter`, `FreeMonoid.IsUnboundedLetter` |
| Section 2, morphic & automatic words, $\phi(w) = w$ | `InfiniteWord.IsNonErasingPureMorphic`, `InfiniteWord.IsPureMorphicWith`, `InfiniteWord.IsNonErasingMorphic`, `TauCeti.IsAutomatic`, `InfiniteWord.isAutomatic_iff_exists_isUniformOf_isPureMorphicWith`, `InfiniteWord.IsPrimitiveMorphic`, `InfiniteWord.IsPureMorphicWith.subst_eq_self` |
| Section 3, partition & $C_{v, M}$ bounds (`\label{eq1}`–`\label{equp}`) | `Papers.arxiv_2405_18696.boundedLetterFreqSum`, `Papers.arxiv_2405_18696.unboundedLetterFreqSum`, `Papers.arxiv_2405_18696.approxFactorFreq`, `Papers.arxiv_2405_18696.eventually_abs_wordFrequency_sub_approxFactorFreq_lt` |
| Section 3, $\alpha < 1$ vs $\alpha = 1$ regimes | `Papers.arxiv_2405_18696.exists_factorFrequency_of_unboundedFreq_pos`, `Papers.arxiv_2405_18696.exists_factorFrequency_of_unboundedFreq_zero` |
| Section 3, Corollary (`\label{eq23}`–`\label{lim}`, repaired) | `Papers.arxiv_2405_18696.pureMorphicWith_tendsto_approxFactorFreq`, `Papers.arxiv_2405_18696.pureMorphic_lim_wordFrequency_eq_lim_approxFactorFreq`, `Papers.arxiv_2405_18696.tendsto_approxFactorFreq_of_unboundedFreq_pos` |
| Regime & counterexample witnesses | `Papers.arxiv_2405_18696.fibonacciWord_corollary_applies` ($\alpha = 0$), `Papers.arxiv_2405_18696.altMixedWord_corollary_applies` ($\alpha = 1/2$), `Papers.arxiv_2405_18696.errata_corollary_zero_unbounded_freq` ($\alpha = 1$) |
