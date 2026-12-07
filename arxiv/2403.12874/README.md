# Formalization of `arXiv:2403.12874`: *Solutions to a Romanoff type problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Yuchen Ding
- **Title**: *Solutions to a Romanoff type problem*
- **Identifier**: [`arXiv:2403.12874`](https://arxiv.org/abs/2403.12874) (published in *Acta Arithmetica*, 2025, DOI `10.4064/aa240319-3-6`; staged source: `main.tex`)
- **Umbrella module**: `Papers.arxiv_2403_12874` ([`Papers/arxiv_2403_12874.lean`](Papers/arxiv_2403_12874/))
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Source & Attribution

- **Title**: *Solutions to a Romanoff type problem*
- **Author(s)**: Yuchen Ding
- **Copyright**: Copyright © 2025 Yuchen Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12874 (`arXiv:2403.12874v1`); DOI: https://doi.org/10.4064/aa240319-3-6; Acta Arithmetica (Rank #212)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, intermediate estimates, and main theorems proved in Sections 1–3 of `main.tex` (`arXiv:2403.12874`; no separate arXiv version metadata file was staged alongside `main.tex`). All statements are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

1. **Counting function, $c$-condition, and Yang–Chen Problems 1 & 2** ([`Defs.lean`](Papers/arxiv_2403_12874/Defs.lean)):
   * $\mathcal{A}(x) = |\mathcal{A} \cap [1, x]|$ (`Papers.arxiv_2403_12874.countingFn`), the $c$-condition $\mathcal{B}(cx) \gg \mathcal{B}(x)$ (`Papers.arxiv_2403_12874.SatisfiesCCondition`), and the Romanoff sumset $\mathcal{S} = \{p + b : p \in \mathcal{P},\, b \in \mathcal{B}\}$ (`Papers.arxiv_2403_12874.sumset`).
   * Formal statements of Yang and Chen's Problem 1 (`Papers.arxiv_2403_12874.YangChenProblem1`) and Problem 2 (`Papers.arxiv_2403_12874.YangChenProblem2`) via `Papers.arxiv_2403_12874.hasPositiveLowerDensity`, together with positive and negative witnesses (`Papers.arxiv_2403_12874.satisfiesCCondition_even`, `Papers.arxiv_2403_12874.exists_not_satisfiesCCondition`).
2. **Shifted prime-pair sieve and Halberstam–Richert bound** ([`PaperLib/NumberTheory/Sieve/ShiftedPrime.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/ShiftedPrime.lean)):
   * Halberstam–Richert bound $\prod_{p \mid h} (1 + 1/p) \ll \log\log(h + 2)$ (`Nat.exists_prod_primeFactors_one_add_inv_le`, `Nat.exists_prod_primeFactors_one_add_inv_le_of_three_le`).
   * Nathanson Theorem 7.3 Selberg $\Lambda^2$ upper bound $\pi_2(x, h) \le 2^{16} (x / (\log x)^2) \prod_{p \mid h} (1 + 1/p)$ keeping odd prime divisors of $h$ inside the sifting modulus (`Nat.shiftedPrimePairCount_le`, `Nat.exists_shiftedPrimePairCount_le_mul_log_log`).
3. **Section 2 — Lower bound and negative resolution of Problem 1** ([`LowerBound.lean`](Papers/arxiv_2403_12874/LowerBound.lean)):
   * Truncated representation function $f_\alpha(n)$ (`Papers.arxiv_2403_12874.truncatedRepCount`), truncated sumset count $\mathcal{S}_\alpha(x)$ (`Papers.arxiv_2403_12874.truncatedSumsetCount`), Cauchy–Schwarz inequality (`Papers.arxiv_2403_12874.sq_sum_truncatedRepCount_le_sum_sq_mul_truncatedSumsetCount`), first-moment lower bound (`Papers.arxiv_2403_12874.exists_sum_truncatedRepCount_ge`), and second-moment upper bound (`Papers.arxiv_2403_12874.exists_sum_truncatedRepCount_sq_le`).
   * **Theorem 1** (`Papers.arxiv_2403_12874.theorem_1`): if $\alpha > 0$ and $\mathcal{B} \subseteq \mathbb{N}$ satisfies the $c$-condition and $\mathcal{B}(x) \gg x^\alpha$, then $\mathcal{S}(x) \gg x / \log\log\log x$.
   * **Negative resolution of Problem 1** (`Papers.arxiv_2403_12874.not_yangChenProblem1`) and intended-domain instantiation (`Papers.arxiv_2403_12874.theorem_1_even_witness`).
4. **Section 3 — Primorial blocks, upper bound, Theorem 2, and $x^{1 - \varepsilon}$ corollary** ([`PrimorialBlocks.lean`](Papers/arxiv_2403_12874/PrimorialBlocks.lean), [`UpperBound.lean`](Papers/arxiv_2403_12874/UpperBound.lean)):
   * 1-indexed primes $p_i$ (`Papers.arxiv_2403_12874.oneIdxPrime`) and primorials $d_t = p_1 \cdots p_t$ (`Papers.arxiv_2403_12874.oneIdxPrimorial`), with Prime Number Theorem / Chebyshev asymptotics $p_t \sim t \log t$ and $\log d_t \sim t \log t$ derived from the Prime Ideal Theorem over $\mathbb{Q}$.
   * Block construction $\mathcal{B}_j = \{n \in \mathbb{N} : d_j \mid n\} \cap [\exp(j^m), \exp((j+1)^m))$ (`Papers.arxiv_2403_12874.romanoffBlock`), $\mathcal{B} = \bigcup_{j \ge 1} \mathcal{B}_j$ (`Papers.arxiv_2403_12874.romanoffSet`), eventual monotonicity $|\mathcal{B}_j| < |\mathcal{B}_{j+1}|$ (`Papers.arxiv_2403_12874.romanoffBlock_card_strictMono`), lower bound on $\mathcal{B}(x)$ (`Papers.arxiv_2403_12874.countingFn_romanoffSet_lower_bound`), and $c$-condition verification $\mathcal{B}(x/2) \ge \mathcal{B}(x)/2$ (`Papers.arxiv_2403_12874.satisfiesCCondition_romanoffSet`).
   * Three-part upper bound $\mathcal{S}(x) \ll x / \log\log\log x$ (`Papers.arxiv_2403_12874.part_I_mertens_bound`, `Papers.arxiv_2403_12874.countingFn_sumset_romanoffSet_upper_bound`), **Theorem 2** (`Papers.arxiv_2403_12874.theorem_2`), and the Section 1 corollary $\mathcal{B}(x) > x^{1 - \varepsilon}$ (`Papers.arxiv_2403_12874.rpow_one_sub_lt_mul_exp_neg`, `Papers.arxiv_2403_12874.theorem_2_rpow_corollary`).

*Scope boundary*: Historical background results cited in Section 1 from Yang and Chen (2014) (Eqs. (1.1)–(1.2)) and Ding (2022) (solving Problem 2 with $k = 2$) are cited context rather than claims proved in this article and are not formalized here.

## Section-to-Module Map

| Source section / labels | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 | [`Defs.lean`](Papers/arxiv_2403_12874/Defs.lean) | `Papers.arxiv_2403_12874.countingFn`, `Papers.arxiv_2403_12874.SatisfiesCCondition`, `Papers.arxiv_2403_12874.sumset`, `Papers.arxiv_2403_12874.YangChenProblem1`, `Papers.arxiv_2403_12874.YangChenProblem2` |
| Section 2 (`\label{eq18-1}`–`\label{equation-18-4}`) | [`LowerBound.lean`](Papers/arxiv_2403_12874/LowerBound.lean) | `Papers.arxiv_2403_12874.truncatedRepCount`, `Papers.arxiv_2403_12874.truncatedSumsetCount`, `Papers.arxiv_2403_12874.theorem_1`, `Papers.arxiv_2403_12874.not_yangChenProblem1` |
| Section 3 (`\label{new19-1}`, `\label{eq0}`–`\label{eq3}`) & Section 1 (`x^{1-\varepsilon}`) | [`PrimorialBlocks.lean`](Papers/arxiv_2403_12874/PrimorialBlocks.lean) | `Papers.arxiv_2403_12874.oneIdxPrime`, `Papers.arxiv_2403_12874.oneIdxPrimorial`, `Papers.arxiv_2403_12874.romanoffBlock`, `Papers.arxiv_2403_12874.romanoffSet`, `Papers.arxiv_2403_12874.romanoffBlock_card_strictMono`, `Papers.arxiv_2403_12874.countingFn_romanoffSet_lower_bound`, `Papers.arxiv_2403_12874.satisfiesCCondition_romanoffSet`, `Papers.arxiv_2403_12874.rpow_one_sub_lt_mul_exp_neg` |
| Section 3 (`\label{eq5}`–`\label{eq8}`) & Section 1 (`x^{1-\varepsilon}`) | [`UpperBound.lean`](Papers/arxiv_2403_12874/UpperBound.lean) | `Papers.arxiv_2403_12874.part_I_mertens_bound`, `Papers.arxiv_2403_12874.countingFn_sumset_romanoffSet_upper_bound`, `Papers.arxiv_2403_12874.theorem_2`, `Papers.arxiv_2403_12874.theorem_2_rpow_corollary` |
| Cited Nathanson Theorem 7.3 & Halberstam–Richert | [`PaperLib/NumberTheory/Sieve/ShiftedPrime.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/ShiftedPrime.lean) | `Nat.shiftedPrimePairCount_le`, `Nat.exists_shiftedPrimePairCount_le_mul_log_log`, `Nat.exists_prod_primeFactors_one_add_inv_le` |

## Build and Verification

```bash
lake build --no-ansi -q PaperLib.NumberTheory.Sieve.ShiftedPrime 'Papers.arxiv_2403_12874'
lake exe runLinter --no-build PaperLib.NumberTheory.Sieve.ShiftedPrime 'Papers.arxiv_2403_12874'
lake exe module-system PaperLib.NumberTheory.Sieve.ShiftedPrime 'Papers.arxiv_2403_12874'
lake exe axioms --module PaperLib.NumberTheory.Sieve.ShiftedPrime
lake exe axioms --module 'Papers.arxiv_2403_12874'
```
