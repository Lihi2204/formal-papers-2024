# $t$-Balanced Codes with the Kendall-$\tau$ Metric (`arXiv:2405.14228v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies observed while formalizing Benjamin Jany and Alberto Ravagnani, *$t$-Balanced Codes with the Kendall-$\tau$ Metric* (`arXiv:2405.14228v1`, submitted `2024-05-23`), relative to the compiled TeX source `main.tex`.

### 1. Gilbert–Varshamov-Like Bound at $M = 1$

- **Source location**: `main.tex`, Section 2, `lines 137–140` (`arXiv:2405.14228v1`).
- **Note**: The bullet states that for positive integers $n, M, d$ satisfying $M \le \frac{n!}{|B_\mathrm{K}(n, d - 1)|}$, there exists a code $\mathcal{C} \subseteq \mathfrak{S}_n$ of cardinality $M$ and minimum distance $d$. Under the paper's standing definition of a code (`lines 100–102`), every code satisfies $|\mathcal{C}| \ge 2$ (and $d_\mathrm{K}(\mathcal{C})$ is defined over distinct codewords in $\mathcal{C}$). At $(n, M, d) = (3, 1, 3)$, $n, M, d$ are positive integers and $1 \le \frac{3!}{|B_\mathrm{K}(3, 2)|} = \frac{6}{5}$ holds (with $M = 1$ the unique positive integer $\le 6/5$), yet no subset $\mathcal{C} \subseteq \mathfrak{S}_3$ with $|\mathcal{C}| \ge 2$ can have $|\mathcal{C}| = 1$.
- **Lean counterexample**: `Papers.arxiv_2405_14228.not_exists_code_gilbertVarshamov_three_one_three` in `Papers/arxiv_2405_14228/KendallSpace.lean` verifies `|B_K(3, 2)| = 5` and `1 ≤ 3! / |B_K(3, 2)|` while giving a counterexample to `∃ C : Finset (Perm (Fin 3)), 2 ≤ C.card ∧ codeMinKendallDist C = 3 ∧ C.card = 1`.
- **Amended formalization**: `Papers.arxiv_2405_14228.exists_code_gilbertVarshamov` adds `2 ≤ M` (and `1 ≤ d`) to construct a code with `2 ≤ C.card`, `codeMinKendallDist C = d`, and `C.card = M`, while `Papers.arxiv_2405_14228.exists_finset_card_eq_of_gilbertVarshamov` covers all `1 ≤ M` via pairwise distance `r + 1 ≤ kendallTauDist σ τ` for distinct codewords.

### 2. Boundary-Puncturing Inheritance at $t = n - 1$ in Lemma `\label{lem:optpunct}` (Part 2)

- **Source location**: `main.tex`, Section 4, Lemma `\label{lem:optpunct}`, `lines 337–338` (`arXiv:2405.14228v1`).
- **Note**: The second sentence states:
  > "In particular, if $\mathcal{C}$ is $t$-balanced then $\mathcal{C}^{i, j}|_{S_i} \subseteq \mathfrak{S}_{n-1}$ is also $t$-balanced for all $i \in \{1, n\}$ and $j \in [n]$."
  By Definition `\label{def:TMDS}` (`lines 294–296`) and the standing definition of a code (`lines 100–102`), a $t$-balanced code in $\mathfrak{S}_{n-1}$ requires $|\mathcal{C}'| \ge 2$ and $t \le (n - 1) - 1 = n - 2$. When $t = n - 1$ (for example $n = 3$, $t = 2$, $\mathcal{C} = A_3$), each punctured slice $\mathcal{C}^{i, j}|_{S_i} \subseteq \mathfrak{S}_{n-1}$ has cardinality $\frac{n!}{n \cdot (n - 1)!} = 1 < 2$ and is therefore a singleton rather than a $t$-balanced code.
- **Lean counterexample**: `Papers.arxiv_2405_14228.not_isTBalancedCode_image_punctureErase_alternatingGroupCode_three` and `Papers.arxiv_2405_14228.not_isTBalancedCode_punctureCode_alternatingGroupCode_three` in `Papers/arxiv_2405_14228/BalancedStructure.lean` establish that `alternatingGroupCode 3` is `2`-balanced on `Fin 3`, whereas its `(0, 0)`-punctured slice has cardinality `1` and does not satisfy `IsTBalancedCode 2`.
- **Amended formalization**: `Papers.arxiv_2405_14228.isTBalancedCode_image_punctureErase_zero`, `Papers.arxiv_2405_14228.isTBalancedCode_image_punctureErase_last`, `Papers.arxiv_2405_14228.isTBalancedCode_punctureCode_erase_zero`, and `Papers.arxiv_2405_14228.isTBalancedCode_punctureCode_erase_last` add the sharp hypothesis `t < m` on `Perm (Fin (m + 1))` (equivalently $t \le n - 2$), which holds in every downstream application (`thm:optstructure` stops at $n - t = 1$ before puncturing, and `thm:2MDScharac` inducts from $n \ge 4$ where $2 < n - 1$).

### 3. Interior Strict-Decrease Range in Lemma `\label{lem:emo}` and Theorem `\label{thm:BOMB1}` (Claim 1)

- **Source location**: `main.tex`, Section 4, Lemma `\label{lem:emo}` (`line 388` and proof `line 403`) and Theorem `\label{thm:BOMB1}` (`lines 431, 445, 447, 451`) (`arXiv:2405.14228v1`).
- **Note**: Lemma `\label{lem:emo}` assumes $s \in [n - 1]$, $\sigma(1) = s + 1$, and $\sigma(n) \ge s$, and characterizes equality $\mathrm{w}_\mathrm{K}(\sigma) = \binom{n - 1}{2} + 1$ by:
  > "$\sigma(n) = s$ and $\sigma(i) > \sigma(i + 1)$ for all $1 < i < n$."
  At $i = n - 1$, however, this asks for $\sigma(n - 1) > \sigma(n) = s$. Whenever $n \ge 3$ and $2 \le s \le n - 1$, the value $1 < s = \sigma(n)$ lies among the middle positions $\{2, \dots, n - 1\}$; because the middle positions are strictly decreasing, $\sigma(n - 1) = 1 < s = \sigma(n)$ (for example, at $n = 3, s = 2$, $\sigma = [3, 1, 2]$ has $\mathrm{w}_\mathrm{K}(\sigma) = 2 = \binom{2}{2} + 1$ with $\sigma(2) = 1 < 2 = \sigma(3)$). In the proof (`line 403`), $\tau|_{S_{n - 1}} \in \mathfrak{S}_{n - 2}$ achieves maximum weight $\binom{n - 2}{2}$ iff $\tau|_{S_{n - 1}}(i) > \tau|_{S_{n - 1}}(i + 1)$ for $1 \le i \le n - 3$, corresponding in $\sigma$ to $\sigma(i) > \sigma(i + 1)$ for $1 < i < n - 1$ rather than $1 < i < n$. Claim 1 of Theorem `\label{thm:BOMB1}` (`lines 431, 445, 447, 451`) inherits this upper endpoint $i \le n - 1$ (and writes $l \le n$ for $l \le t$ in `line 447`), whereas $\sigma_s(n - 1) = n - t < n - t + s - 1 = \sigma_s(n)$ for all $s \ge 2$.
- **Lean counterexamples**: `Papers.arxiv_2405_14228.not_strictAnti_last_of_kendallWeight_eq_fin_three` ($n = 3, s = 2$, $\sigma = [2, 0, 1]$ in $0$-based indexing) and `Papers.arxiv_2405_14228.not_strictAnti_last_of_kendallWeight_eq_fin_four` ($n = 4, s = 2$, $\sigma = [2, 3, 0, 1]$ in $0$-based indexing) in `Papers/arxiv_2405_14228/ExtremalWeight.lean` satisfy all hypotheses of Lemma `\label{lem:emo}` and attain $\mathrm{w}_\mathrm{K}(\sigma) = \binom{n - 1}{2} + 1$, while giving a counterexample to $\sigma(n - 1) > \sigma(n)$.
- **Amended formalization**: `Papers.arxiv_2405_14228.kendallWeight_eq_choose_two_add_one_iff` in `Papers/arxiv_2405_14228/ExtremalWeight.lean` proves the sharp equivalence requiring `(σ ⟨n - 1, _⟩).val = s - 1` and `σ ⟨i.val + 1, _⟩ < σ i` for `1 ≤ i.val` with `i.val + 2 < n` ($1 < i < n - 1$ in $1$-based notation). `Papers.arxiv_2405_14228.balancedPrefixCodeword_last_and_strictAnti`, `Papers.arxiv_2405_14228.kendallTauDist_balancedPrefixCodeword_top_sub_two`, and `Papers.arxiv_2405_14228.not_isTBalancedCode_of_three_le` in `Papers/arxiv_2405_14228/Nonexistence.lean` complete Claim 1, Claim 2 ($d_\mathrm{K}(\sigma_t, \sigma_{t - 2}) = 2t - 4 < \binom{t}{2} + 1$), and Theorem `\label{thm:BOMB1}` using this sharp interior range.

## Source & Attribution

- **Title**: *$t$-Balanced Codes with the Kendall-$\tau$ Metric*
- **Author(s)**: Benjamin Jany, Alberto Ravagnani
- **Copyright**: Copyright © 2024 Benjamin Jany, Alberto Ravagnani (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2405.14228](https://arxiv.org/abs/2405.14228) (`arXiv:2405.14228v1`, submitted `2024-05-23`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original source work and this adaptation are provided on an "as-is" basis without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2405_14228.lean` and `Papers/arxiv_2405_14228/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated to `0`-based `Fin n` indexing in Lean 4, with explicit sharp hypothesis/conclusion adjustments documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Benjamin Jany and Alberto Ravagnani, *$t$-Balanced Codes with the Kendall-$\tau$ Metric* (`arXiv:2405.14228v1`, compiled source `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every compiled definition, theorem, proposition, lemma, corollary, and concrete example in Sections 2–4 is formalized on canonical `Equiv.Perm (Fin n)` and `Finset (Equiv.Perm (Fin n))` carriers inside `namespace Papers.arxiv_2405_14228`, building on `TauCeti.permCoxeterSystem` and `PaperLib.InformationTheory.RankModulation.{KendallMetric,CodeBounds,InversionBall}`. Three minor statement discrepancies in `arXiv:2405.14228v1` (the $M = 1$ edge case of the Gilbert–Varshamov bound, the $t = n - 1$ boundary case of Lemma `\label{lem:optpunct}` Part 2, and the interior strict-decrease endpoint in Lemma `\label{lem:emo}` and Theorem `\label{thm:BOMB1}` Claim 1) are documented in `## Formalization Notes` alongside compiling counterexamples and sharp amended theorems.

## Convention Correspondence

- **Indexing**: Source $1$-based `[n] = {1, ..., n}` corresponds to `Fin n = {0, ..., n - 1}` (shifted by `-1`: position/value `i` in `[n]` becomes `i - 1` in `Fin n`, so `1` is `0` and `n` is `Fin.last (n - 1)`).
- **Permutation product**: The paper writes $(\sigma \alpha)(i) = \alpha(\sigma(i))$, which corresponds to `(α * σ) i = α (σ i)` in `Equiv.Perm (Fin n)`. Consequently, `kendallTauDist σ τ := σ⁻¹.kendallDist τ⁻¹` counts minimal right-applied consecutive-position swaps (`τ * wordProd ω = σ`), right-invariance $d_\mathrm{K}(\sigma \alpha, \tau \alpha) = d_\mathrm{K}(\sigma, \tau)$ in Equation `\label{RI}` corresponds to `kendallTauDist_mul_left`, and right-cosets $\sigma \circ A_n$ in Theorem `\label{thm:2MDScharac}` correspond to `(alternatingGroupCode n).map (Equiv.mulLeft σ).toEmbedding` (and equally to `Equiv.mulRight σ` since $A_n$ is normal in $\mathfrak{S}_n$, proved in `eq_map_mulRight_alternatingGroupCode_of_isTBalancedCode_two`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2405_14228`:

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| [KendallSpace.lean](Papers/arxiv_2405_14228/KendallSpace.lean) | Section 2 (`lines 76–141`) | `kendallTauDist`, `isLeast_kendallTauDist_adjacentSwapWord`, `kendallTauDist_eq_card_discordantPairs`, `kendallTauDist_mul_left`, `codeMinKendallDist`, `kendallWeight`, `permInvSet`, `kendallTauDist_eq_card_symmDiff_permInvSet`, `kendallTauBall`, `card_le_spherePacking_bound`, `exists_finset_card_eq_of_gilbertVarshamov`, `exists_code_gilbertVarshamov`, `not_exists_code_gilbertVarshamov_three_one_three` |
| [Puncturing.lean](Papers/arxiv_2405_14228/Puncturing.lean) | Section 3 (`lines 165–212`) | `puncturePerm`, `punctureCode`, `example_punct_fin_six`, `permInvSetLt`, `permInvSetGt`, `permInvSetAt`, `permInvSetNe`, `psiMap`, `punctureErase`, `card_punctureCode_erase_eq`, `card_permInvSet_punctureErase`, `card_permInvSet_puncturePerm_erase` |
| [BoundaryPuncturing.lean](Papers/arxiv_2405_14228/BoundaryPuncturing.lean) | Section 3 (`lines 214–263`) | `kendallWeight_punctureErase_zero`, `kendallWeight_punctureErase_last`, `kendallWeight_puncturePerm_erase_zero`, `kendallWeight_puncturePerm_erase_last`, `kendallTauDist_punctureErase_zero`, `kendallTauDist_punctureErase_last`, `codeSlice`, `sum_card_codeSlice`, `card_image_punctureErase_codeSlice_zero`, `card_image_punctureErase_codeSlice_last` |
| [AveragingBound.lean](Papers/arxiv_2405_14228/AveragingBound.lean) | Section 2 (`lines 142–150`) & Section 3 (`lines 265–325`) | `card_le_factorial_div_of_choose_lt`, `codeMinKendallDist_le_choose_two_of_gt_factorial_div`, `codeMinKendallDist_le_choose_two_add_one_of_eq_factorial_div`, `IsTBalancedCode`, `IsKendallMDSCode`, `codeMinKendallDist_eq_choose_add_one`, `cubeAnticode`, `isGreatest_kendallTauDist_cubeAnticode`, `card_mul_card_cubeAnticode_le_factorial`, `alternatingGroupCode`, `isTBalancedCode_two_alternatingGroupCode` |
| [BalancedStructure.lean](Papers/arxiv_2405_14228/BalancedStructure.lean) | Section 4 (`lines 327–379`) | `card_codeSlice_zero_of_isTBalancedCode`, `card_codeSlice_last_of_isTBalancedCode`, `isTBalancedCode_image_punctureErase_zero`, `isTBalancedCode_image_punctureErase_last`, `not_isTBalancedCode_image_punctureErase_alternatingGroupCode_three`, `optStructureIndexSet`, `existsUnique_mem_isTBalancedCode_eq`, `example_optstructure_alternatingGroup_four` |
| [ExtremalWeight.lean](Papers/arxiv_2405_14228/ExtremalWeight.lean) | Section 4 (`lines 380–405`) | `kendallWeight_le_choose_two_add_one_of_apply_zero_le_last`, `kendallWeight_eq_choose_two_add_one_iff`, `not_strictAnti_last_of_kendallWeight_eq_fin_three`, `not_strictAnti_last_of_kendallWeight_eq_fin_four`, `tailPerm`, `kendallTauDist_tailPerm`, `puncturePerm_tailIndexSet_eq_tailPerm` |
| [Nonexistence.lean](Papers/arxiv_2405_14228/Nonexistence.lean) | Section 4 (`lines 408–481`) | `balancedPrefixCodeword`, `balancedPrefixCodeword_zero`, `balancedPrefixCodeword_last_and_strictAnti`, `kendallTauDist_balancedPrefixCodeword_top_sub_two`, `kendallTauDist_balancedPrefixCodeword_top_sub_two_lt`, `not_isTBalancedCode_of_three_le` |
| [Classification.lean](Papers/arxiv_2405_14228/Classification.lean) | Section 4 (`lines 482–529`) & Section 3 (`lines 302–303`) | `eq_alternatingGroupCode_of_one_mem_isTBalancedCode_two`, `eq_map_mulLeft_alternatingGroupCode_of_isTBalancedCode_two`, `eq_map_mulRight_alternatingGroupCode_of_isTBalancedCode_two`, `eq_alternatingGroupCode_or_compl_of_isTBalancedCode_two`, `isTBalancedCode_iff_two_and_map_alternatingGroupCode`, `isTBalancedCode_mds_iff`, `isKendallMDSCode_iff_of_card_eq_factorial_div`, `isTBalancedCode_one_iff`, `oddCoset_fin_four_isTBalancedCode_two`, `exists_isKendallMDSCode_not_isTBalancedCode` |
| [../arxiv-2405.14228.lean](Papers/arxiv_2405_14228/) | Umbrella export | Publicly re-exports all eight modules above |

## Building

```bash
lake build
```
