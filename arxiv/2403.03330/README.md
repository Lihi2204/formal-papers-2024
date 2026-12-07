# Assortment Optimization for Conference Goodies with Indifferent Attendees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, theorems, lemmas, and asymptotic bounds in **arXiv:2403.03330**. All formalized results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies found while formalizing the compiled LaTeX source of Fernanda Gutiérrez and Bernardo Subercaseaux, *Assortment Optimization for Conference Goodies with Indifferent Attendees* (`arXiv:2403.03330`, submitted 2024-03-05), together with compiling counterexamples on genuine carriers and the amended Lean theorems.

### 1. Chernoff–Hoeffding Lower Bound (`chernof-stuff.tex`, Lemma 4.2, lines 72–141)

- **Source text (`arXiv:2403.03330`, `chernof-stuff.tex`, lines 72–81, 88, 95, 108–111, 131)**:
  - Lines 78–79 state: for any $K > 1$ and positive integers $n_1, \dots, n_K$, $\mathbb{E}[\tau(n_1, \dots, n_K)] \ge (K - 2) \cdot n_m - \delta$, where $\delta$ satisfies
    $$0 \ge \delta \ge (K - 2)\left(\sqrt{3\ln K \cdot (2 n_m + 3\ln K)} - 3\ln K\right).$$
  - Line 88 states the Chernoff–Hoeffding inequality in two-sided form $\Pr[|Y_n - \mu| \ge d] \le 2\exp(-d^2/(3\mu))$ for $Y_n \sim \mathrm{Bin}(n, 1/K)$ without the standard upper-tail restriction $d \le \mu$ (equivalently $\delta \le 1$ in $d = \delta \mu$), and lines 108–111 apply it to claim $\Pr[Y_n \ge n_m] \le 2/K^2$ for all $x \ge K(\sqrt{3\ln K(2n_m + 3\ln K)} - 3\ln K)$.
  - Line 131 asserts $\lfloor K n_m - x^* \rfloor (1 - 2/K) \ge (K - 2) n_m - x^*(1 - 2/K)$, dropping $-1$ from the floor.

- **Discrepancy summary**:
  1. **Unsatisfiable $\delta$-interval**: For every $K \ge 3$ and $n_m \ge 1$, the right-hand expression `chernoffError K n_m` is strictly positive (`AsymptoticBounds.chernoffError_pos`), matching lines 135–138 of the proof rather than $0 \ge \delta$.
  2. **Failure for small $n_m$ relative to $\ln K$**: Even after omitting $0 \ge \delta$, the inequality $\mathbb{E}[\tau] \ge (K - 2) n_m - \delta$ fails on positive assortments when $n_m < 12 \ln K$ (e.g. for $K = 60$ and $n_c = 1$ for all $c$, where $\mathbb{E}[\tau] = 1 < 58 - \mathrm{chernoffError}\, 60\, 1$).
  3. **Unrestricted two-sided Chernoff step**: When $d > \mu$, line 88 and line 110 fail directly on `Bin(n, 1/K)` and on Model $\mathcal{M}$ (e.g. $K = 20, n_m = 1, n = 1, x = 19$, where $\Pr[p = 0 \land \tau \le 1] = 1/20 > 2/20^2$).
  4. **Floor inequality**: Whenever $K n_m - x^*$ is non-integer, $\lfloor K n_m - x^* \rfloor < K n_m - x^*$; however, summing over $t > n$ in line 128 yields $(n + 1)\Pr[\tau > n]$ rather than $n \Pr[\tau > n]$, and $n + 1 > K n_m - x^*$ avoids the floor loss.

- **Compiling Lean witnesses** (`Papers/arxiv_2403_03330/ErrataWitnesses.lean`):
  - `Papers.arxiv_2403_03330.erratum_chernoff_delta_unsatisfiable` (no $\delta \in \mathbb{R}$ satisfies `chernoffError 3 1 ≤ δ ∧ δ ≤ 0` on `![1, 1, 1]`).
  - `Papers.arxiv_2403_03330.erratum_chernoff_bound_false` ($K = 60$, $n_c = 1$: `expectedFirstEmptyTime n₀ = 1` while `1 < (60 - 2) * 1 - chernoffError 60 1`).
  - `Papers.arxiv_2403_03330.erratum_chernoff_two_sided_without_upper_cond` (`Bin(1, 1/20)` refuting line 88 and $\le 2/K^2$).
  - `Papers.arxiv_2403_03330.erratum_chernoff_line110_false` ($K = 20$, $n_c = 1$, $x = 19$ satisfies the quadratic condition on $x$, yet `2 / 20 ^ 2 < P[p = 0 ∧ τ ≤ 1]`).
  - `Papers.arxiv_2403_03330.erratum_chernoff_floor_rounding` ($K = 3, n_m = 14, x = 21.5$).

- **Amended statements** (`Papers/arxiv_2403_03330/AsymptoticBounds.lean`):
  - `Papers.arxiv_2403_03330.expectedFirstEmptyTime_ge_succ_mul_one_sub_bennett`: unconditional lower bound on $\mathbb{E}[\tau]$ for all $K > 1$ and positive stocks via the Bennett-rate Chernoff bound.
  - `Papers.arxiv_2403_03330.expectedFirstEmptyTime_ge_chernoff_hoeffding`: exact source lower bound $\mathbb{E}[\tau] \ge (K - 2) n_m - \delta$ proved under `chernoffError K n_m ≤ δ` and `K = 2 ∨ 12 * Real.log K ≤ n_m` (where $\delta_n \le 3/2$ makes the one-sided rational bound $\exp(-\mu \delta_n^2 / (2 + 2\delta_n/3)) \le \exp(-\mu \delta_n^2 / 3)$ valid, and $(n + 1) > K n_m - x$ absorbs the floor).
  - `Papers.arxiv_2403_03330.expectedFirstEmptyTime_ge_explicit_omega` and `expectedFirstEmptyTime_div_mul_min_tendsto_one`: repaired proof of Corollary 4.3.

### 2. Stopping-Time Indicator in the Proof of Wald's Equation (`appendix.tex`, lines 24–34, 41)

- **Source text (`arXiv:2403.03330`, `appendix.tex`, lines 24–34, 41)**:
  - In the 1-indexed formulation ($X^{(c)}_1, X^{(c)}_2, \dots$ and $\tau = \min \{j \mid \exists c, \sum_{n=1}^j X^{(c)}_n = n_c\}$), lines 24–34 assert $\mathbb{E}[X^{(c)}_n \mathbf{1}_{\tau > n}] = \mathbb{E}[X^{(c)}_n] \Pr[\tau > n]$ and $\mathbb{E}[X^{(c)}_n \mathbf{1}_{\tau > n} \mid \mathbf{1}_{\tau > n}] = \mathbb{E}[X^{(c)}_n]$. Line 41 also writes `$= g(n_1, \ldots, n_K)$` using an undefined symbol $g$ for $\mathbb{E}_\tau[\tau]$.

- **Discrepancy summary**:
  - Under 1-indexing, $\{\tau > n\}$ depends on the $n$-th draw $X^{(c)}_n$ (if $X^{(c)}_n = 1$ exhausts color $c$ at step $n$, then $\tau = n$, so $\mathbf{1}_{\tau > n} = 0$). Taking $K = 2$, $n_0 = (1, 2)$, $c = 0$, and $n = 1$ (0-indexed draw `indepDraw 0 0` and event `1 < tauDraw ![1, 2] ω`), we have `1 < tauDraw ![1, 2] ω ↔ ω 0 = 1`, so `indepDraw 0 0 * 1_{1 < tauDraw}` vanishes everywhere (`∫ = 0`), whereas `(∫ indepDraw 0 0) * P[1 < tauDraw] = (1/2) * (1/2) = 1/4`.
  - Using the pre-step indicator $\mathbf{1}_{\tau \ge n}$ (0-indexed `{ω | k < tauDraw n₀ ω}`, measurable with respect to $\mathcal{F}_k$ generated by draws `< k`), `indepDraw c k` is independent of `{ω | k < tauDraw n₀ ω}`, and Wald's identity (Lemma 3.2) itself holds as stated.

- **Compiling Lean witnesses** (`Papers/arxiv_2403_03330/ErrataWitnesses.lean`):
  - `Papers.arxiv_2403_03330.erratum_wald_strict_gt_indicator`: witnesses `0 ≠ 1 / 4` on `uniformDraws` for `n₀ = ![1, 2]`.
  - `Papers.arxiv_2403_03330.wald_pre_step_indicator` and `wald_pre_step_indicator_zero`: exact factorization with `{ω | k < tauDraw n₀ ω}`.

- **Repaired proof** (`Papers/arxiv_2403_03330/CouplingAndWald.lean`):
  - `Papers.arxiv_2403_03330.integral_drawCount_tauDraw_eq_mul_integral_tauDraw` and `expectedFirstEmptyTime_le_mul_min` prove Lemma 3.2 via `ProbabilityTheory.integral_stoppedValue_partialSumProcess_of_indep` on the prefix filtration.

### 3. Binomial Coefficients in the Proof of Lemma A.2 (`appendix.tex`, lines 133–134, 158–171)

- **Source text (`arXiv:2403.03330`, `appendix.tex`, lines 133–134, 158–171)**:
  - Applying the shifted coloring-count identity with $x = 1$ to $h_{t - (n_1 + 1)}(n_2 + 1, n_3^K)$ and $h_{t - (n_2 + 1)}(n_1 + 1, n_3^K)$, the inductive step writes $\binom{t - n_1}{n_2}$ and $\binom{t - n_2}{n_1}$ instead of $\binom{t - n_1 - 1}{n_2}$ and $\binom{t - n_2 - 1}{n_1}$, and lines 162–171 then conclude strict inequality from $\left[\binom{t - n_1}{n_2}\binom{t - 1}{n_1}\right] / \left[\binom{t - n_2}{n_1}\binom{t - 1}{n_2}\right] = (t - n_1)/(t - n_2) > 1$.

- **Discrepancy summary**:
  - Substituting $i = t - n_1 - 1$, $m_1 = n_2$, $x = 1$ into the shifted coloring-count identity gives binomial factor $\binom{t - n_1 - 1}{n_2}$ (and symmetrically $\binom{t - n_2 - 1}{n_1}$). For example, at $K = 3, n_1 = 1, n_2 = 2, n_3 = 2, t = 4$, the LHS coloring count is $h_2(3, 2) = 3$, whereas the source expression gives $h_2(2, 2) + h_0(2)\binom{3}{2} = 5 \neq 3$ (and at $n_3 = 3$, $4$ vs $6$).
  - With the corrected binomial factors $\binom{t - n_1 - 1}{n_2}$ and $\binom{t - n_2 - 1}{n_1}$, the two second-term products are identically equal rather than having ratio $(t - n_1)/(t - n_2) > 1$, which still yields the non-strict inequality needed for Lemma A.2.

- **Compiling Lean witnesses** (`Papers/arxiv_2403_03330/ErrataWitnesses.lean`):
  - `Papers.arxiv_2403_03330.erratum_n1vn2_hypLemmaFer` ($K = 3, n_1 = 1, n_2 = 2, n_3 = 2, t = 4$: `3` vs `5`, and `3 = 3` vs `9` and `6`).
  - `Papers.arxiv_2403_03330.erratum_n1vn2_hypLemmaFer_three` ($K = 3, n_1 = 1, n_2 = 2, n_3 = 3, t = 4$: `4` vs `6`).

- **Amended identity & proof** (`Papers/arxiv_2403_03330/FirstEmptyProb.lean`):
  - `Papers.arxiv_2403_03330.boundedColorCount_cons_succ`, `choose_sub_sub_one_mul_choose`, `prob_firstEmptyType_cond_ge_of_lt` (Lemma A.2), and `prob_firstEmptyType_and_firstEmptyTime_le_ge` (Lemma 4.1).

### Routine Formalization Notes

- `k-2.tex` line 23 writes `$n_1, n_2 \ge 0$` for the recursive case Equation (2) where positivity $n_1, n_2 > 0$ is intended (`TwoTypes.expectedHappy_fin2_eq_one_add_half`).
- `chernof-stuff.tex` line 58 (Lemma 4.1) assumes positive initial stocks (`∀ c, 0 < n₀ c`), matching the standing setting of `intro.tex` and `appendix.tex` (`FirstEmptyProb.prob_firstEmptyType_and_firstEmptyTime_le_ge`).
- `chernof-stuff.tex` lines 20–26 define $\hat{h}$ with $\gamma = K \min_c x_c$ and $S = |\{i \mid x_i \ge 1\}|$; once any coordinate drops below $1$, restricting `approxGamma` to active coordinates (`activeCount x * activeMin x`) ensures termination (`AsymptoticBounds.approxHappy`).
- `k-3.tex` lines 275–287 prove only the first inequality of Lemma 3.3 (DILT) in the $s > 0$ branch and omit the $m = s$ case in line 280; both parts of Lemma 3.3 hold and are proved cleanly in `ThreeTypes.lean`.

## Source & Attribution

- **Title**: *Assortment Optimization for Conference Goodies with Indifferent Attendees*
- **Authors**: Fernanda Gutiérrez and Bernardo Subercaseaux
- **Copyright**: Copyright © 2024 Fernanda Gutiérrez and Bernardo Subercaseaux (retained under CC BY 4.0; no separate copyright line appears in the compiled TeX source)
- **Source**: [arXiv:2403.03330v1](https://arxiv.org/abs/2403.03330v1) (submitted 2024-03-05, `math.OC`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer**: Provided without warranties (see Section 5 of CC BY 4.0).
- **Modifications**: The Lean 4 modules in `Papers/arxiv-2403.03330/`, `Papers/arxiv-2403.03330.lean`, and `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-endorsement**: The original authors do not endorse this adapted work.

## Mathematical Scope

This formalization covers all formalizable compiled LaTeX results reachable from `main.tex` prior to `\end{document}`:

- **Covered**:
  - Model $\mathcal{M}$ as a homogeneous Markov chain on `Fin K → ℕ`, happy/unhappy attendee counts, first emptying time $\tau$ and type $p$, recurrence relations, strong Markov identity at $\tau$, spread $\sigma$, and Conjecture 1 (`conjecture:main`).
  - Proof of Conjecture 1 for $K = 2$ (`k-2.tex`) and $K = 3$ (`k-3.tex`), including the non-min/max counterexample $h(2, 2, 5) < h(1, 3, 5)$ (`k-2.tex` line 104).
  - Exact i.i.d. uniform infinite-supply coupling and Wald's upper bound $\mathbb{E}[\tau] \le K \min_c n_c$ (`lemma:wald`).
  - Bounded coloring counts, exact conditional first-emptying probabilities, and tail comparison `lemma:prob-inequality` via `lemma:1vn2` and repaired `lemma:n1vn2` (`appendix.tex`).
  - Recursive heuristic approximation $\hat{h}$, unconditional Bennett–Chernoff lower bounds, repaired `lemma:chernoff-hoeffding`, and asymptotic tightness $\mathbb{E}[\tau] / (K \min_c n_c) \to 1$ (`cor:chernof`, `chernof-stuff.tex`).
  - The compiled Banach-matchbox algebraic decomposition for $K = 2$ (`algebraic.tex` lines 1–123), including `eq:direct_prob`, `eq:linearized`, `eq:E_1`, `eq:E_2`, `eq:main-K-2`, `claim:sign-probs`, maximization of the central binomial remainder term, and `thm:K-2`.
  - Compiling counterexample witnesses for three mathematical discrepancies in compiled statements and proof steps (`## Formalization Notes`, `ErrataWitnesses.lean`).
- **Not formalized / open**:
  - Conjecture 1.1 (`Papers.arxiv_2403_03330.AssortmentConjecture K N`) for general $K \ge 4$ remains an open mathematical conjecture in the source paper (`intro.tex`, `conclusion.tex`).
  - Section 5 (`experimental.tex`) reports empirical Python simulation averages ($\hat{\tau}$) rather than formal theorems (and its five figure `\input`s are commented out in the source).
  - Lines 124–216 of `algebraic.tex` sit inside an uncompiled `\iffalse ... \fi` block and are excluded.

## Module Structure

| Module | Source sections | Key declarations (`Papers.arxiv_2403_03330.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_03330/Model.lean` | `intro.tex`, `k-2.tex`, `k-3.tex`, `chernof-stuff.tex` | `assortmentKernel`, `assortmentLaw`, `happyCount`, `unhappyCount`, `expectedHappy`, `expectedUnhappy`, `firstEmptyTime`, `firstEmptyType`, `expectedFirstEmptyTime`, `expectedHappy_eq_one_add_avg`, `expectedHappy_eq_expectedFirstEmptyTime_add_expected_at_tau`, `spread`, `IsBalanced`, `IsOptimalAssortment`, `AssortmentConjecture`, `exists_optimal_min_spread`, `expectedHappy_two_two`, `expectedHappy_one_three` |
| `Papers/arxiv_2403_03330/TwoTypes.lean` | `k-2.tex` (Equations (1)–(2), Lemma 2.1, Theorem 2.3) | `expectedHappy_fin2_zero_left`, `expectedHappy_fin2_zero_right`, `expectedHappy_fin2_eq_one_add_half`, `expectedHappy_fin2_add_to_min`, `assortmentConjecture_two`, `expectedHappy_fin2_even_min_half` |
| `Papers/arxiv_2403_03330/CouplingAndWald.lean` | `k-3.tex` (Lemma 3.2), `appendix.tex` (lines 4–58) | `uniformDraws`, `indepDraw`, `drawCount`, `tauDraw`, `hasLaw_drawCount_binomial`, `identDistrib_firstEmpty_pair_tauDraw`, `expectedFirstEmptyTime_eq_integral_tauDraw`, `prob_firstEmptyType_and_firstEmptyTime_le_le_bin`, `minStock`, `expectedFirstEmptyTime_le_mul_min`, `expectedHappy_fin_two_le_two_mul_min` |
| `Papers/arxiv_2403_03330/ThreeTypes.lean` | `k-3.tex` (Lemmas 3.3–3.8, Theorem 3.9), `k-2.tex` line 104 | `expectedHappy_fin3_zero_right`, `expectedHappy_fin3_thtb`, `expectedHappy_fin3_ohob`, `expectedHappy_fin3_ctt`, `expectedHappy_fin3_dtp`, `expectedHappy_fin3_ditt`, `expectedHappy_fin3_dilt_mid`, `expectedHappy_fin3_dilt_min`, `expectedHappy_fin3_dilt`, `assortmentConjecture_three`, `expectedHappy_counterexample_non_minmax` |
| `Papers/arxiv_2403_03330/FirstEmptyProb.lean` | `appendix.tex` (Lemmas A.1–A.2), `chernof-stuff.tex` (Lemma 4.1) | `boundedColorCount`, `boundedColorCount_cons`, `boundedColorCount_cons_add`, `firstEmptyPathCount`, `assortmentLaw_real_firstEmptyType_and_firstEmptyTime`, `assortmentLaw_real_firstEmptyType_cond_eq_div`, `choose_sub_sub_one_mul_choose`, `prob_firstEmptyType_cond_ge_of_one_lt`, `prob_firstEmptyType_cond_ge_of_lt`, `prob_firstEmptyType_and_firstEmptyTime_le_ge` |
| `Papers/arxiv_2403_03330/AsymptoticBounds.lean` | `chernof-stuff.tex` ($\hat{h}$, Lemma 4.2, Corollary 4.3) | `approxHappy`, `prob_firstEmptyTime_le_le_bennett`, `expectedFirstEmptyTime_ge_succ_mul_one_sub_bennett`, `chernoffError`, `chernoffError_pos`, `expectedFirstEmptyTime_ge_chernoff_hoeffding`, `expectedFirstEmptyTime_ge_explicit_omega`, `expectedFirstEmptyTime_div_mul_min_tendsto_one` |
| `Papers/arxiv_2403_03330/AlgebraicTwo.lean` | `algebraic.tex` (lines 1–123: Theorem 6.1, Claim 6.2) | `unhappyColorEvent`, `unhappyColorAtEvent`, `probDown`, `probDownAt`, `condExpDown`, `probDownAt_zero_eq`, `probDownAt_linearized`, `condExpDown_zero_eq`, `condExpDown_one_eq`, `expectedUnhappy_fin2_algebraic_eq`, `probDown_rec`, `claim_sign_probs`, `algebraic_second_term_le_half`, `thm_K_2` |
| `Papers/arxiv_2403_03330/ErrataWitnesses.lean` | Compiled-source discrepancy witnesses | `erratum_chernoff_delta_unsatisfiable`, `erratum_chernoff_bound_false`, `erratum_chernoff_two_sided_without_upper_cond`, `erratum_chernoff_line110_false`, `erratum_chernoff_floor_rounding`, `erratum_wald_strict_gt_indicator`, `wald_pre_step_indicator`, `erratum_n1vn2_hypLemmaFer`, `erratum_n1vn2_hypLemmaFer_three` |
| `Papers/arxiv_2403_03330.lean` | Umbrella export | Publicly re-exports all eight submodules above |
| `## Formalization Notes` | Formalization notes documentation | Detailed documentation of source discrepancies, counterexamples, and amended statements |

## Verification

From the repository root, build, lint, module-system, and axiom checks for the paper umbrella run via:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2403_03330'
```
