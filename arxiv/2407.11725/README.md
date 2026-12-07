# `arxiv-2407.11725`: Revisiting the Langlie Procedure

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Dennis Christensen,
*Revisiting the Langlie procedure* (`arXiv:2407.11725v1`, submitted `2024-07-16`,
`https://arxiv.org/abs/2407.11725v1`).

## Formalization Notes

In formalizing Dennis Christensen, *Revisiting the Langlie procedure* (`arXiv:2407.11725v1`,
submitted `2024-07-16`, source file `main.tex`), every stated proposition, lemma, and theorem
(Proposition 2.1, Lemma 3.1, Lemma 3.2, Lemma 3.3, and Theorem 3.1) was found to be
**mathematically true as stated**.

However, three localized proof steps in the compiled source contain statement discrepancies that do
not hold as literally written. Each note below records (1) the exact compiled source location,
(2) why the literal proof step fails, (3) the compiling Lean counterexample satisfying all stated
hypotheses, and (4) the repaired Lean proof used to establish the theorem unconditionally.

---

### Note 1: Unflipped Coupling in the Proof of Lemma 3.1

1. **Source location**: `main.tex`, proof of Lemma 3.1, lines 162–164 (`arXiv:2407.11725v1`,
   `2024-07-16`):
   > Fix an index $n$, and let $U_1, \dots, U_n \sim \mathrm{Uniform}[0, 1]$ be independent uniform
   > random variables. Now let $\tilde{Y}_1 = 2\mathbf{1}\{U_1 \le f_1\} - 1$ and inductively,
   > $\tilde{Y}_{n+1} = 2\mathbf{1}\{U_{n+1} \le f_{n+1}(\tilde{Y}_1, \dots, \tilde{Y}_n)\} - 1$
   > for $n \ge 1$. ... Similarly, let $\tilde{Z}_n = 2\mathbf{1}\{U_n \le p\} - 1$ for all $n$,
   > and define the random variables $\tilde{B}_1, \tilde{B}_2, \dots$ by $\tilde{B}_1 = 1$ and
   > $\tilde{B}_{n+1} = |\tilde{B}_n + \tilde{Z}_{n+1}|$ for $n \ge 1$. ... Now, since $p$ is a
   > lower bound for the set $\mathcal{S} \cup (1 - \mathcal{S})$, we have that
   > $\mathbb{P}(\tilde{B}_n \le \tilde{A}_n) = 1$, and consequently,
   > $\mathbb{P}(\tilde{Q}_n \le \tilde{P}_n) = 1$.

2. **Why the literal proof step fails**:
   The monotone coupling $\tilde{Y}_{k+1} = 2\mathbf{1}\{U_{k+1} \le f_{k+1}(\dots)\} - 1$ and
   $\tilde{Z}_{k+1} = 2\mathbf{1}\{U_{k+1} \le p\} - 1$ ensures $\tilde{Z}_{k+1} \le \tilde{Y}_{k+1}$
   (because $p \le f_{k+1}$). This forces $\tilde{B}_k$ to move *closer* to $0$ than
   $\tilde{S}_k$ when $\tilde{S}_k \ge 0$, **but** when $\tilde{S}_k < 0$, increasing $\tilde{S}_k$
   by $\tilde{Y}_{k+1} = +1$ decreases $|\tilde{S}_k|$ toward $0$, whereas $\tilde{Z}_{k+1} = +1$
   increases $\tilde{B}_k$ away from $0$.

   Concretely, take $f_1 = 1/2$, $f_2 \equiv 1/2$, and $p = 1/4$ (so $\mathcal{S} \cup (1 - \mathcal{S}) = \{1/2\} \ge p$).
   On the event $\{U_1 > 1/2\} \cap \{U_2 \le 1/4\}$ of probability $(1 - 1/2)(1/4) = 1/8 > 0$:
   - $\tilde{Y}_1 = -1$ and $\tilde{Y}_2 = +1$, so $\tilde{S}_2 = 0$, $\tilde{A}_2 = 0$, and $\tilde{P}_2 = 1$;
   - $\tilde{Z}_2 = +1$, so $\tilde{B}_2 = |1 + 1| = 2$ and $\tilde{Q}_2 = \max\{1, 2\} = 2$.
   Hence $\tilde{B}_2 > \tilde{A}_2$ and $\tilde{Q}_2 > \tilde{P}_2$ on an event of measure $1/8$,
   giving $\mathbb{P}(\tilde{B}_2 \le \tilde{A}_2) = \mathbb{P}(\tilde{Q}_2 \le \tilde{P}_2) \le 7/8 < 1$.

3. **Compiling Lean counterexample** (`Papers/arxiv_2407_11725/NonConvergence.lean`):
   - `Papers.arxiv_2407_11725.unflippedZ`, `Papers.arxiv_2407_11725.unflippedB`,
     `Papers.arxiv_2407_11725.unflippedY`, `Papers.arxiv_2407_11725.unflippedS`, and
     `Papers.arxiv_2407_11725.erratum_unflippedCoupling_fails` prove that both
     `uniformSeqMeasure {u | unflippedB (1 / 4) 2 u ≤ |unflippedS 2 u|}` and
     `uniformSeqMeasure {u | runningMax (unflippedB (1 / 4)) 2 u ≤ runningMax (fun k u ↦ |unflippedS k u|) 2 u}`
     are at most `7 / 8` (and hence `≠ 1`).

4. **Repaired Lean proof** (`Papers/arxiv_2407_11725/StochasticComparison.lean`):
   - Define the sign-flipped coupling `Papers.arxiv_2407_11725.coupledZ` so that $\tilde{Z}_{n+2} = +1$
     corresponds to $U_{n+2} \le p$ when $\tilde{S}_{n+1} \ge 0$ and to $1 - p < U_{n+2}$ when
     $\tilde{S}_{n+1} < 0$.
   - `Papers.arxiv_2407_11725.isReflectedRandomWalk_coupled` verifies that `coupledZ` still defines
     an i.i.d. $\mathrm{Bernoulli}(p)$ increment sequence driving `coupledB` (so `coupledB` has the
     exact law of $(B_n)$), while `Papers.arxiv_2407_11725.coupledB_le_abs_coupledS` proves the
     invariant `coupledB n u ≤ |coupledS n u|` (and same parity mod $2$) everywhere, yielding
     `Papers.arxiv_2407_11725.stochasticLe_runningMax_of_isBinaryConditionalProcess`.

---

### Note 2: Step-Size Threshold $\epsilon$ for Eq. (4) in Step 1 of the Proof of Theorem 3.1

1. **Source location**: `main.tex`, proof of Theorem 3.1 (Step 1, establishing Eq. (4)),
   lines 211–212 (`arXiv:2407.11725v1`, `2024-07-16`):
   > Then in particular, for $\epsilon < \min\{(\xi - a)/2, (b - \xi)/2\}$, we know that
   > $|x_n - \xi| < \epsilon$ for sufficiently large $n$. But for any such large $n$ with
   > $\tau_n = 0$, we see that if $y_n = -1$, then
   > $$|x_{n+1} - \xi| = |(x_n + b)/2 - \xi| \ge \frac{1}{2}||b - \xi| - |x_n - \xi|| = \frac{1}{2}|b - \xi| - \frac{1}{2}|x_n - \xi| > \frac{1}{4}|b - \xi| > \epsilon,$$
   > violating convergence.

2. **Why the literal proof step fails**:
   The hypothesis $\epsilon < \min\{(\xi - a)/2, (b - \xi)/2\}$ gives
   $\frac{1}{2}|b - \xi| - \frac{1}{2}\epsilon > \frac{1}{4}|b - \xi|$, **not**
   $\frac{1}{4}|b - \xi| > \epsilon$ (which requires $\epsilon < \min\{(\xi - a)/4, (b - \xi)/4\}$).
   In fact, for $(a, b, \xi) = (-1, 1, 0)$ and $\epsilon = 3/8 < 1/2 = \min\{(\xi - a)/2, (b - \xi)/2\}$,
   both $\frac{1}{4}|b - \xi| = 1/4 < 3/8 = \epsilon$ and the single-step jump conclusion fail:
   at $x_n = -5/16$ we have $|x_n - \xi| = 5/16 < 3/8$ and
   $|(x_n + b)/2 - \xi| = 11/32 < 3/8$.

3. **Compiling Lean counterexample** (`Papers/arxiv_2407_11725/NonConvergence.lean`):
   - `Papers.arxiv_2407_11725.erratum_quarter_gap_lt_eps` verifies for
     `(a, b, ξ, ε, xₙ) = (-1, 1, 0, 3/8, -5/16)` that `0 < ε`,
     `ε < min ((ξ - a) / 2) ((b - ξ) / 2)`, `|xₙ - ξ| < ε`, yet `|(xₙ + b) / 2 - ξ| < ε` and
     `(1 / 4) * |b - ξ| < ε`.

4. **Repaired Lean proof** (`Papers/arxiv_2407_11725/LanglieDesign.lean`):
   - `Papers.arxiv_2407_11725.tendsto_imp_finite_langlieTau_eq_zero` chooses
     $\varepsilon = \min((\xi - a)/4, (b - \xi)/4) > 0$, for which $|x_n - \xi| < \varepsilon$ and
     $|x_{n+1} - \xi| < \varepsilon$ directly yield a linear contradiction when $\tau_n = 0$.

---

### Note 3: Boundary CDF Positivity Assumption in the Proof of Theorem 3.1

1. **Source location**: `main.tex`, proof of Theorem 3.1, line 215 (`arXiv:2407.11725v1`,
   `2024-07-16`):
   > Let $0 < p < \min\{F(a), 1 - F(a), F(b), 1 - F(b)\} < 1/2$ and let $(B_n)$ be a reflected
   > random walk as described in Lemma 3.1 with $p$ as its parameter.

2. **Why the literal proof step fails**:
   Theorem 3.1 assumes only that $F$ is a cumulative distribution function with $a < F^{-1}(q) < b$
   for $q \in (0, 1)$, without assuming $0 < F(a)$ or $F(b) < 1$. Whenever $F(a) = 0$ or
   $F(b) = 1$ (for instance, for any sensitivity distribution supported inside $(a, b)$),
   $\min\{F(a), 1 - F(a), F(b), 1 - F(b)\} = 0$, so no $p > 0$ exists below this minimum.

3. **Compiling Lean counterexample** (`Papers/arxiv_2407_11725/NonConvergence.lean`):
   - `Papers.arxiv_2407_11725.erratum_min_boundary_cdf_eq_zero` constructs
     `F = cdf (TauCeti.Probability.uniformMeasure 0 1)` (`Uniform[0, 1]`), verifying `IsCdf F`,
     `genInvCdf F (1 / 2) = 1 / 2 ∈ (-1, 2)`, and
     `min (F (-1)) (min (1 - F (-1)) (min (F 2) (1 - F 2))) = 0`.

4. **Repaired unconditional Lean theorem** (`Papers/arxiv_2407_11725/NonConvergence.lean`):
   - `Papers.arxiv_2407_11725.langlie_tendsto_mem_quantileInterval_prob_zero` (and specializations
     `Papers.arxiv_2407_11725.langlie_tendsto_quantile_prob_zero`,
     `Papers.arxiv_2407_11725.langlie_tendsto_upperQuantile_prob_zero`,
     `Papers.arxiv_2407_11725.langlie_tendsto_median_prob_zero`) establishes Theorem 3.1
     unconditionally for every `IsCdf F` and every $\xi \in [F^{-}(q), F^{+}(q)] \cap (a, b)$ by
     splitting into three exhaustive regimes:
     1. *Interior regime* ($\exists x_0 < \xi,\, 0 < F(x_0)$ and $F(\xi) < 1$): right-continuity of
        $F$ at $\xi$ yields $x_1 > \xi$ with $F(x_1) < 1$, so once $X_n \in (x_0, x_1)$ for $n \ge N$,
        conditional success probabilities stay inside $[p, 1 - p]$ for
        $p = \min(F(x_0)/2, (1 - F(x_1))/2, 1/4) \in (0, 1/2)$, and
        `Papers.arxiv_2407_11725.prob_bounded_and_tail_condProb_eq_zero` gives probability $0$.
     2. *Left-degenerate boundary regime* ($\forall x < \xi,\, F(x) = 0$): since $q \le F(\xi)$,
        $Y_m = +1$ implies $X_m \ge \xi$ almost surely; on the bounded-sum event, at consecutive
        visits $m_{\mathrm{prev}} < m$ to the maximal infinitely-visited integer level $M^*$ after a
        stabilization threshold $N_0$, the design rule gives $\tau_m = m_{\mathrm{prev}}$ and
        $X_{m+1} = (X_{m_{\mathrm{prev}}} + X_m)/2 \ge \xi$, forcing $Y_{m+1} = -1$ with
        conditional probability $\le 1 - q < 1$ and bounding the $k$-visit survival probability by
        $(1 - q)^{k - 1} \to 0$.
     3. *Right-degenerate boundary regime* ($F(\xi) = 1$): symmetrically, since $F(x) \le q < 1$ for
        all $x < \xi$, $Y_m = -1$ implies $X_m < \xi$ almost surely, and consecutive visits to the
        minimal infinitely-visited integer level force $X_{m+1} < \xi$ and $Y_{m+1} = +1$ with
        conditional probability $\le q < 1$, bounding survival by $q^{k - 1} \to 0$.

## Source & Attribution

- **Title**: *Revisiting the Langlie procedure*
- **Author**: Dennis Christensen (Norwegian Computing Center (NR); Norwegian Defence Research Establishment (FFI))
- **Copyright**: Copyright © 2024 Dennis Christensen (retained under the source license; no separate copyright notice line is printed in the compiled TeX source)
- **Source**: `https://arxiv.org/abs/2407.11725v1` (`arXiv:2407.11725v1`, submitted `2024-07-16`; no DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL `https://creativecommons.org/licenses/by/4.0/`, legal code `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Disclaimer of Warranties**: The original paper is licensed as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2407_11725.lean`, `Papers/arxiv_2407_11725/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formalizing the mathematical definitions, lemmas, propositions, and theorems in Lean 4 (and repairing three proof-step discrepancies documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

- **Root umbrella**: [`Papers/arxiv_2407_11725.lean`](Papers/arxiv_2407_11725/) (`module Papers.arxiv_2407_11725`, namespace `Papers.arxiv_2407_11725`).
- **Scope & Axioms**: All formalizable mathematical definitions, equations, remarks, propositions, lemmas, and theorems in the compiled source (`main.tex`, lines 1–232) are formalized unconditionally under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses.
- **Unconditional generality of Theorem 3.1**: Although the paper's proof of Theorem 3.1 selects `0 < p < min {F(a), 1 - F(a), F(b), 1 - F(b)}`, Theorem 3.1 is proved here unconditionally for **every** cumulative distribution function `F` (`IsCdf F`), every interior level `q ∈ (0, 1)`, and every point `ξ` in the closed quantile interval `[genInvCdf F q, upperInvCdf F q]` strictly inside `(a, b)`.
- **Expository context**: Section 1's historical discussion of Robbins–Monro consistency (Blum 1958, Robbins and Monro 1951) and the empirical simulation plots in Figures 1 and 2 are background/illustrative context; the Figure 1 probit sensitivity distribution `F(x) = Φ(3.333 + 9.999 x)` on `(a, b) = (-1.5, 1.5)` is instantiated directly and proved to satisfy non-convergence (`Papers.arxiv_2407_11725.exists_langlie_probitFig1_nonConvergence`).
- **Proof-step notes**: Three localized discrepancies in the proofs of Lemma 3.1 and Theorem 3.1 are documented with compiling Lean counterexamples and repaired proofs in `## Formalization Notes`.

## Module Architecture

The four modules total approximately 4,715 non-blank lines of Lean code (4,734 prior to docstring cleanup).

| File | Non-blank LOC | Mathematical Scope |
|:--- | ---: |:--- |
| [`LanglieDesign.lean`](Papers/arxiv_2407_11725/LanglieDesign.lean) | ~1,327 | Deterministic Langlie balance predicate `HasBalance` (Eq. (2)), maximal balance index `langlieTau`, cumulative sums `cumSum`, adaptive inputs `langlieInput` / `IsLangliePath` (Eq. (3)), Remark 1, Proposition 2.1, Eq. (4) in Step 1 of Theorem 3.1, binary conditional processes `IsBinaryConditionalProcess`, Langlie procedures `IsLanglieProcedure`, and canonical existence on `uniformSeqMeasure` |
| [`ReflectedWalk.lean`](Papers/arxiv_2407_11725/ReflectedWalk.lean) | ~1,005 | Reflected Markov kernel `reflectedWalkKernel` on `ℕ`, irreducibility for `0 < p < 1`, explicit geometric stationary distribution `reflectedWalkStationaryPMF` for `p < 1 / 2`, positive recurrence, and Lemma 3.3 for general `IsReflectedRandomWalk` |
| [`StochasticComparison.lean`](Papers/arxiv_2407_11725/StochasticComparison.lean) | ~1,365 | Usual stochastic order `StochasticLe` and equality in law `EqInLaw` (Definition 3.1), running maximum `runningMax` and Lemma 3.2, path-law uniqueness, amended sign-flipped coupling `coupledZ`/`coupledB`, Lemma 3.1, and tail-clamping non-boundedness `prob_bounded_and_tail_condProb_eq_zero` |
| [`NonConvergence.lean`](Papers/arxiv_2407_11725/NonConvergence.lean) | ~1,019 | Unconditional Theorem 3.1 across all three boundary regimes (`langlie_tendsto_mem_quantileInterval_prob_zero`, `langlie_tendsto_quantile_prob_zero`, `langlie_tendsto_upperQuantile_prob_zero`, `langlie_tendsto_median_prob_zero`), probit regression model and Figure 1 witness, and three compiling formalization-note counterexamples |
| [`../arxiv_2407_11725.lean`](Papers/arxiv_2407_11725/) | — | Pure-import umbrella re-exporting all four modules |

## Source Correspondence Table

All paper-specific Lean declarations below live in `namespace Papers.arxiv_2407_11725` (`IsCdf`, `genInvCdf`, and `upperInvCdf` are imported from `PaperLib.Probability.Cdf.Basic`).

| Source Item (`main.tex`) | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Binary trials, CDF $F$, quantiles $\xi_{100q}$ (`:84-85`) | `IsCdf`, `genInvCdf`, `upperInvCdf`, `IsLanglieProcedure` | `LanglieDesign`, `NonConvergence` | Functional CDF and generalized inverse interface |
| Adaptive design, Eq. (1) & Langlie bounds (`:87-92`) | `langlieInput_congr`, `langlieInput_mem_Ioo`, `IsLangliePath.mem_Ioo` | `LanglieDesign` | $a < X_n < b$ for all $n \ge 1$ |
| Balance criterion, Eq. (2) (`:93-95`) | `HasBalance`, `hasBalance_def`, `hasBalance_iff` | `LanglieDesign` | Exact count equality of $-1$ and $+1$ outcomes |
| Maximal balance index $\tau_n$ & adaptive rule, Eq. (3) (`:96-102`) | `langlieTau`, `langlieInput`, `IsLangliePath`, `IsLangliePath.eq_langlieInput` | `LanglieDesign` | Canonical 1-based inductive recurrence |
| **Remark 1** (`:105-107`) | `cumSum`, `hasBalance_iff_sum_Icc_eq_zero`, `hasBalance_iff_cumSum_eq` | `LanglieDesign` | Sum and cumulative-sum criteria $S_i = S_n$ |
| Probit model & Figure 1 setup (`:109-125`) | `isCdf_probit`, `genInvCdf_probit_half`, `probitFig1Cdf`, `isCdf_probitFig1Cdf`, `genInvCdf_probitFig1Cdf_half`, `exists_langlie_probitFig1_nonConvergence` | `NonConvergence` | $\Phi(\alpha + \beta x)$ and $(a, b) = (-1.5, 1.5)$ witness |
| **Proposition 2.1** (`:136-142`) | `langlieTau_eq_zero_iff_cumSum_notMem_image`, `finite_langlieTau_eq_zero_iff_bdd_cumSum`, `IsLanglieProcedure.langlieTau_eq_zero_iff` | `LanglieDesign` | Equivalence between $\tau_n = 0$ and new $S_n$ value, plus boundedness equivalence |
| **Definition 3.1** (`:150-152`) | `StochasticLe`, `EqInLaw`, `stochasticLe_iff_cdf_le`, `stochasticLe_iff_isStochasticallyDominated` | `StochasticComparison` | Usual stochastic order $\le_{\mathrm{st}}$ and equality in law $=_{\mathrm{st}}$ |
| **Lemma 3.1** (`:156-165`) | `condProbSet`, `stochasticLe_runningMax_of_isBinaryConditionalProcess`, `coupledZ`, `coupledB`, `coupledB_le_abs_coupledS`, `erratum_unflippedCoupling_fails` | `StochasticComparison`, `NonConvergence` | Proof repaired via sign-flipped coupling (`## Formalization Notes`, Note 1) |
| **Lemma 3.2** (`:169-185`) | `runningMax`, `prob_bddAbove_le_of_runningMax_stochasticLe`, `prob_bounded_le_of_runningMax_stochasticLe` | `StochasticComparison` | Generalized to arbitrary nonnegative measurable real processes |
| **Lemma 3.3** (`:189-197`) | `reflectedWalkKernel`, `reflectedWalkStationaryPMF`, `reflectedWalkKernel_isPositiveRecurrent`, `IsReflectedRandomWalk.prob_infinitelyOften_eq_one`, `IsReflectedRandomWalk.prob_bounded_eq_zero` | `ReflectedWalk` | Explicit geometric stationary law + irreducibility + positive recurrence (all $m \ge 0$) |
| Eq. (4) in Step 1 of Theorem 3.1 (`:207-213`) | `tendsto_imp_finite_langlieTau_eq_zero`, `erratum_quarter_gap_lt_eps` | `LanglieDesign`, `NonConvergence` | Uses $\varepsilon = \min((\xi - a)/4, (b - \xi)/4)$ (`## Formalization Notes`, Note 2) |
| **Theorem 3.1** (`:201-224`) | `langlie_tendsto_mem_quantileInterval_prob_zero`, `langlie_tendsto_quantile_prob_zero`, `langlie_tendsto_quantile_probReal_zero`, `langlie_tendsto_upperQuantile_prob_zero`, `langlie_tendsto_median_prob_zero`, `erratum_min_boundary_cdf_eq_zero` | `NonConvergence` | Proved unconditionally for every `IsCdf F` (`## Formalization Notes`, Note 3) |

## Verification Commands

Run sequentially from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module Papers.arxiv_2407_11725
```
