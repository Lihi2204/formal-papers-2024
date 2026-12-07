# Formalization of `arXiv:2405.16660v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simon Segert's preprint *"A proof that HT is more likely to outnumber HH than vice versa in a sequence of n coin flips"* (`arXiv:2405.16660v1`).

## Source & Attribution

- **Title**: *A proof that HT is more likely to outnumber HH than vice versa in a sequence of n coin flips*
- **Author(s)**: Simon Segert
- **Copyright**: Copyright © 2024 Simon Segert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16660 (`arXiv:2405.16660v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $n \ge 0$ fair coins be flipped independently (`coinFlipMeasure n` on `Fin n → Bool`). Bob scores a point for each adjacent `HT` (`true` followed by `false`), Alice scores a point for each adjacent `HH` (`true` followed by `true`), and $\Delta_n = P_n(\mathrm{Bob}) - P_n(\mathrm{Alice})$ (`winProbDiff n`) measures the difference in their strict-win probabilities.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`s or extra axioms. The formalization covers every active compiled theorem, proposition, lemma, definition, corollary, and Appendix calculation in `main.tex` (Sections 1–3, 4.1–4.2, and Appendix Sections 5.1–5.3). Uncompiled draft material wrapped in `\begin{comment}...\end{comment}` blocks in `main.tex` is excluded.

### Main Results Formalized

1. **Generating Function Identity (`gen_func_thm`, `hasSum_genFuncReal`)**: For $\|t\| < 1/2$,
   $$\sum_{n=0}^{\infty} \Delta_n (2t)^n = \frac{1}{2\sqrt{(1-t)(1-2t)(2t^2+t+1)}} - \frac{1}{2(1-t)}.$$
   Proved from a conditional-probability matrix recurrence (`stepMatrix`), contour-integral extraction (`complex_lemma`), resolvent expansion (`expand_inverse_eqn`), residue computation, and analytic continuation on the open disc of radius $1/2$.

2. **Two Independent Positivity Proofs (`positivity_first_proof`, `positivity_second_proof`, `bobWinProb_gt_aliceWinProb`)**:
   - *Analytic (`k`-samo) proof*: develops strict absolute monotonicity at the origin (`IsKSamo`, `IsSamo`) with closure under sums, positive scalar multiples, subtracting $f(0)$, products, `exp`, `log` lifting, and integration; reduces `IsKSamo genFuncReal 3` to `IsSamo samoAuxH` via the logarithmic derivative identity; and establishes strict positivity of every Taylor coefficient $2\,\mathrm{Re}(\phi^n) + 2^n > 0$ ($\phi = (-1+\sqrt{-7})/2$).
   - *Combinatorial (colored lattice-path) proof*: proves the bivariate generating function `lattice_gf` for colored lattice paths avoiding $(0, 0)$ and Stanley's diagonal lemma `diag_gf` in general form (`MvPowerSeries` and complex-analytic `HasSum`), specializes to `segertStepSet = {(6, 5), (0, 1), (1, 1), (3, 3)}` with `c_(3,3) = 2` to obtain $\Delta_n = (N_{S,C}(n, n) - 1)/2^{n+1}$ (`lattice_thm`), and constructs three distinct paths reaching $(n, n)$ for every $n \ge 3$ (`three_le_latticePathCount_segert`).
   - Both proofs establish `0 < winProbDiff n` (`aliceWinProb n < bobWinProb n`) for all $n \ge 3$ independently of each other.

3. **Asymptotics (`winProbDiff_sub_isBigO`, `winProbDiff_isEquivalent`, `tendsto_winProbDiff_zero`)**:
   Extends $\tilde{f}(z) = 2^{-1}((1-z)(1-2z)(2z^2+z+1))^{-1/2}$ to a $\Delta$-domain around $z = 1/2$ (`fTildeDelta`) via the holomorphic extension `fTildeExt` on $\|z\| < 3/5$, and applies singularity transfer together with Gamma-ratio bounds to establish
   $$\Delta_n = \frac{1}{2\sqrt{n\pi}} + O(n^{-3/2}), \qquad \Delta_n \sim \frac{1}{2\sqrt{n\pi}}, \qquad \lim_{n\to\infty} \Delta_n = 0.$$

4. **Linear Recurrence & $O(n)$-Time Rational Algorithm (`winProbDiff_recurrence`, `fastWinProbDiff_eq`, `fastWinProbDiffSteps_le`)**:
   Derives the first-order linear ODE $(4t^4 - 4t^3 + t^2 - 2t + 1)\tilde{f}'(t) + (8t^3 - 6t^2 + t - 1)\tilde{f}(t) = 0$ analytically (`fTildeReal_linear_ode`) and on formal power series (`dSeries_linear_ode`), extracts the degree-4 recurrences `dSeq_recurrence` and `winProbDiff_recurrence` for $n \ge 4$, and defines computable exact `ℚ` algorithms `fastDSeq`, `fastWinProbDiff`, and `fastWinProbDiffPrefix` paired with operation-counting evaluators (`fastWinProbDiffWithCost`, `fastWinProbDiffPrefixWithCost`) proving exactness and linear complexity (`fastWinProbDiffSteps n ≤ 19 * n`, `fastWinProbDiffPrefixSteps n ≤ 19 * n`).

## Module Map

| Module | Paper Section(s) | Contents |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2405_16660/Basic.lean) | Sec. 1–2, 4.1 | Fair coin-flip space `coinFlipMeasure`, scores, `winProbDiff`, `genFunc`, `fTilde`, `dSeq`, base values for $n \le 4$. |
| [GeneratingFunction.lean](Papers/arxiv_2405_16660/GeneratingFunction.lean) | Sec. 3.1, App. 5.1–5.2 | Conditional probabilities, `stepMatrix`, `complex_lemma`, resolvent series, residue sum, `gen_func_thm`, `hasSum_genFuncReal`. |
| [Samo.lean](Papers/arxiv_2405_16660/Samo.lean) | Sec. 3.2, App. 5.3 | `IsKSamo`/`IsSamo`, closure properties, logarithmic derivative reduction, coefficient formula `samoAuxH_coeff_pos`, `isKSamo_genFuncReal_three`. |
| [LatticePaths.lean](Papers/arxiv_2405_16660/LatticePaths.lean) | Sec. 3.3 | Colored lattice paths, `lattice_gf`, Stanley's `diag_gf`, `segertStepSet`, `hasFPowerSeriesAt_genFunc_lattice`, `three_le_latticePathCount_segert`. |
| [Positivity.lean](Papers/arxiv_2405_16660/Positivity.lean) | Sec. 3.2–3.3 | Independent branches `positivity_first_proof` and `positivity_second_proof`, `lattice_thm`, `winProbDiff_pos`, `bobWinProb_gt_aliceWinProb`. |
| [Asymptotics.lean](Papers/arxiv_2405_16660/Asymptotics.lean) | Sec. 4.1 | Holomorphic extension `fTildeExt` / `fTildeDelta`, singularity transfer, `winProbDiff_sub_isBigO`, `winProbDiff_isEquivalent`. |
| [Recurrence.lean](Papers/arxiv_2405_16660/Recurrence.lean) | Sec. 4.2 | Analytic & power-series ODEs, `dSeq_recurrence`, `winProbDiff_recurrence`, computable `ℚ` $O(n)$ single-term & prefix evaluators and cost bounds. |
| [arxiv-2405.16660.lean](Papers/arxiv_2405_16660/) | All compiled sections | Public umbrella re-exporting all seven modules. |
