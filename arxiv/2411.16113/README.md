# Counting Up-Up-or-Down-Down Permutations (`arXiv:2411.16113`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ira M. Gessel, *Counting up-up-or-down-down permutations* (`arXiv:2411.16113`, `up-up-or-down-down.tex`).

## Formalization Notes

The notes below record minor typographical discrepancies observed while formalizing Ira M. Gessel,
*Counting up-up-or-down-down permutations* (`arXiv:2411.16113`,
`up-up-or-down-down.tex`). Each item below is accompanied by a
verified formal witness in `Papers/arxiv_2411_16113/UnivariateEGF.lean` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the repaired characterization or
formula used throughout the formalization.

1. **Valley definition typo (`up-up-or-down-down.tex:55`, `arXiv:2411.16113`)**
   - **Compiled statement**: Section 1 defines an interior valley at index $i$ ($1 < i < m$) by
     $a_{i-1} > a_i < a_i$, and states that the up-up-or-down-down permutations are those in
     which every peak and every valley is odd.
   - **Note**: The condition $a_i < a_i$ is a typographical slip for $a_{i-1} > a_i < a_{i+1}$.
     Under the literal inequality $a_i < a_i$, no index is ever a valley, so a permutation such as
     $(2, 0, 1)$ vacuously has all peaks and valleys at odd positions even though it is not
     up-up-or-down-down.
   - **Formal witness**: `Papers.arxiv_2411_16113.literal_valley_typo_counterexample`
     (`Papers/arxiv_2411_16113/UnivariateEGF.lean`) exhibits the permutation `(2, 0, 1)` in
     `Equiv.Perm (Fin 3)` failing `IsUpUpOrDownDown` while satisfying the literal odd-index
     peak-or-typo-valley condition. Non-vacuity and non-tautology of `IsUpUpOrDownDown` on
     `Equiv.Perm (Fin 3)` are proved in `Papers.arxiv_2411_16113.exists_isUpUpOrDownDown_fin3`
     and `Papers.arxiv_2411_16113.exists_not_isUpUpOrDownDown_fin3`
     (`Papers/arxiv_2411_16113/Basic.lean`).
   - **Formalization**: Defining valleys via $a_{i-1} > a_i < a_{i+1}$ (`Equiv.Perm.IsValleyAt` /
     `Tuple.IsValleyAt`), `Papers.arxiv_2411_16113.isUpUpOrDownDown_iff_peak_valley_odd` proves
     the exact equivalence claimed in Section 1.

2. **Indexing shift for $U_n$ between Section 1 prose and `\eqref{e-0}` (`up-up-or-down-down.tex:53,59`, `arXiv:2411.16113`)**
   - **Compiled statement**: Line 53 defines $U_n$ as the number of up-up-or-down-down
     permutations of $\{1, 2, \dots, 2n - 1\}$ (so $W_n = 2n U_n$, giving $U_1 = 1$, $U_2 = 2$),
     whereas `\eqref{e-0}` on line 59 writes
     $\sum_{n=0}^\infty U_n \frac{x^{2n+1}}{(2n+1)!} = x + 2\frac{x^3}{3!} + \cdots$,
     indexing $U_n$ at length $2n + 1$ ($U_0 = 1$, $U_1 = 2$).
   - **Note**: The two definitions of $U_n$ differ by an index shift $n \mapsto n + 1$ (since
     length $2n - 1$ for $n \ge 1$ corresponds to length $2(n - 1) + 1$).
   - **Formal witness**: `Papers.arxiv_2411_16113.uuddCount_index_shift_ne`
     (`Papers/arxiv_2411_16113/UnivariateEGF.lean`) verifies
     `uuddCount (2 * 1 - 1) ≠ uuddCount (2 * 1 + 1)` (`1 ≠ 2`).
   - **Formalization**: The formalization keeps `uuddCount m` indexed by permutation length `m`. Line 53
     is formalized verbatim as `uuddCount_even_eq_two_mul_mul` (`uuddCount (2 * n) = 2 * n *
     uuddCount (2 * n - 1)` for `1 ≤ n`), while `\eqref{e-0}` and its relation to $W_n$ are
     formalized with `uuddCount (2 * n + 1)` in `uuddEGF` and `uuddEvenEGF_eq_X_mul_uuddEGF`.

3. **Omitted $x^{11}/11!$ term in the displayed power series (`up-up-or-down-down.tex:61`, `arXiv:2411.16113`)**
   - **Compiled statement**: Line 61 displays the initial expansion of `\eqref{e-0}` as
     $x + 2\frac{x^3}{3!} + 14\frac{x^5}{5!} + 204\frac{x^7}{7!} + 5104\frac{x^9}{9!} +
     10570416\frac{x^{13}}{13!} + \cdots$.
   - **Note**: The expansion jumps directly from $\frac{x^9}{9!}$ to $\frac{x^{13}}{13!}$, omitting
     the $x^{11}/11!$ term, whose coefficient is $U_5 = 195040$.
   - **Formal witness**: `Papers.arxiv_2411_16113.uuddCount_eleven_ne_zero`, together with
     `Papers.arxiv_2411_16113.uuddCount_eleven` (`uuddCount 11 = 195040`),
     `Papers.arxiv_2411_16113.uuddCount_thirteen` (`uuddCount 13 = 10570416`), and
     `Papers.arxiv_2411_16113.uuddEGF_coeff_small` (`[1, 2, 14, 204, 5104, 195040, 10570416]`)
     in `Papers/arxiv_2411_16113/UnivariateEGF.lean`.

## Source & Attribution

- **Title**: *Counting up-up-or-down-down permutations*
- **Author(s)**: Ira M. Gessel
- **Copyright**: Copyright © 2024 Ira M. Gessel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16113 (`arXiv:2411.16113v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every compiled definition, lemma, theorem, and Section 3 remark/example** in `up-up-or-down-down.tex`, all proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external conjecture axioms or imported literature megatheorems:

- Abstract & Section 1: up-up-or-down-down sequences and permutations, equivalence with odd interior peaks and valleys, centered permutation counts `p n k`, and the table of small values ($n = 0, \dots, 4$ and totals up to length `13`).
- Section 2: Knuth's recurrence `\eqref{e-1}` (Lemma `l-red`), symmetry `p n (-k) = p n k` (Lemma `l-0`), second-difference identity (Lemma `l-1`), boundary recurrence (Lemma `l-2`), bivariate formal PDE and Seidel-array factorization (Lemma `l-3` (a)–(b) and the boundary-symmetry remark), and the main bivariate exponential generating function `\eqref{e-2var}`.
- Section 3: both derivations of the univariate generating function `\eqref{e-0}`—via setting $y = 0$ (`\eqref{e-1var}` and $W_n = 2 n U_n = 2 p_n(n)$) and analytically via the Euler beta integral on $|x| < 1$—along with Example 1 (Entringer alternating permutations `\eqref{e-alt}`) and Example 2 (bivariate Eulerian polynomials $A_{m,n}(t)$).

Three minor typographical discrepancies in Section 1 are recorded with formal Lean counterexample witnesses and repairs in `## Formalization Notes`.

## Canonical Carriers & Upstream Dependencies

All statements are formulated on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- Permutations, peaks, valleys, alternating permutations, and descents: `Equiv.Perm (Fin m)`, `Equiv.Perm.IsPeakAt` (`PaperLib.Combinatorics.PermutationPattern.TopStatistics`), `Tuple.IsValleyAt` / `Equiv.Perm.IsValleyAt` (`PaperLib.Combinatorics.ShelfShuffle.Valleys`), `Equiv.Perm.IsDownUp` / `Nat.eulerZigzag` (`PaperLib.Combinatorics.AlternatingPerm.Basic`), `PowerSeries.eulerZigzagSeries` / `PowerSeries.tanh` (`PaperLib.Combinatorics.FelPolynomial.Identities`), and `Equiv.Perm.descentCount` / `Equiv.Perm.eulerianPoly` (`PaperLib.Combinatorics.Derangements.Excedance`).
- Formal power series and analytic integration: `PowerSeries.egf` (`PaperLib.Combinatorics.Analytic.GeneratingSeries`), `PowerSeries.cosh` / `PowerSeries.sinh` (`PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating`), `MvPowerSeries.formalExp` (`PaperLib.RingTheory.MvPowerSeries.ExpLog`), `TauCeti.RingTheory.MvPowerSeries.{Basic,Derivative,Rename,Rescale,Substitution}`, `TauCeti.RingTheory.PowerSeries.EvalAt`, and `Mathlib.MeasureTheory.Integral.IntervalIntegral.{Basic,FundThmCalculus,IntegrationByParts}`.

## Module Map

- `Papers/arxiv_2411_16113.lean`: Umbrella export importing all eight leaf modules.
- `Papers/arxiv_2411_16113/Basic.lean`: `IsUpUpOrDownDownSeq`, `IsUpUpOrDownDown`, peak/valley equivalence, `uuddPerms`, `uuddCount`, `centeredSplitOrderIso`, `centeredOrderIso`, `uuddCenteredEndingAt`, `p n k`, and base counts (`m ≤ 4`).
- `Papers/arxiv_2411_16113/SeidelArrays.lean`: `egf2D`, `diffOp`, `evenPart`/`oddPart`, PDE uniqueness `eq_of_diffOp_eq_two_smul`, and Seidel-array theorems `seidel_eq_exp_mul_subst`, `seidel_symm_of_boundary`, and `seidel_symm` (Lemma `l-3`).
- `Papers/arxiv_2411_16113/Recurrence.lean`: `p_succ_eq_sum`, `p_unique_of_recurrence`, `p_neg`, small values (`n = 2, 3, 4` and `uuddCount 5, 7, 9`), `p_second_diff`, and `p_boundary_rel` (Lemmas `l-red`, `l-0`, `l-1`, `l-2`).
- `Papers/arxiv_2411_16113/MainTheorem.lean`: `pEGF`, `pScaledEGF`, `qScaledEGF`, `rScaledEGF`, formal PDE $\mathscr{L}^2(P) = 4P$, boundary relation $P(x, 0) = 1 + x Q(x, 0)$, and the main theorem `\eqref{e-2var}` (`pEGF_mul_denom`, `pEGF_eq_mul_inv`, `pEGF_eq_div`, `pEGF_real_eq_div`).
- `Papers/arxiv_2411_16113/UnivariateEGF.lean`: `uuddCount_even_eq_two_mul_mul`, `uuddCount_even_eq_two_mul_p_diag`, `pDiagEGF` (`\eqref{e-1var}`), `uuddEGF`, `uuddEvenEGF`, algebraic derivations of `\eqref{e-0}` (`sinh`/`cosh` and `tanh` forms), `uuddCount 11`, `uuddCount 13`, and Section 1 discrepancy witnesses.
- `Papers/arxiv_2411_16113/BetaIntegralDerivation.lean`: Factorial upper bounds (`p_le_factorial`, `uuddCount_le_factorial`), analytic convergence of `pEGF` for $|x| + |y| < 1$, Euler beta integral `betaIntegral_nat`, and term-by-term integral derivation of `\eqref{e-0}` (`uudd_hasSum_real`, `uudd_tsum_real_eq`, `uudd_tsum_real_eq_tanh`).
- `Papers/arxiv_2411_16113/Entringer.lean`: `IsAltDownUpSeq`, `entringerPerms`, `entringerCount`, bijection with `Equiv.Perm.IsDownUp`, Seidel–Entringer recurrences, and Example 1 (`\eqref{e-alt}`: `entringerEGF_mul_cos`, `entringerEGF_eq_mul_inv`, `entringerEGF_eq_div`).
- `Papers/arxiv_2411_16113/BivariateEulerian.lean`: `centeredZeroEndingPerms`, `centeredDescents`, `bivariateEulerianPoly`, specializations to `Equiv.Perm.eulerianPoly`, `worpitzky_bivariate`, and Example 2 (`bivariateEulerianEGF_mul_denom`, `bivariateEulerianEGF_eq_mul_inv`, `bivariateEulerianEGF_eval_mul_denom`, `bivariateEulerianEGF_eval_field`, `bivariateEulerianEGF_eval_field_eq_div`).

## Source Correspondence

| Paper Item (`up-up-or-down-down.tex`) | Lean Declaration(s) (`Papers.arxiv_2411_16113.*`) |
|:--- |:--- |
| Up-up-or-down-down def & odd peak/valley equiv (`L36`, `L54–56`) | `IsUpUpOrDownDownSeq`, `IsUpUpOrDownDown`, `isUpUpOrDownDown_iff_peak_valley_odd` |
| $W_n = 2n U_n$ (`L53`) & `U_n` counts (`L57–63`) | `uuddCount_even_eq_two_mul_mul`, `uuddCount_{zero..thirteen}`, `uuddEGF_coeff_small` |
| Univariate EGF `\eqref{e-0}` (`L58–60`) | `uuddEGF_real_eq_div_sinh_cosh`, `uuddEGF_real_eq_div_tanh`, `uuddEvenEGF_eq_X_mul_div_tanh` |
| Centered counts $p_n(k)$ & small table (`L38–42`, `L65–85`) | `p`, `p_zero_zero`, `p_one_*`, `p_two_*`, `p_three_*`, `p_four_*`, `sum_Icc_p_eq_uuddCount` |
| Knuth's recurrence `\eqref{e-1}` / Lemma `l-red` (`L66–71`, `L92–109`) | `p_succ_eq_sum`, `p_succ_eq_sum_int`, `p_unique_of_recurrence` |
| Lemma `l-0` (`L114–120`): $p_n(-k) = p_n(k)$ | `p_neg`, `p_neg_all` |
| Lemma `l-1` (`L122–143`): second difference | `p_second_diff`, `p_second_diff_nat` |
| Lemma `l-2` (`L145–167`): boundary recurrence | `p_succ_boundary_rel`, `p_boundary_rel`, `p_boundary_rel_int` |
| Lemma `l-3` (a), (b) & remark (`L172–213`): Seidel arrays | `seidel_eq_exp_mul_subst`, `seidel_symm`, `seidel_symm_of_boundary` |
| Main Theorem `\eqref{e-2var}` (`L217–293`) | `pEGF_mul_denom`, `pEGF_eq_mul_inv`, `pEGF_eq_div`, `pEGF_real_eq_div` |
| Section 3 specialization $y = 0$, `\eqref{e-1var}`, $W_n = 2 p_n(n)$ (`L297–304`) | `pDiagEGF_mul_denom`, `pDiagEGF_real_eq_div`, `uuddCount_even_eq_two_mul_p_diag`, `two_mul_pDiagEGF_sub_one` |
| Section 3 beta-integral derivation (`L305–309`) | `pEGF_real_hasSum`, `pEGF_real_tsum`, `betaIntegral_nat`, `integral_pEGF_real_diag`, `uudd_hasSum_real`, `uudd_tsum_real_eq_tanh` |
| Section 3 Example 1 (`L313–319`, `\eqref{e-alt}`) | `entringerCount`, `entringerCount_eq_card_isDownUp`, `entringerEGF_mul_cos`, `entringerEGF_eq_mul_inv`, `entringerEGF_eq_div` |
| Section 3 Example 2 (`L320–324`) | `bivariateEulerianPoly`, `worpitzky_bivariate`, `bivariateEulerianEGF_mul_denom`, `bivariateEulerianEGF_eval_field`, `bivariateEulerianEGF_eval_field_eq_div` |

## Conventions & Normalization Notes

- **Zero-based indexing**: Sequences `Fin m → α` and permutations `Equiv.Perm (Fin m)` use 0-based indices `0, …, m - 1`. In `isUpUpOrDownDown_iff_peak_valley_odd`, 1-based position is written `i.val + 1`, matching the paper's convention.
- **Centered split intervals**: On `L311`, the paper prints $\{-m, -m-1, \dots, 0, \dots, n-1, n\}$ as a minor slip for $\{-m, -m+1, \dots, 0, \dots, n\}$ (which appears on `L320`). Both Section 3 examples use `Finset.Icc (-(m : ℤ)) n` via `centeredSplitOrderIso m n`.
- **Eulerian polynomial convention (`L320`)**: With `Equiv.Perm.eulerianPoly t 1 m = ∑ σ ∈ Perm (Fin m), t ^ σ.descentCount`, permutations of `{-m, …, 0}` ending at `0` have no final descent into `0`, giving `bivariateEulerianPoly m 0 t = Equiv.Perm.eulerianPoly t 1 m` (`bivariateEulerianPoly_zero_right`). By contrast, for `n ≥ 1`, permutations of `{0, …, n}` ending at `0` necessarily have a descent immediately before the final `0`, so `bivariateEulerianPoly 0 n t = t * Equiv.Perm.eulerianPoly t 1 n` (`bivariateEulerianPoly_zero_left`), corresponding to the shifted Eulerian convention $\sum_{\pi} t^{\mathrm{des}(\pi) + 1}$.

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2411_16113'
lake exe axioms --module 'Papers.arxiv_2411_16113'
```
