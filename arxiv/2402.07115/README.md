# Simple Error Bounds for an Asymptotic Expansion of the Partition Function (`arXiv:2402.07115`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Gergő Nemes's paper *Simple error bounds for an asymptotic expansion of the partition function*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2402_07115`.

## Formalization Notes

Two minor statement discrepancies were identified in the compiled source (`main.tex`, `arXiv:2402.07115`) and documented with compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2402_07115/ErrataCounterexamples.lean).

### 1. Real-Branch Domain of $W_{-1}$ in the Threshold $\nu_N(C)$ and Theorem 1.3

- **Compiled location**: `main.tex`, lines 108--109, Theorem `\label{thm3}` (lines 116--126), and proof of Theorem `\label{thm3}` (lines 283--295).
- **Note**: For $N \ge 1$ and $C > 0$, the threshold is written as
  \[
    \nu_N(C) = \left\lceil \frac{3}{2}\left(\frac{2N}{\pi} W_{-1}\!\left(-\frac{\pi}{12N}\bigl(C\sqrt{N + 1}\bigr)^{1/N}\right)\right)^2 \right\rceil,
  \]
  and Theorem `\label{thm3}` states its remainder inequalities uniformly for all $C > 0$ and all $N \ge 1$ (respectively $N \ge 0$, using $\nu_{2N+1}(C)$). However, the real lower Lambert branch $W_{-1}$ is defined only on $[-e^{-1}, 0)$, whereas the argument
  \[
    x_N(C) \coloneqq -\frac{\pi}{12N}\bigl(C\sqrt{N + 1}\bigr)^{1/N}
  \]
  satisfies $x_N(C) < -e^{-1}$ whenever $C\sqrt{N + 1} > \bigl(\frac{12N}{\pi e}\bigr)^N$ — in particular already at $(N = 1, C = 1)$ (giving the $N = 0, C = 1$ case of the odd-index bound via $\nu_1(1)$) and at $(N = 2, C = 5)$ (giving the $N = 1, C = 5$ case of the even-index bound via $\nu_2(5)$). For such $(N, C)$, no real $w$ solves $w e^w = x_N(C)$, even though the exponential-decay inequality
  \[
    \exp\!\left(-\frac{\pi}{2}\sqrt{\frac{2n}{3}}\right) \le C \frac{\sqrt{N + 1}}{(\sqrt{24n})^N}
  \]
  already holds for every $n \ge 1$.
- **Witnesses & resolution**:
  - `Papers.arxiv_2402_07115.nuArg_one_one_lt_neg_exp_neg_one` and `not_exists_mul_exp_eq_nuArg_one_one` prove `nuArg 1 1 < -Real.exp (-1)` and `¬ ∃ w : ℝ, w * Real.exp w = nuArg 1 1`.
  - `Papers.arxiv_2402_07115.nuArg_two_five_lt_neg_exp_neg_one` and `not_exists_mul_exp_eq_nuArg_two_five` prove the analogous failure at $(N = 2, C = 5)$.
  - `Papers.arxiv_2402_07115.exists_pos_C_nuArg_lt_neg_exp_neg_one` proves that for every $N \ge 1$, sufficiently large $C > 0$ drives `nuArg N C` below $-e^{-1}$.
  - Theorem `\label{thm3}` is formalized both under the explicit domain condition `-Real.exp (-1) ≤ nuArg M C` (`remainderR_two_mul_bounds_of_nu_le`, `remainderR_two_mul_add_one_bounds_of_nu_le`) and unconditionally for all $C > 0$ using the piecewise extension `nuExtended M C` returning `nu M C` on $[-e^{-1}, 0)$ and `1` otherwise (`remainderR_two_mul_bounds_of_nuExtended_le`, `remainderR_two_mul_add_one_bounds_of_nuExtended_le`, with domain-sharpness check `remainderR_one_domain_sharpness`).

### 2. Introductory Partition Generating Function Lower Summation Index

- **Compiled location**: `main.tex`, line 38 (Introduction).
- **Note**: The introductory display writes
  \[
    \prod_{m = 1}^\infty \frac{1}{1 - z^m} = \sum_{n = 1}^\infty p(n) z^n,
  \]
  omitting the $n = 0$ constant term $p(0) = 1$ (since $p(0) = 1$, the identity requires starting the right-hand sum at $n = 0$).
- **Witness**:
  - `Papers.arxiv_2402_07115.generatingFunction_line38_ne_at_zero` evaluates both sides at $z = 0$, proving $1 \neq 0$.
  - `Papers.arxiv_2402_07115.constantCoeff_partitionSeries_ne_zero` and `partitionSeries_ne_posIndexSeries` compare the formal power series `Nat.Partition.partitionSeries ℝ` (whose constant coefficient is $p(0) = 1$) with the series starting at $n = 1$.

## Source & Attribution

- **Title**: *Simple error bounds for an asymptotic expansion of the partition function*
- **Author(s)**: Gergő Nemes
- **Copyright**: Copyright © 2024 Gergő Nemes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07115 (`arXiv:2402.07115v2`, submitted 2024-02-11; compiled source `main.tex`); DOI: https://doi.org/10.1007/s11139-024-00958-8; The Ramanujan Journal, Volume 65, Issue 4, 1757-1771 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every formalizable theorem, lemma, generating-function identity, asymptotic equivalence, and explicit numerical estimate in the compiled TeX source (`main.tex`, ending at `\end{document}`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Main results**: Theorems 1.1 (`thm1`), 1.2 (`thm2`), and 1.3 (`thm3`), together with the explicit evaluation $\nu_4(3.474) = 116$ and the resulting sharper bounds on $R_4(n)$ for $n \ge 116$ (Section 1 remark), the asymptotic formulas for $c_{2N}$ and $c_{2N+1}$ (Appendix A, both the Second Proof elementary derivation and the resulting `isEquivalent_coeffC_*` statements), the threshold asymptotic $\nu_N(C) \sim \frac{6}{\pi^2}(N \ln N)^2$, and the Hardy--Ramanujan leading equivalence (`\eqref{eq1}`) and $\mathcal{O}(n^{-N/2})$ truncation order (`\eqref{eq4}`).
- **Proof lemmas**: Lemma 2.1 (`lemma1`: strict monotonicity of $|c_m|$), Lemma 2.2 (`lemma3`: uniform bound $|\widehat{R}(n)| \le \exp(-\frac{\pi}{2}\sqrt{2n/3})$ for all $n \ge 1$, proved analytically for $n \ge 37$ from Rademacher's convergent series and certified by computable pentagonal-number DP + rational interval arithmetic for $1 \le n \le 36$), and Lemma 2.3 (`lemma2`: Kazarinoff-type explicit bounds on $|c_{2m}|$ and $|c_{2m+1}|$, building on Kazarinoff's central binomial inequality formalized in `PaperLib.Combinatorics.Enumerative.Kazarinoff`).
- **Scope note on non-theorem sections**: Section 3 (`Tables 1–2`) reports floating-point numerical examples illustrating Theorems 1.1 and 1.3 (beyond the analytic bound for $R_4(n)$ at $n \ge 116$, which is formally proved), and Section 4 (`Concluding remarks`) contains informal open discussion with no formal claims. For Theorem 1.3, both domain-guarded statements using the real Lambert branch threshold $\nu_M(C)$ and unconditional statements for all $C > 0$ using `nuExtended` are proved (see `## Formalization Notes`).

## Module & Section Mapping

| Module | Paper Section / Content | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2402_07115.lean`](Papers/arxiv_2402_07115/) | Top-level export module | Re-exports all eight submodules |
| [`LambertWNeg.lean`](Papers/arxiv_2402_07115/LambertWNeg.lean) | §1, §2 (Lambert $W_{-1}$ branch) | `lambertWNeg`, `lambertWNeg_mul_exp`, `lambertWNeg_le_iff`, `le_lambertWNeg_iff`, `isEquivalent_lambertWNeg_log_neg` |
| [`Defs.lean`](Papers/arxiv_2402_07115/Defs.lean) | §1 (`\eqref{eq5}`, `\eqref{eq8}`, $\nu_N$), §2 (`lemma1`, `\eqref{eq7}`) | `coeffC`, `tildeCoeff`, `remainderR`, `remainderRHat`, `nuArg`, `nu`, `nuExtended`, `strictAnti_abs_coeffC` |
| [`GeneratingFunction.lean`](Papers/arxiv_2402_07115/GeneratingFunction.lean) | §1 (`\eqref{eq4}` conv.), §2 (line 204), App. A (`\eqref{eq10}`) | `hasSum_generatingFunction_complex`, `hasSum_generatingFunction_real`, `hasSum_coeffC_div_rpow_eq`, `summable_coeffC_div_rpow` |
| [`SmallNCheck.lean`](Papers/arxiv_2402_07115/SmallNCheck.lean) | §2 (`lemma3`, $1 \le n \le 36$ DP verification) | `abs_leading_sub_rademacherLead_le_of_le_thirtySix` |
| [`RademacherBound.lean`](Papers/arxiv_2402_07115/RademacherBound.lean) | §1 (`\eqref{eq3}`), §2 (`lemma3`, $n \ge 1$ bound) | `rademacherKloosterman`, `rademacher_hasSum_partition`, `mu`, `rademacherLead`, `abs_leading_sub_rademacherLead_le` |
| [`CoefficientAsymptotics.lean`](Papers/arxiv_2402_07115/CoefficientAsymptotics.lean) | §1 ($\nu_N$ asymp.), §2 (`lemma2`), App. A (`\eqref{eq11}`, `\eqref{eq12}`) | `abs_coeffC_two_mul_le`, `abs_coeffC_two_mul_add_one_le`, `one_sub_sum_le_prod_one_sub`, `isEquivalent_coeffC_two_mul`, `isEquivalent_coeffC_two_mul_add_one`, `isEquivalent_nu` |
| [`MainBounds.lean`](Papers/arxiv_2402_07115/MainBounds.lean) | §1 (`\eqref{eq1}`, `\eqref{eq4}`, `thm1`--`thm3`, $R_4$), §2 (`lemma3`) | `abs_remainderRHat_le`, `exists_theta_remainderR`, `remainderR_two_mul_bounds`, `remainderR_two_mul_add_one_bounds`, `remainderR_two_mul_bounds_explicit`, `remainderR_two_mul_bounds_of_nu_le`, `remainderR_two_mul_bounds_of_nuExtended_le`, `nu_four_eq`, `remainderR_four_bounds_of_le`, `remainderR_isBigO`, `isEquivalent_card_partition` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2402_07115/ErrataCounterexamples.lean) | §1 (line 38, $\nu_N$ domain & `thm3`), §2 (lines 283--295) | `nuArg_one_one_lt_neg_exp_neg_one`, `nuArg_two_five_lt_neg_exp_neg_one`, `exists_pos_C_nuArg_lt_neg_exp_neg_one`, `remainderR_one_domain_sharpness`, `generatingFunction_line38_ne_at_zero`, `partitionSeries_ne_posIndexSeries` |
| [`PaperLib/Combinatorics/Enumerative/Kazarinoff.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/Kazarinoff.lean) | §2 (`lemma2`), App. A (Kazarinoff central binomial bound) | `Nat.centralBinom_lt_four_pow_div_sqrt_pi_add_quarter`, `Nat.centralBinom_isEquivalent_four_pow_div_sqrt_pi_mul` |
