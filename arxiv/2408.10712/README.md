# Perrin numbers that are palindromic concatenations of two repdigits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Herbert Batte and Prosper Kaggwa, *Perrin numbers that are palindromic concatenations of two repdigits* (`arXiv:2408.10712v1`).

## Source & Attribution

- **Title**: *Perrin numbers that are palindromic concatenations of two repdigits*
- **Author(s)**: Herbert Batte, Prosper Kaggwa
- **Copyright**: Copyright © 2024 Herbert Batte, Prosper Kaggwa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10712v1 (`arXiv:2408.10712v1`); DOI: https://doi.org/10.5281/zenodo.13886753; Published (math.NT, DOI 10.5281/zenodo.13886753)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Author(s)**: Google DeepMind
- **Formalization License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, lemmas, reductions, and the main theorem (Theorem 1.1) of `arXiv:2408.10712v1` inside `namespace Papers.arxiv_2408_10712`.

- **Reduction and computation verification**: The reduction lemmas of Dujella–Pethő (`nat_le_of_dujellaPetho_pow10` in `BakerDavenportSteps.lean`) and Guzmán Sánchez–Luca (`lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat` in `MatveevBounds.lean`) are proved directly inside this formalization, combined with Matveev's linear-forms-in-logarithms bound (`PaperLib.Real.mul_log_sub_log_lt_of_matveev` from `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`), and all numerical computations (including the low range $n \le 700$, 68-digit continued-fraction certification of $\tau = \log 10 / \log \alpha$, and all 1,957 non-degenerate Step 2 Baker–Davenport triples) are certified directly inside Lean.
- **Minor source discrepancies**: See [Formalization Notes](#formalization-notes) for documented minor typos in the source preprint (notably the printed Cardano formula and SageMath convergent using $31/24$ in place of the plastic constant $\alpha$, the reversed inequality direction in the printed statement of Lemma 2.2, and degenerate homogeneous reduction cases), together with their formal counterexample witnesses and corrected proofs.

## Axioms

All declarations in `Papers.arxiv_2408_10712` depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one `PaperLib` megatheorem:

- `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev's lower bound for linear forms in logarithms, invoked via `PaperLib.Real.mul_log_sub_log_lt_of_matveev` in `MatveevBounds.lean`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2408_10712/Defs.lean` | Perrin sequence `perrin`, base-10 palindromic concatenations `palindromicRepdigitConcat` (built on `Nat.repunit 10`), `IsPalindromicConcatTwoRepdigits`, `IsPalindromicTwoBlockConcat`, `IsPerrinSolution`, equation (2.2), characteristic polynomial `perrinCharPoly`, plastic constant `plasticAlpha`, conjugate roots `plasticBeta`/`plasticGamma`, `perrinError`, and `plasticField`. |
| `Papers/arxiv_2408_10712/Preliminaries.lean` | Algebraic and numerical properties of `plasticAlpha`, `plasticBeta`, `plasticGamma`, Binet formula (`perrin_binet`), error bound (`abs_perrinError_lt`), Lemma 2.1 (`perrin_bounds_of_two_le`), digit-length bound `2 * l + m - 2 < n`, irreducibility of $X^3 - X - 1$, `Module.finrank ℚ plasticField = 3`, `NumberField.absLogHeight₁ plasticAlpha = Real.log plasticAlpha / 3`, Galois embedding $\sigma : \alpha \mapsto \beta$, non-rationality of $\alpha^n$, and counterexample witnesses for the source discrepancies. |
| `Papers/arxiv_2408_10712/LogBounds.lean` | Elementary $\operatorname{atanh}$ Taylor bounds, 68-digit certified rational bracket for $\tau = \log 10 / \log \alpha$, elementary unimodular continued-fraction prefix theorem yielding homogeneous lower bounds on $|y\tau - x|$ up to $M_1 = 2.1 \cdot 10^{31}$ and $M_2 = 7 \cdot 10^{16}$, and a computable scale-$10^{28}$ binary-reduction logarithm bracket `logBracket` with soundness proof. |
| `Papers/arxiv_2408_10712/LowRange.lean` | Linear-time Perrin generator and kernel-verified check of Section 3.1 ($n \le 700$): `perrin_low_range_iff` ($P_n$ is a palindromic concatenation iff $n = 11$) and `no_perrin_solution_le_700` (no strict $\ell, m \ge 1$ solutions for $n \le 700$). |
| `Papers/arxiv_2408_10712/MatveevBounds.lean` | Inequalities (3.1), (3.3), (3.5), nonvanishing of $\Gamma, \Gamma_1, \Gamma_2$, Lemma 3.1 (`lemma_lbound`), Lemma 3.2 (`lemma_mbound` plus iterated bound `mbound_of_l_le_36`), Lemma 3.3 (`lemma_nbound` via Guzmán Sánchez–Luca), and unified bound `two_mul_add_le_M1_of_eq`. |
| `Papers/arxiv_2408_10712/BakerDavenportSteps.lean` | Log-linearization bounds, Steps 1–3 linear forms, two-stage Baker–Davenport / Dujella–Pethő and homogeneous continued-fraction reductions (`step1_bound_of_M1`, `step1_bound_of_M2`, `step2_bound_of_M2`), and contradiction `no_solution_of_digit_length_le_72` for $n > 700$. |
| `Papers/arxiv_2408_10712/MainTheorem.lean` | Main Theorem 1.1 (`theorem_1_1`, `perrin_palindromic_concat_iff`, `theorem_1_1_two_block`, `perrin_two_block_palindromic_concat_iff`, `no_perrin_strict_three_block_solution`) and non-vacuity witness `theorem_1_1_witness`. |

## Formalization Notes

The following minor discrepancies were identified in the compiled LaTeX source `main.tex` of `arXiv:2408.10712v1` (Herbert Batte and Prosper Kaggwa, *Perrin numbers that are palindromic concatenations of two repdigits*). Each item is locally repairable, and the main theorem (Theorem 1.1) and all intermediate bounds (Lemmas 2.1, 3.1, 3.2, and 3.3) hold in full after repair.

1. **Cardano formula for $\alpha, \beta$ and SageMath convergent $p_{87}/q_{87}$ (`main.tex:91-97`, `main.tex:405`, and Appendices 2–4 at `main.tex:577-579, 620-622, 665-667`)**:
   - **Discrepancy**: The preprint writes $r_1 = (31 + \sqrt{69})/8$, $r_2 = (31 - \sqrt{69})/8$, and $\alpha = (r_1 + r_2)/6$ (and writes denominator $6$ instead of $12$ in the Cardano formula for $\beta$ at `main.tex:91`), which simplifies $\alpha$ to the rational number $31/24 \approx 1.29167$. This value does not satisfy the characteristic equation $\phi(\alpha) = \alpha^3 - \alpha - 1 = 0$ or the printed estimate $1.32 < \alpha < 1.33$. Because the same expression appears in Appendices 2–4, the reported convergent $p_{87}/q_{87} \approx 8.9968145$ at `main.tex:405` is a convergent of $\log 10 / \log(31/24)$ rather than of $\tau = \log 10 / \log \alpha \approx 8.1884373$.
   - **Formal counterexample**: `Papers.arxiv_2408_10712.cardano_typo_not_root` in `Preliminaries.lean` proves $(31/24)^3 - (31/24) - 1 \ne 0$ and $31/24 < 1.32$ under standard Lean axioms.
   - **Repair**: Using the correct Cardano radical $r_1 = \sqrt[3]{108 + 12\sqrt{69}}$, $r_2 = \sqrt[3]{108 - 12\sqrt{69}}$ (so $\alpha = (r_1 + r_2)/6 \approx 1.324718$ is the unique real root of $x^3 - x - 1 = 0$), all numerical estimates, Lemmas 2.1, 3.1, 3.2, and 3.3, and the Baker–Davenport reduction with convergents of the true $\tau = \log 10 / \log \alpha$ go through and yield Theorem 1.1.

2. **Reversed inequality in the statement of Lemma 2.2 (`main.tex:197`)**:
   - **Discrepancy**: Lemma 2.2 (citing Dujella–Pethő, Lemma 5) states that there is no solution in positive integers $m, n, k$ with $\frac{\log(Aq/\varepsilon)}{\log B} \ge k$ and $m < M$. The inequality on $k$ is printed in the reverse direction: the Baker–Davenport / Dujella–Pethő lemma rules out solutions with $k \ge \frac{\log(Aq/\varepsilon)}{\log B}$ (so every solution satisfies $k < \frac{\log(Aq/\varepsilon)}{\log B}$).
   - **Formal counterexample**: `Papers.arxiv_2408_10712.dujellaPetho_reversed_ineq_counterexample` in `Preliminaries.lean` exhibits an explicit irrational witness $\tau = \sqrt{2}$ with its genuine fourth continued-fraction convergent $p_4 / q_4 = 41 / 29$ ($q_4 = 29 > 6 \cdot 2 = 12$) and $\mu = 1/2, A = 1, B = 2, M = 2, m = 1, n = 2, k = 1$, satisfying every hypothesis of Lemma 2.2 together with $k \le \log(Aq/\varepsilon)/\log B$ and $0 < |m\tau - n + \mu| < A B^{-k}$, under standard Lean axioms.
   - **Repair**: The reduction uses the correct direction $k \ge \log(Aq/\varepsilon)/\log B$ via `nat_le_of_dujellaPetho_pow10` in `BakerDavenportSteps.lean`.

3. **Degenerate homogeneous cases in Section 3.3 (`main.tex:401, 407, 423, 441`)**:
   - **Discrepancy**: In Step 1 of the reduction (`main.tex:401`), when $d_1 = 9$, the shift $\mu(9) = \log(9/9)/\log \alpha = 0$ gives $\|\mu q\| = 0$ and hence $\varepsilon = \|\mu q\| - M\|\tau q\| \le 0$, so inhomogeneous Lemma 2.2 does not apply directly; similarly in Step 2 (`main.tex:423`) when $(d_1, d_2, \ell) = (1, 0, 1)$ (giving $\mu = 0$) or $d_1 = d_2 = 9$ (giving $\mu = \ell \tau$).
   - **Repair**: These degenerate cases reduce to the homogeneous approximation inequality $|y \tau - n| < A B^{-k}$, which is handled rigorously via the unimodular continued-fraction prefix lower bounds `tau_hom_bound_M1` and `tau_hom_bound_M2` in `LogBounds.lean` and `BakerDavenportSteps.lean`.

4. **Strict block lengths $\ell, m \ge 1$ in (1.1) vs. the solution $P_{11} = 22$ (`main.tex:72, 79, 211`)**:
   - **Clarification**: Every base-10 integer of the form $\overline{d_1^\ell d_2^m d_1^\ell}$ with $\ell \ge 1$ and $m \ge 1$ has $2\ell + m \ge 3$ decimal digits, so equation (1.1) has no Perrin number solutions with $\ell \ge 1$ and $m \ge 1$ (proved in `no_perrin_strict_three_block_solution`). The unique solution $P_{11} = 22$ of Theorem 1.1 arises when $m = 0, \ell = 1, d_1 = 2$ (equivalently, as the literal palindromic concatenation $\overline{2}\,\overline{2}$ of two single-digit repdigits), which is covered by `theorem_1_1` and `theorem_1_1_two_block`.

5. **Minor typographical slips in intermediate displays**:
   - `main.tex:131` writes $P_n > 10^{2\ell+m}$ (immediately corrected on `main.tex:133` to $10^{2\ell+m-1}$).
   - `main.tex:140` lists five of the six elements of $S_3$ (omitting the $3$-cycle $(\alpha\gamma\beta)$).
   - `main.tex:175` writes $e^\Gamma - 1$ for $e^\Lambda - 1$, and `main.tex:257, 318, 369` write $\log \Gamma$ for $\log |\Gamma|$.
   - `main.tex:295` inverts the rational expression from `main.tex:291` and drops the factor $10^{\ell+m}$; applying $\sigma$ to `main.tex:291` gives $|\sigma(\alpha^n)| = |\beta|^n < 1 < \frac{(d_1 \cdot 10^\ell - (d_1 - d_2)) \cdot 10^{\ell+m}}{9}$ as intended.
   - `main.tex:397` prints $+\log(9/d_1)/\log \alpha$ for $+\log(d_1/9)/\log \alpha$ (immediately corrected on `main.tex:401`).
