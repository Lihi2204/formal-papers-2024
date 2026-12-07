# Coefficient bounds for starlike functions associated with Gregory coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Molla Basir Ahamed and Sanju Mandal, *"Coefficient bounds for starlike functions associated with Gregory coefficients"* (`arXiv:2412.09127v1`, 2024).

## Formalization Notes

The notes below record discrepancies found in the compiled LaTeX source `San-Aha-25-04-2024.tex` (`arXiv:2412.09127v1`) during formalization.

### 1. Theorem 3.1 (`San-Aha-25-04-2024.tex`, lines 412–422): sign in the $\mu > 4/3$ branch

- **Printed statement**: In Theorem 3.1 (lines 414–420), the upper bound on $|a_3 - \mu a_2^2|$ for $f \in \mathcal{S}^*_G$ in the third case $\mu > 4/3$ is printed as
  $$|a_3 - \mu a_2^2| \le \frac{1}{12}(1 - 3\mu), \qquad \mu > \frac{4}{3}.$$
- **Note**: For every $\mu > 4/3$, the printed right-hand side satisfies $\frac{1}{12}(1 - 3\mu) < -\frac{1}{4} < 0$, whereas the left-hand side $|a_3 - \mu a_2^2|$ is nonnegative. In Case 3 of the proof immediately below (lines 440–443), the authors correctly derive $|c_2 - v c_1^2| \le 4v - 2 = \frac{2(3\mu - 1)}{3}$, which yields $\frac{1}{8} \cdot \frac{2(3\mu - 1)}{3} = \frac{1}{12}(3\mu - 1)$, matching $|a_3 - \mu a_2^2| = \frac{1}{12}|1 - 3\mu|$ in the sharpness check (line 453).
- **Formal counterexample**: `Papers.arxiv_2412_09127.exists_counterexample_printed_feketeSzego_gt_four_thirds` in `Papers/arxiv_2412_09127/FeketeSzegoZalcman.lean` constructs the extremal function $f_2 = \mathrm{gregoryExtremal}\ 1 \in \mathcal{S}^*_G$ ($a_2 = 1/2$, $a_3 = 1/12$) at $\mu = 2 > 4/3$, where $|a_3 - 2 a_2^2| = 5/12 > -5/12 = \frac{1}{12}(1 - 3 \cdot 2)$.
- **Amended formalization**: `Papers.arxiv_2412_09127.gregoryFeketeSzegoBound` uses `(3 * μ - 1) / 12` for $\mu > 4/3$; the sharp bound is proved in `Papers.arxiv_2412_09127.norm_feketeSzego_le` and attained on `gregoryExtremal 1` in `Papers.arxiv_2412_09127.norm_feketeSzego_gregoryExtremal_one`.

## Source & Attribution

- **Title**: *Coefficient bounds for starlike functions associated with Gregory coefficients*
- **Author(s)**: Molla Basir Ahamed, Sanju Mandal
- **Copyright**: Copyright © 2024 Molla Basir Ahamed, Sanju Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.09127 (`arXiv:2412.09127v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, intermediate lemma, theorem, corollary, and sharpness witness of `arXiv:2412.09127v1` (from `\begin{document}` through `\end{document}`) is formalized inside `namespace Papers.arxiv_2412_09127` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems. All definitions build directly on the canonical univalent-function carriers `Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.IsSchwarzMap`, `Complex.IsSubordinate`, `Complex.IsNormalizedCaratheodory`, `Complex.IsMaMindaStarlike`, and `Complex.logCoeff` in `PaperLib.Analysis.UnivalentFunctions`, together with `Complex.taylorCoeffZero` in `PaperLib.Analysis.Prestarlike.Basic`.

One sign discrepancy in the displayed third branch of Theorem 3.1 for $\mu > 4/3$ is amended to match Case 3 of the paper's proof, with a formal counterexample to the printed expression documented in `## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_09127.lean` | Paper export umbrella | Re-exports all five modules below |
| `Papers/arxiv_2412_09127/GregoryStarlike.lean` | Section 1: Gregory generating function $\Psi(z) = z/\log(1+z) = \sum_{n=0}^{\infty} G_n z^n$, class $\mathcal{S}^*_G$, Carathéodory coefficient bridge, rotation covariance, extremal family $f_n$ | `gregoryPsi`, `gregoryCoeff`, `taylorCoeffZero_gregoryPsi`, `hasSum_gregoryCoeff_mul_pow_gregoryPsi`, `IsGregoryStarlike`, `IsGregoryStarlike.exists_isNormalizedCaratheodory_taylorCoeffZero`, `rotateFun`, `gregoryExtremal`, `isGregoryStarlike_gregoryExtremal` |
| `Papers/arxiv_2412_09127/DiscQuadraticBound.lean` | Section 2, Lemma 2.2 (Cho–Kim–Sugawa disc quadratic bound $Y(A,B,C)$) | `choKimSugawaY`, `choKimSugawaR`, `norm_add_mul_add_mul_sq_add_one_sub_norm_sq_le_choKimSugawaY`, `choKimSugawaY_of_mul_nonneg`, `choKimSugawaY_of_mul_neg` |
| `Papers/arxiv_2412_09127/CaratheodoryFunctionals.lean` | Section 4, Lemma 4.1 (Ravichandran–Verma fourth-order bound) & Lemma 4.2 (Ali third-order bound) on $\mathcal{P}$ | `norm_ravichandranVerma_functional_le`, `norm_ali_cubic_functional_le` |
| `Papers/arxiv_2412_09127/LogarithmicHankel.lean` | Section 2: logarithmic coefficients $\gamma_1, \gamma_2, \gamma_3$, $H_{2,1}(F_f/2)$, Lemma 2.1 (Libera–Złotkiewicz parameterization + all 3 extremal uniqueness characterizations), Theorem 2.1 ($|H_{2,1}(F_f/2)| \le 1/64$ + sharpness) | `logCoeff_one_eq_taylorCoeffZero`, `logCoeff_two_eq_taylorCoeffZero`, `logCoeff_three_eq_taylorCoeffZero`, `logHankel21`, `exists_liberaZlotkiewicz_tau_repr`, `caratheodoryExtremalThree`, `eqOn_caratheodoryExtremalThree_of_coeff`, `norm_logHankel21_le`, `exists_isGregoryStarlike_norm_logHankel21_eq` |
| `Papers/arxiv_2412_09127/FeketeSzegoZalcman.lean` | Section 3 (Lemma 3.1, Theorem 3.1 + sharpness + printed-branch counterexample, Corollary 3.1) & Section 4 (Theorem 4.1 + sharpness, Theorem 4.2 + sharpness) | `norm_caratheodory_feketeSzego_real_le`, `norm_caratheodory_feketeSzego_eq_iff_of_lt_zero_or_gt_one`, `norm_caratheodory_feketeSzego_eq_iff_of_pos_of_lt_one`, `gregoryFeketeSzegoBound`, `norm_feketeSzego_le`, `exists_isGregoryStarlike_norm_feketeSzego_eq`, `exists_counterexample_printed_feketeSzego_gt_four_thirds`, `norm_taylorCoeffZero_three_sub_sq_two_le`, `norm_zalcman_three_le`, `norm_generalizedZalcman_two_three_le` |
