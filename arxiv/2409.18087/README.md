# Formalization of Underwood–Paillusson (arXiv:2409.18087)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Nicolas G. Underwood, Fabien Paillusson,
> *One and two sample Dvoretzky-Kiefer-Wolfowitz-Massart type inequalities for differing underlying
> distributions*, `arXiv:2409.18087` (2024).

## Scope

This formalization covers all compiled mathematical definitions, lemmas, corollaries, and
propositions of `1.tex` (with one amended statement discrepancy in Lemma 3; see
`## Formalization Notes`), including the deterministic and probabilistic Kolmogorov–Smirnov
inequalities, the Dvoretzky–Kiefer–Wolfowitz–Massart concentration bounds (via
`PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz`), closed-form integral evaluations
and equal-sample-size specializations, and joint non-vacuity witnesses.

- **Non-theorem prose & plot**: Figure 1 (`1.tex:343-350`) is a numerical plot comparing
  $\alpha_1(z)$, $\alpha_2(z)$, $L(z)$, and $2 e^{-2z^2}$, and Section 4 (`1.tex:352-360`) is a
  prose conclusion; neither introduces additional theorem claims.

Note that the formalized probability theorems hold for arbitrary probability measures
$F, G : \mathrm{Measure}\;\mathbb{R}$ (strictly generalizing the paper's standing continuity
assumption on $F$ and $G$), and the two-sample convolution proofs (`lemma2_two_sample_integral_lower`,
`lemma4_one_sided_sum_prob_ge`) work directly with pushforward probability laws via Fubini's
theorem without assuming Lebesgue densities for the Kolmogorov–Smirnov statistics.

## Module Structure

- `Papers/arxiv_2409_18087.lean`: Umbrella module re-exporting all submodules.
- `Papers/arxiv_2409_18087/Defs.lean`: One-sided KS discrepancy `ksPos`, threshold `dkwmThreshold`,
  bounding densities `mu1` and `mu2`, integration domains `omega1` and `omega2`, integral lower
  bound `alpha3`, and closed-form bounds `twoSampleBound1`, `alpha1`, `twoSampleBound2`, `alpha2`.
- `Papers/arxiv_2409_18087/MetricAndOneSample.lean`: Proposition 1 (rate bound and a.s.
  convergence), Lemma 1, Corollary 1, amended Lemma 3, counterexample `lemma3_literal_false`,
  Corollary 2, one-sided DKWM bounds in both signs (lower tail by reflection), and integral
  recastings of two-sided and one-sided DKWM inequalities.
- `Papers/arxiv_2409_18087/Integrals.lean`: Exact FTC evaluations of the 2D Gaussian-type
  integrals over `omega1` and `omega2` (`one_sub_integral_omega1_eq_twoSampleBound1`,
  `two_sub_two_mul_alpha3_eq`) and equal-sample-size specializations (`twoSampleBound1_eq_alpha1`,
  `twoSampleBound2_eq_alpha2`).
- `Papers/arxiv_2409_18087/TwoSample.lean`: Lemma 2, Proposition 2a (general and $m = n$),
  Lemma 4 (both signs), Proposition 2b (general and $m = n$), and joint non-vacuity witness
  `two_sample_hypotheses_nonvacuous`.

## Correspondence with the Paper

| Paper Item (`1.tex`) | Lean Declaration (`Papers.arxiv_2409_18087.*`) |
|:--- |:--- |
| Proposition 1 (`1.tex:113-118`) | `prop1_one_sample_inequality`, `prop1_convergence_ae` |
| Proposition 2a, general $n, m$ (`1.tex:133-140`) | `prop2a_two_sample_inequality` |
| Proposition 2a, $n = m$ (`1.tex:141-146`) | `prop2a_two_sample_inequality_eq` |
| Proposition 2b, general $n, m$ (`1.tex:151-159`) | `prop2b_two_sample_inequality` |
| Proposition 2b, $n = m$ (`1.tex:160-165`) | `prop2b_two_sample_inequality_eq` |
| Lemma 1 (`1.tex:170-175`) | `lemma1_ks_triangle` |
| Corollary 1 (`1.tex:182-187`) | `corollary1_two_sample_prob_inequality` |
| Notation 1 & Eq. (12) (`1.tex:189-201`) | `mu1`, `integral_mu1_eq`, `recast_dkwm_two_sided` |
| Lemma 2 (`1.tex:203-210`) | `lemma2_two_sample_integral_lower` |
| Lemma 3 (`1.tex:239-246`, repaired; see `## Formalization Notes`) | `lemma3_ks_one_sided_bound`, `lemma3_literal_false` |
| Notation 2 & Eq. (21) (`1.tex:290-299`) | `ksPos`, `mu2`, `integral_mu2_eq`, `recast_dkwm_one_sided_pos`, `recast_dkwm_one_sided_neg` |
| Corollary 2 (`1.tex:300-307`) | `corollary2_two_sample_one_sided_prob_inequality` |
| Lemma 4 (`1.tex:308-318`) | `alpha3`, `lemma4_one_sided_sum_prob_ge`, `lemma4_one_sided_sum_prob_ge_symm` |
| Joint non-vacuity of hypotheses | `two_sample_hypotheses_nonvacuous` |

## Formalization Notes

### Lemma 3 (`1.tex:239-246`)

In `arXiv:2409.18087`, the printed statement of Lemma 3 (`1.tex:242-244`) pairs the one-sided
Kolmogorov–Smirnov discrepancies with matching signs:
$$
\bigl|d(F_n, G_m) - d(F, G)\bigr|
\;\le\;
\max\bigl[\sup_x(F_n - F) + \sup_x(G_m - G),\;\sup_x(F - F_n) + \sup_x(G - G_m)\bigr].
$$
As printed, this inequality does not hold in general, even under all standing assumptions of the
paper (distinct continuous underlying cumulative distribution functions $F \neq G$ and finite
empirical distributions $F_n, G_m$).

- **Counterexample (standard Lean axioms)**:
  `Papers.arxiv_2409_18087.lemma3_literal_false` in
  `Papers/arxiv_2409_18087/MetricAndOneSample.lean` constructs continuous probability distributions
  $F = \mathrm{Uniform}(0, 1)$ and $G = \mathrm{Uniform}(1/32, 33/32)$ ($F \neq G$) together with
  two-point samples $x = (1/8, 1/4)$ and $y = (3/4, 7/8)$ ($n = m = 2$). For this choice:
  - $d(F_2, G_2) \ge 1$ (attained at $t = 1/2$) and $d(F, G) \le 1/32$, so
    $|d(F_2, G_2) - d(F, G)| \ge 31/32$;
  - $\sup_x(F_2 - F) \le 3/4$, $\sup_x(G_2 - G) \le 5/32$, $\sup_x(F - F_2) \le 1/8$, and
    $\sup_x(G - G_2) \le 23/32$, so
    $\max\bigl[\sup_x(F_2 - F) + \sup_x(G_2 - G),\;\sup_x(F - F_2) + \sup_x(G - G_2)\bigr] \le 29/32 < 31/32$.

- **Formalization**:
  The proof of Lemma 3 (`1.tex:280-286`, Eq. (20)) and its downstream use in Corollary 2
  (`1.tex:300-307`) actually establish and use the opposite-sign pairing:
  $$
  \bigl|d(F_n, G_m) - d(F, G)\bigr|
  \;\le\;
  \max\bigl[\sup_x(F_n - F) + \sup_x(G - G_m),\;\sup_x(F - F_n) + \sup_x(G_m - G)\bigr].
  $$
  This amended inequality is proved unconditionally under standard Lean axioms in
  `Papers.arxiv_2409_18087.lemma3_ks_one_sided_bound`, and all downstream results
  (Corollary 2, Lemma 4, and Proposition 2b) follow faithfully from it.

## Source & Attribution

- **Title**: *One and two sample Dvoretzky-Kiefer-Wolfowitz-Massart type inequalities for differing underlying distributions*
- **Author(s)**: Nicolas G. Underwood, Fabien Paillusson
- **Copyright**: Copyright © 2024 Nicolas G. Underwood, Fabien Paillusson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.18087 (`arXiv:2409.18087v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
