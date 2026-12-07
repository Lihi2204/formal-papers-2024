# Isomorphisms between random $d$-hypergraphs (`arXiv:2405.04670v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Théo Lenoir, *Isomorphisms between random $d$-hypergraphs*, `arXiv:2405.04670v1` (submitted 2024-05-07).

## Formalization Notes

Formalization notes and source discrepancies for Théo Lenoir, *Isomorphisms between random $d$-hypergraphs*, `arXiv:2405.04670v1` (2024-05-07):

None.

## Source & Attribution

- **Title**: *Isomorphisms between random $d$-hypergraphs*
- **Author(s)**: Théo Lenoir
- **Copyright**: Copyright © 2024 Théo Lenoir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04670 (`arXiv:2405.04670v1`, 2024-05-07); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, and sharpness remark in Sections 1–3 of `arXiv:2405.04670v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, imported megatheorems, or conditional open-conjecture hypotheses. Section 4 (*Remaining questions*) of the preprint consists solely of informal open-problem discussion and carries no formal statements. All paper-specific declarations reside inside `namespace Papers.arxiv_2405_04670`.

## Mathematical Overview

Given an integer $d \ge 3$ and a sequence of positive vertex counts $(N_2(N_1))_{N_1 \ge 1}$ with $N_1 \ge N_2(N_1)$, let $\Gamma_1$ and $\Gamma_2$ be independent uniform random $d$-hypergraphs on $N_1$ and $N_2(N_1)$ vertices (`TauCeti.UniformHypergraph d (Fin N₁)` and `TauCeti.UniformHypergraph d (Fin (N₂ N₁))`), where each $d$-element subset is included independently with probability $1/2$ (`uniformHypergraphMeasure`).

For a $d$-hypergraph $G = (V, E)$ and an injective $k$-tuple $I \in \mathcal{A}_{V, k}$ (`Fin k ↪ V`), `induceTuple G I` ($G_I$) denotes the induced $d$-hypergraph on `Fin k` whose hyperedges are the $d$-subsets $J \subseteq \mathrm{Fin}\,k$ with $I(J) \in E$. Two hypergraphs $G_1, G_2$ share a common induced subhypergraph of size $k$ (`HasCommonInducedSubgraph G₁ G₂ k`) iff $\exists I, J,\ G_{1, I} = G_{2, J}$ (equivalently, both admit induced embeddings of a common $d$-hypergraph on $k$ vertices), and `largestCommonInducedSize G₁ G₂` denotes the largest such $k$. In particular, `largestCommonInducedSize G₁ G₂ = |V₂|` iff $G_2$ embeds as an induced subhypergraph into $G_1$ (`TauCeti.UniformHypergraph.IsInducedEmbed`).

Setting $N = \sqrt{N_1 N_2}$, $a = \frac{2}{\log 2} d!$, and counting common induced $\ell$-tuples via

$$
W = \left|\left\{(I, J) \in \mathcal{A}_{N_1, \ell} \times \mathcal{A}_{N_2, \ell} : \Gamma_{1, I} = \Gamma_{2, J}\right\}\right|,
$$

the formalization establishes:

1. **First-moment upper tail (`FirstMoment.lean`)**: asymptotic expansion of $U_{\alpha, N_1} = 2 \log N - \frac{(\alpha \ell - 1)\cdots(\alpha \ell - (d - 1))}{d!} \log 2$ for $\ell = (a \log N)^{1/(d - 1)} + \beta_{N_1}$ with $(\beta_{N_1})$ bounded, exact and asymptotic evaluation of $\mathbb{E}[W]$, and Markov's inequality showing that w.h.p. `largestCommonInducedSize` is at most $\lfloor x_{N_1} + \varepsilon_{N_1}\rfloor$ whenever $\varepsilon_{N_1}$ is bounded and $\varepsilon_{N_1} \gg (\log N)^{-1/(d - 1)}$, where

   $$
   x_{N_1} = \left(d! \log_2(N_1 N_2(N_1))\right)^{\frac{1}{d - 1}} + \frac{d}{2}.
   $$

2. **Second-moment overlap decomposition & Paley–Zygmund lower tail (`Overlap.lean`, `SecondMoment.lean`)**: decomposition $\mathbb{E}[W^2] = S_0 + \sum_{m=1}^\ell S_m$ by vertex-image overlap $|B \cap D| = m$, conditional independence and vertex-relabelling reduction via the three-event factorization $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$ and self-overlap sums $T_m$, discrete convexity of $j \mapsto -2 j \log N + \binom{j}{d} \log 2$ yielding the asymptotic upper bound on $\mathbb{E}[W^2]$, and Paley–Zygmund concentration showing that w.h.p. `largestCommonInducedSize` is at least $\lfloor x_{N_1} - \varepsilon_{N_1}\rfloor$ whenever $\varepsilon_{N_1} \gg (\log \log N) / (\log N)^{1/(d - 1)}$ and $N_2(N_1) \ge \lfloor x_{N_1} - \varepsilon_{N_1}\rfloor$ eventually.

3. **Two-point concentration, phase transition, and threshold sharpness (`MainTheorem.lean`)**:
   - **Item 1 (comparable / supercritical regime)**: if $\liminf_{N_1 \to \infty} \frac{\log_2 N_2(N_1)}{(\log_2 N_1)^{1 - 1/(d - 1)}} > 0$ (formulated in `EReal` so unbounded ratios such as $N_2(N_1) = N_1$ evaluate to $+\infty > 0$), then w.h.p. `largestCommonInducedSize` equals either $\lfloor x_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$ or $\lfloor x_{N_1} + (\log_2 N_1)^{-1/d}\rfloor$.
   - **Item 2a (subcritical two-point concentration)**: if $\log_2 N_2(N_1) = o((\log_2 N_1)^{1 - 1/(d - 1)})$ and $N_2(N_1) > \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$ eventually, where $y_{N_1} = (d! \log_2 N_1)^{1/(d - 1)} + d/2$, then there exists a positive sequence $\mu_{N_1} \to 0$ such that w.h.p. `largestCommonInducedSize` equals either $\lfloor y_{N_1} - \mu_{N_1}\rfloor$ or $\lfloor y_{N_1} + \mu_{N_1}\rfloor$.
   - **Item 2b (subcritical induced-inclusion phase)**: if $N_2(N_1) \le \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$ eventually, then w.h.p. $\Gamma_2$ embeds as an induced subhypergraph into $\Gamma_1$.
   - **Random-variable transfer & sharpness**: all three regimes are proved both on the canonical product space `pairMeasure` and for arbitrary sequences of probability spaces $(\Omega_{N_1}, P_{N_1})$ carrying independent uniform random $d$-hypergraphs via `ProbabilityTheory.HasLaw` and `ProbabilityTheory.IndepFun`. At $N_2(N_1) = \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor + 2$, w.h.p. $\Gamma_2$ is not an induced subhypergraph of $\Gamma_1$.

## Section-to-Module Mapping

| Source section (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1.1–1.2 (Definition 1.2, hypergraph probability law, scale parameters) | `Papers/arxiv_2405_04670/Defs.lean` | `edgeBoolEquiv`, `induceTuple`, `HasCommonInducedSubgraph`, `largestCommonInducedSize`, `largestCommonInducedSize_eq_right_iff_isInducedEmbed`, `uniformHypergraphMeasure`, `pairMeasure`, `hasLaw_pair_of_indepFun`, `commonTupleCount`, `geomMeanSize`, `scaleConst`, `targetX`, `targetY` |
| Section 2 (Lemmas 2.1–2.3: $U_{\alpha, N_1}$ expansion, $\mathbb{E}[W]$ asymptotics, first-moment upper bound) | `Papers/arxiv_2405_04670/FirstMoment.lean` | `exponentU`, `exponentU_asymptotic`, `exponentU_one_asymptotic`, `integral_commonTupleCount_eq`, `descFactorial_div_pow_bounds`, `first_moment_asymptotic`, `tendsto_prob_hasCommonInducedSubgraph_upper_zero`, `tendsto_prob_largestCommonInducedSize_le_floor_add` |
| Section 3, lines 305–369 ($\mathbb{E}[W^2] = S_0 + \sum S_m$, $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$ factorization, $T_m$ bound) | `Papers/arxiv_2405_04670/Overlap.lean` | `tupleImage`, `overlapTerm`, `integral_commonTupleCount_sq_eq_sum_overlapTerm`, `overlapTerm_zero_eq`, `overlapTerm_zero_le`, `selfOverlapSum`, `overlapTerm_eq`, `overlapTerm_le`, `selfOverlapSum_le`, `integral_commonTupleCount_sq_le_algebraic` |
| Section 3, lines 298–300 & 370–430 (Lemma 3.1 asymptotic bound on $\mathbb{E}[W^2]$, Lemma 3.2 Paley–Zygmund lower bound) | `Papers/arxiv_2405_04670/SecondMoment.lean` | `second_moment_upper_bound`, `div_integral_sq_le_pairMeasure_hasCommonInducedSubgraph`, `tendsto_prob_hasCommonInducedSubgraph_lower_one`, `tendsto_prob_largestCommonInducedSize_ge_floor_sub` |
| Section 1.1 & Section 3, lines 131–145 & 432–457 (Theorem 1.1, threshold sharpness, concrete regime witnesses) | `Papers/arxiv_2405_04670/MainTheorem.lean` | `pairMeasure_real_isInducedEmbed_antitone_right`, `tendsto_prob_largestCommonInducedSize_two_point_of_liminf_pos`, `exists_tendsto_prob_largestCommonInducedSize_two_point_of_isLittleO`, `tendsto_prob_isInducedEmbed_of_eventually_le`, `grosthm_part2`, `grosthm_rv_part1`, `grosthm_rv_part2a`, `grosthm_rv_part2b`, `grosthm_rv`, `tendsto_prob_not_isInducedEmbed_at_threshold_add_two`, `diagonal_regime_two_point_concentration`, `exists_subcritical_two_point_and_non_inclusion_regime`, `exists_growing_subcritical_inclusion_regime` |
| Top-level paper umbrella | `Papers/arxiv_2405_04670.lean` | Re-exports `Defs`, `FirstMoment`, `Overlap`, `SecondMoment`, and `MainTheorem` |
