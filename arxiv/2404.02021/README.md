# On Off-Diagonal Hypergraph Ramsey Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of David Conlon, Jacob Fox, Benjamin Gunby,
Xiaoyu He, Dhruv Mubayi, Andrew Suk, and Jacques Verstraëte, *On Off-Diagonal Hypergraph Ramsey
Numbers* (`arXiv:2404.02021`, International Mathematics Research Notices 2025, DOI
`10.1093/imrn/rnaf122`).

All definitions, lemmas, propositions, claims, theorems, and corollaries compiled in
`main.tex` are formalized inside `namespace Papers.arxiv_2404_02021`
on canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms,
with two minor boundary-case repairs documented in `## Formalization Notes` below. The four open
conjectures from Section 4 are also stated faithfully as `Prop` definitions in `Defs.lean`.

## Source & Attribution

- **Title**: *On Off-Diagonal Hypergraph Ramsey Numbers*
- **Author(s)**: David Conlon, Jacob Fox, Benjamin Gunby, Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte
- **Copyright**: Copyright © 2025 David Conlon, Jacob Fox, Benjamin Gunby, Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02021 (`arXiv:2404.02021v1`); DOI: https://doi.org/10.1093/imrn/rnaf122; International Mathematics Research Notices
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2404_02021.lean` — Root re-export umbrella for the package.
- `Papers/arxiv_2404_02021/Defs.lean` — Core definitions on `TauCeti.UniformHypergraph`
  (`Knnn`, `K1nn`, `Kn3`, `ramsey3`, `linkHypergraph`, `linkCycle`, `OrientedThreeGraph`,
  `IsPairHom`, `mpairOrd`, `mpair`, `HasBergeCycle`, `IsBergeAcyclic`, `IsAvoidable`,
  `Is123Inducible`, `pairColoring`, `pairRamseyNumber`, `stepDelta`, `steppingUpColoring`,
  `minEdgesChromaticAtLeast`) and the four Section 4 open conjectures
  (`PairConstructionComplexityConjecture`, `ExponentialHypergraphRamseyConjecture`,
  `CliquePolynomialExponentConjecture`, `LinearHypergraphRamseyConjecture`).
- `Papers/arxiv_2404_02021/Avoidability.lean` — Pair-density API, Lemma 2.7
  (`card_supportVerts_le_two_mul_card_edges_add_one`,
  `card_supportVerts_eq_two_mul_card_edges_add_one_iff`,
  `hasBergeCycle_of_shadow_cycle_ge_four`), Lemma 2.1 (`isAvoidable_iff_one_half_le_mpair`),
  Lemma 2.2 (`is123Inducible_iff_mpair_eq_one_third`), Lemma 4.5 (`linkPath_123_alternating`),
  and Proposition 4.4 (`exists_one_third_lt_mpair_lt_one_half`).
- `Papers/arxiv_2404_02021/CycleAvoidability.lean` — Lemma 2.8
  (`tightCycleWalk_no_long_cycle_and_no_reverse`), Proposition 2.6 (`mpair_tightCycle_*`,
  including `n = 4` counterexample `mpair_tightCycle_four`), Lemma 2.10 (`linkCycleWalk_bipartite`),
  and Proposition 2.9 (`mpair_linkCycle_eq_one_third_of_even`, `mpair_linkCycle_eq_one_half_of_odd`).
- `Papers/arxiv_2404_02021/PairTable.lean` — Good pair-table construction (Lemma 2.4:
  `exists_isGoodPairTable`, `no_red_copy_of_isGoodPairTable`) and Theorem 1.2
  (`ramsey3_Knnn_ge_of_one_third_lt_mpair`).
- `Papers/arxiv_2404_02021/PairRamseyLower.lean` — Section 2.3 counting argument: ordered
  tripartite subset extraction (`exists_ordered_tripartite_sub`), Claim 2 (`card_bad_f_jr_K_le`,
  with sharpness example `exists_counterexample_claim_jr_linear_n`), Claim 1 (`card_slow_step_le`),
  Lemma 2.5 (`card_blue_pair_functions_le`), and `exists_pairColoring_no_blue_Knnn_of_table`.
- `Papers/arxiv_2404_02021/Supersaturation.lean` — Lemma 2.11 (`ramsey3_Knnn_le_K1nn_pow`),
  Lemma 2.12 (`ramsey3_insertEdge_K1nn_le`, `ramsey3_insertEdge_K1nn_poly`), Theorem 1.3
  (`ramsey3_Knnn_le_exp_n_log_n_of_isShadowIncreasing`, `isShadowIncreasing_linkCycle`,
  `isShadowIncreasing_tightCycle`, `not_isShadowIncreasing_tightCycle_four`), and Proposition 4.2
  (`pairRamseyNumber_Knnn_le`, `pairRamseyNumber_Knnn_le_of_two_le`,
  `pairRamseyNumber_one_Knnn_one`, `ramsey3_Knnn_diag_ge`, `pairRamseyNumber_Knnn_subpoly`).
- `Papers/arxiv_2404_02021/SteppingUpProb.lean` — Finite Bernoulli product toolbox
  (`chernoff_lower_tail`, `krivelevich_disjoint_pairs_bound`), Lemma 3.1
  (`exists_pseudorandom_linear_triple_system`), and Lemma 3.2 (`exists_sparse_high_clique_graph`).
- `Papers/arxiv_2404_02021/SteppingUpBase.lean` — `stepDelta` Properties I–II, Claim 3
  (`card_le_choose_of_no_delta_inc_dec`), and Lemma 3.3 (`card_blue_clique_steppingUpColoring_lt`,
  `not_embeds_blue_clique_steppingUpColoring` for all `n ≥ 3`, plus `n = 2` sharpness
  `exists_blue_clique_steppingUpColoring_top` and `n ≥ 2` bound
  `card_blue_clique_steppingUpColoring_le`).
- `Papers/arxiv_2404_02021/SteppingUpRed.lean` — Maximal partition $\mathcal{P}_t$ and absence of
  red copies of $F$ (`not_embeds_red_steppingUpColoring`).
- `Papers/arxiv_2404_02021/SteppingUp.lean` — Theorem 1.4 (`exists_linear_ramsey3_Kn3_gt`) and the
  Bohman–Frieze–Mubayi chromatic-edge corollary (`exists_linear_minEdgesChromaticAtLeast_le`,
  `card_edges_ge_of_not_properColoring`, `exists_linear_minEdgesChromaticAtLeast_bounds`).
- `Papers/arxiv_2404_02021/PairRamseyMain.lean` — Theorem 2.3 (`ramsey3_Knnn_ge_of_isAvoidable`),
  Theorem 1.1 (`ramsey3_Knnn_ge_of_one_half_le_mpair`, `ramsey3_Kn3_ge_of_one_half_le_mpair`),
  matching $2^{\Theta(n \log n)}$ corollaries for odd link cycles and tight cycles, and
  unconditional non-degenerate joint-hypothesis witnesses.

## Formalization Notes

1. **Tight $4$-cycle in Proposition 2.6 (`main.tex:371-374`) and shadow-increasing note (`main.tex:133`), `arXiv:2404.02021`:**
   For $n = 4$, the tight $3$-cycle $C_4^{(3)} = K_4^{(3)}$ has $4$ edges and $6$ shadow pairs
   (so $e(C_4^{(3)}) > |\partial C_4^{(3)}|/2$), and any pair homomorphism sends all $4$ edges to
   distinct oriented triples; hence $m_{\mathrm{pair}}(C_4^{(3)}) = 2/3 \neq 1/2$ even though $3 \nmid 4$
   (`Papers.arxiv_2404_02021.mpair_tightCycle_four`, `mpair_tightCycle_four_ne_one_half`).
   Similarly, $C_4^{(3)}$ cannot be constructed by strictly shadow-increasing edge additions
   (`Papers.arxiv_2404_02021.not_isShadowIncreasing_tightCycle_four`), because any $3$ edges on
   $4$ vertices already cover all $6$ pairs. The sharp statements
   `mpair_tightCycle_eq_one_third_of_dvd` ($n \ge 3$, $3 \mid n$),
   `mpair_tightCycle_eq_one_half_of_not_dvd` ($n \ge 5$, $3 \nmid n$), and
   `one_half_le_mpair_tightCycle_of_not_dvd` (all $n \ge 3$, $3 \nmid n$) are proved in
   `CycleAvoidability.lean`, and Theorem 1.1 still applies to all tight cycles with $3 \nmid n$
   including $n = 4$ (`ramsey3_tightCycle_Knnn_ge`).

2. **Boundary case $p = 1$ in Proposition 4.2 (`main.tex:845-847`), `arXiv:2404.02021`:**
   For $p = 1$, $\log p = 0$ yields $2^{C n \log 1} = 1$, whereas $r^1(K_{n,n,n}^{(3)}) = 3n$
   (`Papers.arxiv_2404_02021.pairRamseyNumber_one_Knnn_one` proves
   $r^1(K_{1,1,1}^{(3)}) = 3 > 1$). Using $\log(2p)$ as in the paper's proof (`main.tex:849, 855`),
   `pairRamseyNumber_Knnn_le` proves $r^p(K_{n,n,n}^{(3)}) \le 2^{C n \log(2p)}$ for all $n, p \ge 1$,
   `pairRamseyNumber_Knnn_le_of_two_le` proves $r^p(K_{n,n,n}^{(3)}) \le 2^{C n \log p}$ for all
   $n \ge 1, p \ge 2$, and `pairRamseyNumber_Knnn_subpoly` proves the full $p = 2^{o(n)}$
   consequence for all $p(n) \ge 1$.
