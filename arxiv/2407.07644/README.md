# Formalization of `arXiv:2407.07644v1` — *Improved bounds for zero-sum cycles in $\mathbb{Z}_p^d$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Improved bounds for zero-sum cycles in $\mathbb{Z}_p^d$*
- **Authors**: Micha Christoph, Charlotte Knierim, Anders Martinsson, and Raphael Steiner (Department of Computer Science, Institute of Theoretical Computer Science, ETH Zürich, Switzerland)
- **Copyright**: Copyright © 2024 Micha Christoph, Charlotte Knierim, Anders Martinsson, and Raphael Steiner (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2407.07644](https://arxiv.org/abs/2407.07644), formalized from staged TeX `arXiv:2407.07644v1` (`main.tex`); published in *Journal of Combinatorial Theory, Series B* (2025), DOI: [https://doi.org/10.1016/j.jctb.2025.03.001](https://doi.org/10.1016/j.jctb.2025.03.001)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided "as-is" without representations or warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2407_07644.lean` and `Papers/arxiv_2407_07644/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. Mathematical definitions, lemmas, theorems, corollaries, and proofs were translated and formalized in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

This directory provides a complete, unconditional, `sorry`-free formalization of `arXiv:2407.07644v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only; zero imported megatheorems and zero unproven conjecture assumptions):

- Every definition, lemma, theorem, and corollary in Sections 1–3 of `main.tex` is formalized directly on `Digraph V`, edge-indexed finite `MultiHypergraph V E`, Mathlib's `Matroid α` (including `Matroid.sum'` and `Matroid.vectorMatroid`), and `Fin d → ZMod p`.
- The cited external additive-basis bound of Alon, Linial, and Meshulam (1991) for $f(p, d)$ (`Additive.additiveBasisNum`) is proved unconditionally under standard Lean axioms in `PaperLib.Combinatorics.Additive.AdditiveBasis` via reduced-polynomial finite-difference degree drop over $\mathbb{F}_p[X_1, \dots, X_d]$.
- Following standard combinatorics convention in `main.tex`, the dimension parameter $d \in \mathbb{N}$ in Section 1 denotes a positive integer ($1 \le d$).

## Section-to-Module Mapping

All paper-specific declarations in `Defs.lean`, `IndependentMatching.lean`, and `MainResult.lean` live in `namespace Papers.arxiv_2407_07644`.

| Source Section & Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 — $\Gamma$-labelled complete digraphs, zero-sum cycles, and $n(\Gamma)$ (`ll. 118–122`) | `Defs.lean` | `isDirectedCycle_loopless_top_iff`, `cycleArcs`, `cycleArcSum`, `IsZeroSumCycle`, `HasZeroSumCycle`, `zeroSumCycleNum`, `exists_hasZeroSumCycle_of_finite` |
| Sec. 1 — Additive bases and $f(p, d)$ (`ll. 128–130, 134`) | `PaperLib/Combinatorics/Additive/AdditiveBasis.lean` | `Additive.IsAdditiveBasis`, `Additive.HasAdditiveBasisProperty`, `Additive.additiveBasisNum`, `Additive.additiveBasisNum_two`, `Additive.additiveBasisNum_mono`, `Additive.additiveBasisNum_le_alm_nat`, `Additive.additiveBasisNum_le_alm_real` |
| Sec. 1 & Sec. 3 — Main Theorem  ($n(\mathbb{Z}_p^d) \le 5d \cdot f(p, d)$, `ll. 131–133, 219–229`) | `Defs.lean`, `MainResult.lean` | `baseCycle`, `shortcutCycle`, `cycleArcSum_shortcutCycle`, `cycleArcSum_eq_sum_triangle_diff`, `orderedTripleHypergraph`, `triangleCoboundary`, `zeroSumCycleNum_zmod_pi_le`, `hasZeroSumCycle_zmod_pi_of_card_ge` |
| Sec. 1 — Corollary ($n(\mathbb{Z}_p^d) = O(pd \log d)$ for primes $p \ge 3$, `ll. 135–137`) | `MainResult.lean` | `zeroSumCycleNum_zmod_pi_le_alm_nat`, `zeroSumCycleNum_zmod_pi_le_alm_real`, `zeroSumCycleNum_zmod_pi_le_fifteen_mul_log`, `zeroSumCycleNum_zmod_pi_isBigO_atTop`, `zeroSumCycleNum_zmod_pi_isBigO_uniform` |
| Sec. 1 — Corollary ($n(\mathbb{Z}_2^d) \le 5d$, `ll. 138–140`) | `MainResult.lean` | `zeroSumCycleNum_zmod_two_pi_le`, `hasZeroSumCycle_zmod_two_pi_of_card_ge` |
| Sec. 1 — Quantitative additive-basis transfer & lower bound $n(\mathbb{Z}_p^d) > (p - 1)d$ (`ll. 142–144`) | `MainResult.lean` | `zeroSumCycleNum_zmod_pi_le_of_additiveBasisNum_le`, `exists_not_hasZeroSumCycle_zmod_pi`, `mul_pred_lt_zeroSumCycleNum_zmod_pi`, `lt_zeroSumCycleNum_zmod_two_pi` |
| Sec. 2 — Multi-hypergraph deletion, connectedness, and Definition 2.1 (independent, inclusion-wise maximal, and maximal matchings, `ll. 155–167`) | `Defs.lean` | `HasNonemptyEdges`, `MaxEdgeSize`, `deleteVerts`, `coveredVerts`, `edgeSubhypergraph`, `isConnected_iff_forall_partition`, `card_coveredVerts_le_of_isConnected`, `IsIndepMatching`, `IsInclMaxIndepMatching`, `IsMaximalIndepMatching`, `exists_isMaximalIndepMatching` |
| Sec. 3 — Lemma  (connected deletion preserving maximal independent matchings, `ll. 173–188`) | `IndependentMatching.lean` | `exists_connected_delete_maximal_indepMatching` |
| Sec. 3 — Lemma  (matroidal Haxell hypergraph matching dichotomy, `ll. 193–207`) | `IndependentMatching.lean` | `exists_indepMatching_or_delete_spanning` |
| Sec. 3 — Lemma  ($m$ pairwise vertex-disjoint basis-inducing matchings, `ll. 209–215`) | `IndependentMatching.lean` | `exists_delete_pairwiseDisjoint_matchings_basis` |
