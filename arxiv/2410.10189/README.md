# Strong Composition of XOR and a Random Function (`arXiv:2410.10189`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nikolai Chukhin, Alexander S. Kulikov, and Ivan Mihajlin,
*Toward Better Depth Lower Bounds: Strong Composition of XOR and a Random Function*
(`arXiv:2410.10189`, STACS 2025).

Every result used in the paper's proof chain — including the Bonet–Buss (1994) formula and
protocol balancing theorem, Khrapchenko's bipartite graph subadditivity and degree-pruning
lemmas, sparse projection bounds, Wegener's formal complexity measure bound, De Morgan formula
counting, random-function balance and approximation hardness, and both main strong-composition
lower bounds — is proved from scratch under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.
Theorem `thm:meir` in Section 1 (Meir, FOCS 2023) is cited in the paper solely as comparative
related work and is not used in any proof.

## Source & Attribution

- **Title**: *Toward Better Depth Lower Bounds: Strong Composition of XOR and a Random Function*
- **Author(s)**: Nikolai Chukhin, Alexander S. Kulikov, Ivan Mihajlin
- **Copyright**: \Copyright{Nikolai Chukhin, Alexander~S. Kulikov, Ivan Mikhajlin}
- **Source**: https://arxiv.org/abs/2410.10189 (`arXiv:2410.10189v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2410_10189.lean`: Root re-export umbrella for `Papers.arxiv_2410_10189`.
- `Papers/arxiv_2410_10189/Defs.lean`: Bipartite graphs and Khrapchenko's measure `ψ(G)`,
  row projections `proj_i`, `α`-boundedness, `α`-balance, rectangle and approximate formula
  size `L_{3/4}(f)`, real-valued formal complexity measures, and strong composition
  `KW_f ⊛ KW_g` built on `Cslib.BooleanFunction`, `Cslib.Circuits.Formula`, and
  `Cslib.Communication.Protocol`.
- `Papers/arxiv_2410_10189/GraphLemmas.lean`: Khrapchenko subadditivity, minimal-degree
  balancing, sparse projections bound, Wegener's Lemma 8.1, and rectangle formula size API
  (including equivalence with KW protocol leaf count on nonempty rectangles).
- `Papers/arxiv_2410_10189/Balancing.lean`: Self-contained proof of the Bonet–Buss (1994)
  size–depth tradeoff (`D(F') ≤ 3 ln 2 · k · log₂ L(F)` and `L(F') ≤ L(F)^γ`,
  `γ = 1 + 1 / (1 + log₂ (k - 1))`) for both De Morgan formulas and deterministic
  communication protocols.
- `Papers/arxiv_2410_10189/RandomFunction.lean`: Binary entropy binomial upper bound,
  De Morgan formula count upper bound `(17 n)^l`, and random-function balance and
  `(3/4)`-approximation hardness (`L_{3/4}(f) = Ω(2^n / log₂ n)` with probability `1 - o(1)`).
- `Papers/arxiv_2410_10189/GraphCleaning.lean`: Hypercube parity block graph, root block
  properties, light-edge pruning (`degree_changes`, `degree_changes_bob`), adjusted graph
  construction (`balancing_graph`), and semi-subadditivity (`semi_subadditivity_alice`,
  `semi_subadditivity_bob`).
- `Papers/arxiv_2410_10189/AndreevBound.lean`: Measure switching (`changing_measure`,
  `changing_measure_right`), special-node bound (`base_andreev`), and logarithmic-depth
  protocol lower bound (`andreev_bound_l_k`).
- `Papers/arxiv_2410_10189/MainProof.lean`: Main `n^{2 - o(1)} · L_{3/4}(f)` and
  `n^{3 - o(1)}` leaf lower bounds (`main_classes`, `main`), `(3 - o(1)) log₂ n` depth lower
  bound (`main_depth`), and unconditional non-degenerate non-vacuity witnesses.

## Source Correspondence

| Source item (`inverse-andreev.tex`) | Lean declaration (`Papers.arxiv_2410_10189.*`) |
| :--- | :--- |
| Eq. `\eqref{eq:binomialestimate}` (upper bound, L217) | `choose_le_two_rpow_binEntropy` |
| Eq. `\eqref{df:avgdeg}`, `\eqref{eq:graphmeasure}` (L237, L243) | `BipartiteGraph.avgDegLeft`, `BipartiteGraph.avgDegRight`, `BipartiteGraph.graphMeasure` |
| Lemma `lemma:khrapchekno_subadditive` (L248–259) | `khrapchenko_subadditive`, `khrapchenko_subadditive_right` |
| Lemma `lemma:minimal_degree_balancing` (L276–286) | `minimal_degree_balancing`, `minimal_degree_balancing_right` |
| Eq. `\eqref{df:projection}` (L333) | `rowProj` |
| Lemma `lemma:sparse_projections_bound` (L344–350) | `sparse_projections_bound`, `sparse_projections_bound_real` |
| Theorem `theorem:formula_balancing` (Bonet–Buss, L395–401) | `formula_balancing`, `protocol_balancing` |
| Lemma `\eqref{eq:totalformulas}` (L412–419) | `card_deMorganFormulas_le` |
| Lemma `lemma:balanced_hard` (L435–439) | `balanced_hard_random_function` |
| Lemma (Wegener Lemma 8.1, L517–519) | `formal_complexity_measure_le_formulaSize`, `formal_complexity_measure_le_leafSize` |
| Definition `\eqref{eq:big_degree}` (L609–614) | `IsAdjusted` |
| Lemma `lemma:block_graph_properties` (L617–625) | `block_graph_properties` |
| Lemma `lemma:degree_changes` (L670–675) | `degree_changes`, `degree_changes_bob` |
| Lemma `lemma:balancing_graph` (L713–717) | `balancing_graph` |
| Eq. `\eqref{eq:semi_subadditivity}` (L735–738) | `semi_subadditivity_alice`, `semi_subadditivity_bob` |
| Lemma `lemma:changing_measure` (L744–750) | `changing_measure`, `changing_measure_right` |
| Lemma `lemma:base_andreev` (L800–808) | `base_andreev` |
| Theorem `theorem:andreev_bound_l_k` (L827–833) | `andreev_bound_l_k` |
| Theorem `theorem:main_classes` (L172–174, L861–871) | `main_classes`, `main_classes_eps` |
| Corollary `theorem:main` (L167–169, L527–531) | `main`, `main_eps`, `main_depth` |

## Implementation Notes

- **Integer subset sizes for $m = 2^r$**: For $f : \{0, 1\}^r \to \{0, 1\}$ with domain size
  $m = 2^r$, $0.49 m$ is non-integral. Following standard rounding conventions, the
  formalization chooses subsets $\mathcal{X}_0 \subseteq f^{-1}(1)$ and
  $\mathcal{Y}_0 \subseteq f^{-1}(0)$ of exact integer size
  $s = \lceil 0.49 m \rceil \in [0.49 m, 0.5 m]$ (valid for every $r \ge 1$ since $2 \mid m$),
  preserving both $\alpha = s / m \in [0.49, 0.5]$ and $\log_2^{-1}(8 \alpha / 3) < 3$.
- **Upper bound on $L_{3/4}(f)$ in the balancing step**: The proof of
  `theorem:main_classes` (`inverse-andreev.tex:868`) invokes $L_{3/4}(f) \le m$ to absorb
  $L_{3/4}(f)^{\gamma - 1}$ into $m^{\varepsilon - \varepsilon'}$. The formalization uses
  the unconditional elementary DNF bound $L_{3/4}(f) \le m \log_2 m \le m^2$
  (`approxFormulaSize_le_two_pow_mul`), which yields the same contradiction with
  $\alpha = 12 \ln 2 \cdot k$ and $k = 1 + 2^{8 / \varepsilon_0}$.
- **Background comparison theorem**: Theorem `thm:meir` (`inverse-andreev.tex:138-144`, Meir,
  FOCS 2023) is cited in Section 1 purely for comparative discussion and does not appear in
  any proof of the paper; it is therefore omitted.
