# Compact Majority-Minority Districts Almost Never Exist (`arXiv:2408.05832v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Boris Alexeev and Dustin G. Mixon, *"Compact majority-minority districts
almost never exist"* (`arXiv:2408.05832v1`, 2024), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record one statement-level boundary regularity note in Boris Alexeev and Dustin G.
Mixon, *"Compact majority-minority districts almost never exist"* (`arXiv:2408.05832v1`,
`main.tex`).

### 1. Simple Closed (Jordan) Boundary Requirement on Planar Districts (`Theorem 1` and `Theorem 2`)

- **Source locations (`arXiv:2408.05832v1`)**:
  - `Theorem 1` (`main.tex`, lines 54–64) and Section 3 (`main.tex`, lines 228–242).
  - `Theorem 2` (`main.tex`, lines 91–106) and proof (`main.tex`, lines 191–203).
- **Statement note**:
  In `Theorem 1` and `Theorem 2`, planar states $S \subseteq \mathbb{R}^2$ and voting districts
  $D \subseteq S$ are described informally as subsets "with rectifiable boundary." In the proofs,
  however, $\partial D$ (and $\partial S$ in Section 3, line 228) is used directly as a single
  closed curve:
  1. In the proof of `Theorem 2` (`main.tex`, line 192), `Lemma 5` (Buffon's closed-curve lemma,
     proved for a single closed curve $C \subseteq \mathbb{R}^2$ of length $> 1$ and formalized in
     `buffon_closed_curve` for a simple closed rectifiable Jordan curve) is applied directly to
     $C = \partial D$ to conclude $\#(\text{split precincts}) \le 4\,\mathrm{length}(\partial D)$.
  2. In `main.tex`, line 201, the inequality $\mathrm{length}(\partial D) \ge 2\,\mathrm{diam}(B)$
     is invoked for a subset $B \subseteq D$, which requires connectedness of the exterior boundary
     enclosing $D$.
  If $D \subseteq S$ is instead allowed to be a connected smooth bounded regular-open planar domain
  with countably $1$-rectifiable boundary of finite length (`IsOpen D`, `IsBounded D`,
  `IsConnected D`, `interior (closure D) = D`, `TauCeti.CountablyRectifiable 1 (frontier D)`,
  `μH[1] (frontier D) ≠ ∞`, and `0 < volume D`) whose boundary has multiple connected components
  (holes), one can excise finitely many tiny pairwise-disjoint closed disks around every majority
  voter inside a large open disk in $S$. Each tiny hole removes negligible area $\pi \varepsilon^2$
  and adds negligible perimeter $2\pi \varepsilon$, yielding a connected majority-minority district
  $D \subseteq S$ of large population whose Polsby-Popper score is arbitrarily close to $1$
  (`polsbyPopper D > 9 / 10`), violating the upper bounds of both `Theorem 2` and `Theorem 1`.
- **Verified counterexamples on Euclidean carriers**:
  - `Papers.arxiv_2408_05832.exists_holed_domain_counterexample_model_free`
    (`Papers/arxiv-2408.05832/Counterexamples.lean`): on the connected circular Jordan state
    `S = Metric.ball 0 2000` (with nonempty inner precincts), constructs positive parameters
    `k, a, b, c`, a finite injective population in `S` satisfying all precinct, inner-precinct,
    and census-block hypotheses of `Theorem 2`, and a connected punctured-disk majority-minority
    district `D ⊆ S` (`IsOpen D`, `IsBounded D`, `IsConnected D`, `interior (closure D) = D`,
    `TauCeti.CountablyRectifiable 1 (frontier D)`, `μH[1] (frontier D) ≠ ∞`, `0 < volume D`) with
    population `> 4 c` satisfying `8 * π * ((a + b) / b) * (k / (√(d / c) - 2)) < polsbyPopper D`.
  - `Papers.arxiv_2408_05832.exists_holed_domain_counterexample_main_result`
    (`Papers/arxiv-2408.05832/PuncturedDisks.lean`): for every candidate constant `c₀ > 0`, on the
    connected disk `S = Metric.ball 0 10` (`polsbyPopper S = 1`) with `α = 1 / 3` and `β = 1 / 6`,
    proves that for all sufficiently large `n = 3 * m`, with probability at least
    `1 - exp (-3 m / 100)` under `n` independent uniform draws on `S`, there exists a connected
    punctured-disk majority-minority district `D ⊆ S` (`IsOpen D`, `IsBounded D`, `IsConnected D`,
    `interior (closure D) = D`, `TauCeti.CountablyRectifiable 1 (frontier D)`,
    `μH[1] (frontier D) ≠ ∞`, `0 < volume D`) containing at least `β n` voters whose
    Polsby-Popper score exceeds `c₀ * (1 / (1 - 2 α)) * (log^2 n / √(β n))`.
- **Formalized statement**:
  Planar states and districts with rectifiable boundary in `Theorem 1` (`main_result`,
  `main_result_quantitative`, `main_result_exact`, `main_result_tendsto`) and districts in
  `Theorem 2` (`model_free`, `model_free_scaled`) are formalized as bounded planar regions whose
  frontier is a rectifiable Jordan curve (`IsBounded`, `TauCeti.IsJordanCurve (frontier _)`, and
  `μH[1] (frontier _) ≠ ∞`).

## Source & Attribution

- **Title**: *Compact majority-minority districts almost never exist*
- **Author(s)**: Boris Alexeev, Dustin G. Mixon
- **Copyright**: Copyright © 2024 Boris Alexeev, Dustin G. Mixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05832 (`arXiv:2408.05832`, formalized version `arXiv:2408.05832v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and theorems from `main.tex`
(`arXiv:2408.05832v1`) are proved in `namespace Papers.arxiv_2408_05832` under standard Lean
axioms on `R2 := EuclideanSpace ℝ (Fin 2)` (with planar states and districts formalized as
bounded regions with rectifiable Jordan-curve frontier; see `## Formalization Notes`):

- **Planar Jordan domains and Polsby-Popper compactness (`PlanarDomains.lean`)**: planar
  isoperimetric inequality (`four_pi_mul_volume_real_le_length_sq`), diameter-perimeter bound
  (`two_mul_diam_le_length`), and the Polsby-Popper score `polsbyPopper` with nonnegativity, upper
  bound `≤ 1` (`polsbyPopper_le_one`), positivity (`polsbyPopper_pos`), and dilation invariance
  (`polsbyPopper_smul`).
- **Grid geometry, squares per unit length, and large-set diameter (`GridGeometry.lean`)**:
  axis-aligned square precincts (`unitPrecinct`, `unitPrecinctInterior`), `1 / k`-side census
  blocks (`censusBlock`, `precinctCensusBlocks`), majority-minority districts
  (`IsMajorityMinority`), Lemma 4 (`squares_per_unit_length`), and Lemma 6
  (`large_set_has_large_diameter`, `diam_ge_censusBlock`).
- **Buffon closed-curve counting (`Buffon.lean`)**: simple rectifiable unit-length subarcs
  (`IsUnitLengthSubarc`), Lemma 5 (`buffon_closed_curve`) via periodic unit-speed arclength
  averaging, and split-precinct perimeter bounds (`card_unitPrecincts_inter_jordanCurve_le`,
  `card_unitPrecinctInteriors_inter_jordanCurve_le`).
- **Urn ransacking and model-free Polsby-Popper bound (`ModelFree.lean`)**: Lemma 3
  (`urn_lemma_real`, `urn_lemma`), topological precinct-splitting dichotomies
  (`unitPrecinct_subset_interior_of_disjoint_frontier`, `boundary_constituent_precinct_is_split`),
  and Theorem 2 both at unit scale (`model_free`) and for square grids of arbitrary side length
  `s > 0` (`model_free_scaled`).
- **Binomial Chernoff concentration and Section 3 asymptotics (`Chernoff.lean`)**: Proposition 7
  (`binomial_chernoff_two_sided`), stochastic-domination Binomial tail bounds
  (`binomial_gt_prob_le_of_le_prob`, `binomial_dominated_chernoff_upper`), scaled `pdf.IsUniform`
  hit-count laws and Chernoff bounds, and convergence to zero of `section3FailureProb`
  (`tendsto_section3FailureProb_zero`).
- **High-probability Polsby-Popper bound (`MainResult.lean`)**: the Section 3 inner- and
  intersecting-precinct counting chain (`section3_precinct_count_bounds`), quantitative finite-`n`
  concentration bounds (`main_result_quantitative`, `main_result_exact_prob_bound`), and Theorem 1
  (`main_result`, `main_result_exact`, `main_result_tendsto`), handling both exact rational
  minority counts `(M.ncard : ℝ) = α * n` and integer-rounded minority counts
  `|(M.ncard : ℝ) - α * n| ≤ 1` across all `n → ∞` for arbitrary real `α ∈ (0, 1 / 2)`.
- **Euclidean ball witnesses and punctured-disk counterexamples (`Counterexamples.lean`,
  `PuncturedDisks.lean`)**: Polsby-Popper optimality on Euclidean disks (`polsbyPopper_ball`),
  joint satisfiability witnesses (`exists_model_free_witness`, `exists_main_result_witness`,
  `exists_main_result_sequence_witness`), and smooth punctured-disk counterexamples
  (`exists_holed_domain_counterexample_model_free`,
  `exists_holed_domain_counterexample_main_result`) accompanying `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2408.05832/PlanarDomains.lean` | Planar Jordan domains, isoperimetric and diameter-perimeter inequalities, `polsbyPopper` and scale invariance |
| `Papers/arxiv-2408.05832/GridGeometry.lean` | Precinct/census-block partitions, `IsMajorityMinority`, Lemma 4 (`squares_per_unit_length`), Lemma 6 (`large_set_has_large_diameter`) |
| `Papers/arxiv-2408.05832/Buffon.lean` | Unit-length subarcs, Lemma 5 (`buffon_closed_curve`), Jordan-curve split-precinct bounds |
| `Papers/arxiv-2408.05832/ModelFree.lean` | Lemma 3 (`urn_lemma`), precinct-splitting dichotomies, Theorem 2 (`model_free`, `model_free_scaled`) |
| `Papers/arxiv-2408.05832/Chernoff.lean` | Proposition 7 (`binomial_chernoff_two_sided`), scaled `pdf.IsUniform` Binomial concentration, Section 3 asymptotics |
| `Papers/arxiv-2408.05832/MainResult.lean` | Section 3 precinct-count inequalities and Theorem 1 (`main_result`, `main_result_quantitative`, `main_result_exact`, `main_result_tendsto`) |
| `Papers/arxiv-2408.05832/Counterexamples.lean` | Euclidean disk computations, deterministic/finite-`n` witnesses, deterministic punctured-disk counterexample (`exists_holed_domain_counterexample_model_free`) |
| `Papers/arxiv-2408.05832/PuncturedDisks.lean` | Sequence non-vacuity witness (`exists_main_result_sequence_witness`) and high-probability punctured-disk counterexample (`exists_holed_domain_counterexample_main_result`) |
| `Papers/arxiv-2408.05832.lean` | Top-level umbrella module re-exporting all modules of the formalization |
