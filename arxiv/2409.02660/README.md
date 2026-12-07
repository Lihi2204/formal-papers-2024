# Lean 4 Formalization of `arXiv:2409.02660v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Natalia Cardona-Tobón, Anja Sturm, and Jan M. Swart, *A min-max random game on a
graph that is not a tree* (`arXiv:2409.02660v1`, `2024-09-04`), compiled source
`minmax.tex`.

## Source & Attribution

- **Title**: *A min-max random game on a graph that is not a tree*
- **Author(s)**: Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart
- **Copyright**: Copyright © 2024 Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02660 (`arXiv:2409.02660v1`, `2024-09-04`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, remarks, and counterexamples in this formalization
are proved unconditionally **under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`)** with zero `sorry`s, zero external axioms, and zero unproved hypotheses. In
particular, the Kahn–Kalai–Linial (KKL) inequality at $p = 1/2$ and the $p$-biased
Bourgain–Kahn–Kalai–Katznelson–Linial (BKKKL) coordinate-influence inequality required for the
sharpness bound (`T:sharp`) are formalized directly from Fourier hypercontractivity and binary-slice
lifting under standard Lean axioms in
[`PaperLib/Combinatorics/BooleanFunction/KklInequality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BooleanFunction/KklInequality.lean)
and
[`PaperLib/Combinatorics/BooleanFunction/InfluenceThreshold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BooleanFunction/InfluenceThreshold.lean).

Three minor typographical/caption/parity discrepancies in `arXiv:2409.02660v1` (`Figure 5` caption
min/max swap, odd-depth wording in Lemma `L:funcstrat`, and two slips in the proof of Proposition
`P:domain`) are repaired sharply and accompanied by compiling counterexamples; see
[Formalization Notes](#formalization-notes). Note that Figures 1 and 5 (`fig:treesim` and `fig:Ucell`) contain
numerical simulation plots that are empirical illustrations rather than mathematical theorems,
while the coupled cellular-automaton dynamics and convergence in probability of $U^{\rm Ab}_t$ and
$U^{\rm aB}_t$ to the critical thresholds are formally proved in
[`AutomatonAsymptotics.lean`](Papers/arxiv_2409_02660/AutomatonAsymptotics.lean).

## Module Map

### Entry Module

- [`Papers/arxiv_2409_02660.lean`](Papers/arxiv_2409_02660/): top-level umbrella importing
  `MainTheorems` and `AutomatonAsymptotics`, transitively exporting all 20 paper modules.

### Supporting Boolean-Function Library Modules (`PaperLib`)

- [`PaperLib/Combinatorics/BooleanFunction/KklInequality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BooleanFunction/KklInequality.lean):
  uniform ($p = 1/2$) KKL coordinate-influence inequality (`pBiasedTotalInf_ge_kkl_half`) via $(2, 4)$
  hypercontractivity, plus an 8-bit sharpness witness (`exists_kkl_sharpness_constant_lt_four`).
- [`PaperLib/Combinatorics/BooleanFunction/InfluenceThreshold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BooleanFunction/InfluenceThreshold.lean):
  $p$-biased BKKKL inequality (`pBiasedTotalInf_ge_bkkkl`) via dyadic binary-slice lifting,
  complement duality, and continuity, together with Bernoulli-cube transport
  (`totalInfluence_const_ge_bkkkl_of_isUpperSet`, `totalInfluence_const_ge_bkkkl_max_of_isUpperSet`)
  and a 2-bit non-vacuity witness (`exists_bkkkl_witness_fin_two`).

### Paper Modules (`namespace Papers.arxiv_2409_02660`)

| Module | Source Sections | Summary of Formalized Content |
| :--- | :--- | :--- |
| [`GameGraph.lean`](Papers/arxiv_2409_02660/GameGraph.lean) | §§1.2, 2.3 | `Player`, `GameGraph`, `IsGameGraph`, `DecisionGraph`, `ltimes`/`rtimes`, `binTreeGraph`, `gridGraph`, games `AB`/`Ab`/`aB`/`ab`/`Ab'`/`ab'`, Zermelo determinacy |
| [`BooleanComparison.lean`](Papers/arxiv_2409_02660/BooleanComparison.lean) | §2.1 | `oneSets`, `minOneSets`, `zeroSets`, `minZeroSets`, `boolSliceTwo`, Lemma `L:contract`, Proposition `P:compar` |
| [`TreeComparison.lean`](Papers/arxiv_2409_02660/TreeComparison.lean) | §2.2 | Strategy sets (`L:ZZZ`), projections (`L:project`), functional strategy property (`L:funcstrat`), tree comparison (`P:treecomp`) |
| [`PearlThreshold.lean`](Papers/arxiv_2409_02660/PearlThreshold.lean) | §1.1 | `pearlCrit`, exact recurrence (`probAB_zero`, `probAB_succ`), Pearl's golden-ratio limit law (`\eqref{Pearl}`) |
| [`CellularAutomaton.lean`](Papers/arxiv_2409_02660/CellularAutomaton.lean) | §§1.3, 2.7 | Boolean and $[0, 1]$-coupled cellular automata (`caAB/Ab/aB/ab/AbHat`, `caUAB/Ab/aB/ab`), duality `\eqref{hataB}`, coupling `\eqref{PU}` |
| [`ColumnDynamics.lean`](Papers/arxiv_2409_02660/ColumnDynamics.lean) | §2.7 | Shift-stationary column laws $\mathcal{S} \subseteq \mathcal{M}$, `colMapA`/`b`/`F`/`FHat` (`L:Fiprop`), column independence (`L:column`), density bounds (`L:nul`) |
| [`DomainAttraction.lean`](Papers/arxiv_2409_02660/DomainAttraction.lean) | §2.7 | Fixed points `diracZero`/`diracOne`, `prodCol`, exact $r^{2^n}$ mixture iterates, openness and density of $\mathcal{D}_0, \widehat{\mathcal{D}}_0 \subseteq \mathcal{S}$ (`P:domain`) |
| [`AutomatonBridge.lean`](Papers/arxiv_2409_02660/AutomatonBridge.lean) | §§1.3, 2.3, 2.5, 2.7 | Real minimax value `\eqref{out}`, genealogy maps, `\eqref{Pcell}`, `\eqref{PU}`, `\eqref{PFi}`, spin-flip duality (`Ab'`/`aB`, `ab'`/`ab`) |
| [`Sharpness.lean`](Papers/arxiv_2409_02660/Sharpness.lean) | §2.6 | Binary-tree flip symmetry (`L:inflow`), Russo's formula `\eqref{eq:russo}`, strict monotonicity, inverse quantiles, sharpness (`T:sharp`) |
| [`ThresholdCore.lean`](Papers/arxiv_2409_02660/ThresholdCore.lean) | §§1.1, 2.7, 2.8 | Nonreactive Alice strategy ($p < 1/2$), critical thresholds `critAb` and `critaB`, quantile limits, `half_le_critAb`, `critaB_le_pearlCrit`, `P:domain` errata witnesses |
| [`ToomCycle.lean`](Papers/arxiv_2409_02660/ToomCycle.lean) | §2.4 | `ToomStep`, `VisitKind`, `toomStepOfEdge`, `IsWeakToomCycle`, `IsToomCycle`, `ToomCycle`, `Present`, concrete edge characterizations |
| [`ToomExpansion.lean`](Papers/arxiv_2409_02660/ToomExpansion.lean) | §2.4 | Inductive Alice-turn (`expandAlice_weakToomCycle`) and Bob-turn (`expandBob_weakToomCycle`) boundary expansions |
| [`ToomLoopErasion.lean`](Papers/arxiv_2409_02660/ToomLoopErasion.lean) | §2.4 | Loop splicing (`eraseLoopList`) and minimal-length reduction (`exists_toomCycle_of_weakToomCycle`) |
| [`ToomPresence.lean`](Papers/arxiv_2409_02660/ToomPresence.lean) | §2.4 | Inductive proof of Theorem `T:Toom` for `ltimes` and `rtimes` and all four games `Ab`, `ab`, `Ab'`, `ab'` |
| [`ToomRemarks.lean`](Papers/arxiv_2409_02660/ToomRemarks.lean) | §§2.2, 2.4 | Minimal Alice strategies (`IsMinimalAliceStrategy`), strict inclusions `\eqref{ZZZ2}`, Figure 7 cycle and `ru → rd` witness, $m = 1$ `L:funcstrat` counterexample |
| [`PeierlsStep.lean`](Papers/arxiv_2409_02660/PeierlsStep.lean) | §2.5 | Walk step-counts, consecutive pair decomposition, Lemma `L:step` ($m \ge n$, $m + 1$ outcomes) and `rtimes` analog |
| [`PeierlsCount.lean`](Papers/arxiv_2409_02660/PeierlsCount.lean) | §2.5 | Injective binary encodings and Peierls cycle counts ($\le 2^{3m}, 2^{4m}, 2^{4m}, 2^{6m}$) and finiteness |
| [`Peierls.lean`](Papers/arxiv_2409_02660/Peierls.lean) | §§1.1, 2.5 | Cylinder probabilities, Peierls series bounds (`P:APei`, `P:BPei`), limit regimes for `Ab`, `aB`, `ab` (`P:ab`) |
| [`AutomatonAsymptotics.lean`](Papers/arxiv_2409_02660/AutomatonAsymptotics.lean) | §§1.3, 1.4, 2.7 | Propagation of chaos for `caAB`, all-time column independence, upper domains $\mathcal{D}_1, \widehat{\mathcal{D}}_1$, optimal payout a.s. uniqueness, convergence in measure of `caUAb`/`caUaB`, Fig. 5 caption-swap counterexample |
| [`MainTheorems.lean`](Papers/arxiv_2409_02660/MainTheorems.lean) | §§1.1, 1.2, 2.4, 2.8 | Golden-ratio identities, `threshold_bounds` (`P:bounds`), `sharp_threshold` & `existsUnique_sharp_thresholds` (`T:threshold`), `bounds_small_large_probab` (`P:ab`), all-depth `T:Toom` corollaries, outcome cardinalities, $\mathbb{T} \ltimes \mathbb{T} \cong \mathbb{T}$ |

## Source-to-Lean Result Index

| Source Item (`minmax.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Pearl's threshold `\eqref{Pearl}` (§1.1, L354–362) | `probAB_tendsto_zero_of_lt`, `probAB_eq_pearlCrit`, `probAB_tendsto_one_of_gt`, `probAB_tendsto_pearlCrit`, `pearlCrit_lt_half`, `pearlCrit_eq_inv_goldenRatio_sq`, `one_sub_pearlCrit_eq_inv_goldenRatio` |
| Proposition `P:treecomp` (§1.1, L368–370) | `probAb_le_probAB`, `probAB_le_probaB` |
| Theorem `T:threshold` (§1.1, L376–388) | `sharp_threshold`, `existsUnique_sharp_thresholds`, `probAb_tendsto_zero_iff_real`, `probAb_tendsto_one_of_gt_real`, `probaB_tendsto_zero_of_lt_real`, `probaB_tendsto_one_iff_real`, `not_probAb_tendsto_zero_at_critAb`, `not_probaB_tendsto_one_at_critaB` |
| Proposition `P:bounds` (§1.1, L401–403) | `threshold_bounds`, `half_le_critAb`, `critAb_le_seven_eighths`, `one_sixteenth_le_critaB`, `critaB_le_pearlCrit` |
| Proposition `P:ab` (§1.1, L413–421) | `bounds_small_large_probab`, `probab_tendsto_zero_of_lt_one_sixty_fourth`, `probab_tendsto_one_of_gt_fifteen_sixteenths` |
| Game-graphs & $\mathbb{T} \ltimes \mathbb{T} \cong \mathbb{T}$ (§1.2) | `GameGraph`, `DecisionGraph.ltimes`, `card_boundary_gameAB/Ab/aB/ab`, `treeTreeEquivBinTree` |
| Cellular automata & minimax payouts (§1.3, `\eqref{Pcell}`, `\eqref{PU}`) | `prob*_eq_ca*`, `prob*_eq_caU*`, `GameGraph.ae_existsUnique_boundary_eq_sup_inf`, `tendstoInMeasure_caUAb_critAb`, `tendstoInMeasure_caUaB_critaB` |
| Mean-field propagation of chaos (§§1.3–1.4) | `map_caAB_bernoulliHomMeasure`, `caAB_iIndepFun_and_hasLaw`, `map_caAB_two_mul_pearlCrit` |
| Lemma `L:contract` & Proposition `P:compar` (§2.1) | `contraction_two_points`, `prob_comp_le_of_card_image_minOneSets`, `prob_le_comp_of_card_image_minZeroSets` |
| Lemmas `L:ZZZ`, `L:project`, `L:funcstrat` (§2.2) | `minZeroSets_subset_stratZeroSets`, `DecisionGraph.booleanFn_project_eq`, `existsUnique_alice_of_stratZeroSet_gameAB`, `existsUnique_alice_of_stratZeroSet_truncate` |
| Theorem `T:Toom` & Remarks (§2.4) | `exists_present_toomCycle_gameAb/ab/Ab'/ab'`, `exists_present_toomCycle_ltimes/rtimes_of_aliceWinning`, `stratZeroSets_ssubset_zeroSets_gameAb`, `minZeroSets_ssubset_stratZeroSets_gameab`, `exists_present_toomCycle_not_aliceWinning_gameab`, `exists_toomCycle_ru_rd_gameab` |
| Lemma `L:step` & Propositions `P:APei`, `P:BPei` (§2.5) | `toomCycle_step_counts_ltimes/gameAb/gameab/rtimes`, `one_sub_probAb/ab_le_tsum`, `aliceWinProbAb'/ab'_le_tsum`, `probAb/ab_tendsto_*`, `probaB_tendsto_zero_of_lt_one_sixteenth` |
| Lemma `L:inflow` & Theorem `T:sharp` (§2.6) | `totalInfluence_gameAb_ge_inflow`, `totalInfluence_gameaB_ge_inflow`, `sharpness_probAb`, `sharpness_probaB` |
| Lemmas `L:column`, `L:Fiprop`, `L:nul` & Proposition `P:domain` (§2.7) | `caAb_cols_iIndepFun_and_hasLaw`, `caAb_cols_iIndepFun_all_time`, `continuous_colMap*`, `meanCol_colMapF/FHat_le`, `isOpen_domainZero/HatZero`, `dense_domainZero/HatZero`, `mem_domainOne_iff_meanCol_tendsto_one` |
| Source discrepancies & repairs | See [Formalization Notes](#formalization-notes) |

## Formalization Notes

This note records minor discrepancies identified during formalization of Natalia Cardona-Tobón,
Anja Sturm, and Jan M. Swart, *A min-max random game on a graph that is not a tree*
(`arXiv:2409.02660v1`, `2024-09-04`, compiled source `minmax.tex`).
Each item below concerns a minor caption, parity-index, or notation slip in the compiled text;
all main theorems and proofs hold as intended, and each discrepancy is accompanied by a compiling
Lean 4 counterexample on the paper's canonical objects together with the corresponding sharp repair.

### 1. Inverted Odd/Even Rules in the Caption of Figure 5 (`minmax.tex` L653)

- **Compiled statement (`minmax.tex` L653, `arXiv:2409.02660v1`)**: The caption of Figure 5
  states for the coupled $[0, 1]$-valued cellular automaton $(U^{\rm Ab}_t)_{t \in \mathbb{N}}$:
  *"At odd times, the value of $(i,j)$ is replaced by the maximum of the values at $(i,j)$ and
  $(i,j+1)$, and at even times, the value at $(i,j)$ is replaced by the minimum of the values at
  $(2i,j)$ and $(2i+1,j)$."*
- **Discrepancy**: Equations `\eqref{AUrules}`–`\eqref{BUrules}` (`minmax.tex` L607–617) define
  the opposite update order: at **even** times $t > 0$, rule `A` sets $U_t(i, j) =
  U_{t-1}(2i, j) \vee U_{t-1}(2i + 1, j)$ (maximum), and at **odd** times $t > 0$, rule `b` sets
  $U_t(i, j) = U_{t-1}(i, j) \wedge U_{t-1}(i, j + 1)$ (minimum).
- **Lean counterexample**: `Papers.arxiv_2409_02660.exists_caUAbCaptionSwap_prob_ne_probAb` in
  [`AutomatonAsymptotics.lean`](Papers/arxiv_2409_02660/AutomatonAsymptotics.lean) defines `caUAbCaptionSwap` following the
  caption text literally and shows that at $n = 1$, $p = 1/2$,
  $\mathbb{P}[U^{\mathrm{swap}}_2(0, 0) \le 1/2] = 7/16 \ne 9/16 = P^{\rm Ab}_1(1/2)$.
- **Formalized repair**: `Papers.arxiv_2409_02660.caUAb` (`CellularAutomaton.lean`),
  `Papers.arxiv_2409_02660.probAb_eq_caUAb` (`AutomatonBridge.lean`), and
  `Papers.arxiv_2409_02660.tendstoInMeasure_caUAb_critAb` (`AutomatonAsymptotics.lean`) follow
  `\eqref{AUrules}`–`\eqref{BUrules}` and establish `\eqref{PU}` and convergence in probability to
  $p^{\rm Ab}_{\rm c}$.

### 2. Omitted Parity Restriction in Lemma `L:funcstrat` (`minmax.tex` L926–928)

- **Compiled statement (`minmax.tex` L926–928)**: Lemma `L:funcstrat` is
  stated for the general depth-$n$ game-graph $G_n(\mathbb{T} \ltimes \mathbb{T})$ and asserts that
  for every $\mathbf{j} \in \partial_n \mathbb{T}$ there exists precisely one $\mathbf{i} \in
  \partial_n \mathbb{T}$ with $(\mathbf{i}, \mathbf{j}) \in Z(\sigma_1)$ (and symmetrically for
  $\mathbf{i} \in \partial_n \mathbb{T}$ and $A(\sigma_2)$).
- **Discrepancy**: In $G_m(\mathbb{T} \ltimes \mathbb{T})$, Alice moves at even steps and Bob
  moves at odd steps, so boundary vertices at depth $m$ lie in
  $\partial_{\lceil m / 2 \rceil}\mathbb{T} \times \partial_{\lfloor m / 2 \rfloor}\mathbb{T}$.
  The layers are both $\partial_n\mathbb{T}$ when the total depth is $m = 2n$ (the case used in
  Proposition `P:treecomp`), whereas at odd depth $m$ Bob's coordinate has length
  $\lfloor m / 2 \rfloor = (m - 1)/2 < m$ and Alice's has length $\lceil m / 2 \rceil = (m + 1)/2
  \ne m$.
- **Lean counterexample**: At odd depth $m = 1$ on $G_1(\mathbb{T} \ltimes \mathbb{T})$,
  `Papers.arxiv_2409_02660.exists_odd_depth_counterexample_funcstrat`,
  `Papers.arxiv_2409_02660.not_exists_layer_one_match_truncate_one`, and
  `Papers.arxiv_2409_02660.not_exists_layer_one_bob_match_truncate_one` in
  [`ToomRemarks.lean`](Papers/arxiv_2409_02660/ToomRemarks.lean) show that every boundary outcome has empty second
  coordinate `[]`, so no strategy can hit any $\mathbf{j} \in \partial_1 \mathbb{T}$.
- **Formalized repair**: [`TreeComparison.lean`](Papers/arxiv_2409_02660/TreeComparison.lean) proves both the intended
  even-depth formulation on $G_{2n}(\mathbb{T} \ltimes \mathbb{T})$
  (`Papers.arxiv_2409_02660.existsUnique_alice_of_stratZeroSet_gameAB`,
  `Papers.arxiv_2409_02660.existsUnique_bob_of_stratOneSet_gameAB`) and the sharp all-depth
  statement on $G_m(\mathbb{T} \ltimes \mathbb{T})$ with layers
  $\partial_{\lceil m / 2 \rceil}\mathbb{T}$ and $\partial_{\lfloor m / 2 \rfloor}\mathbb{T}$
  (`Papers.arxiv_2409_02660.existsUnique_alice_of_stratZeroSet_truncate`,
  `Papers.arxiv_2409_02660.existsUnique_bob_of_stratOneSet_truncate`).

### 3. Two Typographical Slips in the Proof of Proposition `P:domain` (`minmax.tex` L1449–1451)

- **Compiled text (`minmax.tex` L1449–1451, proof of `\label{P:domain}`)**:
  1. Line 1449 displays
     $$\mathcal{F}^n\bigl(r\mu + (1 - r)\pi_0\bigr) = r^{n+1}\widehat{\mathcal{F}}(\mu) +
     (1 - r^{n+1})\pi_0 \qquad (r \in [0, 1)).$$
  2. Line 1451 writes *"we conclude that $\mathcal{D}_0$ is dense in $\mathcal{M}$"* (and
     similarly for $\widehat{\mathcal{D}}_0$), whereas the proposition statement (L1429) correctly
     states that $\mathcal{D}_0$ and $\widehat{\mathcal{D}}_0$ are open, dense subsets of
     $\mathcal{S}$.
- **Discrepancy**:
  1. Since $\mathcal{F}(r\nu + (1 - r)\pi_0) = r^2\mathcal{F}(\nu) + (1 - r^2)\pi_0$, iterating
     $n$ times squares the coefficient at each step, yielding $r^{2^n}\mathcal{F}^n(\mu) +
     (1 - r^{2^n})\pi_0$ rather than $r^{n+1}\widehat{\mathcal{F}}(\mu) + (1 - r^{n+1})\pi_0$.
  2. Since $\mathcal{D}_0, \widehat{\mathcal{D}}_0 \subseteq \mathcal{S}$ and $\mathcal{S}$ is a
     proper closed subset of $\mathcal{M}$, neither domain is dense in the full space
     $\mathcal{M}$ of non-stationary probability measures on $\{0, 1\}^\mathbb{N}$.
- **Lean counterexamples**: In [`ThresholdCore.lean`](Papers/arxiv_2409_02660/ThresholdCore.lean),
  `Papers.arxiv_2409_02660.exists_colMapF_iterate_mixZero_ne_typo` witnesses at $n = 2$,
  $r = 1/2$, $\mu = \delta_{\underline{1}} \in \mathcal{S}$ that
  $\mathcal{F}^2(r\mu + (1 - r)\pi_0)$ has mean density $(1/2)^4 = 1/16$ rather than $(1/2)^3 =
  1/8$; and `Papers.arxiv_2409_02660.exists_not_mem_closure_domainZero_in_all_measures`,
  `exists_not_mem_closure_domainHatZero_in_all_measures`, `not_dense_domainZero_in_all_measures`,
  and `not_dense_domainHatZero_in_all_measures` exhibit the non-stationary Dirac measure
  $\delta_{(1, 0, 0, \dots)} \in \mathcal{M} \setminus \overline{\mathcal{D}_0}$ and
  $\mathcal{M} \setminus \overline{\widehat{\mathcal{D}}_0}$.
- **Formalized repair**: [`DomainAttraction.lean`](Papers/arxiv_2409_02660/DomainAttraction.lean) proves the exact
  $n$-fold iterate formulas `Papers.arxiv_2409_02660.colMapF_iterate_mixZero` and
  `Papers.arxiv_2409_02660.colMapFHat_iterate_mixZero` with exponent $2^n$ and operator iterates
  $\mathcal{F}^n(\mu)$ / $\widehat{\mathcal{F}}^n(\mu)$, and deduces openness and density in
  $\mathcal{S}$ (`Papers.arxiv_2409_02660.isOpen_domainZero`, `isOpen_domainHatZero`,
  `dense_domainZero`, `dense_domainHatZero`).
