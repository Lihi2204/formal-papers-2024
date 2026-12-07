# Formalization of `arXiv:2403.18153`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of David J. Aldous, Madelyn Cruz, and Shi Feng, *Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures* (`arXiv:2403.18153`, 2024-03-26; LaTeX source in `mappings_long.tex`).

All declarations are packaged inside `namespace Papers.arxiv_2403_18153` and exported via `Papers/arxiv_2403_18153.lean`.

## Scope

Every compiled mathematical definition, proposition, lemma, theorem, open conjecture statement (`FiniteDistinctOmnipresentConjecture`, `PlanarEuclideanDiracConjecture`), explicit counterexample and finite/continuous witness, and the complete classification of Table 1 (`binomial_table_one_classification`, repairing `(j, k) = (7, 8)` as documented in `## Formalization Notes`) is formalized. Open conjectures in the paper are defined as named `Prop` predicates rather than assumed as axioms. Empirical simulation figures (`Figures 1–17`, Monte Carlo plots) and informal scaling heuristics are non-theorem observational material and are not reproduced graphically.

## Module Map

| Module | Paper Section(s) | Key Declarations (`Papers.arxiv_2403_18153.*`) |
| --- | --- | --- |
| `Kernel.lean` | §1, §2 (`\ref{tkA}`) | `nearestKernel`, `nearestStepKernel`, `pow_apply_le_nearestKernel`, `nearestKernel_le_mul`, `nearestKernel_dirac` |
| `StationaryMap.lean` | §2 (`\ref{T:1}`, `\ref{VD}`, `\ref{tkA}`) | `nearestStationary`, `existsUnique_invariant_nearestKernel`, `tvDist_div_two_pow_comp_nearestStationary_le`, `support_nearestStationary` |
| `SymmetryFixedPoints.lean` | §3 (`\ref{L:sym}`, `\ref{sec:symmetry}`, `\ref{P:k=2}`) | `nearestStationary_one_two_eq_iff_two_two`, `nearestStationary_map_of_isometry`, `IsOmnipresent`, `nearestStationary_haar`, `nearestStationary_uniformProb` |
| `Feller.lean` | §2.1 (`\ref{Fel:1}`–`\ref{Fel:3a}`) | `HasNonatomicDist`, `HasNoDistTiesAt`, `HasAEDistTiesFree`, `isFellerKernel_nearestKernel_of_forall` |
| `FellerContinuity.lean` | §2.1 (`\ref{P:Feller}`) | `tendsto_bind_nearestKernel_of_le`, `tendsto_nearestStationary_of_hasAEDistTiesFree` |
| `FellerCounterexample.lean` | §2.1 ($\frac{1}{3}(\delta_0 + \delta_1 + \lambda)$) | `fellerCounterexampleMeasure`, `not_hasNoDistTiesAt_fellerCounterexample`, `not_isFellerKernel_fellerCounterexample` |
| `Binomial.lean` | §2 Remark (b), §4 (`\ref{Table:1}`) | `binomialStationaryMap`, `two_pow_sub_two_le_of_tvDist_div_two_le_quarter`, `exists_critical_seven_eight`, `not_isBinomialTypeII_seven_eight`, `binomial_table_one_classification` |
| `FiniteSpaces.lean` | §5 (`\ref{L:rank}`, `\ref{Con:12}`, `\ref{C:Euclid}`, `\ref{Fig:9points}`) | `IsRankMatrix`, `IsFeasibleRankMatrix`, `nearestStationary_uniformProb_of_latin`, `feasible_iff_symmetric_of_latin`, `FiniteDistinctOmnipresentConjecture`, `PlanarEuclideanDiracConjecture`, `ninePointPlanarSet` |
| `FivePointExample.lean` | §5.1 (5-point example) | `FivePointVertex`, `fivePointDist`, `fivePointRank`, `fivePointInvProb`, `exists_nonuniform_fullSupport_invariant_fivePoint`, `fivePointInvProb_approx` |
| `FourPointExample.lean` | §5.1 (`\ref{R2}`) | `FourPointVertex`, `fourPointRankR2`, `fourPointInvProb`, `nearestStationary_fourPointInvProb_one_two`, `tendsto_iterate_fourPoint_one_two_left`, `tendsto_iterate_fourPoint_two_two` |
| `WeightedTree.lean` | §6 (`\ref{sec:tree}`) | `WeightedTree`, `WeightedTree.Leaves`, `WeightedTree.IsBinaryTree`, `WeightedTree.isGromovHyperbolicWith_zero`, `HasDistinctPairwiseDist` |
| `ZeroHyperbolicFixedPoints.lean` | §6 (Gromov $0$-hyperbolic spaces) | `no_fullSupport_invariant_of_isGromovHyperbolic_zero`, `eq_twoPointProb_of_invariant_card_two`, `omnipresent_of_invariant_isGromovHyperbolic_zero` |
| `BinaryTreeLeaves.lean` | §6 (`\ref{Conj}`, `\ref{Fig:BTL}`) | `btl_no_fullSupport_invariant`, `btl_invariant_implies_omnipresent`, `btl_invariant_iff_omnipresent`, `exampleBTLTree`, `sevenLeafBTLTree` |
| `UnitInterval.lean` | §3.3, §7.1–7.2 | `unitIntervalReflect`, `unitIntervalUniformProb`, `unitIntervalTiltedProb`, `unitIntervalMoreTiltedProb`, `unitInterval_zero_one_invariant_four_eq_twoPointProb` |
| `UnitIntervalFixedPoints.lean` | §7.3 (`\ref{P:0122}`) | `sInf_atom_pos_of_invariant_one_two`, `sSup_atom_pos_of_invariant_one_two`, `unitInterval_invariant_one_two_iff_omnipresent`, `unitInterval_invariant_two_two_iff_omnipresent`, `unitInterval_no_nonOmnipresent_invariant` |
| `FourIntervalDiscrete.lean` | §7.4 ($\{0, 0.4, 0.6, 1\}$ Proposition) | `fourIntervalPoint`, `fourIntervalUniformProb`, `fourIntervalTransition`, `nearestKernel_fourIntervalUniformProb_three_four`, `nearestStationary_fourIntervalUniformProb` |
| `UnitIntervalDensityFactor.lean` | §7.3 (`\ref{sec:rig}`) | `unitIntervalDensityFactor`, `pow_mul_one_sub_pow_le_extremal`, `unitIntervalDensityFactor_lt_two_of_le_two` |
| `UnitIntervalDensity.lean` | §7.3 (`\ref{sec:rig}`) | `no_nonatomic_invariant_unitInterval_of_eq`, `no_nonatomic_invariant_unitInterval_of_factor_le_two`, `no_invariant_density_unitInterval` |
| `Circle.lean` | §8 (`\ref{sec:circle}`, `\ref{disc-density}`) | `circleUniformProb`, `nearestStationary_circleUniformProb`, `circlePolygonProb`, `nearestStationary_circlePolygonProb`, `iterate_circle_rotation_symm`, `circleSlantProb` |
| `HighDim.lean` | §9 (`\ref{sec:highdim}`) | `WeightedHypercube`, `highDimDensityProb`, `support_highDimDensityProb`, `hasAEDistTiesFree_highDimDensityProb`, `isFellerKernel_nearestKernel_highDimDensityProb` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for the single verified formalization note: Table 1 (`mappings_long.tex:548`) classifies `(j, k) = (7, 8)` as type `(ii)`, whereas it has type `(iii)` behavior with $p_{\mathrm{crit}} \in (0.04476, 0.04477)$.

Source paper: David J. Aldous, Madelyn Cruz, Shi Feng, *Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures*, `arXiv:2403.18153` (`mappings_long.tex`, 2024-03-26).

### 1. Misclassification of `(j, k) = (7, 8)` in Table 1 (`mappings_long.tex:548`)

- **Location in compiled source**: `mappings_long.tex:548` (`\label{Table:1}`, row `k = 8`, `arXiv:2403.18153`).
- **Published statement**: In Table 1 (`k` vs. qualitative behavior types `(i)`, `(iii)`, `(ii)` on the 2-element space $S = \{a, b\}$), the row for $k = 8$ reads:
  ```tex
  8 & [1 - 5] & 6\  (0.26405) & [7,8] \\
  ```
  placing both $j = 7$ and $j = 8$ in column `(ii)` (all iterates from $p \in (0, 1/2)$ converge to $1/2$).
- **Note**: For $(j, k) = (7, 8)$, the binomial stationary map $\pi_{7,8} : [0, 1] \to [0, 1]$ instead exhibits type `(iii)` behavior: it admits a unique critical interior fixed point $p_{\mathrm{crit}} \in (0.04476, 0.04477)$ (`p_crit ≈ 0.044767...`), with iterates $\pi_{7,8}^n(p) \to 0$ for every $p \in (0, p_{\mathrm{crit}})$ and $\pi_{7,8}^n(p) \to 1/2$ for every $p \in (p_{\mathrm{crit}}, 1/2)$. In particular, `(7, 8)` does not have type `(ii)` behavior.
- **Formalization in `Papers/arxiv_2403_18153/Binomial.lean`**:
  - Counterexample / refutation of the Table 1 `(ii)` placement:
    - `Papers.arxiv_2403_18153.exists_critical_seven_eight`: proves the existence of $p_{\mathrm{crit}} \in (0.04476, 0.04477)$ satisfying $\pi_{7,8}(p_{\mathrm{crit}}) = p_{\mathrm{crit}}$ with convergence to $0$ below $p_{\mathrm{crit}}$ and to $1/2$ above $p_{\mathrm{crit}}$.
    - `Papers.arxiv_2403_18153.isBinomialTypeIII_seven_eight`: concludes `IsBinomialTypeIII 7 8`.
    - `Papers.arxiv_2403_18153.not_isBinomialTypeII_seven_eight`: disproves `IsBinomialTypeII 7 8`.
  - Sharp repaired Table 1 classification:
    - `Papers.arxiv_2403_18153.binomial_table_one_classification`: establishes the complete iff classification of `IsBinomialTypeI j k`, `IsBinomialTypeII j k`, and `IsBinomialTypeIII j k` for all $2 \le k \le 9$ and $1 \le j \le k$, placing `(7, 8)` in Type `(iii)` alongside `(4, 5)`, `(5, 6)`, `(6, 7)`, `(6, 8)`, `(7, 9)`, and `(8, 9)` (leaving `(8, 8)` as the sole Type `(ii)` case for $k = 8$).

## Source & Attribution

- **Title**: *Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures*
- **Author(s)**: David J. Aldous, Madelyn Cruz, Shi Feng
- **Copyright**: Copyright © 2024 David J. Aldous, Madelyn Cruz, Shi Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18153 (`arXiv:2403.18153v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
