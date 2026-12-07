# A Note on Weak Banach Mean Equicontinuity (`arXiv:2401.09744v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongxuan Yang and Xiaojun Huang, *"A note on weak Banach mean equicoontinuity"*, `arXiv:2401.09744v1`.

## Formalization Notes

- **Paper**: Zhongxuan Yang and Xiaojun Huang, *"A note on weak Banach mean equicoontinuity"*, `arXiv:2401.09744v1` (`main.tex`).

### 1. Converse Direction of Theorem 5.6 (`main.tex:1043–1047`)

- **Compiled statement (`main.tex:1043`)**:
  > **Theorem 5.6.** Let $(X, T)$ be a topological dynamical system. Then $(X, T)$ is uniquely ergodic if and only if $N(\underline{BF}) = X \times X$.

- **Analysis**:
  Under the standing assumptions of `arXiv:2401.09744v1` (`main.tex:121–122`, where $(X, T)$ is a continuous self-map of a compact metric space $X$), the forward implication ($(X, T)$ uniquely ergodic $\implies N(\underline{BF}) = X \times X$, `main.tex:1045`) holds without additional hypotheses (`Papers.arxiv_2401_09744.zeroLowerBFLocus_eq_univ_of_isUniquelyErgodic`).

  In the proof of the converse implication (`main.tex:1047`), the argument takes two ergodic Borel probability measures $\mu_1, \mu_2$ on $(X, T)$ and cites Kerr and Li ([4], *Ergodic Theory: Independence and Dichotomies*, Springer, 2016, Theorem 4.28, p. 90) to obtain points $x, y \in X$ satisfying $M_{B,x} = \{\mu_1\}$ and $M_{B,y} = \{\mu_2\}$ (that is, *uniformly* generic points in the uniform basins $B(\mu_1)$ and $B(\mu_2)$). However, Theorem 4.28 of Kerr and Li (Birkhoff's pointwise ergodic theorem) guarantees $\mu$-almost everywhere convergence of standard Cesàro averages $\frac{1}{n} \sum_{k=0}^{n-1} f(T^k x)$, rather than convergence along arbitrary Banach intervals $[m, n)$ with $n - m \to +\infty$; an ergodic measure on a compact metric dynamical system can have an empty uniform basin (`M_{B,x} = \{\mu\}` for no $x \in X$).

  (Note: the same citation to [4], Theorem 4.28 appears in the converse proof of Theorem 5.4 at `main.tex:1025`, where the stronger hypothesis $N(BF) = X \times X$ is assumed; Theorem 5.4 itself holds unconditionally because $BF(x, y) = 0$ implies $\overline{F}(x, y) = 0$, allowing standard Cesàro Birkhoff averages and dominated convergence on $\mu \times \mu_0$ to conclude unique ergodicity in `Papers.arxiv_2401_09744.isUniquelyErgodic_iff_zeroBFLocus_eq_univ`.)

- **Counterexample (`Papers/arxiv_2401_09744/Theorem56Counterexample.lean`)**:
  We construct a nonempty, nontrivial closed shift-invariant subshift `DiffBasisSubshift` of $\mathbb{N} \to \mathrm{Bool}$ (equipped with the compact product metric induced from `PiNat.metricSpace` and continuous left shift `diffBasisShift`) based on multiscale difference-basis zero windows:
  - `(DiffBasisSubshift, diffBasisShift)` is a nonempty, nontrivial compact metric Borel dynamical system with continuous map (`instMetricSpaceDiffBasisSubshift`, `instCompactSpaceDiffBasisSubshift`, `instBorelSpaceDiffBasisSubshift`, `instNonemptyDiffBasisSubshift`, `instNontrivialDiffBasisSubshift`, `continuous_diffBasisShift`).
  - Every pair $(x, y)$ satisfies $\underline{BF}(x, y) = 0$, so $N(\underline{BF}) = X \times X$ (`Papers.arxiv_2401_09744.zeroLowerBFLocus_diffBasisShift_eq_univ`).
  - `(DiffBasisSubshift, diffBasisShift)` admits at least two distinct shift-invariant Borel probability measures and is therefore not uniquely ergodic (`Papers.arxiv_2401_09744.not_isUniquelyErgodic_diffBasisShift`, `Papers.arxiv_2401_09744.exists_counterexample_theorem56_converse`), and exhibits an ergodic Borel probability measure whose uniform basin is empty (`Papers.arxiv_2401_09744.exists_ergodic_uniformBasin_diffBasisShift_eq_empty`).

- **Amended statements (`Papers/arxiv_2401_09744/InvariantMeasures.lean`)**:
  1. `Papers.arxiv_2401_09744.zeroLowerBFLocus_eq_univ_of_isUniquelyErgodic`: proves the unconditional forward implication `IsUniquelyErgodic T → zeroLowerBFLocus T = Set.univ`.
  2. `Papers.arxiv_2401_09744.isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_ergodic_uniformBasin_nonempty`: proves `IsUniquelyErgodic T ↔ zeroLowerBFLocus T = Set.univ` under the hypothesis invoked at `main.tex:1047` that every ergodic Borel probability measure $\mu$ has nonempty uniform basin `(uniformBasin T μ).Nonempty`.
  3. `Papers.arxiv_2401_09744.isUniquelyErgodic_iff_zeroLowerBFLocus_eq_univ_of_uniformlyGenericSet_eq_univ`: proves `IsUniquelyErgodic T ↔ zeroLowerBFLocus T = Set.univ` when every point of $X$ is uniformly generic (`uniformlyGenericSet T = Set.univ`).

## Source & Attribution

- **Title**: *A note on weak Banach mean equicoontinuity*
- **Author(s)**: Zhongxuan Yang, Xiaojun Huang
- **Copyright**: Copyright © 2024 Zhongxuan Yang, Xiaojun Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.09744 (`arXiv:2401.09744v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2401_09744/` live inside `namespace Papers.arxiv_2401_09744` (exported via `Papers/arxiv_2401_09744.lean`) and depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture or preprint hypotheses.

Every compiled definition, lemma, claim, proposition, theorem, and corollary across Sections 1–6 of `arXiv:2401.09744v1` (`main.tex`) is formalized on canonical topological, metric, and Borel probability-measure carriers:

- Compact metric topological dynamical systems `(X, T)` on `[MetricSpace X] [CompactSpace X]` with `Continuous T` (and `[MeasurableSpace X] [BorelSpace X]` where Borel measures enter).
- Canonical ergodic and topological dynamics predicates from `Mathlib` and `PaperLib`: `MeasureTheory.ProbabilityMeasure`, `MeasureTheory.MeasurePreserving`, `MeasureTheory.Ergodic`, `MeasureTheory.IsUniquelyErgodic`, `MeasureTheory.IsStrictlyErgodic`, `birkhoffAverage`, `Dynamics.IsPointTransitive`, `Dynamics.IsTopologicallyTransitive`, and `Dynamics.IsMinimalSubset`.
- **Formalization note (Theorem 5.6)**: In `main.tex:1043–1047`, the forward direction (`IsUniquelyErgodic T → zeroLowerBFLocus T = Set.univ`) holds without extra hypotheses, whereas the unguarded converse fails on a compact metric difference-basis subshift constructed in `Theorem56Counterexample.lean` (`exists_counterexample_theorem56_converse`). Both sharp repaired equivalences (under nonemptiness of ergodic uniform basins and under `uniformlyGenericSet T = Set.univ`) are proved in `InvariantMeasures.lean`; see `## Formalization Notes` for details.

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Pseudometrics.lean` | Section 1 (`main.tex:148–210`) | Banach-interval filter `banachIntervalFilter`, finite-window permutation matching (`permMatchSum`, `permMatchAvg`, `orbitMatchAvg`), weak Banach mean and weak mean pseudometrics (`upperBF`, `lowerBF`, `HasBF`, `bfDist`, `upperF`, `lowerF`, `HasF`, `fDist`), zero loci/fibers, and **Definitions 1.1–1.4** (`IsUpperFContinuous`, `IsFContinuous`, `IsUpperBFContinuous`, `IsBFContinuous`). |
| `Defs.lean` | Section 2.1–2.2 (`main.tex:212–270`) | Canonical `PaperLib` subset-density characterizations (`Dynamics.upperNaturalDensity`, `ProbabilityTheory.lowerAsymptoticDensity`, `ProbabilityTheory.HasAsymptoticDensity`, `Dynamics.upperBanachDensityNat`, `upperBanachDensityNat_eq_limsup_banachIntervalFilter`), window and Cesàro time averages (`banachTimeAvg`, `cesaroTimeAvg`), Banach empirical measures (`banachEmpiricalMeasure`), invariant-measure cluster sets `banachMeasureSet` ($M_{B,x}$), generic/uniformly generic points (`IsGenericPt`, `IsUniformlyGenericPt`, `uniformlyGenericSet`), `uniformTimeAvg`, `timeAvg`, `uniformBasin`, and **Definition 2.1** (`IsUniformlyPhysicalMeasure`). |
| `Prelims.lean` | Section 2.2 (`main.tex:240–288`) | Nonemptiness and $T$-invariance of $M_{B,x}$, weak-* characterizations of `IsUniformlyGenericPt` and `IsGenericPt`, **Lemma 2.2** (Portmanteau bounds along `banachIntervalFilter`), and **Lemma 2.3** (pairwise disjoint closed/open small-diameter covers capturing $1 - \varepsilon$ of mass). |
| `Basic.lean` | Section 3 (`main.tex:289–552`) | **Proposition 3.1** (symmetry and triangle inequalities), **Proposition 3.2** (shift invariance of `upperBF`, `lowerBF`, `bfDist`, and zero loci/fibers), **Proposition 3.3** (`upperBF_le_of_disjoint_sets`), and **Proposition 3.4** (`lowerBF_le_of_disjoint_sets_seq`). |
| `Replication.lean` | Section 4 (`main.tex:554–620`) | **Lemma 4.1** (`permMatchSum_replicate_eq` via the Birkhoff–von Neumann theorem on doubly stochastic matrices), subset-replication lower bound `inf_bij_subset_replicate`, and cell quantization `quantizePt`. |
| `QuantizedBounds.lean` | Section 4 (`main.tex:621–898`) | **Lemma 4.3** (`permMatchAvg_quantized_approx`), **Claim 1** (`card_visits_ge_mul_truncated`), **Lemma 4.4** (`permMatchAvg_quantized_lower_bound`), and **Lemma 4.5** (`permMatchAvg_quantized_upper_bound`). |
| `UniformlyGeneric.lean` | Section 4 (`main.tex:566–930`) | General window-filter convergence `limsup_eq_liminf_orbitMatchAvg_of_tendsto_empirical`, **Theorem 4.2** (`hasBF_of_isUniformlyGenericPt`), and `hasF_of_isGenericPt`. |
| `InvariantMeasures.lean` | Section 5 (`main.tex:932–1048`) | Continuous-observable comparison `abs_banachTimeAvg_sub_le_of_orbitMatchAvg`, **Proposition 5.1** (`banachMeasureSet_eq_of_bfDist_eq_zero`), **Proposition 5.2** (`banachMeasureSet_inter_nonempty_of_lowerBF_eq_zero`), **Proposition 5.3** (`bfDist_eq_zero_iff_banachMeasureSet_eq_of_isUniformlyGenericPt`), **Theorem 5.4** (`isUniquelyErgodic_iff_zeroBFLocus_eq_univ`, `isUniquelyErgodic_iff_zeroUpperBFLocus_eq_univ`), **Corollary 5.5** (`isUniquelyErgodic_of_isPointTransitive_isUpperBFContinuous`, `isUniquelyErgodic_of_isTopologicallyTransitive_isUpperBFContinuous`), and **Theorem 5.6** (forward direction + two sharp repaired equivalences). |
| `PhysicalMeasures.lean` | Section 5 (`main.tex:1051–1081`) | Continuity of `orbitMatchAvg`, Borel measurability of `upperBF`, `lowerBF`, $N(\overline{BF})$, $N(BF)$, $N(\underline{BF})$, `uniformlyGenericSet` ($Q$), and `uniformBasin`, plus **Theorem 5.7** (`exists_isUniformlyPhysicalMeasure_tfae`). |
| `Theorem56Counterexample.lean` | Section 5 Formalization note & Domain Witnesses | Compact difference-basis subshift `(DiffBasisSubshift, diffBasisShift)` disproving the unguarded converse of Theorem 5.6 (`exists_counterexample_theorem56_converse`), plus concrete domain witnesses on irrational circle rotation (`AddCircle (1 : ℝ)`) and `Bool`. |
| `WeakMeanEquic.lean` | Section 6, Part I (`main.tex:1084–1255`) | Pseudometric API for `upperF`/`lowerF`, **Lemma 6.1** (`isUpperFContinuous_iff_isFContinuous`), **Lemma 6.2** (`isUniformlyGenericPt_of_isUniquelyErgodic`, `timeAvg_eq_uniformTimeAvg_of_isUniquelyErgodic`), **Lemma 6.3** (`isGenericPt_of_isUpperFContinuous`), **Lemma 6.9** (`isUniquelyErgodic_of_isPointTransitive_isUpperFContinuous`), general-filter Claim 2, and **Lemma 6.13** (`isUpperFContinuous_iff_forall_hasContinuousTimeAvg`). |
| `Equicontinuity.lean` | Section 6, Part II (`main.tex:1095–1261`) | **Proposition 6.4** (`isUniformlyGenericPt_of_isUpperBFContinuous`), **Proposition 6.5** (`isUniformlyGenericPt_of_isBFContinuous`), **Proposition 6.6** (`isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isPointTransitive`), **Theorem 6.7** (`isUpperBFContinuous_iff_isBFContinuous`), **Theorem 6.8** (`isUpperBFContinuous_iff_isUpperFContinuous_of_isUniquelyErgodic`), **Theorem 6.10** (`isUpperBFContinuous_iff_isUpperFContinuous_of_isPointTransitive`), **Corollary 6.11** (`isUpperBFContinuous_iff_isUpperFContinuous_of_isMinimalSubset_univ`), **Claim 2** (`exists_open_thickening_liminf_gap_of_upperBF_ge`), **Theorem 6.12** (`isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg`), and **Corollaries 6.14–6.16**. |
