# Formalization of `arXiv:2406.14905`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Morteza Maleknia and Majid Soleimani-damaneh, *An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex multiobjective optimization* (`arXiv:2406.14905`, compiled source `Paper4.tex`).

All definitions, algorithms, lemmas, theorems, remarks, and test-problem analyses are formalized in `namespace Papers.arxiv_2406_14905` on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `VariationalAnalysis.clarkeGradSubdiff`, `NonsmoothOptimization.goldsteinSubdiff`, `Optimization.metricProj`, `Multiobjective.IsEfficient`, `Multiobjective.IsParetoCritical`) and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source inspected: `Paper4.tex` (`arXiv:2406.14905`, Morteza Maleknia and Majid Soleimani-damaneh, *An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex multiobjective optimization*).

### 1. Fixed-radius upper semicontinuity of the open-ball Goldstein $\varepsilon$-subdifferential (Section 2, lines 113 and 123–125)

- **Compiled statement**: In Section 2 (`Paper4.tex`, line 113), the ball $\mathcal{B}(\bm x, \varepsilon)$ is defined as the **open** ball $\{\bm y \in \mathbb{R}^n : \|\bm y - \bm x\| < \varepsilon\}$, and line 123 defines the Goldstein $\varepsilon$-subdifferential by
  $$\partial_\varepsilon f(\bm x) := \mathrm{cl\,conv}\{\partial f(\bm y) : \bm y \in \mathcal{B}(\bm x, \varepsilon)\}.$$
  Line 125 then asserts that for any fixed $\varepsilon > 0$, the set-valued map $\partial_\varepsilon f : \mathbb{R}^n \rightrightarrows \mathbb{R}^n$ is upper semicontinuous.
- **Why this fails as written**: With the open ball $\mathcal{B}(\bm x, \varepsilon)$, boundary points at distance exactly $\varepsilon$ from $\bm x$ are excluded from $\partial_\varepsilon f(\bm x)$ but enter $\mathcal{B}(\bm y, \varepsilon)$ for arbitrarily close points $\bm y \to \bm x$, causing $\partial_\varepsilon f(\bm y)$ to jump discontinuously outside an open neighborhood of $\partial_\varepsilon f(\bm x)$.
- **Formalized counterexample**: `Papers.arxiv_2406_14905.goldsteinOpenSubdiff_fixed_radius_not_usc_counterexample` in `Papers/arxiv_2406_14905/Semismoothness.lean` proves that for the convex coercive function $f : \mathbb{R}^1 \to \mathbb{R}$ given by $f(x) = |x_0 - 1/2|$ (which satisfies `ConvexOn ℝ Set.univ f` and `StandingAssumption (fun _ : Fin 1 ↦ f) 0`), at $\varepsilon = 1/2$:
  - $\partial_{1/2} f(0) = \{-e_0\}$,
  - for every $t \in (0, 1/2)$, $+e_0 \in \partial_{1/2} f(t e_0)$,
  - hence $\partial_{1/2} f(y) \not\subseteq \mathcal{B}(-e_0, 1)$ arbitrarily close to $y = 0$, giving a counterexample to upper semicontinuity at fixed $\varepsilon = 1/2$.
- **Adjusted formulation & impact on main theorems**:
  1. At fixed $\varepsilon \ge 0$, upper semicontinuity in $x$ holds for the **closed-ball** Goldstein subdifferential `NonsmoothOptimization.goldsteinSubdiff f ε x` (`Papers.arxiv_2406_14905.mem_goldsteinSubdiff_of_tendsto` and `Papers.arxiv_2406_14905.eventually_goldsteinSubdiff_subset_of_isOpen` in `Papers/arxiv_2406_14905/Defs.lean`).
  2. In the proof of Theorem 4.3 (`Paper4.tex`, lines 642–645), upper semicontinuity is only invoked in the joint limit $(y_\nu, \varepsilon_\nu) \to (x^*, 0^+)$. That joint closed-graph upper semicontinuity holds directly for the **open-ball** definition `goldsteinOpenSubdiff` (`Papers.arxiv_2406_14905.mem_clarkeGradSubdiff_of_tendsto_goldsteinOpenSubdiff` in `Papers/arxiv_2406_14905/Defs.lean`), so every numbered lemma and theorem of Sections 3 and 4 holds verbatim for the open-ball Goldstein subdifferential without modification.

## Source & Attribution

- **Title**: *An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex multiobjective optimization*
- **Author(s)**: Morteza Maleknia, Majid Soleimani-damaneh
- **Copyright**: Copyright © 2024 Morteza Maleknia, Majid Soleimani-damaneh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14905 (`arXiv:2406.14905v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2406_14905.lean`: Root export module importing all seven submodules.
- `Papers/arxiv_2406_14905/Defs.lean`: Section 2 preliminaries — Rademacher a.e. differentiability, Clarke subdifferential characterizations, compactness, generalized directional derivative support formula, open-ball Goldstein $\varepsilon$-subdifferential (`goldsteinOpenSubdiff`), local boundedness, joint $(y, \varepsilon) \to (x^*, 0^+)$ upper semicontinuity, and closed-ball fixed-$\varepsilon$ upper semicontinuity.
- `Papers/arxiv_2406_14905/Substationarity.lean`: Pareto efficiency bridge, Clarke substationarity (`IsClarkeSubstationary`), convex-hull-of-union simplex characterization, smooth Pareto criticality equivalence, finite working-set hull (`approxHull`), minimum-norm subproblem (`minNormSubgrad`), and Definition 4.1 (`IsDeltaSubstationary`).
- `Papers/arxiv_2406_14905/Semismoothness.lean`: Definition 2.1 (`IsWeaklyUpperSemismooth`) and its real-valued / non-monotone sequence equivalences, sublevel sets and Assumption 4.1 (`StandingAssumption`), weak upper semismoothness of $C^1$, convex, concave, and finite max/min of $C^1$ functions, and the counterexample `goldsteinOpenSubdiff_fixed_radius_not_usc_counterexample`.
- `Papers/arxiv_2406_14905/DescentDirection.lean`: Section 3 descent directions (`IsDescentDirection`), Lemma 3.1 (`isDescentDirection_of_min_norm_clarkeSubdiffHull`), Pareto optimality necessary conditions, Goldstein steepest-descent subproblem `(5)`, sufficient decrease `(7)` and exact index set `(8)`, Algorithm 1 (`lbls`) with Case I/II dichotomy, working-set enrichment, and Lemma 3.2 (`notMem_convexHull_of_inner_normalizedSearchDir_ge`).
- `Papers/arxiv_2406_14905/LineSearch.lean`: Section 3 Algorithm 2 (`FES`: `fesLower`, `fesUpper`, `IsFesSequence`, midpoint/canonical realizations), Lemma 3.3 parts (i)–(iii) (`fes_bounds_invariants`, `exists_tendsto_fes_limit`, `infinite_fesUpperUpdateSet`), Theorem 3.4 finite termination (`fes_terminates`), and the concrete `fes` operator.
- `Papers/arxiv_2406_14905/GlobalConvergence.lean`: Section 4 Algorithm 3 (`DS-SP`: `dsspSeriousSteps`, `IsDsspSequence`, `dsspPoints`, `dsspSets`), Lemma 4.1 (`finite_dsspSeriousSteps`), Theorem 4.2 (`dssp_terminates`, `dssp`, `dssp_spec`), Remark 4.1 (`isClarkeSubstationary_of_mapClusterPt_isDeltaSubstationary`), Algorithm 4 (`IsAlg4Sequence`, `alg4Seq`, `alg4_terminates_of_pos`), and Theorem 4.3 (`alg4_exists_clusterPt`, `alg4_clusterPt_isClarkeSubstationary`, `alg4Seq_exists_clusterPt`, `alg4Seq_clusterPt_isClarkeSubstationary`).
- `Papers/arxiv_2406_14905/TestProblems.lean`: Section 6 `SUMOPT` parameter schedules and strict two-sided backtracking bounds (`sumoptBacktracks_strict_bounds`, `sumoptMainSchedule_properties`, `p1Schedule_properties`), `HAS`/`HRS` Pareto-front uniformity indicators, concrete multiobjective problems `P1`, `FL` (with weighted-sum scalarization `WS`), and `F_MOP`, and end-to-end instantiations of Theorems 4.2 and 4.3 on `P1` and `F_MOP`.

## Paper-to-Lean Correspondence

| Paper item (`Paper4.tex`) | Lean declaration (`Papers.arxiv_2406_14905`) | Module |
| --- | --- | --- |
| Section 2 Clarke & Goldstein $\partial_\varepsilon f(x)$ | `clarkeGradSubdiff_eq_convexHull_limitingGradient`, `goldsteinOpenSubdiff`, `mem_clarkeGradSubdiff_of_tendsto_goldsteinOpenSubdiff` | `Defs.lean` |
| Definition 2.1 (Weakly upper semismooth) | `IsWeaklyUpperSemismooth`, `IsWeaklyUpperSemismooth.of_convexOn`, `IsWeaklyUpperSemismooth.finset_sup'_of_contDiff` | `Semismoothness.lean` |
| Problem `(1)` & Clarke substationarity | `isEfficient_univ_iff_no_dominating`, `IsClarkeSubstationary`, `isClarkeSubstationary_iff_exists_weights` | `Substationarity.lean` |
| Lemma 3.1 (Descent direction from minimum-norm Clarke subgradient) | `isDescentDirection_of_min_norm_clarkeSubdiffHull`, `isClarkeSubstationary_of_isEfficient` | `DescentDirection.lean` |
| Algorithm 1 (`LBLS`) | `lbls`, `lbls_dichotomy`, `lbls_pos_imp`, `lbls_eq_zero_imp` | `DescentDirection.lean` |
| Lemma 3.2 (Working-set separation criterion) | `notMem_approxHull_of_inner_normalizedSearchDir_ge`, `notMem_convexHull_of_inner_normalizedSearchDir_ge` | `DescentDirection.lean` |
| Algorithm 2 (`FES`) | `IsFesSequence`, `fesSteps`, `fesMidpointSteps`, `fes`, `fes_spec` | `LineSearch.lean` |
| Lemma 3.3 | `fes_bounds_invariants`, `exists_tendsto_fes_limit`, `infinite_fesUpperUpdateSet` | `LineSearch.lean` |
| Theorem 3.4 | `fes_terminates`, `fes_terminates_of_mem_lbls` | `LineSearch.lean` |
| Definition 4.1 | `IsDeltaSubstationary`, `isDeltaSubstationary_iff_norm_minNormSubgrad_le` | `Substationarity.lean` |
| Algorithm 3 (`DS-SP`) | `IsDsspSequence`, `dsspPoints`, `dsspSets`, `dssp`, `dssp_spec` | `GlobalConvergence.lean` |
| Assumption 4.1 | `StandingAssumption`, `StandingAssumption.exists_global_min` | `Semismoothness.lean` |
| Lemma 4.1 | `finite_dsspSeriousSteps` | `GlobalConvergence.lean` |
| Theorem 4.2 | `dssp_terminates`, `dssp_spec` | `GlobalConvergence.lean` |
| Algorithm 4 | `IsAlg4Sequence`, `alg4Seq`, `alg4Sets`, `isAlg4Sequence_alg4Seq`, `alg4_terminates_of_pos` | `GlobalConvergence.lean` |
| Theorem 4.3 | `alg4_exists_clusterPt`, `alg4_clusterPt_isClarkeSubstationary`, `alg4Seq_exists_clusterPt`, `alg4Seq_clusterPt_isClarkeSubstationary` | `GlobalConvergence.lean` |
| Remark 4.1 | `isClarkeSubstationary_of_mapClusterPt_isDeltaSubstationary` | `GlobalConvergence.lean` |
| Section 6 (`SUMOPT`, `HAS`/`HRS`, `P1`, `FL`, `F_MOP`) | `sumoptMainSchedule_properties`, `p1Schedule_properties`, `one_le_hrsIndicator`, `standingAssumption_problemP1`, `isClarkeSubstationary_flowerMOP_iff`, `standingAssumption_sparseLinearSystemMOP`, `problemP1_alg4_convergence`, `sparseLinearSystemMOP_alg4_convergence` | `TestProblems.lean` |

## Formalization Context

- **Axioms**: Every theorem and lemma is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: See `## Formalization Notes` for the fixed-radius open-ball Goldstein upper-semicontinuity note (`Paper4.tex`, lines 113 and 123–125) together with the formalized counterexample and repairs.
- **Empirical experiments**: Section 6 MATLAB/Fortran numerical benchmark tables, CPU timings, random-seed outputs, and empirical plots (`Tables 1–4`, `Figures 1–2`) are non-theorem experimental data and are not reproduced as numerical tables; all analytical definitions, schedules, indicators, and test-problem structural properties from Section 6 are formalized in `TestProblems.lean`.
