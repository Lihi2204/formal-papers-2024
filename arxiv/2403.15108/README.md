# Active Learning for Regression based on Wasserstein distance and GroupSort Neural Networks (`arXiv:2403.15108v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, empirical Wasserstein convergence rates,
Wasserstein Active Regression (WAR) algorithm, and GroupSort neural-network duality and
approximation theory from `WAR.tex`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below refer to compiled text before `\end{document}` in
`WAR.tex` (`arXiv:2403.15108v1`).

### 1. Empirical Wasserstein Concentration Rate for `d ≥ 2` (Corollary 1)

- **Source location**: `WAR.tex`, lines 118–140
  (`\label{coro:wass_emp_dist}`, `arXiv:2403.15108v1`).
- **Note**: Assuming $\mathbb{E}(X^{d/2 + 2}) < \infty$, Corollary 1 writes
  $$|\mathcal{R}_{P_X}(\hat h) - \mathcal{R}_{\mathbb{P}_{K \cup B}}(\hat h)| \le W_1(\mathbb{P}_n, \mathbb{P}_{K \cup B}) + O_{\mathbb{P}}\!\left(\frac{1}{n^{d/2}}\right),$$
  and its proof cites Theorem 2 of Fournier and Guillin (2015) with a $n^{-d/2}$ term. In
  Theorem 2 of Fournier and Guillin (2015) (with $p = 1$ and $q = d/2 + 2$), the concentration
  bound produces the $O_{\mathbb{P}}(n^{-1/2})$ rate only in dimension $d = 1$; for $d = 2$
  the rate is $O_{\mathbb{P}}(\log(n+2)/\sqrt{n})$, and for $d \ge 3$ the finite-sample rate is
  $O_{\mathbb{P}}(n^{-1/d})$. In fact, no rate of order $O_{\mathbb{P}}(n^{-d/2})$ can hold
  in any dimension $d \ge 2$, even for bounded compactly supported distributions.
- **Lean counterexamples** (`Papers/arxiv_2403_15108/EmpiricalRates.lean`, under standard Lean
  axioms):
  - `refute_coro_wass_emp_dist_twoPoint` and `not_coro_wass_emp_dist_poly_d_half`: for every
    `d ≥ 2`, taking the two-point measure `P_X = halfDiracOriginUnitVec d`
    ($\tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_{e_0}$, which has finite moments of every
    order), the jointly strictly convex $1$-Lipschitz loss `strictHuberRegLoss`
    (`isStrictlyConvexLoss_strictHuberRegLoss`), $1$-Lipschitz target $h(x) = x_0$, estimator
    $\hat h = 0$, $K = \{0\}$, and $B = \{1, \dots, n - 1\}$ for $n \ge 2$ (nonempty disjoint sets
    with $|K| \le |U|$ and $W_1(\mathbb{P}_n, \mathbb{P}_{K\cup B}) = 0$), for every `C > 0` and all
    sufficiently large `n`,
    `(Measure.pi fun _ : Fin n ↦ P_X).real {x | ... > C * n ^ (-d/2)} ≥ 3 / 16`.
  - `unifUnitCubeMeasure_wassersteinEDist_gt_mul_rpow_half` and
    `measureReal_unifUnitCubeMeasure_wassersteinEDist_gt_one`: for the uniform distribution
    `unifUnitCubeMeasure d` on $[0, 1]^d$, every empirical sample satisfies
    `W₁(μ_cube, ℙ_n) ≥ (1 / 8) * n ^ (-1/d) > C * n ^ (-d/2)` deterministically for all `d ≥ 2`
    and large `n`.
- **Amended theorems**: `coro_wass_emp_dist`, `coro_wass_emp_dist_adaptive`,
  `coro_wass_emp_dist_of_gt_two`, and `expected_empirical_risk_gap_le` formalize the sharp
  Fournier–Guillin bound across all `d ≥ 1` using `MeasureTheory.euclideanWassersteinRate d n`,
  while `coro_wass_emp_dist_dim_one` records the exact `O_ℙ(n^{-1/2})` specialization at
  `d = 1`.

### 2. Ambient Metric in GroupSort Kantorovich–Rubinstein Duality for `d ≥ 2` (Proposition 2)

- **Source location**: `WAR.tex`, lines 340–365
  (`\label{prop:was_GS_NN}`, `arXiv:2403.15108v1`).
- **Note**: Proposition 2 assumes a compact subset $\mathcal{X} \subset \mathbb{R}^d$
  "endowed with the $L_1$ metric" and states
  $$W_1(P, Q) = \sup_{\varphi \in \mathrm{GS}_2} \int_{\mathcal{X}} \varphi\,\mathrm{d}P - \int_{\mathcal{X}} \varphi\,\mathrm{d}Q.$$
  However, Assumption 1 (`WAR.tex:330-338`) constrains the first-layer
  weight matrix by $\|V_1\|_{2,\infty} \le 1$, so every function in $\mathrm{GS}_2$ is
  $1$-Lipschitz with respect to the **Euclidean ($L_2$) metric** on $\mathbb{R}^d$
  (`GroupSortNetwork.lipschitzWith_of_mem_GS`). While the $L_1$ and $L_2$ metrics coincide when
  $d = 1$, for all $d \ge 2$ a Euclidean $1$-Lipschitz potential can have difference at most
  $\sqrt{d}$ between $0$ and $(1, \dots, 1)$, whereas the $L_1$ distance is $d > \sqrt{d}$.
- **Lean counterexample** (`Papers/arxiv_2403_15108/GroupSort.lean`, under standard Lean axioms):
  - `not_prop2_wasserstein_groupSort2_l1`: for every `d ≥ 2`, on
    the compact hypercube $K_1 = [0, 1]^d \subset \ell_1(\mathbb{R}^d)$ with $P_1 = \delta_0$
    and $Q_1 = \delta_{(1,\dots,1)}$, we have `W₁(P₁, Q₁) = d`, while every `φ ∈ GS 2 d`
    satisfies `∫ φ dP₁ - ∫ φ dQ₁ ≤ √d < d`, so the supremum over `GS 2 d` is strictly less
    than `W₁(P₁, Q₁)`.
- **Amended theorems**: `prop2_wassersteinEDist_eq_iSup_groupSort2` and
  `prop2_wasserstein_toReal_eq_sSup_groupSort2` prove exact $\mathrm{GS}_2$ duality on compact
  subsets of Euclidean space `EuclideanSpace ℝ (Fin d)` in all dimensions `d`, and
  `prop2_wasserstein_groupSort2_l1_dim1` / `prop2_wasserstein_toReal_groupSort2_l1_dim1` verify
  the exact $\ell_1$ statement in dimension `d = 1`.

## Source & Attribution

- **Title**: *Active Learning for Regression based on Wasserstein distance and GroupSort Neural Networks*
- **Author(s)**: Benjamin Bobbia, Matthias Picard
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.15108 (`arXiv:2403.15108v1`); arXiv cs.LG (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axioms**: Every theorem in `Papers.arxiv_2403_15108` is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.
- **Mathematical scope**: All compiled definitions, assumptions, propositions, theorems,
  corollaries, algorithms, and key mathematical remarks in Sections 1–3 of `WAR.tex` are
  formalized inside `namespace Papers.arxiv_2403_15108` on canonical `Mathlib`, `TauCeti`,
  and `PaperLib` carriers.
- **Statement refinements (`## Formalization Notes`)**: Two compiled claims require refinements proved with
  compiling counterexamples and amended theorems:
  1. **Corollary 1**: the stated `O_ℙ(n^{-d/2})` rate holds for
     `d = 1` (`n^{-1/2}`) and fails for `d ≥ 2`; the amended bound uses the sharp
     Fournier–Guillin Euclidean rate (`log (n + 2) / √n` for `d = 2`, `n^{-1/d}` for `d ≥ 3`).
  2. **Proposition 2**: `W₁` duality over `GS₂` holds for compact
     subsets of Euclidean space (`L_2` metric) in all dimensions and for `d = 1` under `ℓ₁`, but
     fails under the `ℓ₁` metric for all `d ≥ 2` because Assumption 1 bounds `‖V₁‖_{2,∞} ≤ 1`.
- **Minor proof normalizations**: Remark 1 normalizes the composite loss by the full product
  factor `λ * (λ₁ + λ₂)` (`empirical_risk_bound_wasserstein_rescaled`), and Proposition 3
  constructs a single `GS₂` network from `ε` that simultaneously satisfies the size and depth
  bounds across all `0 < δ < ε` while guarding nonpositive logarithms when `(ε - δ) / 2 > √d`.
- **Empirical sections**: Sections 4–5 (`WAR.tex:412-673`) report experimental RMSE benchmarks on
  UCI datasets and contain no mathematical theorems; `Algorithm.lean` includes concrete
  non-vacuity and retraining-diversity instantiations in `EuclideanSpace ℝ (Fin 2)`.

## Module & Section Map

| Source Section (`WAR.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1.1–§1.2, §2.1 Thm. 1, Remark 1, Fig. 1 | `Papers/arxiv_2403_15108/Framework.lean` | `expectedRisk`, `subsetEmpiricalMeasure`, `empiricalRisk`, `IsStrictlyConvexLoss`, `strictHuberRegLoss`, `empirical_risk_bound_wasserstein`, `lipschitz_robustness`, `lipschitz_overfitting_bound`, `empirical_risk_bound_wasserstein_rescaled`, `kantorovich_potential_labeled_envelope` |
| §2.1 Coro. 1, `\label{eq:bound_milestone}` | `Papers/arxiv_2403_15108/EmpiricalRates.lean` | `empirical_risk_gap_le_wasserstein_empirical_add`, `expectedRisk_le_empiricalRisk_add_wasserstein`, `coro_wass_emp_dist`, `coro_wass_emp_dist_adaptive`, `expected_empirical_risk_gap_le`, `coro_wass_emp_dist_dim_one`, `refute_coro_wass_emp_dist_twoPoint`, `not_coro_wass_emp_dist_poly_d_half`, `unifUnitCubeMeasure_wassersteinEDist_gt_mul_rpow_half` |
| §2.2–§2.4 (`\label{eq:hatW_emp}`, Algs. 1–2) | `Papers/arxiv_2403_15108/Algorithm.lean` | `empiricalKRDiscrepancy`, `sSup_empiricalKRDiscrepancy_eq_wasserstein`, `sSup_empiricalKRDiscrepancy_eq_wasserstein_groupSort2`, `committeeUncertainty`, `meanSampleDist`, `penalizedUncertainty`, `acquisitionScore`, `warBatchSelect`, `war_retrained_diversity_vs_frozen`, `kmeansInit`, `fullWAR`, `exists_fullWAR_nontrivial_euclidean` |
| §3 (`\label{sec:GS_NN}`, Defs. 2–3, Assum. 1, Props. 2–3) | `Papers/arxiv_2403_15108/GroupSort.lean` | `groupSort_three_running_example_15`, `potentialDiff_lipschitz_supNormOn`, `exists_oneLipschitz_potential_within`, `prop2_wasserstein_toReal_eq_sSup_groupSort2`, `prop2_wasserstein_groupSort2_l1_dim1`, `not_prop2_wasserstein_groupSort2_l1`, `wasserstein_approx_error_splitting`, `groupSort2_wasserstein_approx_bounds` |
| Root export | `Papers/arxiv_2403_15108.lean` | Imports all four modules in `Papers.arxiv_2403_15108` |
