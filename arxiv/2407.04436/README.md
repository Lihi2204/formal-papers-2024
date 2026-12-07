# A Tunneling Method for Nonlinear Multi-objective Optimization Problems (`arXiv:2407.04436`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, tunneling constructions, algorithm structure, and
multi-objective performance-profile metrics from *A Tunneling Method for Nonlinear Multi-objective
Optimization Problems* by Bikram Adhikary and Md Abu Talhamainuddin Ansary (`arXiv:2407.04436`,
initial preprint July 2024; `2025-10-03` revision `tunnel_amsa_final.tex`, formatted for *Annals of
Mathematical Sciences and Applications*, 2026).

## Formalization Notes

The notes below record a statement discrepancy identified while formalizing Bikram Adhikary and
Md Abu Talhamainuddin Ansary, *A Tunneling Method for Nonlinear Multi-objective Optimization
Problems*, `arXiv:2407.04436` (`2025-10-03` revision `tunnel_amsa_final.tex`, formatted for
*Annals of Mathematical Sciences and Applications*, 2026).

---

### 1. Directional Quantification in Theorem 3.1

- **Source location**: `tunnel_amsa_final.tex`, Section 3, Theorem 3.1 (lines 227–232) and its
  proof (lines 233–311), in the `2025-10-03` revision of `arXiv:2407.04436`.
- **Compiled statement**:
  > Let $\bar{z}$ be a critical point of the problem $(\mathrm{TP})$. If, for every direction $d$
  > and for step size $\alpha \in (0, \bar{\alpha}]$, the point $\bar{z} + \alpha d$ lies closer
  > to $z^*$ than $\bar{z}$, then $\bar{z}$ is also a critical point of the problem
  > $(\mathrm{MOP}_{BC})$.
- **Explanation of discrepancy**:
  1. **Universal quantification over unconstrained directions is unsatisfiable**: In $\mathbb{R}^n$
     with $n \ge 1$ and $\bar{\alpha} > 0$, no pair of points $(\bar{z}, z^*)$ satisfies
     $\lVert \bar{z} + \alpha d - z^* \rVert \le \lVert \bar{z} - z^* \rVert$ for *every*
     direction $d \in \mathbb{R}^n$ and $\alpha \in (0, \bar{\alpha}]$: choosing $d = \bar{z} - z^*$
     when $\bar{z} \ne z^*$ (or any unit basis vector when $\bar{z} = z^*$) strictly increases the
     Euclidean distance to $z^*$.
  2. **Role of the directional condition in the proof**: In the compiled proof of Theorem 3.1
     (lines 241–245 and 297–301), assuming $\bar{z}$ is not a critical point of
     $(\mathrm{MOP}_{BC})$ yields a *specific* feasible descent direction $d$ of $\boldsymbol{\psi}$
     at $\bar{z}$, and the inequality
     $\lVert \bar{z} + \alpha d - z^* \rVert \le \lVert \bar{z} - z^* \rVert$ is invoked only for
     that direction $d$. When tunneling from a local Pareto-efficient anchor $z^*$ of a non-convex
     problem (as in Phase 1–2 of the method, lines 196, 202, and 335), the directional condition
     cannot simply be dropped: because
     $$\nabla \mathbb{T}_k(\bar{z}) = \lVert \bar{z} - z^* \rVert^{-2\eta} \left(\nabla \psi_k(\bar{z}) - \frac{2\eta(\psi_k(\bar{z}) - \psi_k(z^*))}{\lVert \bar{z} - z^* \rVert^2}(\bar{z} - z^*)\right),$$
     whenever $\psi_k(\bar{z}) < \psi_k(z^*)$ the radial term can cancel a nonzero objective
     gradient $\nabla \psi_k(\bar{z})$ at an interior point $\bar{z}$. (By contrast, if $z^*$ is
     already *globally* weakly efficient for $(\mathrm{MOP}_{BC})$, every $(\mathrm{TP})$-feasible
     point $\bar{z}$ satisfies $\psi_k(\bar{z}) \le \psi_k(z^*)$ and is therefore automatically
     globally weakly efficient and critical for $(\mathrm{MOP}_{BC})$, proved in
     `Papers.arxiv_2407_04436.isCriticalPoint_of_mem_tunnelingFeasibleSet_of_isWeaklyEfficient` in
     `Papers/arxiv_2407_04436/Tunneling.lean`.)
- **Lean counterexamples** (`Papers/arxiv_2407_04436/CriticalityTransfer.lean`):
  - `Papers.arxiv_2407_04436.not_forall_dir_closer_to_anchor`: proves that for every $n \ge 1$,
    $\bar{z}, z^* \in \mathbb{R}^n$, and $\bar{\alpha} > 0$,
    `¬ ∀ d α, 0 < α → α ≤ αBar → ‖zBar + α • d - zStar‖ ≤ ‖zBar - zStar‖`.
  - `Papers.arxiv_2407_04436.exists_tunneling_critical_not_mop_critical`: on
    $[0, 4]^2 \subset \mathbb{R}^2$ with $m = 2$, $\eta = 1$, and smooth polynomial objectives
    $\psi_1(x, y) = x^4 - 4 x^3 + 3 x^2 + y^2$ and $\psi_2(x, y) = x^4 - 4 x^3 + 3 x^2 + 2 y^2$,
    proves that $z^* = (0, 0)$ is a strict local Pareto-efficient and critical point of
    $(\mathrm{MOP}_{BC})$ and $\bar{z} = (2, 0)$ is both a critical point and a global
    Pareto-efficient solution of $(\mathrm{TP})$, yet $\bar{z}$ is not a critical point of
    $(\mathrm{MOP}_{BC})$.
- **Amended statements proved in Lean** (`Papers/arxiv_2407_04436/CriticalityTransfer.lean`):
  - `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_feasible_closer`: restricts
    the geometric closer-to-$z^*$ hypothesis from unconstrained directions $d \in \mathbb{R}^n$ to
    feasible box chords $d = z - \bar{z}$ ($z \in \mathcal{Z}$); verified jointly non-vacuous on a
    smooth non-convex bi-objective problem in
    `Papers.arxiv_2407_04436.exists_nontrivial_feasible_closer_theorem31_witness`.
  - `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_step_closer` and
    `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_descent_inward`: require the
    closer-to-$z^*$ (or inward inner-product $\langle \bar{z} - z^*, z - \bar{z} \rangle \le 0$)
    condition only along feasible first-order descent chords of $\boldsymbol{\psi}$ at $\bar{z}$,
    matching the compiled proof of Theorem 3.1; verified on an interior-coordinate example in
    `Papers.arxiv_2407_04436.exists_nontrivial_repaired_theorem31_witness`.
  - `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_obj_eq`: proves unconditional
    criticality transfer whenever $\psi_k(\bar{z}) = \psi_k(z^*)$ for all $k$.

## Source & Attribution

- **Title**: *A Tunneling Method for Nonlinear Multi-objective Optimization Problems*
- **Authors**: Bikram Adhikary and Md Abu Talhamainuddin Ansary (Department of Mathematics, Indian
  Institute of Technology Jodhpur, India)
- **Copyright**: Copyright © 2025 Bikram Adhikary and Md Abu Talhamainuddin Ansary, retained under
  the source license below.
- **Source**: https://arxiv.org/abs/2407.04436 (`arXiv:2407.04436v2`, initial preprint July 2024;
  `2025-10-03` revision `tunnel_amsa_final.tex`, formatted for *Annals of Mathematical Sciences and
  Applications*, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided on an "as-is" basis without
  warranties or conditions of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2407_04436.lean` and
  `Papers/arxiv_2407_04436/*.lean`) and companion documentation (`README.md`)
  constitute an AI-generated formalization adapted from the source article by translating its
  definitions, theorems, proofs, and algorithmic metrics into Lean 4 (including statement repairs
  noted in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Mathematical Scope & Verification Status

- **Axiomatic foundation**: Verified under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`). Zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses are used.
- **Formalized mathematical content (Sections 2–4)**:
  - **Section 2 (`Preliminaries.lean`)**: Box-constrained feasible sets in Euclidean space
    `EuclideanSpace ℝ (Fin n)`, ideal solutions, Pareto efficiency and weak efficiency, Pareto
    fronts, Fritz–John and KKT criticality systems (both in split upper/lower multiplier form and
    concatenated `Fin (2 * n) → ℝ` form), the first-order necessary condition for local and global
    weak efficiency (Theorem 2.1), and convex / strictly convex sufficiency of criticality (Note 1).
  - **Section 3 (`Tunneling.lean`, `CriticalityTransfer.lean`)**: The multi-objective tunneling
    function (both finite `ℝ`-valued away from the anchor and `EReal`-valued with `⊤` at the
    anchor), the tunneling feasible set, exact finite-step difference and Fréchet gradient
    formulas, KKT criticality for `(TP)` (proved necessary for every locally weakly efficient point
    of `(TP)`), global weak efficiency transfer, counterexamples and sharp amended formulations
    for Theorem 3.1, and concrete smooth non-convex bi-objective witnesses.
  - **Section 3.1 (`Algorithm.lean`)**: Finite Pareto dominance and nondominated filtering (`PF`,
    `PFT`, and multi-solver reference fronts), and the bounded-attempt Phase 2 tunneling loop with
    global-optimum stationary fallback, monotone coordinatewise objective non-increase,
    post-filtering dominance guarantees, and a smooth non-convex escape witness.
  - **Section 4 (`PerformanceMetrics.lean`)**: Dolan–Moré performance ratios and cumulative
    profiles over `ℝ` and `ℝ≥0∞` (guarding zero denominators and `⊤` failure sentinels), and the
    purity, front-sorted `Γ`-spread and `Δ`-spread, front-dominance Monte Carlo hypervolume /
    inverse hypervolume, and function-evaluation efficiency metrics.
- **Out-of-scope empirical computations**: In Section 4 (Table 1 and Figures 1–5) and Phase 0 of
  Algorithm 1, the paper reports numerical MATLAB (`R2024b`) experiments comparing `MOTM`,
  `MOSQCQP`, and `NSGA-II` across 42 benchmark problems using random initialization and quadratic
  subproblem solvers. Those empirical simulation runs are not deductive theorems and are outside
  the formalization scope, whereas all mathematical definitions and properties of the algorithm's
  tunneling/filtering stages and the five performance-profile indicators in Sections 3.1 and 4 are
  formalized.

## Section-to-Module Mapping

| Paper Section | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2407_04436.lean` | Re-exports all modules for `arXiv:2407.04436` |
| Section 2: Preliminaries, Theorem 2.1, Definition 1, Note 1 | `Papers/arxiv_2407_04436/Preliminaries.lean` | `Papers.arxiv_2407_04436.boxSet`, `Papers.arxiv_2407_04436.IsIdealSolution`, `Papers.arxiv_2407_04436.IsFritzJohnMultipliers`, `Papers.arxiv_2407_04436.IsFritzJohnMultipliersVec`, `Papers.arxiv_2407_04436.IsFritzJohnPoint`, `Papers.arxiv_2407_04436.IsCriticalPoint`, `Papers.arxiv_2407_04436.isFritzJohnPoint_of_isWeaklyEfficient`, `Papers.arxiv_2407_04436.exists_fritzJohnMultipliersVec_of_isWeaklyEfficient`, `Papers.arxiv_2407_04436.isWeaklyEfficient_of_isCriticalPoint_convex`, `Papers.arxiv_2407_04436.isEfficient_of_isCriticalPoint_strictConvex` |
| Section 3: Tunneling problem `(TP)`, auxiliary function, and KKT criticality | `Papers/arxiv_2407_04436/Tunneling.lean` | `Papers.arxiv_2407_04436.tunnelingFun`, `Papers.arxiv_2407_04436.tunnelingFunEReal`, `Papers.arxiv_2407_04436.tunnelingFeasibleSet`, `Papers.arxiv_2407_04436.tunnelingFun_sub_eq`, `Papers.arxiv_2407_04436.gradient_tunnelingFun`, `Papers.arxiv_2407_04436.IsTunnelingCriticalPoint`, `Papers.arxiv_2407_04436.isTunnelingCriticalPoint_of_isLocallyWeaklyEfficient`, `Papers.arxiv_2407_04436.isCriticalPoint_of_mem_tunnelingFeasibleSet_of_isWeaklyEfficient` |
| Section 3: Theorem 3.1 counterexamples and criticality transfer | `Papers/arxiv_2407_04436/CriticalityTransfer.lean` | `Papers.arxiv_2407_04436.not_forall_dir_closer_to_anchor`, `Papers.arxiv_2407_04436.exists_tunneling_critical_not_mop_critical`, `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_feasible_closer`, `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_descent_inward`, `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_step_closer`, `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_obj_eq`, `Papers.arxiv_2407_04436.exists_nontrivial_feasible_closer_theorem31_witness` |
| Section 3.1: Algorithm 1 filtering and Phase 2 tunneling loop | `Papers/arxiv_2407_04436/Algorithm.lean` | `Papers.arxiv_2407_04436.Dominates`, `Papers.arxiv_2407_04436.filterNondominated`, `Papers.arxiv_2407_04436.pooledFront`, `Papers.arxiv_2407_04436.referenceFront`, `Papers.arxiv_2407_04436.tunnelingStep`, `Papers.arxiv_2407_04436.tunnelingLoop`, `Papers.arxiv_2407_04436.tunnelingStep_stationary_of_empty`, `Papers.arxiv_2407_04436.tunnelingLoop_mono_obj`, `Papers.arxiv_2407_04436.exists_le_mem_pfAfter_of_converged`, `Papers.arxiv_2407_04436.exists_nontrivial_tunnelingLoop_witness` |
| Section 4: Performance profiles and multi-objective quality indicators | `Papers/arxiv_2407_04436/PerformanceMetrics.lean` | `Papers.arxiv_2407_04436.performanceRatio`, `Papers.arxiv_2407_04436.performanceProfile`, `Papers.arxiv_2407_04436.performanceRatioENNReal`, `Papers.arxiv_2407_04436.performanceProfileENNReal`, `Papers.arxiv_2407_04436.purityMetric`, `Papers.arxiv_2407_04436.sortedObjSeq`, `Papers.arxiv_2407_04436.augmentedObjVals`, `Papers.arxiv_2407_04436.frontObjGaps`, `Papers.arxiv_2407_04436.gammaSpread`, `Papers.arxiv_2407_04436.deltaSpread`, `Papers.arxiv_2407_04436.dominatedSampleIndices`, `Papers.arxiv_2407_04436.mcHypervolume`, `Papers.arxiv_2407_04436.invMcHypervolume`, `Papers.arxiv_2407_04436.funcEvalMetric` |

See `## Formalization Notes` for details on the directional hypothesis of Theorem 3.1.
