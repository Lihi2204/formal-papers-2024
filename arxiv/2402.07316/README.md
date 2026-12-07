# Bounds on Growth and Impossibility of Collapse for Point Vortex Systems (`arXiv:2402.07316`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bounds on Growth and Impossibility of Collapse for Point Vortex Systems*
- **Author(s)**: Samuel Zbarsky
- **Copyright**: Copyright © 2024 Samuel Zbarsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07316 (`arXiv:2402.07316v1`, submitted 2024-02-11); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate estimates, counterexamples, and main theorems from `pointvorticesedited.tex` (`arXiv:2402.07316v1`, submitted 2024-02-11) are formalized inside `namespace Papers.arxiv_2402_07316` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Conjecture 4 (`WeakNoSpiralGrowthConjecture`) is an open conjecture in the source paper and is formalized as a `Prop` predicate in `Defs.lean` rather than proved or assumed. The formalization reuses canonical planar Kirchhoff point-vortex and ODE continuation interfaces from `PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex` (`TauCeti.PDE.planarBiotSavartKernel`, `IsKirchhoffVortexTrajectoryOn`, `linearImpulse`, `angularImpulse`, `vortexVirial`, `kirchhoffHamiltonian`) and `PaperLib.Analysis.ODE.CompactExit`.

Standing assumptions from Section 1 (nonzero masses and collision-free initial positions at $t = 0$) and Section 5 (scale separation $C a \le b$) are explicitly satisfied and tested across the modules (`not_exists_sol_oneBigNegative_colliding_witness` in `OneBigNegative.lean`, `not_clusterEnergy_deriv_bound_without_scale_separation` in `Clusters.lean`, and explicit `0 < n i`, `y₀ ∈ vortexConfigSpace` hypotheses in `FiniteTimeStability.lean` and `Corollaries.lean`), while low-cardinality boundary cases (`n = 1` in Theorem 7 and `n < 2` in Theorem 11) are handled separately (`oneBigNegative_fin_one`, `thm_nocollisions_and_slow_growth`).

For genuine statement discrepancies in the compiled source established during formalization, see [Formalization Notes](#formalization-notes).

## Module Overview & Source Map

| Module | Compiled Source Section / Items | Main Lean Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §1 (Eq. (1), Conditions 1–2, Conjecture 4), §6 (Condition 10), §7 (Condition 14 — definitions) | `vortexKernel`, `vortexVelocity`, `IsPointVortexSolOn`, `linearImpulse`, `centerOfMass`, `secondMoment`, `vortexEnergy`, `virialQuantity`, conservation laws, `NoTranslationCondition`, `NoSpiralCondition`, `SimpleMassCondition`, `OrderMassCondition`, `WeakNoSpiralGrowthConjecture` |
| `MassConditions.lean` | §1, §6, §7 (implications among mass conditions) | `simpleMassCondition_to_orderMassCondition`, `OrderMassCondition.subsetMass_bounds`, `OrderMassCondition.noTranslation`, `OrderMassCondition.clusterPair_domination`, `OrderMassCondition.noSpiral`, `SimpleMassCondition.noSpiral` |
| `KernelTaylor.lean` | §1.1 (Eq. (2)), §1 & §3 (ODE uniqueness & breakdown), §5 (kernel Taylor bounds) | `iteratedFDeriv_vortexKernel`, `norm_iteratedFDeriv_vortexKernel_le`, `vortexKernel_taylor_sub_eq`, `norm_vortexKernel_taylor_sub_sub_le`, `vortexConfigSpace`, `locallyLipschitzOn_vortexVelocity`, `exists_global_or_maximal_collision`, `exists_collision_of_not_extendable` |
| `Examples.lean` | §1 (1-/2-vortex & equilateral orbits), §2 (Examples) | 1-/2-vortex orbits, `equilateralThreeVortex`, `selfSimilarMasses`, `selfSimilarExpandSol`, `selfSimilarCollapseSol`, `no_selfSimilar_of_sum_prod_ne_zero`, `no_selfSimilar_of_noSpiralCondition` |
| `MovementBound.lean` | §3 (Movement bound): Lemma 5, Theorem 6, Eqs. (3)–(4), collision breakdown | `subsetCenter`, `movement_bound_subset`, `movement_bound_subset_Icc`, `not_split_lower_bound_pos_without_abs`, `movement_bound`, `tendsto_limit_of_isPointVortexSolOn_Ico`, `CollidesAt`, `equivalence_collidesAt`, `exists_isolated_collision_cluster` |
| `OneBigNegative.lean` | §4 (One big negative): Theorem 7, Eq. (5) | `OneBigNegativeMass`, `subsetVirial`, `abs_deriv_subsetVirial_le`, `exists_global_and_bounded_of_oneBigNegative`, `oneBigNegative_fin_one`, `not_exists_sol_oneBigNegative_colliding_witness` |
| `Clusters.lean` | §5 (Clusters): Definition 8, Eq. (6), Lemma 9, Eqs. (7)–(10) | `IsClusterAt`, `IsIsolatedClusterAt`, `clusterCenter`, `replacedEnergy`, `clusterEnergy`, `clusterEnergy_deriv_bound`, `not_clusterEnergy_deriv_bound_without_scale_separation` |
| `SlowGrowthDefs.lean` | §6: shifted log-distance $\overline{d}$, interaction energy $E(S_1,\dots,S_k)$, average distance $\hat{d}$, Eqs. (12)–(13), Claim 13, Eqs. (14)–(19) | `SubsetOrderMassCondition`, `clusterDist`, `shiftedLogDist`, `subclusterEnergy`, `avgLogDist`, `IsScaleSeparatedAt`, `subclusterEnergy_approx`, `avgLogDist_approx`, `slowGrowthAlpha`, `slowGrowthKappa`, `claim13_distant_scales` |
| `SlowGrowthLemma.lean` | §6: Lemma 12, Eq. (11) | `lemma12Threshold`, `lemma12_subsetOrderMass`, `lemma12_orderMass`, `lemma12_simpleMass`, `lemma12_simpleMass_rpow` |
| `SlowGrowth.lean` | §6: Theorem 11 (including §7 Condition 14 generalization) | `singletonSubclusterPartition`, `exists_global_of_orderMass`, `thm_nocollisions_and_slow_growth_orderMass`, `thm_nocollisions_and_slow_growth`, `exists_simpleMassCondition_witness` |
| `ThreeVortexShape.lean` | §7 (supporting Corollary 16): three-vortex geometry & shape stability | `signedTriangleArea`, `sixteen_mul_sq_signedTriangleArea`, `threeVortexExpansionRate`, `IsSelfSimilarExpandingThreeVortex`, `shape_stability_of_virial_and_energy_close`, `exists_expansionRate_stability` |
| `ThreeVortexStability.lean` | §7 (supporting Corollary 16): three-cluster $\sqrt{1 + t}$ expansion bootstrap | `virialQuantity_sub_clusterCenter_eq`, `three_cluster_expansion_bound` |
| `FiniteTimeStability.lean` | §1 (Theorem 3), §7 (Corollary 15) | `swarmIndexEquiv`, `swarmClusterFinset`, `swarmMass`, `finiteTimeStability_of_partition`, `corollary15_orderMass`, `corollary15_simpleMass`, `corollary15_three_vortices`, `exists_corollary15_witness`, `isOpen_simpleMassCondition`, `isOpen_orderMassCondition`, `theorem3_overview` |
| `TwoScaleEnergy.lean` | §7 (supporting Corollary 16): two-scale energy derivative & distant-scale extensions | `clusterEnergy_deriv_bound_twoScale`, `IsTwoScaleSeparatedAt`, `subclusterEnergy_approx_twoScale`, `avgLogDist_change_le_twoScale`, `claim13_distant_scales_twoScale` |
| `TwoScaleLemma12.lean` | §7 (supporting Corollary 16): two-scale logarithmic-distance induction | `twoScaleLemma12Threshold`, `lemma12_twoScale_of_le`, `lemma12_twoScale`, `lemma12_twoScale_rpow` |
| `Corollaries.lean` | §7: Corollary 16 | `corollary16_of_partition`, `corollary16_orderMass`, `corollary16_simpleMass`, `exists_corollary16_witness`, `not_diam_le_rpow_at_zero` |

## Formalization Notes

### Statement Clarifications and Formalization Notes (`arXiv:2402.07316v1`)

This note records genuine statement and proof discrepancies identified in the compiled LaTeX source while formalizing Samuel Zbarsky, *Bounds on Growth and Impossibility of Collapse for Point Vortex Systems* (`pointvorticesedited.tex`, `arXiv:2402.07316v1`).

1. **Missing absolute value and interval endpoint mismatch in Lemma 5 (§3)**
   - **Source text**: In the proof of Lemma 5, the pair-distance lower bound and split-gap estimate Eq. (4) write $\sum_{k \in S} m_k$ without absolute value in the numerator:
     $$|x_i - x_j| \ge \frac{\sum_{k \in S} m_k}{\sum_{k \in S} |m_k|} \frac{C_S}{3}\sqrt{T}.$$
     When $\sum_{k \in S} m_k < 0$, the right-hand side is negative (`not_split_lower_bound_pos_without_abs` in `MovementBound.lean` verifies this for the `NoTranslationCondition` system $m = (-2, 1)$), so it cannot exceed $C_A + C_B + 1 > 0$. In addition, Lemma 5 assumes an ODE solution on $[t_1, t_1 + T)$ while stating the separation hypothesis and conclusion for $s \in [t_1, t_1 + T]$.
   - **Formalization & resolution**: `exists_pairwise_dist_ge_of_dist_center` and `movement_bound_subset` in `MovementBound.lean` use the strictly positive numerator $\lvert \sum_{k \in S} m_k \rvert$ guaranteed by `NoTranslationCondition`, proving the bound on `[t₁, t₁ + T)` (`movement_bound_subset`) and also on `[t₁, t₁ + T]` (`movement_bound_subset_Icc`) when the solution and separation hold on the closed interval.

2. **Dimension wording in Corollary 15 (§7)**
   - **Source text**: Corollary 15 begins with an arbitrary finite point-vortex system $(m_i, x_i(t))$ over $[0, T]$, and then writes *"for each of the three vortices"* (echoing Corollary 16), even though the proof and statement apply to any finite number $N$ of vortices.
   - **Formalization**: `FiniteTimeStability.lean` proves both the general arbitrary-`N` statements (`corollary15_orderMass`, `corollary15_simpleMass`, `finiteTimeStability_of_partition`, instantiated at `N = 2` in `exists_corollary15_witness`) and the `N = 3` specialization (`corollary15_three_vortices`).

3. **Initial-time $t = 0$ singularity of $t^a$ in Corollary 16 (§7)**
   - **Source text**: Corollary 16 concludes *"at all times $t$, we will have three clusters, each of diameter at most $t^a$ for some $a < 1/2$ and with the distance between clusters being at least $c\sqrt{t}$"*.
   - **Counterexample & formalization**: For any $a > 0$, $(0 : \mathbb{R})^a = 0$, so whenever at least one cluster contains two or more distinct vortices starting at collision-free positions, its diameter at $t = 0$ cannot satisfy $\le t^a$ (`not_diam_le_rpow_at_zero` in `Corollaries.lean`). Accordingly, `corollary16_of_partition`, `corollary16_orderMass`, and `corollary16_simpleMass` establish diameter bounds $(1 + t)^a$ and inter-cluster separation $c\sqrt{1 + t}$ for all $t \ge 0$, together with late-time bounds $t^{a'}$ (for $a < a' < 1/2$) and $c\sqrt{t}$ for all $t \ge T_1 \ge 1$ (and explicit mixed-sign realization `exists_corollary16_witness`).
