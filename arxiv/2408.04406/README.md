# Finite sample learning of moving targets

Lean 4 formalization of Nikolaus Vertovec, Kostas Margellos, and Maria Prandini, *"Finite sample learning of moving targets"* (`arXiv:2408.04406v2`, `arXiv math.OC (2025)`).

## Formalization Notes

### 1. Strict `< 0` Inequality in the Polytope MILP $I_0$ Constraint (Section 4, Eqs. (33) and (36))

- **Source location**: `4-HypothesisComputation.tex` (`arXiv:2408.04406v2`), Section 4, Eqs. (33) and (36).
- **Note**: In the mixed-integer linear program of Eqs. (34)–(36) for minimizing empirical sample disagreements over convex polytopes $B_{h_m}(A, b) = \{x \in \mathbb{R}^n : \langle a_j, x \rangle + b_j \le 0 \ \forall j = 1, \dots, n_f\}$, each negative-label sample $i \in I_0$ ($f_i(x_i) = 0$) has binary disagreement indicator $v_i \in \{0, 1\}$, non-negative slack variables $s_{ij} \ge 0$, and lower facet bounds $m_j < 0$. Eqs. (33) and (36) impose the strict inequality
  $$\sum_{j=1}^{n_f} s_{ij} + v_i \sum_{j=1}^{n_f} m_j < 0.$$
  When $x_i \notin B_{h_m}(A, b)$ (so $h_m$ agrees with $f_i(x_i) = 0$ and incurs zero disagreement), setting $v_i = 0$ reduces the left-hand side to $\sum_{j=1}^{n_f} s_{ij} \ge 0$, which cannot satisfy $< 0$. Consequently, $v_i = 0$ is infeasible for every $i \in I_0$ across all feasible solutions, forcing $v_i = 1$ on all negative-label samples regardless of whether $x_i \notin B_{h_m}(A, b)$ (`strict_milp_forces_violation_on_zero_labels`). Whenever $I_0$ is nonempty, this inflates the objective above the true disagreement count (so a zero-disagreement optimal polytope attains minimum feasible objective $|I_0|$) and causes optimal polytopes to tie with $I_0$-violating suboptimal polytopes.
- **Lean counterexample & amended theorem**:
  - Counterexample on `EuclideanSpace ℝ (Fin 1)` ($n = 1$, $n_f = 1$, $m = 1$): `Papers.arxiv_2408_04406.strict_milp_suboptimal_counterexample` in `Papers/arxiv_2408_04406/PolytopeMILP.lean` shows that for a 1-sample problem with $x_0 = 0$ and $f_0 = \emptyset$ ($f_0(x_0) = 0$), a zero-disagreement half-space $\{x \in \mathbb{R}^1 : 1 \le 0\} = \emptyset$ exists in the parameter box, yet every `StrictMILPFeasible` assignment has objective $\sum_{i=1}^1 v_i \ge 1$.
  - Repaired equivalence: replacing `< 0` in Eqs. (33) and (36) with `≤ 0` (`MILPFeasible` in `Papers/arxiv_2408_04406/PolytopeMILP.lean`, matching Remark 4 at numerical tolerance $\varrho = 0$) restores exact equivalence between minimum MILP objective value and minimal sample disagreement (`milp_objective_ge_disagreementCount`, `exists_milpFeasible_eq_disagreementCount`, and `milp_minimizer_mem_minDisagreementSet`).

## Source & Attribution

- **Title**: *Finite sample learning of moving targets*
- **Author(s)**: Nikolaus Vertovec, Kostas Margellos, Maria Prandini
- **Copyright**: Copyright © 2025 Nikolaus Vertovec, Kostas Margellos, Maria Prandini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04406 (`arXiv:2408.04406v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical definitions, concentration inequalities, relative-deviation Vapnik–Chervonenkis (VC) sample complexity bounds, finite-sample probabilistic tracking certificates for moving and constant targets, mixed-integer linear program (MILP) polytope learning formulations, and the Autonomous Emergency Braking (AEB) geometric and redundant-sample discarding analysis in `arXiv:2408.04406v2`:

- **Problem setup & minimal-disagreement set (`Defs.lean`)**: target/hypothesis disagreement functionals $\mathrm{er}$ and $\widehat{\mathrm{er}}_m$ (Eqs. (3)–(4)), sample disagreement against time-varying targets $f_1, \dots, f_m$, average target drift $\mu$ and Assumption 2 (`TargetDriftBounds`, Eq. (8)), and the minimal-disagreement set $M_m$ (Definition 1, Eq. (9)) with nonemptiness guarantees.
- **Concentration & relative-deviation VC bound (`ConcentrationAndPAC.lean`)**: Hoeffding's inequality for independent Bernoulli random variables (Proposition 1, Eq. (5)), symmetric-difference VC invariance, and the relative-deviation VC sample complexity bound (Theorem 2.1, Eqs. (6)–(7); Alamo, Tempo, and Camacho, *IEEE Trans. Autom. Control* 54(11), 2009, Theorem 7), proved from first principles via quartile ghost-sample symmetrization, coordinate-swap hypercube concentration, and Sauer–Shelah–Perles shattering bounds.
- **Moving-target & constant-target PAC certificates (`MovingTargetCertificate.lean`)**: sample complexity bound $m_0(\varepsilon, \delta)$ (Eq. (10)), Hoeffding bound on the target-drift approximation event $A$ and ERM triangle-inequality reduction on $E \cap \overline{A}$ (Eqs. (12)–(21)), the main finite-sample probabilistic tracking certificate for moving targets (Theorem 3.1, Eq. (11)), and its specialization to a constant target (Appendix A, Theorem A.1).
- **Convex polytope MILP learning (`PolytopeMILP.lean`)**: convex polytope concept class (Eqs. (22)–(23)), big-$M$/small-$m$ binary indicator reformulation (Eq. (29)), mixed-integer linear program characterization of $M_m$ (Eqs. (34)–(36)), formal counterexample to the strict `< 0` constraint in Eqs. (33) and (36) (see `## Formalization Notes`), repaired non-strict `≤ 0` MILP equivalence, and numerical tolerance relaxation (Remark 4).
- **Autonomous Emergency Braking (AEB) case study (`AEBExample.lean`)**: kinematic safety region and labeling mechanism (Eqs. (37)–(38)), single-facet reduction to parallel half-planes of VC dimension $d = 1$ (Eq. (39)), exact redundant-sample discarding invariance (Section 5.1, Figure 4), and a continuous intended-domain non-vacuity witness satisfying all hypotheses and conclusions of Theorem 3.1.

Empirical benchmark timings, solver runtime comparisons, and numerical simulation tables in Sections 4.2 and 5.2 are outside the formal theorem scope. All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2408.04406v2`) | Lean Module | Key Declarations |
|---|---|---|
| Section 2.1 (`2-LearningMovingTargets.tex`, Problem 1, Eqs. (2)–(4), Assumption 2, Eq. (8)) & Section 3.1 (Definition 1, Eq. (9)) | `Papers/arxiv_2408_04406/Defs.lean` | `probDisagreement`, `empDisagreement`, `sampleDisagreement`, `avgTargetDrift`, `TargetDriftBounds`, `minDisagreementSet`, `nonempty_minDisagreementSet` |
| Section 2.2 (`2-LearningMovingTargets.tex`, Proposition 1, Eq. (5), Theorem 2.1, Eqs. (6)–(7)) | `Papers/arxiv_2408_04406/ConcentrationAndPAC.lean` | `measureReal_sum_bernoulli_sub_gt_le_hoeffding`, `hasVCDimLe_symmDiff`, `relativeVCSampleBound`, `measureReal_exists_empDisagreement_le_and_probDisagreement_gt_le` |
| Section 3 (`3-FiniteSampleProbabilisticCertificates.tex`, Theorem 3.1, Eqs. (10)–(21)) | `Papers/arxiv_2408_04406/MovingTargetCertificate.lean` | `movingTargetSampleBound`, `approxEvent`, `errorEvent`, `measureReal_approxEvent_le_exp`, `measureReal_approxEvent_le_half_delta`, `movingTarget_pac_error_le`, `movingTarget_pac_certificate` |
| Section 4 (`4-HypothesisComputation.tex`, Eqs. (22)–(36), Remark 4) | `Papers/arxiv_2408_04406/PolytopeMILP.lean` | `convexPolytope`, `notMem_convexPolytope_iff_exists_binary`, `StrictMILPFeasible`, `strict_milp_suboptimal_counterexample`, `MILPFeasible`, `milp_objective_ge_disagreementCount`, `exists_milpFeasible_eq_disagreementCount`, `milp_minimizer_mem_minDisagreementSet`, `TolMILPFeasible` |
| Section 5.1 (`5-NumericalExample.tex`, Eqs. (37)–(39), Figure 4) | `Papers/arxiv_2408_04406/AEBExample.lean` | `aebSafeSet`, `aebLabel`, `aebRotationMatrix`, `aebHalfPlane_eq_aebSafeSet_of_tan`, `hasVCDimLe_parallelHalfPlanes_one`, `aeb_disagreement_clamped_le`, `aeb_discard_redundant_samples_eq`, `exists_intended_domain_movingTarget_witness` |
| Appendix A (`Appendix.tex`, Theorem A.1) | `Papers/arxiv_2408_04406/MovingTargetCertificate.lean` | `constantTargetSampleBound`, `empDisagreement_eq_zero_of_mem_minDisagreementSet_const`, `constantTarget_pac_error_le`, `constantTarget_pac_certificate` |
