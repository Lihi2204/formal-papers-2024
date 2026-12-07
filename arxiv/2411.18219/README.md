# On analysis of open optimization algorithms (`arXiv:2411.18219`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jaap Eising and Florian Dörfler, *On analysis of open optimization
algorithms* (`arXiv:2411.18219`, `onlineopt.tex`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On analysis of open optimization algorithms*
- **Author(s)**: Jaap Eising, Florian Dörfler
- **Copyright**: Copyright © 2024 Jaap Eising, Florian Dörfler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.18219 (`arXiv:2411.18219v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, lemmas, theorems, remarks, and analytical
examples in Sections 2–6 of `onlineopt.tex` (`arXiv:2411.18219`)
under standard Lean axioms:

- **Sections 2–3 (`Defs.lean`)**: Quadratic storage and supply rates (`quadStorage`, `quadSupply`),
  closed and open discrete-time linear systems (`ClosedLinearSystem`, `OpenLinearSystem`), static
  oracle interconnections (`OpenLinearSystem.IsOpenAlgTrajectory`,
  `OpenLinearSystem.IsExtAlgTrajectory`), nonlinear plants (`NonlinearPlant`), closed-loop
  interconnections (`IsClosedLoopPlantAlg`, `closedLoopStateTraj`), and incremental dissipativity
  and contraction definitions (`IsIncrementallyDissipative`, `IsStrictlyIncrementallyDissipative`,
  `IsExpIncrementallyDissipative`, `IsNonexpansive`, `IsContracting`, `IsExpContracting`).
- **Section 4.1 (`LMIs.lean`, `Oracles.lean`)**: Quadratic supply matrices
  (`strongMonotoneSupplyMatrix`, `firmlyNonexpansiveSupplyMatrix`, `lipschitzSupplyMatrix`,
  `cocoerciveSectorSupplyMatrix`), Lemma 4.1 connecting $\mu$-strong convexity to $\mu$-strong
  monotonicity of the gradient (`strongConvexOn_iff_isStronglyMonotoneOperator_gradient`), firm
  nonexpansiveness and variational minimizer characterizations of proximal operators
  (`isFirmlyNonexpansive_proximalMap`, `eq_proximalMap_one_iff_isMin`) and Euclidean projections
  (`isFirmlyNonexpansive_convexProj`, `eq_convexProj_iff_isMinOn`), and quadratic supply
  equivalences.
- **Section 4.2 & Section 5 Steps 1–4 (`LMIs.lean`, `Dissipativity.lean`)**: Linear matrix
  inequality certificates (Lemma 4.3, `ClosedLinearSystem.isIncrementallyDissipative_of_LMI`,
  `ClosedLinearSystem.isStrictlyIncrementallyDissipative_of_LMI`,
  `ClosedLinearSystem.isExpIncrementallyDissipative_of_LMI`), contraction and fixed-point
  convergence consequences (`existsUnique_fixedPoint_of_quadStorage_contracting`,
  `tendsto_fixedPoint_of_isContracting_continuous`), open-algorithm LMI certificates
  (`OpenLinearSystem.isExpIncrementallyDissipative_of_LMI`), and the Section 5.2 eigenvalue
  overshoot bound (`norm_sub_sq_le_pow_mul_cond_of_isExpContracting`,
  `norm_sub_stationary_sq_le_pow_mul_cond`).
- **Section 5.1 & Section 5.2 (`ClosedLoopAndRobustness.lean`)**: Closed-loop exponential
  contraction under complementary quadratic supply rates (Lemma 5.1,
  `closedLoop_isExpContracting_of_isExpIncrementallyDissipative`), incremental $\ell^2$ small-gain
  non-expansiveness (Remark 5.3, `closedLoop_isNonexpansive_of_smallGain`), finite- and
  infinite-horizon $\ell^2$-gain energy inequalities (`sum_range_norm_output_sq_le_of_l2Gain`,
  `tsum_norm_output_sq_le_of_l2Gain`), and Theorem 5.2 (`theorem_cor_ell2`) proving
  incremental $\ell^2$ gain $\le \lvert\mu\rvert$, nominal exponential contraction toward a unique
  stationary point, and disturbance-to-output $\ell^2$ bounds from `bigRobustnessLMI`.
- **Examples 1–3 & Section 6 (`Examples.lean`)**: Closed and open Nesterov acceleration
  (`nesterovClosedSystem`, `openNesterovSystem`), scalar closed-loop instability for all
  $0 < K, \eta < 2$ (`ex2ClosedLoopMatrix_not_isSchurStable_of_Ioo`) and Schur stabilization at
  $(K, \eta) = (3, -1/2)$ (`ex2ClosedLoopMatrix_isSchurStable_witness`), the Section 6
  parameterized 2-state algorithms (`GD`, `GDL`, `GD10L`, `HB`, `FG`, `TM`, `RM`), cocoercive
  sector bound (`sec6_oracle_cocoercive_supply`), linear plant small-gain threshold
  (`sec6Plant_smallGain_threshold`), and an exact rational positive-semidefinite LMI witness for
  `GDL` (`sec6_GDL_l2Gain_LMI_witness`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_18219.lean` | Root re-export module |
| `Papers/arxiv_2411_18219/Defs.lean` | Quadratic forms, system models, interconnections, and dissipativity/contraction predicates |
| `Papers/arxiv_2411_18219/LMIs.lean` | Quadratic supply matrices and LMI matrix operators with evaluation identities |
| `Papers/arxiv_2411_18219/Oracles.lean` | Section 4.1 oracle characterizations (Lemma 4.1) and quadratic supply equivalences |
| `Papers/arxiv_2411_18219/Dissipativity.lean` | Section 4.2 LMI certificates (Lemma 4.3), convergence, open-algorithm LMIs, and overshoot bound |
| `Papers/arxiv_2411_18219/ClosedLoopAndRobustness.lean` | Section 5.1 Lemma 5.1, Remark 5.3, and Theorem 5.2 |
| `Papers/arxiv_2411_18219/Examples.lean` | Examples 1–3 and Section 6 parameterized algorithms, plant, and LMI witness |

## Formalization Notes

To make all hypotheses explicit and fully machine-checked in Lean 4, a few standard conventions
and implicit conditions from the preprint are stated directly in the formalized theorems:

- **Lemma 4.1 (Euclidean projection onto a convex set)**: In `isFirmlyNonexpansive_convexProj`
  (and `eq_convexProj_iff_isMinOn`), the formalization explicitly includes the standard hypotheses
  `C.Nonempty` and `IsClosed C` so that the Euclidean projection $\Pi_C$ onto the convex set $C$
  exists and is uniquely defined everywhere.
- **Lemma 4.3 (LMI incremental dissipativity certificate)**: Although the preprint's statement of
  Lemma 4.3 cross-references the two-port linear system (1), the LMI itself is written in
  single-port $(A, B, C, D)$ form. Accordingly, `ClosedLinearSystem.isIncrementallyDissipative_of_LMI`
  (together with its strict and exponential variants) formalizes Lemma 4.3 for single-port linear
  systems `ClosedLinearSystem`, while `OpenLinearSystem.isExpIncrementallyDissipative_of_LMI`
  provides the two-port open-algorithm generalization used in Section 5.
- **Theorem 5.2 (Noise robustness and nominal stationary point)**: In `theorem_cor_ell2` (and
  `openAlg_nominal_existsUnique_stationaryPoint`), two conditions left implicit in the preprint's
  statement are made explicit:
  1. Non-negativity of the S-procedure multiplier `0 ≤ lam` (consistent with Section 5, Step 3,
     which introduces $\lambda > 0$), ensuring that scaling the oracle inequality
     `quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0` by `lam` preserves its sign.
  2. Nominal algebraic-loop well-posedness
     `hwp : ∀ x, ∃! y, y.ofLp = sys.C₁ *ᵥ x.ofLp + sys.D₁₁ *ᵥ (φ y).ofLp`, ensuring that the
     implicit feedback equation $y = C_1 x + D_{11}\varphi(y)$ uniquely determines the nominal
     state transition. When $D_{11} = 0$ (as in all explicit-oracle algorithms in the paper), this
     condition holds automatically and is discharged in
     `openAlg_nominal_existsUnique_stationaryPoint_of_D11_eq_zero`; when $D_{11} \neq 0$,
     stationary-point uniqueness can fail without `hwp` even when LMI (12) is feasible.
