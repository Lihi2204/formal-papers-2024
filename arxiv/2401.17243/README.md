# `arXiv:2401.17243` — Transformations of Relative Motions for the 2D Many-Body Delta-Bose Gas

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Yu-Ting Chen,
*Stochastic motions of the two-dimensional many-body delta-Bose gas, IV: Transformations of relative motions*
([arXiv:2401.17243v3](https://arxiv.org/abs/2401.17243v3),
`SDBG4_arXiv_v2.tex`).

## Source & Attribution

- **Title**: *Stochastic motions of the two-dimensional many-body delta-Bose gas, IV: Transformations of relative motions*
- **Author(s)**: Yu-Ting Chen
- **Copyright**: Copyright © 2025 Yu-Ting Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17243v3 (`arXiv:2401.17243v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Verification Status

- **Axioms**: standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`); `0` `sorry`, `0` custom
  axioms, `0` `megatheorem`s, `0` open-conjecture hypotheses.
- **Umbrella target**: `Papers.arxiv_2401_17243`
  ([`Papers/arxiv-2401.17243.lean`](Papers/arxiv_2401_17243/)).
- **Reused Layer 1–3 infrastructure**: built over `Mathlib`, `TauCeti`
  (`TauCeti.MeasureTheory.Measure.NNReal`, `TauCeti.Probability.BrownianMotion.QuadraticVariation`),
  and `PaperLib`
  (`PaperLib.Probability.BrownianMotion.BesselProcess`,
  `PaperLib.Probability.StochasticCalculus.PathwiseStieltjes`,
  `PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian`,
  `PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow`).
- **Formalization notes**: `## Formalization Notes` (`None.` — every formalizable statement in the
  paper holds as stated under standard Lean axioms).

## Source-to-Lean Correspondence

| Paper item (`SDBG4_arXiv_v2.tex`) | Lean module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, Problem 1.1 `(1°)` (`E = ℝ^d`, $\mathcal{E}_N$, `(1.4)`, $N=3$ non-invertibility & $N\ge 4$ overdetermination, L370–404) | `Algebra` | `PairIdx`, `card_pairIdx`, `relDiffMap`, `mem_range_relDiffMap_iff`, `relDiffMap_not_injective`, `relDiffMap_not_surjective`, `relDiffMap_three_card_and_not_bijective`, `card_lt_card_pairIdx_of_four_le` |
| Sec. 2, Definition 2.1 (`(2.1)`, `(2.2)`, $\delta E^N$, L410–425) | `Algebra` | `PairIdx.oplus`, `IsDiffConsistent`, `isDiffConsistent_of_two`, `isDiffConsistent_telescoping`, `telescopingExtend`, `telescopingExtendLM`, `deltaSpace`, `deltaSpace_eq_top`, `deltaSpaceEquiv` |
| Proposition 2.2 `(1°)` (`(2.3)`–`(2.10)`, `(2.9)`–`(2.11)`, five-case inverse proof, L430–600) | `Algebra` | `qMatrix`, `mMatrix`, `diffCenterMatrix`, `diffCenterInvMatrix`, `qMatrix_mul_mMatrix`, `mMatrix_mul_qMatrix`, `diffCenterMatrix_eq_diagonal_mul_qMatrix`, `diffCenterInvMatrix_eq_mMatrix_mul_diagonal`, `diffCenterMatrix_mul_diffCenterInvMatrix`, `diffCenterInvMatrix_mul_diffCenterMatrix`, `invVec`, `relDiff_invVec`, `mean_invVec`, `invVec_relDiff_mean`, `eq_invVec_iff`, `diffCenterEquiv` |
| Lemma 2.5 (drift difference-consistency, L725–735; generalized to all `N : ℕ`) | `Algebra` | `lemma_dc` |
| Proof of Prop. 2.2 `(2°)` drift conversion (`(2.14)`, `(2.15)`–`(2.19)`, L617–669, L718) | `Algebra` | `pairVec`, `dotProduct_pairVec_eq`, `dotProduct_pairVec_ofNe_cases`, `support_dotProduct_pairVec`, `sub_div_sqrtTwo_particleDriftSum`, `sub_div_sqrtTwo_symmDriftSum`, `sum_skew_erase_eq_zero` |
| Remark 2.4 `(1°)` (`a_{ij} = a_{ji}` well-definedness of `(2.7)`, L514–516) | `RelativeMotion` | `particleToRelCoeff`, `relToParticleCoeff`, `relToParticleCoeff_particleToRelCoeff_iff`, `symmOffDiagEquiv` |
| Remark 2.4 `(2°)` (`(2.8)` center of mass & Brownian independence, L517–523) | `BrownianTransform`, `RelativeMotion` | `centerOfMassBM`, `relMotionBM`, `isIndepBrownian_centerOfMassBM_scaled`, `indepFun_relMotionBM_centerOfMassBM`, `stochasticCenterOfMass_eq` |
| Proposition 2.2 `(2°)` Step 1 & Step 2 Brownian theory (`(2.23)`, `(2.21)`, `(2.25)`, L486–490, L681–698) | `BrownianTransform` | `HasQuadCovariationEq`, `HasLawOfLinearTransformBM`, `hasQuadCovariationEq_relMotionBM_same`, `hasQuadCovariationEq_relMotionBM_ne`, `identDistrib_relMotionBM_of_hasQuadCovariationEq`, `identDistrib_relMotionBM_prod_centerOfMassBM`, `ae_isDiffConsistent_of_hasQuadCovariationEq`, `isIndepBrownian_invVec_of_hasQuadCovariationEq` |
| Problem 1.1 `(2°)`–`(3°)` & Proposition 2.2 `(2°)` (`[N]` `(2.5)`, `[\mathcal{E}_N]` `(2.6)`, `(2.7)`, Steps 1–3, L398–400, L464–506, L604–722) | `RelativeMotion` | `IsParticleLangevinSDE`, `IsRelMotionLangevinSDE`, `isRelMotionLangevinSDE_of_isParticleLangevinSDE`, `ae_isDiffConsistent_of_isRelMotionLangevinSDE`, `relToParticleProcess`, `relToParticleBM`, `isParticleLangevinSDE_of_isRelMotionLangevinSDE`, `relToParticle_particleToRel_eq`, `particleToRel_relToParticle_indist`, `relMotionLangevinEquiv`, `isParticleLangevinSDE_of_isRelMotionLangevinSDE_const`, `isRelMotionLangevinSDE_const_of_isParticleLangevinSDE` |
| Intended-domain `d = 2`, `N = 3, 4` joint non-vacuity & sharpness witnesses | `Witnesses` | `pairwiseRepulsionDrift`, `witnessCoeff`, `witnessParticleZ`, `witnessFiltration`, `isParticleLangevinSDE_witnessParticleZ`, `witnessInit32`, `witnessCenter32`, `badRel3`, `asymCoeff`, `dupParticleBM32`, `witness_sde_joint_domain_nonvacuity`, `witness_sharpness_counterexamples` |

## Layer 4 Module Metrics

| Module | Lines | Mathematical content |
|:--- | ---: |:--- |
| `Algebra.lean` | 996 | `PairIdx`, `IsDiffConsistent`, $\mathsf{Q}, \mathsf{M}, \mathsf{R}, \mathsf{R}^{-1}$, `diffCenterEquiv`, drift conversion, `lemma_dc` |
| `BrownianTransform.lean` | 1,430 | `relMotionBM`, `centerOfMassBM`, quadratic covariation, Gaussian path laws, Steps 1–2 for Brownian motions |
| `RelativeMotion.lean` | 955 | Symmetric coefficients, SDE classes `[N]` and `[ℰ_N]`, center-of-mass identity, quotient bijection |
| `Witnesses.lean` | 445 | Coupled `2D` `3`-particle Wiener-space Langevin SDE joint non-vacuity & sharpness counterexamples |
| `arxiv-2401.17243.lean` | 99 | Paper umbrella module re-exporting all 4 modules (`Papers.arxiv_2401_17243`) |
| **Total** | **3,925** | **5 Lean modules**, `0` `sorry`, standard Lean axioms |
