# Formalization of `arXiv:2408.06535`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stationary Distribution of open Asymmetric Simple Exclusion Processes on an Interval as a marginal of a two-layer ensemble*
- **Author(s)**: Wlodek Bryc
- **Copyright**: Copyright © 2024 Wlodek Bryc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.06535 (`arXiv:2408.06535v3`); DOI: https://doi.org/10.30757/ALEA.v22-04; ALEA, Lat. Am. J. Probab. Math. Stat. 22, 131-148 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Formalization Scope

This directory contains a complete Lean 4 formalization of Włodek Bryc's paper (`arXiv:2408.06535`,
ALEA 22, 131–148, 2025), covering every compiled definition, lemma, theorem, remark, both
independent proofs of the main theorem, and the comparison with the Duchi–Schaeffer two-layer
model. All declarations live strictly inside `namespace Papers.arxiv_2408_06535`.

- **Source discrepancies repaired**: Two minor statement discrepancies in the compiled manuscript
  are documented in [Formalization Notes](#formalization-notes), proved false on the literal claims under standard
  Lean axioms, and sharply repaired so that all downstream results hold in full generality:
  1. Figure 1.2 bottom-row `W`/`B` labeling and weight claim vs. the text rule
     Eq. (1.23) (`Papers.arxiv_2408_06535.erratum_fig2L_duchiWeight_ne`); the text rule is
     proved to solve the TASEP (`q = 0`) basic weight equations for all `L`
     (`sum_duchiWeight_isBasicWeightSolution`, `duchiProb_eq_openASEPStationary_tasep`).
  2. Surjectivity in the claimed bijection $\Omega_L \times \Omega_L \to \Omega_L \times \mathcal{S}_L$
     (`Papers.arxiv_2408_06535.not_bijective_top_rwPath`), sharply repaired by restricting to
     compatible pairs (`twoLayerEquivCompatibleWalk`) to complete the second proof of Theorem 1.1
     (`theorem1_secondProof`).

## Canonical Shared Carriers

Rather than duplicating finite Markov-chain, composition, or $q$-calculus infrastructure, the
formalization builds directly on canonical `Mathlib` and `PaperLib` types:

- **Compositions**: `Composition (L + 1)` from `Mathlib.Combinatorics.Enumerative.Composition`.
- **$q$-Analogue & Jackson calculus**: `QAnalogue.qInt`, `QAnalogue.qFactorial`,
  `QAnalogue.qPochhammer` (`PaperLib.RingTheory.HabiroRing.QAnalogue`) and
  `QCalculus.qDeriv` (`PaperLib.Analysis.QCalculus.Basic`).
- **Spin configurations & finite probability**: `ProbabilityTheory.IsProbDist`
  (`PaperLib.Probability.ProbabilityMassFunction.Basic`), `ProbabilityTheory.occInd`,
  `ProbabilityTheory.swapCoord` (`PaperLib.Probability.InteractingParticleSystem.SpinConfiguration`).
- **Continuous-time Markov generators & ergodicity**: `ProbabilityTheory.HasNonnegOffDiag`,
  `ProbabilityTheory.jumpRateMatrix`, `ProbabilityTheory.IsJumpInvariant`,
  `Matrix.IsMarkovGenerator`, `Matrix.IsIrreducibleGenerator`, `Matrix.stationaryWeight`,
  `Matrix.uniformizedChain`, and `ProbabilityTheory.IsStationaryMeasure`
  (`PaperLib.Probability.InteractingParticleSystem.JumpGenerator` and
  `PaperLib.Probability.MarkovProcess.{MatrixUniformization,CycleFlux,UnichainErgodicity,IntertwiningDuality}`).
- **Motzkin paths**: `Combinatorics.MotzkinPath` and `Combinatorics.MotzkinStep`
  (`PaperLib.Combinatorics.LatticePath.Motzkin`).

## Module Map

- [Papers/arxiv_2408_06535.lean](Papers/arxiv_2408_06535/): root export module re-exporting all
  six submodules.
- [Defs.lean](Papers/arxiv_2408_06535/Defs.lean): configuration space `Config L`, Liggett condition `IsLiggettCondition`,
  $\kappa_\pm$, Jackson composition operators `compQOp`, polynomial recurrence `wPoly`, random
  walk path `rwPath`, induced composition `twoLayerComposition`, weights `twoLayerWeight` and
  `twoLayerTildeWeight`, partition function `partitionFun`, and two-layer law `twoLayerProb`.
- [OpenASEP.lean](Papers/arxiv_2408_06535/OpenASEP.lean): open ASEP jump rates `openASEPRate`, generator
  `openASEPGenerator`, irreducibility, uniqueness (`existsUnique_stationary_openASEP`), canonical
  stationary measure `openASEPStationary`, ergodicity (`tendsto_vecMul_exp_openASEP`), Brak et
  al. basic weight equations `IsBasicWeightSolution` and telescoping theorem
  (`vecMul_openASEPGenerator_eq_zero_of_isBasicWeight`), and polynomial/continuity regularity in
  `(a, b)`.
- [QPoly.lean](Papers/arxiv_2408_06535/QPoly.lean): Jackson $q$-commutation Eq. (2.1), Lemma 2.1
  (`wRational_eq_wPoly`, coefficient nonnegativity, exact degree `L - r`), convergent power series
  Eq. (1.5) (`wPoly_eval_eq_qPochhammer_mul_tsum`), extremal composition bounds, limits at
  `z = 0, 1`, and explicit `L = 1` evaluations.
- [BoundaryIdentities.lean](Papers/arxiv_2408_06535/BoundaryIdentities.lean): Theorem 1.2 (`theorem2`), proving the left
  boundary (Eq. (1.18)), right boundary (Eq. (1.19)), and bulk (Eq. (1.20))
  identities for `twoLayerTildeWeight` across all generic and exceptional boundary configurations.
- [BasicWeight.lean](Papers/arxiv_2408_06535/BasicWeight.lean): Theorem 1.1 (`theorem1`,
  `twoLayerTopProb_eq_openASEPStationary`) via `phiSol` and continuity extension to all
  `a, b ≥ 0`, support characterization and Motzkin bridge (Remark 1.4 and Eq. (1.22)), Duchi–Schaeffer
  comparison (Section 1.4), and the Figure 1.2 weight discrepancy (`erratum_fig2L_duchiWeight_ne`).
- [SecondProof.lean](Papers/arxiv_2408_06535/SecondProof.lean): independent Section 3 proof (`theorem1_secondProof`) via
  walk paths `WalkPath`, generalized Motzkin paths `GenMotzkinPath`, and DEPA matrix operators
  (`depaStep`, `depaBasicWeight`), together with the Section 3 bijection refinement (`not_bijective_top_rwPath`,
  `twoLayerEquivCompatibleWalk`) and the sign-change counterexample for `a = 0, b < 0`.

## Compiled Source Inventory

| Source reference (`main.tex`) | Formalized declaration(s) |
| :--- | :--- |
| Section 1.1: ASEP generator, Figure 1.1, Eqs. (1.1)–(1.2) (`L304–422`) | `openASEPRate`, `openASEPGenerator`, `existsUnique_stationary_openASEP`, `openASEPStationary`, `tendsto_vecMul_exp_openASEP`, `IsLiggettCondition`, `liggett_reparam_identities` |
| Sections 1.2–1.3: Jackson derivative $\mathcal{D}_q$, Eqs. (1.3)–(1.9), bounds at $z = 0, 1$ (`L423–508`) | `compQOp`, `wRational`, `wPoly`, `rwPath`, `twoLayerComposition`, `twoLayerWeight`, `partitionFun`, `twoLayerProb`, `twoLayerTopProb`, `surjective_pathComposition`, `wPoly_eval_zero`, `wPoly_eval_one` |
| Theorem 1.1 (Eq. (1.10), `L514–521`) and proof (`L618–682`) | `theorem1`, `theorem1_kappaPlus`, `twoLayerTopProb_eq_openASEPStationary`, `phiSol_isBasicWeightSolution`, `continuousOn_twoLayerTopProb` |
| Basic weight equations Eqs. (1.11)–(1.15) (`L527–545`) | `IsBasicWeightSolution`, `vecMul_openASEPGenerator_eq_zero_of_isBasicWeight`, `openASEPStationary_eq_div_of_vecMul_eq_zero` |
| Theorem 1.2 (Eqs. (1.16)–(1.20), `L547–585`) & $L = 1$ check (`L587–611`) | `twoLayerTildeWeight`, `theorem2`, `twoLayerWeight_finOne`, `twoLayerTildeWeight_finOne` |
| Remark 1.3 (`L684–690`, context only) & Remark 1.4 (Eq. (1.22), `L692–704`) | `IsMotzkinTwoLayer`, `motzkinPathOfTwoLayer_surjective`, `twoLayerProb_pos_of_pos`, `twoLayerProb_pos_iff_zero_left`, `twoLayerProb_pos_iff_zero_right`, `twoLayerProb_zero_zero_eq`, `twoLayerProb_zero_zero_q_zero` |
| Section 1.4, Eq. (1.23), Figure 1.2 (`L705–829`) | `duchiWeight`, `duchiProb`, `duchiProb_zero_zero_eq_twoLayerProb`, `sum_duchiWeight_isBasicWeightSolution`, `duchiProb_eq_openASEPStationary_tasep`, `erratum_fig2L_duchiWeight_ne` |
| Identities Eqs. (2.1)–(2.3), Lemma 2.1 (`L833–952`) | `qDerivMulId_sub_mul_qDeriv`, `qDeriv_inv_qPochhammer`, `wPoly_coeff_nonneg`, `wPoly_natDegree_le`, `wPoly_natDegree_eq`, `wRational_eq_wPoly`, `wPoly_eval_eq_qPochhammer_mul_tsum` |
| Section 2.1: Proof of Theorem 1.2, generic and exceptional boundary cases (`L954–1861`) | `twoLayerWeight_left_eq`, `twoLayerTildeWeight_left_eq`, `twoLayerWeight_right_eq`, `twoLayerTildeWeight_right_eq`, `twoLayerWeight_bulk_eq`, `twoLayerTildeWeight_bulk_eq` |
| Section 3: second proof via Motzkin paths & DEPA, sign-change example (`L1864–1948`) | `not_bijective_top_rwPath`, `twoLayerEquivCompatibleWalk`, `sum_walkProb_mul_condTopProb_eq_twoLayerTopProb`, `GenMotzkinPath`, `motzkinTopProb_eq_twoLayerTopProb`, `isBasicWeightSolution_depaBasicWeight`, `theorem1_secondProof`, `exists_neg_twoLayerWeight_of_b_neg` |

## Formalization Notes

Source analyzed: `main.tex` — Włodek Bryc, *"Stationary
distribution of open asymmetric simple exclusion processes on an interval as a marginal of a
two-layer ensemble"* (`arXiv:2408.06535`; ALEA, Lat. Am. J. Probab. Math. Stat. 22, 131–148,
2025; DOI `10.30757/ALEA.v22-04`; CC BY 4.0).

All counterexamples, disproofs, and sharp repairs below are verified in Lean 4 strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream theorems
in the paper hold on the sharp formulations.

---

### 1. Figure 1.2 Labeling and Weight vs. Duchi–Schaeffer Text Rule

- **Compiled source location**: `main.tex`, lines 759–761 and
  810–812 (Figure 1.2) versus lines 712–719 (Eq. (1.23)).
- **Discrepancy**: For the $L = 10$ example in Figure 1.2 (`main.tex:813`),
  $$\tau = (1,0,1,1,0,0,1,0,0,0), \qquad \xi = (1,0,0,0,1,1,0,1,0,0),$$
  with random-walk path $\gamma = (0,0,0,1,2,1,0,1,0,0,0)$, the labeling rule stated in
  `main.tex:712–714` (translating Bertini et al., 2007, Section 2.7) assigns label `W` to
  1-based site $j$ iff $\gamma_{j-1} = \gamma_j = 0$ and $\xi_j = 1$, and assigns label `B` iff
  $\gamma_{j-1} = 0$, $\xi_j = 0$, and there are no `W`-labeled sites strictly to the left of $j$.
  Evaluating this rule on $(\tau, \xi)$:
  - At $j = 1$: $\gamma_0 = \gamma_1 = 0$ and $\xi_1 = 1$, so site $1$ is labeled `W` (not `B`).
  - At $j = 2, 3, 7, 9, 10$: site $1$ is already labeled `W` to the left, so no site receives `B`,
    and every remaining site has $\xi_j = 0$ whenever $\gamma_{j-1} = \gamma_j = 0$, so no
    further site receives `W`.
  Thus $N(W) = 1$, $N(B) = 0$, and Eq. (1.23) assigns weight $1 + \mathsf{b}$ rather than
  $(1 + \mathsf{a})(1 + \mathsf{b})^2$. The left TikZ diagram in Figure 1.2
  (`main.tex:759–761`) instead places `B` at site $1$ and `W` at sites $2$ and $10$ (and omits
  site $9$ even under a bottom-layer hole/particle inversion), and the caption (`main.tex:810–812`)
  gives $(1 + \mathsf{a})(1 + \mathsf{b})^2$.
- **Lean verification and repair**:
  - The text rule `main.tex:712–719` is mathematically sound and gives the stationary law of open
    TASEP ($q = 0$) for all $L \in \mathbb{N}$ and $\mathsf{a}, \mathsf{b} \ge 0$, proved in
    `Papers.arxiv_2408_06535.sum_duchiWeight_isBasicWeightSolution` and
    `Papers.arxiv_2408_06535.duchiProb_eq_openASEPStationary_tasep` (with explicit checks for
    $L = 1, 2$ in `sum_duchiWeight_finOne` and `sum_duchiWeight_finTwo`).
  - On the Figure 1.2 configuration (`tauFig2L`, `xiFig2L`),
    `Papers.arxiv_2408_06535.rwPath_fig2L`, `twoLayerComposition_fig2L`, and
    `twoLayerWeight_fig2L` confirm the remaining caption claims ($\gamma$, $\sigma(\gamma) =
    (7,3,1)$, and $Q(\tau/\xi) = 1$ at $q = 0$), while `duchiCountW_fig2L` (`= 1`),
    `duchiCountB_fig2L` (`= 0`), `duchiWeight_fig2L` (`= 1 + b`),
    `Papers.arxiv_2408_06535.erratum_fig2L_duchiWeight_ne` (all `a, b ≥ 0` with `a > 0` or
    `b > 0`), and `Papers.arxiv_2408_06535.erratum_fig2L_duchiWeight_one_one` (`2 ≠ 8` at
    `a = b = 1`) formally establish the discrepancy against `main.tex:759–761, 810–812`.

---

### 2. Bijection Claim Between $\Omega_L \times \Omega_L$ and $\Omega_L \times \mathcal{S}_L$

- **Compiled source location**: `main.tex`, lines 1870–1871
  (Section 3).
- **Discrepancy**: Section 3 writes that the mapping
  $$\Omega_L \times \Omega_L \ni (\tau, \xi) \longmapsto (\tau, \gamma(\tau, \xi)) \in
  \Omega_L \times \mathcal{S}_L$$
  is a bijection. For every $L \ge 1$, the domain has cardinality $4^L$ whereas the stated codomain
  has cardinality $6^L$ (since $|\mathcal{S}_L| = 3^L$), so the map is injective onto its image
  but cannot be surjective. Concretely, $\gamma_j - \gamma_{j-1} = \tau_j - \xi_j$ forces
  $\gamma_j - \gamma_{j-1} \le 0$ whenever $\tau_j = 0$ and $\gamma_j - \gamma_{j-1} \ge 0$
  whenever $\tau_j = 1$; thus any pair with $\tau_1 = 0$ and $\gamma_1 - \gamma_0 = 1$ lies
  outside the image.
- **Lean verification and sharp repair**:
  - Disproved for every `L ≥ 1` by `Papers.arxiv_2408_06535.not_bijective_top_rwPath` (paired
    with `Papers.arxiv_2408_06535.card_top_rwPath_lt`).
  - Sharply repaired by restricting the codomain to compatible pairs `{p : Config L × WalkPath L
    // IsCompatibleWalk p.1 p.2}` (where upward steps occur only when $\tau_i = 1$ and downward
    steps only when $\tau_i = 0$), constructed as the equivalence
    `Papers.arxiv_2408_06535.twoLayerEquivCompatibleWalk`. The horizontal-step fiber count
    $2^{H(\gamma)}$ (`Papers.arxiv_2408_06535.card_compatibleTop_eq_two_pow`) yields the
    exact two-step marginal law (`sum_walkProb_mul_condTopProb_eq_twoLayerTopProb`), completing
    Section 3 unconditionally in `Papers.arxiv_2408_06535.theorem1_secondProof`.
