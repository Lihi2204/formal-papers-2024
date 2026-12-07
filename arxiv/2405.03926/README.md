# Generalized Nash Equilibrium Problems with Quasi-Linear Constraints (`arXiv:2405.03926v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiyoung Choi, Jiawang Nie, Xindong Tang, and Suhan Zhong's paper
*"Generalized Nash equilibrium problems with quasi-linear constraints"* (`arXiv:2405.03926v3`,
2024). All formalized definitions, lemmas, propositions, theorems, corollaries, analytical
examples, and illustrative constructions are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

These notes record the implicit conventions, notation clarifications, and background-theorem
delegation choices made while formalizing `arXiv:2405.03926v3` (`phGNEP_arXiv_final.tex`, Jiyoung
Choi, Jiawang Nie, Xindong Tang, and Suhan Zhong, *"Generalized Nash equilibrium problems with
quasi-linear constraints"*, 2024).

---

### 1. Level-Uniqueness Convention in Proposition 4.3 and Nonconvex KKT-vs-GNE Filtering

- **Compiled source location (`arXiv:2405.03926v3`)**:
  `phGNEP_arXiv_final.tex`, Section 4.1, Algorithm 4.2 and Proposition 4.3 (items (i) and (iii)).
- **Implicit level-uniqueness convention**:
  In Proposition 4.3(i), exhausting $\mathcal{K}_J$ as a set (rather than merely exhausting the
  finite set of $\theta_\Theta$-values attained on $\mathcal{K}_J$) relies on no two distinct points
  of $\mathcal{K}_J$ sharing a visited value $\theta_\Theta(u^{(k)})$ (otherwise a tie at
  $\theta_\Theta(u^{(j)})$ could be skipped when stepping above $\theta_\Theta(u^{(j)}) + \delta$
  in `(4.7)`). This no-ties property is an implicit consequence of Algorithm 4.2's standing
  assumption that $\Theta \succ 0$ is generic, and holds simultaneously with step-size existence for
  Lebesgue-almost every positive-definite matrix $\Theta$, as used in the singular-normal argument
  of Proposition 4.3(iii).
- **Formalized statements**:
  - `Papers.arxiv_2405_03926.prop4_3_value_exhaustion`
    (`Papers/arxiv_2405_03926/BranchingGNE.lean`): proves unconditionally that every
    $v \in \mathcal{K}_J$ shares a $\theta_\Theta$-value with some $u^{(k)}$ on a terminating trace.
  - `Papers.arxiv_2405_03926.prop4_3_repaired_set_exhaustion`
    (`Papers/arxiv_2405_03926/BranchingGNE.lean`): proves under explicit level uniqueness on
    $\mathcal{K}_J$ at visited trace levels that $\mathcal{K}_J = \operatorname{range}(u)$,
    `traceGNESet u = 𝒦_J ∩ 𝒮`, and (additionally) $\operatorname{range}(u) = \mathcal{K}_J \cap \mathcal{S}$
    when `G.IsConvexGNEP`.
  - `Papers.arxiv_2405_03926.prop4_3_ae_level_unique_and_halving`
    (`Papers/arxiv_2405_03926/BranchingGNE.lean`): proves for Lebesgue-almost every
    $\theta \in \mathrm{QuadCoeffSpace}$ with $\Theta \succ 0$ that level uniqueness, step-size
    existence, and finite halving termination hold simultaneously on every trace of isolated points.
- **Illustrative nonconvex KKT-vs-GNE example**:
  - `Papers.arxiv_2405_03926.prop4_3CounterexampleGNEP` and
    `Papers.arxiv_2405_03926.prop4_3_counterexample_trace`
    (`Papers/arxiv_2405_03926/BranchingGNE.lean`): illustrates why the Step 2 GNE verification
    filter `(4.2)` in Algorithm 4.2 is essential for nonconvex GNEPs (unlike convex GNEPs where
    $\mathcal{K} = \mathcal{S}$). On the 1-player polynomial GNEP on $x \in [-1, 1] \subseteq \mathbb{R}^1$
    with nonconvex objective $f_1(x) = -x^2$, constraint matrix $A_1 = [1, -1]^{\mathsf{T}}$ (rank
    $1 = n_1$), and label tuple $J = (\{0\})$, the positive-definite quadratic
    $\theta_\Theta(x) = 1 + \frac{1}{10}x + x^2$ yields a terminating branching trace $u = (0, -1)$
    visiting both points of $\mathcal{K}_J = \{0, -1\}$ in strictly increasing
    $\theta_\Theta$-order with $\delta = 1/2$, $\theta_{\max} = \theta_\Theta(-1)$, and infeasible
    `(4.7)`. Because the local maximizer $0$ is a KKT point but not a GNE ($\mathcal{S} = \{-1, 1\}$),
    the Step 2 filtered set `traceGNESet u` recovers the exact set $\mathcal{K}_J \cap \mathcal{S} = \{-1\}$
    (matching Proposition 4.3(i) for $S_J$), whereas the unfiltered KKT trace
    $\operatorname{range}(u) = \{0, -1\}$ strictly contains $\mathcal{K}_J \cap \mathcal{S}$.

---

### 2. Notation Shorthand in Algorithm 4.2 Step 4

- **Compiled source location (`arXiv:2405.03926v3`)**:
  `phGNEP_arXiv_final.tex`, Section 4.1, Algorithm 4.2, Step 4.
- **Note**:
  Step 4 of Algorithm 4.2 writes $\theta_{\max} = \theta(u)$ (reusing the shorthand
  $u \coloneqq u^{(j)}$ introduced in Step 2) for $\theta_{\max} = \theta(u^{(j)})$. Formalized at
  the current iterate `u^{(j)}`.

---

### 3. Background Theorem Delegation (Theorem 2.1)

- **Compiled source location (`arXiv:2405.03926v3`)**:
  `phGNEP_arXiv_final.tex`, Section 2.5, Theorem 2.1 (conic Carathéodory's theorem for a nonempty
  subset of an $m$-dimensional vector space, citing `[MPO, Theorem 1.2.4]`).
- **Note**:
  Rather than re-exporting this cited background result inside `Papers.arxiv_2405_03926`, the
  formalization delegates it directly to the shared library `PaperLib` via
  `VariationalAnalysis.exists_linearIndependent_finsuppCombo_of_mem_indexedConicHull`, which is
  invoked in `Papers/arxiv_2405_03926/PartialLME.lean` to prove Theorem 3.3
  (`Papers.arxiv_2405_03926.isPlayerKKT_iff_exists_isPlayerPLMEKKTAt`).

## Source & Attribution

- **Title**: *Generalized Nash equilibrium problems with quasi-linear constraints*
- **Author(s)**: Jiyoung Choi, Jiawang Nie, Xindong Tang, Suhan Zhong
- **Copyright**: Copyright © 2024 Jiyoung Choi, Jiawang Nie, Xindong Tang, Suhan Zhong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03926 (`arXiv:2405.03926v3`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization proves all core mathematical results of Sections 1–5 of `arXiv:2405.03926v3`
(`phGNEP_arXiv_final.tex`, with the cited background conic Carathéodory Theorem 2.1 delegated to
`PaperLib`), together with the analytical examples of Section 3 (Examples 3.1 and 3.6) and the
quartic polynomial convexity criterion of Section 6 (Example 6.6), inside
`namespace Papers.arxiv_2405_03926`:

1. **GNEPs with quasi-linear constraints and KKT foundations** (`Papers/arxiv_2405_03926/Defs.lean`):
   - Strategy profile flattening (`StrategyIdx`, `OtherStrategyIdx`, `StrategyProfile`,
     `flatStrategyEquiv`), polynomial GNEPs with own-strategy linear constraints
     `A_i x_i - b_i(x_{-i}) ≥ 0` (`QuasiLinearGNEP`), feasible sets (`playerFeasibleSet`,
     `feasibleSet`), NEPs, convex GNEPs (`IsConvexGNEP`), GNEs (`IsGNE`, `gneSet`), and GNE
     verification optimization gaps (`verifyGap`, `verifyOptVal`).
   - Own-strategy polynomial partial gradients (`partialGrad`), KKT systems (`IsPlayerKKTWith`,
     `IsPlayerKKT`, `kktSet`), constraint-qualification-free linear KKT necessity proved via
     the homogeneous Farkas lemma (`isPlayerKKT_of_mem_playerMinimizerSet`, `isGNE_imp_mem_kktSet`),
     and convex KKT sufficiency (`gneSet_eq_kktSet_of_isConvexGNEP`).
2. **Partial Lagrange multiplier expressions** (`Papers/arxiv_2405_03926/PartialLME.lean`):
   - Row ranks `r_i = rank(A_i)` (`playerRank`), row submatrices `A_{i, J_i}` (`subMatA`),
     full-row-rank basis label sets `𝒫_i` (`playerLabelSet`) and `𝒫 = ∏_i 𝒫_i` (`labelSet`),
     nonemptiness of `𝒫_i` (`playerLabelSet_nonempty`), and invertibility of `A_{i, J_i} A_{i, J_i}ᵀ`
     (`isUnit_subMatA_mul_transpose`).
   - Basic feasible multipliers (`IsBasicFeasibleMultiplier`), explicit closed-form `pLME`, the
     `r_i = n_i` inverse-transpose simplification (`pLME_eq_inv_transpose_mulVec_of_rank_eq`),
     single-player KKT equivalence via conic Carathéodory reduction (Theorem 2.1 delegated to
     `PaperLib`'s `VariationalAnalysis.exists_linearIndependent_finsuppCombo_of_mem_indexedConicHull`;
     Theorem 3.3, `isPlayerKKT_iff_exists_isPlayerPLMEKKTAt`), full KKT slice decomposition
     `𝒦 = ⋃_{J ∈ 𝒫} 𝒦_J` (Theorem 3.4, `kktSet_eq_biUnion_kktSlice`), and Corollary 3.5
     (`kktSet_eq_biUnion_of_forall_playerRank_eq`).
3. **Branching POPs and quadratic auxiliary geometry** (`Papers/arxiv_2405_03926/BranchingDefs.lean`,
   `Papers/arxiv_2405_03926/BranchingGNE.lean`):
   - Augmented degree-1 vector `[x]_1`, positive-definite quadratic objective `θ_Θ(x) = [x]_1ᵀ Θ [x]_1`,
     continuous linear isomorphism `quadCoeffsLinearEquiv` between symmetric matrices and
     `QuadCoeffSpace`, openness and positive Lebesgue volume of the `Θ ≻ 0` cone, coercivity and
     compactness of KKT slice sublevel sets, and polynomial descriptions `(Φ_J, Ψ_J)` for `𝒦_J`.
   - Theorem 4.1 (`firstKKTPOP_dichotomy`), `EReal`-guarded GNE verification `(4.2)`
     (`isGNE_iff_forall_verifyOptValEReal_nonneg`), isolated-point gaps `(4.3)`–`(4.4)`, branching
     minimization `(4.7)`, step-size maximization `(4.8)` (`thetaMaxVal`), Proposition 4.3
     (`prop4_3_value_exhaustion`, `prop4_3_repaired_set_exhaustion`, `prop4_3_step_bounds`,
     `prop4_3_ae_level_unique_and_halving`) proved via countable isolated-point exhaustion for
     singular normal vectors, and almost-everywhere finite termination and exactness of Algorithms
     4.2 (`algPLMEJ`, Theorem 4.4) and 4.5 (`algPLMEAll`, Theorem 4.6).
4. **Moment–SOS hierarchy and finite-variety convergence** (`Papers/arxiv_2405_03926/MomentSOS.lean`):
   - Primal moment `(5.2)` and dual SOS `(5.3)` relaxations (`momentFeasibleSet`, `sosFeasibleSet`),
     weak duality, Archimedean characterization of `Ideal[Φ] + QM[Ψ]`, Putinar's Positivstellensatz
     (`mem_idealPlusQMod_of_forall_eval_pos`), and asymptotic Moment–SOS convergence
     (`tendsto_sosOptVal_atTop_optVal`, `tendsto_momentOptVal_atTop_optVal`).
   - Curto–Fialkow flat truncation `(5.4)` minimizer extraction
     (`extract_minimizers_of_isMomentMinimizer_of_isFlatMomentMatrix`), infeasibility and
     early-stopping GNE verification certificates, Theorem 5.2 finite-variety convergence and
     rank-1 extraction (`branchingPOP_infeasible_eventually_moment_infeasible`,
     `branchingPOP_feasible_eventually_exact_and_flat`,
     `ae_firstKKTPOP_or_branchMinPOP_eventually_unique_minimizer`), and joint intended-domain
     non-vacuity on Example 3.1 (`example3_1_firstKKTPOP_eventually_rank_one`).
5. **Examples and non-mathematical benchmark scope** (`Papers/arxiv_2405_03926/Examples.lean`):
   - Example 3.1 (`example3_1GNEP`, `|𝒫| = 30`, explicit pLMEs), Example 3.6 (singleton `𝒦_J`,
     unique KKT/GNE `{(18/49, 3/49, 0, 62/49)}`, 3-branch membership, strict active-set inclusion),
     and the Example 6.6 quartic polynomial convexity criterion (`convexOn_univ_quarticRandomObj`,
     `isConvexGNEP_of_evalObj_eq_quarticRandomObj`).
   - Numerical experiment reports: the MATLAB/GloptiPoly3/MOSEK runtime experiments, random
     instance benchmarks, and 4-digit floating-point solver output tables in Section 6 (Examples
     6.1–6.5 and the solver experiments of Section 6) and the 9 Appendix A benchmark specifications
     are empirical software experiment reports rather than mathematical theorems; the mathematical
     convexity criterion underlying Example 6.6 is proved in Lean for arbitrary dimensions.
   - Generic-polynomial finiteness remarks cited to external work (`Nie–Ranestad–Tang`,
     `arXiv:2208.00357`, `[Nie22]`) are isolated cleanly as explicit finiteness hypotheses
     (`hfin : G.kktSet.Finite`, `hZ : P.zeroLocus.Finite`) in Theorems 4.4, 4.6, and 5.2, matching
     the paper's formal statements.

## Module Map

| Module | Summary |
|:--- |:--- |
| [Papers/arxiv_2405_03926.lean](Papers/arxiv_2405_03926/) | Top-level public import aggregator |
| [Defs.lean](Papers/arxiv_2405_03926/Defs.lean) | `QuasiLinearGNEP`, feasible sets, GNEs, KKT necessity (Farkas) & convex sufficiency |
| [PartialLME.lean](Papers/arxiv_2405_03926/PartialLME.lean) | Section 3: row ranks, label sets `𝒫_i`/`𝒫`, pLMEs, KKT decomposition (Thms 3.3–3.4, Cor 3.5) |
| [BranchingDefs.lean](Papers/arxiv_2405_03926/BranchingDefs.lean) | Augmented `[x]_1`, `θ_Θ`, `QuadCoeffSpace`, coercivity, KKT slice polynomials, POP constructors |
| [Examples.lean](Papers/arxiv_2405_03926/Examples.lean) | Example 3.1, Example 3.6, and Example 6.6 quartic convexity criterion |
| [BranchingGNE.lean](Papers/arxiv_2405_03926/BranchingGNE.lean) | Section 4: Theorem 4.1, `(4.2)`, `thetaMaxVal` `(4.8)`, Prop 4.3, Algs 4.2 & 4.5, Thms 4.4 & 4.6, nonconvex example |
| [MomentSOS.lean](Papers/arxiv_2405_03926/MomentSOS.lean) | Section 5: Moment–SOS `(5.2)`–`(5.3)`, Putinar convergence, flat truncation `(5.4)`, Theorem 5.2 |

Reusable mathematical foundations developed alongside this formalization are exported in
[`PaperLib.Geometry.Convex.SingularNormal`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/SingularNormal.lean)
and
[`PaperLib.Optimization.SumOfSquares.FiniteVariety`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/SumOfSquares/FiniteVariety.lean).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped
`lake build`, `lake exe runLinter --no-build`,
`lake exe module-system`, and `lake exe axioms --module Papers.arxiv_2405_03926`.
