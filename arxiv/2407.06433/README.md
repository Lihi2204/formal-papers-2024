# Electrostatics on Branching Processes (`arXiv:2407.06433`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. D. Sinclair, *"Electrostatics on branching processes"* (`arXiv:2407.06433`,
DOI `10.1063/5.0315074`, *Journal of Mathematical Physics*, 2026), compiled from
`randomtree.tex` and `randomtreefigure.pdf`.

## Source & Attribution

- **Title**: *Electrostatics on branching processes*
- **Author(s)**: C. D. Sinclair
- **Copyright**: Copyright © 2026 C. D. Sinclair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06433 (`arXiv:2407.06433v1`); DOI: https://doi.org/10.1063/5.0315074; Journal of Mathematical Physics (Rank #112)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2407_06433/` live inside `namespace Papers.arxiv_2407_06433` and
are proved without `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems. Every compiled definition, construction, lemma,
proposition, theorem, corollary, and example in `randomtree.tex` (together with the atomic-ray
construction in `randomtreefigure.pdf`) is formalized on canonical shared carriers (`SimpleGraph.IsTree`,
`ulamHarrisAliveSet`, `ProbabilityTheory.gwTreeMeasure`, `ProbabilityTheory.Kernel.traj`,
`IsUltrametricDist`, `ℤ_[p]`, `PowerSeries`, `MvPolynomial`, and `FractionRing`). Minor source
normalization discrepancies and omissions are documented with machine-verified counterexamples and
sharp repairs in [Formalization Notes](#formalization-notes).

## Module Inventory & Source Correspondence

| Module | Source Section (`randomtree.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| [`ProfiniteTree.lean`](Papers/arxiv_2407_06433/ProfiniteTree.lean) | §2 (`72–95`) | `DescendantChain`, `sectorCylinder`, `strictAncestorFinset`, profinite topology, `BorelSpace`, `subtreeChainEquiv` |
| [`InheritanceMeasure.lean`](Papers/arxiv_2407_06433/InheritanceMeasure.lean) | §2 (`90–95`) | `inheritanceMeasure` via Ionescu–Tulcea, `inheritanceMeasure_sectorCylinder`, `inheritanceMeasure_eq_of_cylinder`, `inheritanceMeasure_map_subtreeChainEmb` |
| [`TreeUltrametric.lean`](Papers/arxiv_2407_06433/TreeUltrametric.lean) | §2 (`96–128`), `randomtreefigure.pdf` | `treeDist`, `treeDist_triangle_max` (Lemma `ultrametric`), `continuous_treeDist`, `treeMetricSpace`, `isUltrametricDist_treeMetricSpace`, `figureUnaryAtomTree_atom_pos`, `regularTreeConfig` |
| [`Electrostatics.lean`](Papers/arxiv_2407_06433/Electrostatics.lean) | §3 (`132–164`), §6 (`414–437`) | `pairEnergy`, `totalEnergy`, `boltzmannKernel`, `canonicalPartition`, `boltzmannMeasure`, `grandCanonicalPartition`, `chemicalGrandCanonicalPartition`, `energyGrandCanonicalPartition`, `sectorPartition_integral_eq`, `canonicalPartition_sectorCylinder_eq`, `canonicalPartition_children_eq` |
| [`PadicHaar.lean`](Papers/arxiv_2407_06433/PadicHaar.lean) | §2 (`130`), §3.1 (`165–186`), §4 (`282`), §5 (`353–357`) | `regCanonicalPartition_rec`, `regZSeries_eq_rescale_pow`, `regGrandCanonicalPartition_eq_pow`, `erratum2_regular_quadratic_rec_ne_zero`, `regCanonicalPartition_quadratic_rec`, `padicChainEquiv`, `treeDist_padicChainEquiv`, `padicHaarMeasure`, `inheritanceMeasure_map_padicChainEquiv`, `regCanonicalPartition_eq_padic_integral` |
| [`CanonicalEnsemble.lean`](Papers/arxiv_2407_06433/CanonicalEnsemble.lean) | §4 (`190–262`) | `ae_pos_gwTreeMeasure`, `ae_noAtoms_inheritanceMeasure_gwTreeMeasure`, `randomCanonicalPartition`, `aestronglyMeasurable_randomCanonicalPartition`, `integrable_randomCanonicalPartition`, `meanCanonicalPartition`, `cond_mean_canonicalPartition_eq`, `cond_mean_childSectorPartition_eq` (`lemma:1`), `erratum_subtreeScaling_false`, `meanCanonicalPartition_rec`, `meanCanonicalPartition_rec_integral`, `meanCanonicalPartition_rat_of_bounded`, `meanCanonicalPartition_rat_of_bounded_full` |
| [`PadicSpecialization.lean`](Papers/arxiv_2407_06433/PadicSpecialization.lean) | §4 Ex (`264–285`), §5 Ex (`350–360`) | `twoPointMeasure`, `meanCanonicalPartition_twoPoint_eq_reg`, `meanCanonicalPartition_twoPoint_eq_padic_integral`, `regGluedEquiv`, `inheritanceMeasure_glued_eq_map_regGluedEquiv`, `gluedDelta_regGluedEquiv`, `expectedNumInP_regular_glued`, `regCanonicalPartition_quadratic_rec_of_gluing`, `padic_integral_quadratic_rec` |
| [`DeterministicQuadratic.lean`](Papers/arxiv_2407_06433/DeterministicQuadratic.lean) | §5 (`287–347`) | `gluedGraph`, `isTree_gluedGraph`, `gluedSumEquiv`, `inheritanceMeasure_glued_restrict_inl`, `inheritanceMeasure_glued_restrict_inr`, `gluedDelta`, `gluedCanonicalPartition_eq`, `expectedNumInP_mul_partition_eq`, `quadratic_recursion` (`thm: quadratic recursion`), `gluedDelta_ne_treeDist_regular2`, `errata343_344_mismatch_regular2` |
| [`QuadraticRecurrences.lean`](Papers/arxiv_2407_06433/QuadraticRecurrences.lean) | §5.1 (`362–379`) | `twoChildGraph`, `isTree_twoChildGraph`, `twoChildSumEquiv`, `inheritanceMeasure_twoChild_restrict_inl`, `inheritanceMeasure_twoChild_restrict_inr`, `twoChildDelta`, `twoChildCanonicalPartition_eq`, `twoChildNumInPWeighted_eq` |
| [`MeanQuadraticRecurrences.lean`](Papers/arxiv_2407_06433/MeanQuadraticRecurrences.lean) | §5.1 (`377–412`) | `meanTwoChildPartition_eq`, `annealedExpectedNumInP_eq`, `erratum383_387_witness`, `erratum383_387_witness_dirac2`, `random_quadratic_recurrence` (`thm:random quadratic recurrence`), `annealedExpectedNumInP_iid_zero`, `random_quadratic_recurrence_iid_zero_vacuous`, `expectation_glued_quadratic_recursion`, `erratum_remark405_counterexample`, `erratum_remark405_counterexample_dirac2` |
| [`GrandCanonical.lean`](Papers/arxiv_2407_06433/GrandCanonical.lean) | §6.1 (`438–497`) | `randomGrandCanonicalPartition`, `randomFq`, `meanFq`, `meanGrandCanonicalPartition`, `meanGrandCanonicalPartition_eq_tsum_pow`, `meanGrandCanonicalPartition_eq_integral_gw_law`, `meanGrandCanonicalPartition_eq_cond_tsum`, `meanGrandCanonicalPartition_eq_cond_integral` (`thm:1`), `meanFq_beta_zero`, `meanGrandCanonicalPartition_beta_zero`, `tendsto_meanFq_atTop`, `tendsto_meanGrandCanonicalPartition_atTop_tsum`, `tendsto_meanGrandCanonicalPartition_atTop`, `tendsto_regGrandCanonicalPartition_atTop`, `tendsto_meanGrandCanonicalPartition_twoPoint_atTop` |
| [`GrandCanonicalOperator.lean`](Papers/arxiv_2407_06433/GrandCanonicalOperator.lean) | §6.1 (`499–515`) | `xiOp`, `seriesRescale`, `meanZSeries`, `meanFqSeries`, `xiOp_meanZSeries_eq_meanFqSeries`, `grandCanonicalOp`, `grandCanonicalCondOp`, `summable_grandCanonicalOp_coeff`, `fixedPoint_grandCanonicalOp_iff_condOp`, `isFixedPoint_grandCanonicalOp_meanZSeries`, `unique_fixedPoint_grandCanonicalOp`, `unique_fixedPoint_grandCanonicalCondOp`, `erratum_grandCanonicalOp_ne_condOp` |

## Formalization Notes

This document records typographical omissions, normalization discrepancies, and domain clarifications
identified while formalizing C. D. Sinclair, *"Electrostatics on branching processes"*
(`arXiv:2407.06433`, DOI `10.1063/5.0315074`, `randomtree.tex`).
Every discrepancy below has both a verified counterexample witness and a sharp repaired theorem
proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv_2407_06433/`.

---

### 1. Pseudo-ultrametric remark when $\mu$ has atoms (`randomtree.tex:102`, `128`)

- **Compiled source**: Lemma `ultrametric` (`randomtree.tex:96–103`) defines
  $$\delta(\mathbf{v}, \mathbf{w}) = \inf\{\mu(\mathcal{T}(v)) : v \in V,\, \mathbf{v}, \mathbf{w} \in \mathcal{T}(v)\}$$
  and remarks at line 102: *"If $\mu$ has atoms then $\delta$ is a pseudo-ultrametric."* (Later, line
  128 clarifies that $\delta(\mathbf{u}, \mathbf{u}) = \mu\{\mathbf{u}\} > 0$, so *"$\delta$ is not
  a metric (though it still satisfies the strong triangle inequality)"*.)
- **Discrepancy**: In standard metric-space terminology, a pseudometric must satisfy
  $d(x, x) = 0$. Whenever $\mathbf{u}$ is an atom of $\mu$, $\delta(\mathbf{u}, \mathbf{u}) =
  \mu\{\mathbf{u}\} > 0$, so `dist_self = 0` fails.
- **Formal witness and repair (`TreeUltrametric.lean`)**:
  - `Papers.arxiv_2407_06433.figureUnaryAtomTree_atom_pos` constructs the example tree from
    `randomtreefigure.pdf` (`randomtree.tex:125–128`) and proves $\mu\{\mathbf{u}\} = 1/18$ and
    $\delta(\mathbf{u}, \mathbf{u}) = 1/18 > 0$.
  - `treeDist_symm` and `treeDist_triangle_max` prove symmetry and the strong triangle inequality
    unconditionally; under `[NullSingletonClass (inheritanceMeasure hG o hne)]`,
    `treeMetricSpace` and `isUltrametricDist_treeMetricSpace` construct a true ultrametric
    `MetricSpace`.

### 2. Omitted `-n` exponent in regular $q$-ary quadratic recursion (`randomtree.tex:184`)

- **Compiled source**: `randomtree.tex:184` states:
  $$\sum_{n=0}^N \left(\frac{N}{q+1} - n)\right) q^{-\beta\binom{n}{2}} Z_q(n, \beta) Z_q(N-n, \beta) = 0.$$
- **Discrepancy**: Applying the logarithmic derivative $t \frac{d}{dt} \log$ to the $q$-power identity
  $Z_q(t, \beta) = F_q(t/q, \beta)^q$ (`randomtree.tex:180`) retains the $(t/q)^n$ factor, yielding
  $q^{-\beta\binom{n}{2} - n}$ (matching `randomtree.tex:357` in Section 5). Line 184 also contains
  a stray closing parenthesis after `n`.
- **Formal witness and repair (`PadicHaar.lean`, `PadicSpecialization.lean`)**:
  - `Papers.arxiv_2407_06433.erratum2_regular_quadratic_rec_ne_zero` proves that at
    $q = 2, N = 2, \beta = 0$, the literal expression at line 184 evaluates to $-2/3 \neq 0$.
  - `Papers.arxiv_2407_06433.regCanonicalPartition_quadratic_rec` (via formal power-series
    differentiation) and `Papers.arxiv_2407_06433.regCanonicalPartition_quadratic_rec_of_gluing`
    (via Section 5 gluing symmetry) prove the sharp identity with $q^{-\beta\binom{n}{2} - n}$ for
    all $q \ge 1$, $N \in \mathbb{N}$, and $\beta \ge 0$.

### 3. Reversed subtree scaling equations in proof of Lemma `lemma:1` (`randomtree.tex:225`)

- **Compiled source**: In the proof of Lemma `lemma:1` (`randomtree.tex:223–226`), $\mu_k$ and
  $\delta_k$ are introduced as the inheritance measure and ultrametric on $\mathcal{T}(w_k)$ rooted
  at $w_k$, followed by
  $$\delta_k(\mathbf{v}_n, \mathbf{v}_m) = \frac{1}{q} \delta(\mathbf{v}_n, \mathbf{v}_m) \qquad \text{and} \qquad \mu_k(dv) = \frac{1}{q} \mu(dv).$$
- **Discrepancy**: Both $1/q$ factors are placed on the subtree side instead of the ambient tree
  side. Since $\mu_k$ is a probability measure on $\mathcal{T}(w_k)$ and $\mu(\mathcal{T}(w_k)) = 1/q$,
  the true relations are $\mu|_{\mathcal{T}(w_k)} = \frac{1}{q} (\mathrm{emb}_k)_* \mu_k$ and
  $\delta(\mathbf{x}, \mathbf{y}) = \frac{1}{q} \delta_k(\mathbf{x}, \mathbf{y})$, which yield the
  factor $q^{-N_k - \beta\binom{N_k}{2}}$ in Lemma `lemma:1` (`randomtree.tex:219`).
- **Formal witness and repair (`CanonicalEnsemble.lean`)**:
  - `Papers.arxiv_2407_06433.erratum_subtreeScaling_false` disproves both literal equations on
    the regular $q$-ary tree for every $q \ge 2$ ($\mu_0(\mathcal{T}(w_0)) = 1 \neq q^{-2}$ and
    $\delta_0 \neq q^{-1}\delta$ on child chains).
  - `inheritanceMeasure_map_subtreeChainEmb`, `treeDist_subtreeChainEmb`,
    `randomChildSectorPartition_eq_rpow_mul_shift`, and `cond_mean_childSectorPartition_eq` prove
    the exact subtree scaling and Lemma `lemma:1`.

### 4. Intermediate normalization in proof of `thm: quadratic recursion` (`randomtree.tex:343–344`)

- **Compiled source**: In the proof of `thm: quadratic recursion` (`randomtree.tex:342–345`), line
  343 replaces $\Delta_{\mathcal{U}}$ by $\delta_{\mathcal{U}}$ and inserts explicit factors
  $(q+1)^{-n}$ and $(q+1)^{n-N}$ in front of the $\mu_{\mathcal{U}}$-integrals; line 344 replaces
  $\mu_{\mathcal{U}}$ by $\mu_{\mathcal{P}}$ and $\mu_{\mathcal{T}}$ while omitting $1/(N-n)!$.
- **Discrepancy**: On $\mathcal{T}$-sectors, $\Delta_{\mathcal{U}} = \delta_{\mathcal{T}} \neq
  \delta_{\mathcal{U}}$ (since $\mu_{\mathcal{U}}(\mathcal{T}(v)) = \frac{q}{q+1} \mu_{\mathcal{T}}(\mathcal{T}(v))$).
  Moreover, $\mu_{\mathcal{U}}$ already includes the root-branching weights $(q+1)^{-1}$ on
  $\mathcal{P}$ and $\frac{q}{q+1}$ on $\mathcal{T}$, so inserting additional $(q+1)^{-n}$ and
  $(q+1)^{n-N}$ factors in line 343 double-counts them, and omitting $1/(N-n)!$ in line 344 leaves
  the expression non-zero.
- **Formal witness and repair (`DeterministicQuadratic.lean`)**:
  - `Papers.arxiv_2407_06433.gluedDelta_ne_treeDist_regular2` exhibits points in the `[0]`-sector
    of $\mathcal{T}$ on the glued regular binary tree with $\Delta_{\mathcal{U}} = 1/2 \neq 1/3 =
    \delta_{\mathcal{U}}$.
  - `Papers.arxiv_2407_06433.errata343_344_mismatch_regular2` proves that for $q = 2, N = 2,
    \beta = 0$, the literal line 343 expression vanishes whereas the literal line 344 expression
    equals $1/3 \neq 0$.
  - `gluedCanonicalPartition_eq`, `expectedNumInP_mul_partition_eq`, and `quadratic_recursion`
    prove `thm: quadratic recursion` (`randomtree.tex:327–332`) directly from the true restricted
    measures `inheritanceMeasure_glued_restrict_inl` and `inheritanceMeasure_glued_restrict_inr`.

### 5. Random two-child gluing factor $2^N$ vs. $2^{-N}$ (`randomtree.tex:375`, `383`, `387`)

- **Compiled source**: Lines 383 and 387 of `randomtree.tex` write:
  $$\overline{Z}_{N,\mathcal{U}}(\beta) = 2^N \sum_{n=0}^N e^{-\beta E_n} \overline{Z}_{n,\mathcal{P}}(\beta) \overline{Z}_{N-n,\mathcal{T}}(\beta), \qquad \mathbb{E}[N_{\mathcal{P}}] = \frac{2^N}{\overline{Z}_{N,\mathcal{U}}(\beta)} \sum_{n=0}^N n e^{-\beta E_n} \overline{Z}_{n,\mathcal{P}}(\beta) \overline{Z}_{N-n,\mathcal{T}}(\beta).$$
  Additionally, the displayed energy formula on line 375 writes
  $E(\vec{\mathbf{u}}) = -E_n - \sum_{j<k}^n \log \Delta_{\mathcal{U}}(\mathbf{u}_j, \mathbf{u}_k)$
  for an $N$-particle configuration with $N_{\mathcal{P}} = n$.
- **Discrepancy**: From $2\mu_{\mathcal{U}} = \mu_{\mathcal{P}}$ on $\mathcal{P}$ and $2\mu_{\mathcal{U}}
  = \mu_{\mathcal{T}}$ on $\mathcal{T}$, we have $\mu_{\mathcal{U}}|_{\mathcal{P}} = \frac{1}{2}\mu_{\mathcal{P}}$
  and $\mu_{\mathcal{U}}|_{\mathcal{T}} = \frac{1}{2}\mu_{\mathcal{T}}$, so the product measure
  $\mu_{\mathcal{U}}^N$ contributes $2^{-n} \cdot 2^{-(N-n)} = 2^{-N}$ (not $2^N$). When forming
  `thm:random quadratic recurrence` (`randomtree.tex:393`), the common $2^{-N}$ factor cancels. On
  line 375, lines 373 and 379 make clear that the Boltzmann factor is $e^{-\beta E_n}$ and the
  pairwise sum runs over all $N$ particles $j < k \le N$.
- **Formal witness and repair (`MeanQuadraticRecurrences.lean`)**:
  - `Papers.arxiv_2407_06433.erratum383_387_witness` and `erratum383_387_witness_dirac2` verify
    at $N = 1, \beta = 0, E \equiv 0$ that $\overline{Z}_{1,\mathcal{U}}(0) = 1 \neq 4$ and
    $\mathbb{E}[N_{\mathcal{P}}] = 1/2 \neq 2$.
  - `meanTwoChildPartition_eq`, `annealedExpectedNumInP_eq`, and `random_quadratic_recurrence`
    establish the exact $2^{-N}$ identities and `thm:random quadratic recurrence`.

### 6. Section 5.1 Example 2 ansatz check (`randomtree.tex:402–412`)

- **Compiled source**: Example 2 asks whether $\mathbb{E}[N_{\mathcal{P}}] = N/(\mathbb{E}[Q]+1)$
  when $E_n = \binom{n}{2}\log \mathbb{E}[Q]$ and whether
  $0 = \sum_{n=0}^N (\frac{N}{\mathbb{E}[Q]+1} - n) \mathbb{E}[Q]^{-\beta\binom{n}{2}} \overline{Z}_{n,\mathcal{T}}(\beta) \overline{Z}_{N-n,\mathcal{T}}(\beta)$
  (`randomtree.tex:405`), before explaining why averaging `thm: quadratic recursion` does not yield
  this identity.
- **Formal verification (`MeanQuadraticRecurrences.lean`)**:
  - `Papers.arxiv_2407_06433.erratum_remark405_counterexample` and
    `erratum_remark405_counterexample_dirac2` prove that for every branching law with $p_0 = 0$,
    $p_1 \neq 1$, and finite mean $m = \mathbb{E}[Q]$, one has $m > 1$, the line 405 sum at $N = 1$
    equals $(1 - m)/(m + 1) \neq 0$ (e.g. $-1/3$ when $Q \equiv 2$), and taking $E_n = \binom{n}{2}\log m$
    yields $\mathbb{E}[N_{\mathcal{P}}] = 1/2 \neq 1/(m+1)$ at $N = 1$.
  - `expectation_glued_quadratic_recursion` proves the valid annealed expectation identity
    (`randomtree.tex:409`).

### 7. Unconditional vs. conditioned operators off fixed points (`randomtree.tex:511`)

- **Compiled source**: The Corollary (`randomtree.tex:508–514`) states that $\overline{Z}(\beta, t)$
  is the unique fixed point in $\mathbb{C}[[t]]$ with $\alpha(0) = \alpha'(0) = 1$ of the operator
  $$\alpha(t) \mapsto \sum_q p_q \Xi(q^{-\beta}, \alpha(t/q))^q = \mathbb{E}[\Xi(Q^{-\beta}, \alpha(t/Q))^Q] = \mathbb{E}[\Xi(Q^{-\beta}, \alpha(t/Q))^Q \mid Q > 1].$$
- **Discrepancy**: Defining $T_1(\alpha) = \sum_q p_q \Xi(q^{-\beta}, \alpha(t/q))^q$ and
  $T_2(\alpha) = (1 - p_1)^{-1} \sum_{q > 1} p_q \Xi(q^{-\beta}, \alpha(t/q))^q$, the identity
  $T_1(\alpha) = p_1 \alpha + (1 - p_1) T_2(\alpha)$ implies that $T_1$ and $T_2$ have identical
  fixed points on $\{\alpha : \|\alpha(0)\| \le 1\}$ whenever $p_0 = 0, p_1 \neq 1$, so uniqueness of
  the normalized fixed point $\overline{Z}(\beta, t)$ holds for both operators. As maps on
  $\mathbb{C}[[t]]$, however, $T_1(\alpha) \neq T_2(\alpha)$ outside the fixed-point locus whenever
  $p_1 > 0$.
- **Formal witness and repair (`GrandCanonicalOperator.lean`)**:
  - `Papers.arxiv_2407_06433.erratum_grandCanonicalOp_ne_condOp` proves that for
    $\alpha(t) = 1 + t$ (which satisfies $\alpha(0) = \alpha'(0) = 1$) and any branching law with
    $p_0 = 0$, $p_1 \neq 1$, $p_1 \neq 0$, and $\beta \ge 0$, the degree-$2$ coefficients of
    `grandCanonicalOp μ β α` ($T_1$) and `grandCanonicalCondOp μ β α` ($T_2$) differ.
  - `fixedPoint_grandCanonicalOp_iff_condOp`, `unique_fixedPoint_grandCanonicalOp`, and
    `unique_fixedPoint_grandCanonicalCondOp` prove the fixed-point equivalence and uniqueness for
    both operators.
