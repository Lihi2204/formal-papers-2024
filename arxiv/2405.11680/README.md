# Formalization of arXiv:2405.11680v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization reference: `arXiv:2405.11680v1` (*"Contrasting chaotic and stochastic forcing: tipping windows and attractor crises"*, `rethinkingnoise.tex`).

### 1. Lemma 2 (`lemma:App_attr`, Appendix A.8, `rethinkingnoise.tex:797–799`, proof lines 804–808)

#### Statement in the preprint

In `rethinkingnoise.tex:797–799`, Lemma 2 states:

> Fix $(\beta, \sigma) \in S^+$. The set $[x^*,\infty) \times [0,2\pi)$ is uniformly attracted to
> $\mathcal{A}^+_{\beta,\sigma}$.

Here the definition of *uniformly attracted* in Section 3 (`rethinkingnoise.tex:195`) requires a
sequence of real values $\varphi_n \ge 0$ tending to $0$ such that
$\mathrm{dist}(G^n_{\beta,\sigma}(x_0,\theta_0), \mathcal{A}^+_{\beta,\sigma}) \le \varphi_n$ for
all $(x_0, \theta_0) \in [x^*, \infty) \times [0, 2\pi)$ and all $n \ge 0$. In the proof of Lemma 2
(`rethinkingnoise.tex:804–808`), the bounding sequence is chosen as $\varphi_n = \varphi^n(\infty)$,
where $\varphi^0(\infty) = +\infty$ is not a finite real number at $n = 0$.

#### Discrepancy and formal counterexample

For every $\alpha > 1$ and every $(\beta, \sigma) \in S^+$, the upper attractor
$\mathcal{A}^+_{\beta,\sigma} \subseteq [a^+_{\beta-\sigma}, a^+_{\beta+\sigma}] \times \mathbb{S}^1$
is compact and bounded in the $x$-coordinate, whereas the strip
$[x^*, \infty) \times \mathbb{S}^1$ is unbounded above in $x$. Consequently, at $n = 0$, the quantity
$\sup_{(x,\theta) \in [x^*,\infty) \times \mathbb{S}^1} \mathrm{dist}((x,\theta), \mathcal{A}^+_{\beta,\sigma})$
is infinite, so no real-valued number $\varphi_0 \in \mathbb{R}$ can bound
$\mathrm{dist}(G^0_{\beta,\sigma}(x,\theta), \mathcal{A}^+_{\beta,\sigma}) = \mathrm{dist}((x,\theta), \mathcal{A}^+_{\beta,\sigma})$
for all $x \ge x^*$.

This is established formally under all standing assumptions of Lemma 2 in:

- General theorem for all $\alpha > 1$ and $(\beta, \sigma) \in S^+$:
  `Papers.arxiv_2405_11680.not_isUniformlyAttracted_Ici_critPt_upperAttr`
  (`Papers/arxiv_2405_11680/UpperBranchDynamics.lean`)
- Mirrored lower-branch theorem on $(-\infty, -x^*] \times \mathbb{S}^1$ for $(\beta, \sigma) \in S^-$:
  `Papers.arxiv_2405_11680.not_isUniformlyAttracted_Iic_neg_critPt_lowerAttr`
  (`Papers/arxiv_2405_11680/LowerBranch.lean`)
- Concrete parameter witness at $\alpha = 2$, $\beta = 0$, $\sigma = 0$:
  `Papers.arxiv_2405_11680.not_isUniformlyAttracted_Ici_critPt_upperAttr_two_zero`
  (`Papers/arxiv_2405_11680/LowerBranch.lean`)

#### Exact mathematical repairs

Both natural interpretations of the proof are verified formally in `UpperBranchDynamics.lean` (and
mirrored in `LowerBranch.lean`):

1. **Uniform attraction for all $n \ge 1$**: using the proof's actual bound
   $\varphi^{n-1}(\varphi(\infty)) \in [0, \infty)$ defined for every $n \ge 1$ (since one step maps
   $[x^*, \infty)$ into $[x^*, \beta + \sigma + \alpha \pi / 2]$),
   `tendsto_dist_upperAttr_of_ge_critPt` and `infDist_iterate_upperAttr_le` prove that for every
   $(x, \theta) \in [x^*, \infty) \times \mathbb{S}^1$ and every $n \ge 1$,
   $$\mathrm{dist}(G^n_{\beta,\sigma}(x,\theta), \mathcal{A}^+_{\beta,\sigma}) \le \varphi^{n-1}(\varphi(\infty)) \to 0.$$
2. **Uniform attraction for all $n \ge 0$ on arbitrary bounded strips**: for every $M \in \mathbb{R}$,
   `isUniformlyAttracted_Icc_critPt_upperAttr` proves that $[x^*, M] \times \mathbb{S}^1$ is uniformly
   attracted to $\mathcal{A}^+_{\beta,\sigma}$ under `IsUniformlyAttracted` for all $n \ge 0$, which
   suffices unconditionally for Corollary 3 (`cor:App_localattr`, `isLocalAttractor_upperAttr`).

### 2. Section 3.1 fiber Lyapunov exponent domain (`rethinkingnoise.tex:288`)

In Section 3.1 (`rethinkingnoise.tex:288`), the bullet point writes
"$(\beta,\sigma) \in S^+ \setminus \{(\mp \beta^*, 0)\}$" rather than
"$(\beta,\sigma) \in S^\pm \setminus \{(\mp \beta^*, 0)\}$". As established in Appendix A.9, the
lower-branch statement $\lambda_{\beta,\sigma}(\mu^-_{\beta,\sigma}) < 0$ holds throughout
$S^- \setminus \{(\beta^*, 0)\}$ (`fiberLE_lowerMeasure_neg` in `LowerBranch.lean`).

### 3. Proof-label typo in Proposition 12 (`rethinkingnoise.tex:1148`)

In the proof of Proposition 12 (`prop:App_tildeD`, `rethinkingnoise.tex:1148`), the text writes
"To show (i)$\Rightarrow$(ii), suppose for a contradiction that (i) holds and (ii) does not" where
the argument proves `(ii) => (iii)` (having already proved `(i) <=> (ii)` and `(iii) => (i)` above).
The Lean formalization proves all three implications faithfully (`mem_regionTildeD_tfae` in
`GlobalContraction.lean`).

## Source & Attribution

- **Title**: *Contrasting chaotic and stochastic forcing: tipping windows and attractor crises*
- **Author(s)**: Peter Ashwin, Julian Newman, Raphael Römer
- **Copyright**: Copyright © 2024 Peter Ashwin, Julian Newman, Raphael Römer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11680 (`arXiv:2405.11680v1`); arXiv nlin.CD (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical results proved in Ashwin, Newman, and Römer,
*"Contrasting chaotic and stochastic forcing: tipping windows and attractor crises"*
(`arXiv:2405.11680v1`, compiled source `rethinkingnoise.tex`),
entirely inside `namespace Papers.arxiv_2405_11680` and solely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

All analytical results in Sections 3, 3.1, 3.2, 3.3 (backward convergence on the chaotic saddle in
Section 3.3.1), 4 (monotonicity and boundedness for non-autonomous parameter ramping), and
Appendix A (Sections A.1–A.19) are formally verified under standard Lean axioms. Numerical
experiments, empirical scaling fits, and random-sampling dimension estimates (Sections 3.3.1–3.3.2
numerical tables/plots, Figure simulations, and empirical CDF fits) are out of mathematical theorem
scope; Section 3.1's open conjecture $\mathrm{D} \subseteq \tilde{\mathrm{D}}_{\lambda < 0}$ is
stated as an equivalence theorem (`regionD_subset_regionTildeDNeg_iff`) and conditional
weak-continuity theorem (`continuousOn_globalMeasure_paramSpace_sdiff_regionA_of_subset`) taking
the conjecture as an explicit hypothesis. Note that `fiberWidth α β σ n θ` indexes the
$(n+1)$-step interval width $X_{\beta,\sigma,n+1}(\theta)$ (finite for every step $\ge 1$ via
`fiberRange`).

For **Lemma 2 (`lemma:App_attr`)**, the source statement claims that the unbounded half-space
$[x^*, \infty) \times \mathbb{S}^1$ is uniformly attracted to $\mathcal{A}^+_{\beta,\sigma}$ via a
sequence $\varphi_n \ge 0$ with $\varphi_n \to 0$ starting at $n = 0$ (where the proof implicitly
allows $\varphi_0 = \varphi^0(\infty) = +\infty$); see `## Formalization Notes` for the
compiling counterexample when $\varphi_0 \in \mathbb{R}$ and the two adjusted formulations (starting at
$n \ge 1$, and uniform attraction over arbitrary bounded strips $[x^*, M] \times \mathbb{S}^1$).

## Module Map

Modules directory: [Papers/arxiv_2405_11680/](Papers/arxiv_2405_11680/).

| Module | Contents |
|:--- |:--- |
| [CircleDynamics.lean](Papers/arxiv_2405_11680/CircleDynamics.lean) | Circle carrier `Circle2Pi` (`AddCircle (2 * Real.pi)`), Haar probability measure `circleProbMeasure`, tripling map `triplingMap` ($\theta \mapsto 3\theta$), ergodicity, full topological support, cosine observable `circleCos`, and symbolic ternary coding `upoAngle` for UPOs. |
| [UnforcedMap.lean](Papers/arxiv_2405_11680/UnforcedMap.lean) | Unforced fiber map `unforcedMap` ($x \mapsto \alpha \arctan x + \beta$), derivative `fiberDeriv`, fixed-point gap `fixedGap`, critical threshold `critPt` ($x^* = \sqrt{\alpha - 1}$), saddle-node parameter `critParam` ($\beta^*$), Lipschitz regularity of $\ln f'$, and `[-\infty, \infty]` extension `extFiberMap`. |
| [FixedPointBranches.lean](Papers/arxiv_2405_11680/FixedPointBranches.lean) | Continuous fixed-point branches `unforcedAttrPlus` ($a^+_\beta$), `unforcedAttrMinus` ($a^-_\beta$), `unforcedRepeller` ($r_\beta$), symmetric fixed point `symAttrPt` ($a_0$), autonomous convergence limits, and upper bounding contraction `auxPhi` ($\varphi$). |
| [InverseBranches.lean](Papers/arxiv_2405_11680/InverseBranches.lean) | Monotone fiber inverse `fiberInv` ($h$), step bounds for `auxPhi`, saddle-node contraction `auxPsi` ($\psi$), heteroclinic convergence to $0$, and backward convergence to `unforcedRepeller` ($r_\beta$). |
| [FiberDynamics.lean](Papers/arxiv_2405_11680/FiberDynamics.lean) | Forced fiber map `fiberMap` ($f_{\beta,\sigma,\theta}$), forward/backward iterates `fiberIter` / `fiberInvIter`, $(n+1)$-step fiber width `fiberWidth` ($X_{\beta,\sigma,n+1}$), full skew product `skewMap` ($G_{\beta,\sigma}$), symmetry involution `conjInvolution` ($\iota$), absorbing box `closedRangeBox`, and non-autonomous ramping bounds `nonautFiberIter_bounding` (Section 4). |
| [ParameterSpace.lean](Papers/arxiv_2405_11680/ParameterSpace.lean) | Parameter space `paramSpace` ($\mathbb{R} \times [0, \infty)$), regions `regionSMinus`, `regionSPlus`, `regionA`, `regionBMinus`, `regionBPlus`, `regionCMinus`, `regionCPlus`, `regionD`, boundary segments `segLMinus`, `segLPlus`, convex hull, partition, reflection symmetries, openness/closedness, and relative boundaries. |
| [AttractorsAndErgodic.lean](Papers/arxiv_2405_11680/AttractorsAndErgodic.lean) | `IsInvariantSet`, `IsPosInvariantSet`, `basinOfAttraction` (with openness), `IsUniformlyAttracted`, `IsLocalAttractor`, `IsGlobalAttractor`, `IsEdgeStateOn`, `measureBasin`, `IsPhysicalMeasure`, `fiberLE`, Birkhoff average theorem, bilateral extension `Theta` / `thetaShift` / `thetaProbMeasure`, `lemma:App_ergdec` (Lemma 1), and random Krylov–Bogolyubov existence. |
| [AutonomousRegime.lean](Papers/arxiv_2405_11680/AutonomousRegime.lean) | Unforced $\sigma = 0$ regime: explicit enclosure $2.33 < a_0 < 2.34$ at $\alpha = 2$, symmetric attractors $\mathcal{A}^\pm$ and edge state $\mathcal{C}$, hysteresis across $|\beta| < \beta^*$, saddle-node non-attractivity at $\beta = \pm \beta^*$, global attractors for $|\beta| > \beta^*$, and Lyapunov exponent signs. |
| [UpperBranch.lean](Papers/arxiv_2405_11680/UpperBranch.lean) | Measurable projection lemmas, `lemma:App_convprob` (Lemma 11, `ae_liminf_cesaro_eq_zero_of_tendstoInMeasure`), pullback graph `upperGraph` ($a^+_{\beta,\sigma}$), morphism `upperMap` ($\Pi^+_{\beta,\sigma}$), invariant measure `upperMeasure` ($\mu^+_{\beta,\sigma}$), attractor `upperAttr` ($\mathcal{A}^+_{\beta,\sigma}$), ergodicity, and weak/Hausdorff continuity on $S^+$. |
| [UpperBranchDynamics.lean](Papers/arxiv_2405_11680/UpperBranchDynamics.lean) | $x$-projection bounds in $[a^+_{\beta-\sigma}, a^+_{\beta+\sigma}]$, endpoint intersections with $\mathcal{A}^+_{\beta\pm\sigma}$, $(\theta = 0)$/$(\theta = \pi)$ section dynamics, negativity & continuity of `fiberLE` on $\mu^+_{\beta,\sigma}$, Lemma 2 (`lemma:App_attr`: sharp $n \ge 1$ bound, bounded-strip uniform attraction, and $n = 0$ counterexample), and Corollary 3 (`cor:App_localattr`). |
| [LowerBranch.lean](Papers/arxiv_2405_11680/LowerBranch.lean) | Conjugate construction via `conjInvolution` for `lowerGraph`, `lowerMap`, `lowerMeasure`, and `lowerAttr` across $S^-$, mirroring Sections A.1–A.9 and A.15, plus the concrete $(\alpha = 2, \beta = 0, \sigma = 0)$ counterexample witness to Lemma 2 at $n = 0$. |
| [RepellerBranch.lean](Papers/arxiv_2405_11680/RepellerBranch.lean) | Pullback chaotic saddle `repellerGraph` ($r_{\beta,\sigma}$), morphism `repellerMap`, ergodic invariant measure `repellerMeasure` ($\nu_{\beta,\sigma}$), invariant repeller set `repellerSet` ($\mathcal{C}_{\beta,\sigma}$), Section 3.3.1 backward attraction, positive LE $\lambda_{\beta,\sigma}(\nu_{\beta,\sigma}) > 0$, intersections on $\mathrm{int}(\mathrm{A})$ and $L^\pm$, and measure separation $\mu^+_{\beta,\sigma} \ne \mu^-_{\beta,\sigma}$ on $\mathrm{A}$. |
| [BasinStructure.lean](Papers/arxiv_2405_11680/BasinStructure.lean) | Proposition 4 (`prop:App_bb`): epigraph/hypograph basin equalities, shared basin boundary $\partial\mathcal{B}(\mathcal{A}^+_{\beta,\sigma}) = \partial\mathcal{B}(\mathcal{A}^-_{\beta,\sigma}) = \mathcal{C}_{\beta,\sigma}$, and edge-state property; Proposition 5 (`prop:App_full`): $\mathrm{C}^\pm$ half-space and full-measure basin cylinders and $\mathrm{B}^\pm$ global attractors. |
| [PhysicalMeasures.lean](Papers/arxiv_2405_11680/PhysicalMeasures.lean) | Lemma 6 (`lemma:App_contr`), Proposition 7 (`prop:App_phys`), full-Lebesgue measure basin membership, physicality of $\mu^\pm_{\beta,\sigma}$ on $S^\pm$, and branch-restricted uniqueness in $S^\pm$. |
| [RegionDSupports.lean](Papers/arxiv_2405_11680/RegionDSupports.lean) | Proposition 8 (`prop:App_big_ga`), support trapping and ergodic measure existence in $\mathrm{D}$, Lemma 10 (`lemma:App_globcontr`), Proposition 9 (`prop:App_endpoints`), and Proposition 14 (`prop:App_pi/2`) at $\beta = 0, \theta = \pi/2$ showing no $\mathbb{P}$-a.s. deterministic vanishing width bound in $\mathrm{D}$. |
| [GlobalContraction.lean](Papers/arxiv_2405_11680/GlobalContraction.lean) | Lower pullback graph `dotLowerGraph`, synchronization set $\Theta_{\beta,\sigma}$ (`thetaSingletonSet`), global graph/measure/attractor `globalGraph` / `globalMeasure` / `globalAttr`, sets `regionTildeD` ($\tilde{\mathrm{D}}$) and `regionTildeDNeg` ($\tilde{\mathrm{D}}_{\lambda<0}$), Proposition 12 (`prop:App_tildeD`), and finite-width interval criterion. |
| [GlobalContractionBasin.lean](Papers/arxiv_2405_11680/GlobalContractionBasin.lean) | Proposition 13 (`prop:App_expconv`) exponential synchronization via Birkhoff contraction, continuous dependence of $a_{\beta,\sigma}$, $\mu_{\beta,\sigma}$, and $\lambda_{\beta,\sigma}$ on $\tilde{\mathrm{D}}$, and basin/physicality results (`cor:App_attrinv`, `cor:App_Dbasin`, `prop:App_physD`, Corollaries 15–16 and Proposition 17). |
| [ParameterSynthesis.lean](Papers/arxiv_2405_11680/ParameterSynthesis.lean) | Uniqueness on $S^\pm \setminus \mathrm{A}$, inclusion $(S^- \cup S^+) \setminus \mathrm{A} \subseteq \tilde{\mathrm{D}}_{\lambda<0}$, exclusion $\tilde{\mathrm{D}} \cap \mathrm{A} = \emptyset$, Hausdorff continuity vs. crisis non-extendability into $\mathrm{D}$, conjecture equivalence $\mathrm{D} \subseteq \tilde{\mathrm{D}}_{\lambda<0} \iff \tilde{\mathrm{D}} = \tilde{\mathrm{D}}_{\lambda<0} = (\mathbb{R} \times [0,\infty)) \setminus \mathrm{A}$, and joint intended-domain witnesses at $\alpha = 2, \sigma > 0$. |

## Theorem Correspondence

| Source Reference | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| Sec. 3, Eq. (1)–(4) | Skew-product map, monotonicity, boundedness into $I_{\beta,\sigma}$ | `skewMap`, `monotone_fiberMap`, `fiberMap_mem_fiberRange` |
| Sec. 3 ($\beta=\sigma=0$, $\sigma=0$) | Symmetric $\mathcal{A}^\pm, \mathcal{C}$, $a_0 \in (2.33, 2.34)$, hysteresis, global attractors | `symAttrPt_two_bounds`, `isLocalAttractor_symAttrPlusSet`, `isLocalAttractor_symAttrMinusSet`, `basinOfAttraction_symAttrPlusSet`, `frontier_basinOfAttraction_symAttrPlusSet`, `isEdgeStateOn_symEdgeSet`, `isLocalAttractor_unforcedAttrPlusSet_sigma_zero`, `not_isLocalAttractor_unforcedAttrPlusSet_neg_critParam`, `isGlobalAttractor_unforcedAttrMinusSet_sigma_zero`, `isGlobalAttractor_unforcedAttrPlusSet_sigma_zero` |
| Sec. 3.1 ($S^\pm$ bullets) | Existence/uniqueness/support/ergodicity/continuity/LE of $\mu^\pm_{\beta,\sigma}$ | `upperMeasure`, `lowerMeasure`, `ergodic_upperMeasure`, `support_upperMeasure_eq_upperAttr`, `continuousOn_upperMeasure`, `fiberLE_upperMeasure_neg`, `continuousOn_fiberLE_upperMeasure` |
| Sec. 3.1 ($\mathrm{A}$ bullets) | Graph $\mathcal{C}_{\beta,\sigma}$, $r_{\beta,\sigma}$, $\nu_{\beta,\sigma}$, $\lambda_{\beta,\sigma}(\nu_{\beta,\sigma}) > 0$, continuity | `repellerSet_def`, `support_repellerMeasure_eq_repellerSet`, `continuousOn_repellerGraph`, `ergodic_repellerMeasure`, `fiberLE_repellerMeasure_pos`, `continuousOn_repellerMeasure`, `continuous_repellerSetCompacts` |
| Sec. 3.1 ($\mathcal{A}^\pm \cap \mathcal{C}$) | Disjointness on $\mathrm{int}(\mathrm{A})$; singleton intersections on $L^\pm \setminus \{(\pm\beta^*, 0)\}$ | `repellerSet_inter_upperAttr_and_lowerAttr_eq_empty_of_mem_interior`, `repellerSet_inter_upperAttr_eq_singleton_of_segLMinus`, `repellerSet_inter_lowerAttr_eq_singleton_of_segLPlus` |
| Sec. 3.1 ($\mathrm{D}$, lines 365–389) | Unique measures on $S^\pm \setminus \mathrm{A}$, $\tilde{\mathrm{D}} \cap \mathrm{A} = \emptyset$, Hausdorff crisis discontinuity, conjecture equivalence | `eq_upperMeasure_of_invariant_of_mem_regionSPlus_sdiff`, `regionS_union_sdiff_regionA_subset_regionTildeDNeg`, `disjoint_regionTildeD_regionA`, `continuous_globalAttrCompactsOnS`, `not_hausdorff_continuous_extension_into_regionD`, `regionD_subset_regionTildeDNeg_iff`, `mem_regionTildeD_iff_tendstoInMeasure_intervalWidth` |
| Sec. 3.2 (`upoAngle`) | Ternary UPO coding $\theta(a)$ and exact period-$N$ characterization | `upoAngle`, `triplingMap_upoAngle`, `iterate_triplingMap_upoAngle_period`, `exists_upoCoding_of_isPeriodicPt` |
| Sec. 3.3.1 | Backward fiber convergence onto $\mathcal{C}_{\beta,\sigma}$ | `tendsto_fiberInvIter_repellerGraph` |
| Sec. 4, Eq. (8)–(9) | Non-autonomous parameter ramping monotonicity & bounding trajectories | `strictMono_nonautFiberIter`, `monotone_nonautFiberIter`, `nonautFiberIter_bounding` |
| Sec. A.1 (Lemma 1, `lemma:App_ergdec`) | Ergodic measure filter with $\theta$-marginal $\mathbb{P}$ | `exists_ergodic_invariant_of_invariant`, `exists_pair_ergodic_invariant_of_ne` |
| Sec. A.2–A.5 | Construction, continuity, invariance, ergodicity, weak & Hausdorff continuity of $\mu^\pm, \mathcal{A}^\pm$ | `upperGraph`, `continuousOn_upperGraph`, `upperGraph_thetaShift`, `ergodic_upperMeasure`, `continuous_upperAttrCompacts` |
| Sec. A.6–A.7 | Projection bounds $[a^\pm_{\beta-\sigma}, a^\pm_{\beta+\sigma}]$, $(\theta = 0,\pi)$ endpoints, $\lambda < 0$ | `upperAttr_subset_Icc_prod_univ`, `upperAttr_inter_unforcedAttrPlus_sub`, `upperAttr_inter_unforcedAttrPlus_add`, `fiberLE_upperMeasure_neg` |
| Sec. A.8 (Lemma 2 `lemma:App_attr`, Corollary 3 `cor:App_localattr`) | Sharp $n \ge 1$ attraction, bounded strips, $n = 0$ counterexample, local attractivity | `tendsto_dist_upperAttr_of_ge_critPt`, `isUniformlyAttracted_Icc_critPt_upperAttr`, `not_isUniformlyAttracted_Ici_critPt_upperAttr`, `isLocalAttractor_upperAttr` |
| Sec. A.9–A.12 | Lower branch $\mu^-$ and repeller branch $r_{\beta,\sigma}, \nu_{\beta,\sigma}, \mathcal{C}_{\beta,\sigma}$ | `lowerMeasure`, `repellerGraph`, `repellerMeasure`, `fiberLE_repellerMeasure_pos` |
| Sec. A.13 (Proposition 4, `prop:App_bb`) | Shared basin boundary $\partial\mathcal{B}(\mathcal{A}^+) = \partial\mathcal{B}(\mathcal{A}^-) = \mathcal{C}$ and edge state | `basinOfAttraction_upperAttr_eq_epigraph`, `basinOfAttraction_lowerAttr_eq_hypograph`, `frontier_basinOfAttraction_upperAttr_eq_repellerSet`, `frontier_basinOfAttraction_lowerAttr_eq_repellerSet`, `isEdgeStateOn_repellerSet`, `isEdgeStateOn_repellerSet_lowerAttr` |
| Sec. A.14 (Proposition 5, `prop:App_full`) | Full-measure basins on $\mathrm{C}^\pm$ and global attractors on $\mathrm{B}^\pm$ | `exists_fullMeasure_prod_subset_basinOfAttraction_upperAttr_of_regionCPlus`, `isGlobalAttractor_upperAttr_of_regionBPlus`, `isGlobalAttractor_lowerAttr_of_regionBMinus` |
| Sec. A.15 (Lemma 6 `lemma:App_contr`, Proposition 7 `prop:App_phys`) | Synchronization to $a^\pm$, measure basins, physicality of $\mu^\pm$ | `tendsto_fiberIter_sub_upperGraph`, `exists_fullMeasure_subset_measureBasin_upperMeasure`, `isPhysicalMeasure_upperMeasure`, `eq_upperMeasure_of_invariant_supported_Ici` |
| Sec. A.16 (Proposition 8 `prop:App_big_ga`, Proposition 9 `prop:App_endpoints`, Lemma 10 `lemma:App_globcontr`) | Trapping in $[a^-_{\beta-\sigma}, a^+_{\beta+\sigma}] \times \mathbb{S}^1$ and endpoint support in $\mathrm{D}$ | `tendsto_infDist_Icc_attrMinus_attrPlus_of_mem_regionD`, `exists_ergodic_invariant_of_mem_regionD`, `mem_support_endpoints_of_mem_regionD` |
| Sec. A.17 (Lemma 11 `lemma:App_convprob`, Proposition 12 `prop:App_tildeD`, Proposition 13 `prop:App_expconv`, Proposition 14 `prop:App_pi/2`) | Cesàro convergence, $\tilde{\mathrm{D}}$ equivalence, exponential decay on $\tilde{\mathrm{D}}_{\lambda<0}$, $\theta = \pi/2$ obstruction | `ae_liminf_cesaro_eq_zero_of_tendstoInMeasure`, `mem_regionTildeD_tfae`, `ae_exponential_decay_fiberWidth_of_regionTildeDNeg`, `not_tendstoUniformlyOn_fiberWidth_zero_of_fullMeasure`, `exists_regionD_no_ae_deterministic_bound_fiberWidth` |
| Sec. A.18–A.19 (Corollaries 15–16 `cor:App_attrinv`, `cor:App_Dbasin`; Proposition 17 `prop:App_physD`) | Continuous dependence and basins/physicality on $\tilde{\mathrm{D}}$ / $\tilde{\mathrm{D}}_{\lambda<0}$ | `continuousOn_globalGraph`, `continuousOn_globalMeasure`, `exists_fullMeasure_thetaSingletonSet_tendsto_globalGraph`, `exists_fullMeasure_basinOfAttraction_globalAttr`, `exists_fullMeasure_measureBasin_globalMeasure`, `isPhysicalMeasure_globalMeasure` |
