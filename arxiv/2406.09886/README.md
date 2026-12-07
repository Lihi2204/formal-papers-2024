# Formalization of `arXiv:2406.09886`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Occupation times and areas derived from random sampling"* by Frank Aurzada, Leif Döring, and Helmut H. Pitters (`arXiv:2406.09886`, `DOI: 10.1214/25-aihp1561`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2406_09886` and exported by [Papers/arxiv-2406.09886.lean](Papers/arxiv_2406_09886/).

## Source & Attribution

- **Title**: *Occupation times and areas derived from random sampling*
- **Author(s)**: Frank Aurzada, Leif Döring, Helmut H. Pitters
- **Copyright**: Copyright © 2024 Frank Aurzada, Leif Döring, Helmut H. Pitters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.09886 (`arXiv:2406.09886v1`); DOI: https://doi.org/10.1214/25-aihp1561; Annales de l'Institut Henri Poincaré, Probabilités et Statistiques
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All 15 numbered propositions, lemmas, theorems, and corollaries and both unnumbered remarks in `occupation_time.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Five intermediate statements in Sections 2.1 and 2.2.2 require minor local repairs as written (full cyclic exchangeability or deterministic polar anchor on higher-dimensional spheres, $k = m$ atomlessness of a bridge endpoint, 1-cycle indexing versus cyclic shifts in Baxter's lemma, and open-versus-closed half-spaces in Baxter's corollary); each discrepancy is documented with explicit counterexample theorems and sharp repairs in [Formalization Notes](#formalization-notes), and every downstream main theorem is proved in full using the repaired intermediate results.

## Module & Source Correspondence

| Module | Source reference (`occupation_time.tex`) | Key Lean declarations (`Papers.arxiv_2406_09886.*`) |
| :--- | :--- | :--- |
| [Sampling.lean](Papers/arxiv_2406_09886/Sampling.lean) | §1, Proposition 1 (`prop:sampling`, L252–266) | `occupationTime`, `sampling_indicator_moment`, `sampling_indicator_moment_prod`, `sampling_indicator_moment_of_continuous`, `eq_betaMeasure_of_moments`, `eq_uniformMeasure_zero_one_of_moments`, `eq_arcsineMeasure_of_moments` |
| [ArcsineLaw.lean](Papers/arxiv_2406_09886/ArcsineLaw.lean) | §1.1, Theorem 1 (`thm:levysfirstarcsinelaw`, L280–318) | `brownianMod`, `hasLaw_mul_orderStatistic_eq_partialSums_exp`, `laplaceStepLaw`, `hasLaw_laplaceWalk_increments`, `persistence_prob_of_symm_noAtoms`, `persistence_prob_eq_centralBinom`, `levy_second_arcsine_law`, `levy_second_arcsine_law_gluedWienerProcess` |
| [ConeOccupation.lean](Papers/arxiv_2406_09886/ConeOccupation.lean) | §1, Remark following Prop. 1 (L272–274) | `euclideanBrownian`, `indepBrownianMod`, `multivarLaplaceStepLaw`, `hasLaw_multivarLaplaceWalk_increments`, `cone_occupation_moment_eq_persistence`, `cone_occupation_moment_eq_infinitePi_persistence`, `convexCone_occupation_moment_eq_persistence`, `posOrthantCone`, `posQuadrant_occupation_moment_one_piGluedWienerProcess`, `nonCone_unitBall_occupation_moment_fails` |
| [SphericalCoordinates.lean](Papers/arxiv_2406_09886/SphericalCoordinates.lean) | §2.1, spherical coordinates & order (`eq:def_spherical_coordinates`, L486–547) | `sphericalTailNorm`, `sphericalPhi`, `sphericalTheta`, `aemeasurable_sphereDist_pair`, `sphereLexLinearOrder`, `sphereOrderStatistic`, `sphereOrderStatisticWithEndpoints`, `planarRotationLastTwo`, `sphereDist_planarRotationLastTwo` |
| [SphericalUniform.lean](Papers/arxiv_2406_09886/SphericalUniform.lean) | §2.1, Lemma 1 (`lem:uniform_sample_on_sphere`, L526–537) & `d = 2` Prop. (`prop:cyclically_exchangeable_distances`, L541–564) | `theta2D`, `map_sphericalPhi_prod_sphericalTheta_uniformSphere`, `hasLaw_sphericalTheta_uniformSphere`, `indepFun_sphericalPhi_sphericalTheta_uniformSphere`, `circle_orderStatistic_distances_exchangeable` |
| [SphericalCyclicOrder.lean](Papers/arxiv_2406_09886/SphericalCyclicOrder.lean) | §2.1, repaired `prop:cyclically_exchangeable_distances` (`d ≥ 2`) | `relAngleModTwoPi`, `sphereCyclicOrder`, `sphere_cyclicOrder_shiftInvariant`, `sphere_cyclic_inner_shiftInvariant`, `sphere_cyclic_distances_shiftInvariant` |
| [SphericalDetOriginCounterexample.lean](Papers/arxiv_2406_09886/SphericalDetOriginCounterexample.lean) | §2.1, `prop:cyclically_exchangeable_distances` erratum (deterministic `O` on $\mathbb{S}^2$) | `sphere3NorthPole`, `counterexample_d3_m3_detOrigin_first_mean_eq_zero`, `counterexample_d3_m3_detOrigin_second_mean_pos`, `counterexample_d3_m3_detOrigin_not_shiftInvariant` |
| [SphericalCyclicCounterexample.lean](Papers/arxiv_2406_09886/SphericalCyclicCounterexample.lean) | §2.1, `prop:cyclically_exchangeable_distances` erratum (`Cyc(4)` on $\mathbb{S}^2$) | `counterexample_d3_m3_cyclic_not_oneCycle_invariant` |
| [RandomWalkBridge.lean](Papers/arxiv_2406_09886/RandomWalkBridge.lean) | §2.1, Proposition 4 (`prop:uniform_law_random_bridges`, L610–660) | `IsCyclicPerm`, `IsCyclicallyExchangeable`, `walkBridgeSum`, `IsRandomWalkBridge`, `not_nullSingletonClass_walkBridgeSum_self`, `uniform_law_random_bridges_of_shiftInvariant`, `uniform_law_random_bridges`, `isRandomWalkBridge_uniform_neg_one_one`, `uniform_law_random_bridges_witness_two` |
| [SphericalFBMKernel.lean](Papers/arxiv_2406_09886/SphericalFBMKernel.lean) | §1.2 (`eq:sfbm_increment`, L320–340) & §2.1 (L569–581) | `sphericalFBMKernel`, `uniformSphereMeasure_symmDiff_hemispheres`, `isCovarianceKernel_sphericalFBMKernel_half`, `isCovarianceKernel_sphericalFBMKernel`, `exists_jointlyMeasurable_sphericalFBM`, `circleOrigin`, `circleWienerProcess` |
| [SphericalFBM.lean](Papers/arxiv_2406_09886/SphericalFBM.lean) | §1.2, Theorem 2 (`thm:sfbm_sojourn_time`, L332–340) & §2.1, Prop. (`prop:sfbm_increments`, L512–518, L566–601, L665–669) | `IsSphericalFBM`, `sfbm_persistence_eq_reanchor`, `sfbm_cyclicOrder_increments_shiftInvariant`, `sfbm_circle_detOrigin_increments_shiftInvariant`, `sfbm_persistence_prob`, `sfbm_sojourn_time_uniform`, `sfbm_sojourn_time_toSphere_uniform`, `isSphericalFBM_circleWienerProcess`, `circleWienerProcess_sojourn_time_uniform`, `exists_isSphericalFBM` |
| [SphericalFBMCounterexample.lean](Papers/arxiv_2406_09886/SphericalFBMCounterexample.lean) | §2.1, `prop:sfbm_increments` errata (`d = 2` `Cyc(4)` and `d = 3` deterministic `O`) | `counterexample_sfbm_d2_m3_not_cyclicallyExchangeable`, `counterexample_circleWiener_m3_not_cyclicallyExchangeable`, `counterexample_sfbm_d3_m3_detOrigin_not_shiftInvariant` |
| [SpitzerBell.lean](Papers/arxiv_2406_09886/SpitzerBell.lean) | §2.2.1, Corollaries (`eq:Spitzer`, `cor:survival_probabilities`, L673–731) & Bell identities | `goodPermCountNonneg`, `goodPermCountPos`, `spitzer_survival_partition_nonneg`, `spitzer_survival_partition_pos`, `partialBellPoly`, `completeBellPoly`, `bell_generating_function`, `spitzer_generating_function_nonneg`, `spitzer_generating_function_pos`, `exists_iid_rademacher_spitzer_witness` |
| [LevyOccupation.lean](Papers/arxiv_2406_09886/LevyOccupation.lean) | §1.3 & §2.2.1, Volterra convolution algebra | `MeasureTheory.halfLineConv`, `laplace_halfLineConv`, `laplace_halfLineConv_one_left`, `halfLineConv_assoc`, `volConvList`, `volConvList_perm`, `laplace_volConvList`, `finpartitionVolConv`, `laplace_finpartitionVolConv` |
| [PoissonSampling.lean](Papers/arxiv_2406_09886/PoissonSampling.lean) | §2.2.1, Poisson sampling Laplace formula (`eqn:F`, L732–765) | `poisson_sampling_laplace_eq` |
| [LevyOccupationMoments.lean](Papers/arxiv_2406_09886/LevyOccupationMoments.lean) | §1.3, Theorem 3 (`thm:occupation_time`, `eq:occupation_time`, `eq:occupation_time_moments`, L349–362, L760–779) | `levy_occupationTime_moment_pos`, `levy_occupationTime_moment_nonneg`, `levy_occupationTime_first_moment_pos`, `levy_occupationTime_first_moment_nonneg`, `levy_occupationTime_second_moment_pos`, `levy_occupationTime_second_moment_nonneg`, `unitPoissonProcess_occupationTime_first_moment` |
| [MonomialConvolution.lean](Papers/arxiv_2406_09886/MonomialConvolution.lean) | §2.2.1, Lemma 2 (`lem:monomials_convolution`, L783–839) & Stirling partition sum | `monomials_halfLineConv_rpow`, `monomials_volConvList`, `monomials_finpartitionVolConv`, `sum_finpartition_pow_card_mul_factorial`, `sum_finpartition_pow_card_mul_factorial_eq_stirlingFirst` |
| [GetoorSharpe.lean](Papers/arxiv_2406_09886/GetoorSharpe.lean) | §1.3, Corollary 1 (`cor:GS`, L367–378) & §2.2.1 (L821–842) | `getoor_sharpe_pos`, `brownian_getoor_sharpe_witness`, `unitPoissonProcess_not_getoor_sharpe` |
| [BaxterLemma.lean](Papers/arxiv_2406_09886/BaxterLemma.lean) | §2.2.2, Lemma 3 (`lem:baxters_lemma`, L855–861) & Lemma 4 (`lem:baxter_corollary`, L866–869) | `crossProd2D`, `leftHalfSpace`, `leftHalfSpaceOpen`, `IsSkewVecs`, `cyclicShiftPartialSum`, `baxter_lemma_cyclicShift`, `baxter_lemma_cyclicShift_closed`, `baxter_lemma_oneCycle_counterexample`, `bridgeFn`, `baxter_corollary_open`, `baxter_corollary_closed`, `baxter_corollary_closed_of_end`, `baxter_corollary_closed_counterexample` |
| [LevyBridge.lean](Papers/arxiv_2406_09886/LevyBridge.lean) | §1.3, Theorem 4 (`thm:occupation_time_levy_bridge`, L433–435), §2.2.2 (L877–920), & Remark (L918–920) | `levyBridge`, `levyBridgeIncrementVec`, `map_perm_levyBridgeIncrementVec`, `ae_isSkewVecs_levyBridgeIncrementVec_prod`, `persistence_prob_bridge_of_gapIncrements`, `occupation_time_bridge_of_exchangeable_gapIncrements`, `occupation_time_levy_bridge`, `occupation_time_levy_bridge_of_isAtomless`, `occupation_time_brownian_bridge_gluedWienerProcess`, `zero_levyProcess_bridge_not_uniform` |

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2406_09886'`
- `lake exe axioms --module 'Papers.arxiv_2406_09886'`

## Formalization Notes

This document records discrepancies encountered while formalizing Frank Aurzada, Leif Döring, and Helmut H. Pitters, *"Occupation times and areas derived from random sampling"* (`arXiv:2406.09886`, `DOI: 10.1214/25-aihp1561`, source file `occupation_time.tex`), together with the formal counterexamples and repaired statements proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Consecutive geodesic distances on $\mathbb{S}^{d-1}$ (`prop:cyclically_exchangeable_distances`, `occupation_time.tex:541–547`)

- **Statement in source**: Proposition `prop:cyclically_exchangeable_distances` states that for $m \in \mathbb{N}$ and i.i.d. uniform points $U_1, \ldots, U_m$ on $\mathbb{S}^{d-1}$ ordered lexicographically with deterministic endpoints $U_{m:0} = U_{m:m+1} = O \in \mathbb{S}^{d-1}$ ($\theta(O) = 0$), the consecutive geodesic distances $(d(U_{m:k}, U_{m:k-1}))_{k=1}^{m+1}$ are **exchangeable** (and in particular cyclically exchangeable).
- **Discrepancies for $d \ge 3$**:
  1. **Deterministic origin $O$**: On $\mathbb{S}^2$ ($d = 3$) with $O = e_0 = (1, 0, 0)$ (where $\theta(O) = 0$ while $\varphi_1(O) = 0$), the north-pole anchor $O$ breaks even cyclic-shift invariance for $m = 3$: $\mathbb{E}[\cos d(U_{3:1}, O)] = 0 < \mathbb{E}[\cos d(U_{3:2}, U_{3:1})]$. Formalized in `Papers.arxiv_2406_09886.counterexample_d3_m3_detOrigin_not_shiftInvariant` ([SphericalDetOriginCounterexample.lean](Papers/arxiv_2406_09886/SphericalDetOriginCounterexample.lean)).
  2. **Full exchangeability / $\mathrm{Cyc}(4)$**: Even when replacing $O$ by an independent uniform random point $U_0 \sim \mathrm{Unif}(\mathbb{S}^2)$ and ordering $(U_1, U_2, U_3)$ by relative azimuthal angle $(\theta(U_j) - \theta(U_0)) \bmod 2\pi$, adjacent consecutive distances on $\mathbb{S}^2$ are not interchangeable with non-adjacent pairs:
     $$\mathbb{E}[\cos^2 d(V_1, V_0)\cos^2 d(V_2, V_1)] - \mathbb{E}[\cos^2 d(V_1, V_0)\cos^2 d(V_3, V_2)] = -\frac{4}{405}\cdot\frac{3}{16\pi^2} \neq 0,$$
     violating invariance under the 4-cycle $\sigma = (0\ 1\ 3\ 2) \in \mathrm{Cyc}(4)$. Formalized in `Papers.arxiv_2406_09886.counterexample_d3_m3_cyclic_not_oneCycle_invariant` ([SphericalCyclicCounterexample.lean](Papers/arxiv_2406_09886/SphericalCyclicCounterexample.lean)).
- **Formalized repairs**:
  - For $d = 2$ ($\mathbb{S}^1$), full exchangeability holds verbatim even with deterministic $O$: `Papers.arxiv_2406_09886.circle_orderStatistic_distances_exchangeable` ([SphericalUniform.lean](Papers/arxiv_2406_09886/SphericalUniform.lean)).
  - For all $d \ge 2$, under an independent uniform basepoint $U_0$ and relative-angle cyclic ordering `sphereCyclicOrder`, the ordered points, Gram matrix $(\langle V_i, V_j\rangle)$, and consecutive distances $(d(V_{k+1}, V_k))_{k : \mathrm{Fin}(m+1)}$ are invariant under all cyclic shifts $k \mapsto k + r$: `Papers.arxiv_2406_09886.sphere_cyclicOrder_shiftInvariant`, `Papers.arxiv_2406_09886.sphere_cyclic_inner_shiftInvariant`, and `Papers.arxiv_2406_09886.sphere_cyclic_distances_shiftInvariant` ([SphericalCyclicOrder.lean](Papers/arxiv_2406_09886/SphericalCyclicOrder.lean)).

---

### 2. Increments of spherical fractional Brownian motion (`prop:sfbm_increments`, `occupation_time.tex:512–518`)

- **Statement in source**: Proposition `prop:sfbm_increments` claims that for spherical fBM $(X_t)_{t \in \mathbb{S}^{d-1}}$ ($0 < H \le 1/2$) anchored at a fixed deterministic $O \in \mathbb{S}^{d-1}$ with $\theta(O) = 0$, the ordered increments $(X_{U_{m:k}} - X_{U_{m:k-1}})_{k=1}^{m+1}$ ($U_{m:0} = U_{m:m+1} = O$) are cyclically exchangeable (invariant in law under every full-support 1-cycle $\pi \in \mathrm{Cyc}(m+1)$).
- **Discrepancies**:
  1. **Failure of $\mathrm{Cyc}(4)$ invariance for $d = 2, m = 3, H = 1/2$**: Even on $\mathbb{S}^1$ with deterministic $O$, adjacent increments satisfy $\mathbb{E}[\xi_0 \xi_1] = -\pi/8$ whereas non-adjacent increments satisfy $\mathbb{E}[\xi_1 \xi_3] = -3\pi/16$, refuting invariance under $\sigma = (0\ 1\ 3\ 2) \in \mathrm{Cyc}(4)$. Formalized for every genuine `IsSphericalFBM 2 (1/2) O X P` (`θ(O) = 0`) in `Papers.arxiv_2406_09886.counterexample_sfbm_d2_m3_not_cyclicallyExchangeable` and concretely on `circleWienerProcess` in `Papers.arxiv_2406_09886.counterexample_circleWiener_m3_not_cyclicallyExchangeable` ([SphericalFBMCounterexample.lean](Papers/arxiv_2406_09886/SphericalFBMCounterexample.lean)).
  2. **Failure of cyclic-shift invariance for $d = 3, m = 3, H = 1/2$ with deterministic pole**: When $O = e_0 \in \mathbb{S}^2$ (`sphere3NorthPole`), $\mathbb{E}[\xi_0^2] = \pi/2 > \mathbb{E}[\xi_1^2]$ for every genuine `IsSphericalFBM 3 (1/2) sphere3NorthPole X P` (non-vacuous by `exists_isSphericalFBM`). Formalized in `Papers.arxiv_2406_09886.counterexample_sfbm_d3_m3_detOrigin_not_shiftInvariant` ([SphericalFBMCounterexample.lean](Papers/arxiv_2406_09886/SphericalFBMCounterexample.lean)).
- **Formalized repair and downstream preservation**:
  - Using a uniform random anchor $U_0$ and relative-angle cyclic ordering `sphereCyclicOrder`, the ordered increments $(X_{V_{k+1}} - X_{V_k})_{k : \mathrm{Fin}(m+1)}$ are invariant under all cyclic shifts $k \mapsto k + r$ for every $d \ge 2$ and $0 < H \le 1/2$ (`Papers.arxiv_2406_09886.sfbm_cyclicOrder_increments_shiftInvariant`, `Papers.arxiv_2406_09886.sfbm_cyclicOrder_increments_shiftInvariant_of_continuous` in [SphericalFBM.lean](Papers/arxiv_2406_09886/SphericalFBM.lean)); for $d = 2$ cyclic-shift invariance also holds with deterministic $O$ (`sfbm_circle_detOrigin_increments_shiftInvariant`).
  - Cyclic-shift invariance together with $O(d)$-rotation re-anchoring (`sfbm_persistence_eq_reanchor`) yields Theorem 2 (`thm:sfbm_sojourn_time`) unconditionally for all $d \ge 2$ and $0 < H \le 1/2$ (`Papers.arxiv_2406_09886.sfbm_sojourn_time_uniform`, `Papers.arxiv_2406_09886.sfbm_sojourn_time_toSphere_uniform`).

---

### 3. Atomlessness index range for random walk bridges (`prop:uniform_law_random_bridges`, `occupation_time.tex:626`)

- **Statement in source**: Line 626 requires that "$S_k$ has no atoms for any $1 \le k \le m$" for a random walk bridge $(S_k)_{k=0}^m$ satisfying $S_m = 0$ a.s. (whereas the standing assumption (iii) at line 621 correctly states $1 \le k \le m - 1$).
- **Discrepancy**: Because $S_m = \sum_{i=1}^m \xi_i = 0$ a.s., the law of $S_m$ is the point mass $\delta_0$ whenever $P$ is a probability measure, so $S_m$ cannot be atomless. Formalized in `Papers.arxiv_2406_09886.not_nullSingletonClass_walkBridgeSum_self` ([RandomWalkBridge.lean](Papers/arxiv_2406_09886/RandomWalkBridge.lean)).
- **Formalized repair**: Restoring $1 \le k \le m - 1$ (matching line 621) and requiring cyclic-shift invariance yields $\mathbb{P}(S_1 > 0, \ldots, S_{m-1} > 0) = 1/m$ for all $m \ge 1$: `Papers.arxiv_2406_09886.uniform_law_random_bridges` and `Papers.arxiv_2406_09886.uniform_law_random_bridges_of_shiftInvariant` ([RandomWalkBridge.lean](Papers/arxiv_2406_09886/RandomWalkBridge.lean)).

---

### 4. Full-support 1-cycles vs. cyclic shifts in Baxter's lemma (`lem:baxters_lemma`, `occupation_time.tex:855–861`)

- **Statement in source**: Lemma `lem:baxters_lemma` states that for $n \in \mathbb{N}$ and skew vectors $z_1, \ldots, z_n \in \mathbb{R}^2$, $\#\{\pi \in \mathrm{Cyc}(n) : \{s_k[\pi]\}_{k=1}^n \subseteq H(s_n)\} = 1$, where $\mathrm{Cyc}(n)$ was defined at line 510 as the set of permutations decomposing into a single cycle of full support.
- **Discrepancy**: The combinatorial argument counts the $n$ cyclic shifts $i \mapsto (i + r) \bmod n$ ($0 \le r < n$), which includes the identity permutation ($r = 0$). For $n \ge 2$, the identity is not in $\mathrm{Cyc}(n)$. When $n = 3$ and the unshifted partial sums already satisfy $\{s_k[\mathrm{id}_3]\}_{k=1}^3 \subseteq H(s_3)$, the identity is the unique valid cyclic shift, so zero permutations in $\mathrm{Cyc}(3)$ satisfy the condition. Formalized in `Papers.arxiv_2406_09886.baxter_lemma_oneCycle_counterexample` ([BaxterLemma.lean](Papers/arxiv_2406_09886/BaxterLemma.lean)).
- **Formalized repair**: For all $n \ge 1$ and skew $z : \mathrm{Fin}\ n \to \mathbb{R}^2$, there exists a unique cyclic shift $r : \mathrm{Fin}\ n$ whose shifted partial sums lie in $H(s_n)$ (and strictly in $H^\circ(s_n)$ for $1 \le k < n$): `Papers.arxiv_2406_09886.baxter_lemma_cyclicShift` and `Papers.arxiv_2406_09886.baxter_lemma_cyclicShift_closed` ([BaxterLemma.lean](Papers/arxiv_2406_09886/BaxterLemma.lean)).

---

### 5. Open vs. closed half-space in Baxter's bridge corollary (`lem:baxter_corollary`, `occupation_time.tex:866–869`)

- **Statement in source**: Lemma `lem:baxter_corollary` asserts that $\mathring{f}(t_k) > 0$ for $1 \le k \le n$ if and only if $(t_k, f(t_k)) \in H((1, f(1)))$ for $1 \le k \le n + 1$, where $H(z)$ is defined at line 854 as the **closed** left half-space including the boundary line through $0$ and $z$.
- **Discrepancy**: Points on the line through $(1, f(1))$ satisfy $\mathring{f}(t_k) = 0 \not> 0$ while still lying in the closed half-space $H((1, f(1)))$ (in particular, the endpoint $(1, f(1))$ at $k = n + 1$ always lies in $H((1, f(1)))$ even though $\mathring{f}(1) = 0$). Taking $f \equiv 0$, $n = 1$, and $t = (0, 1/2, 1)$ gives $(t_k, f(t_k)) \in H((1, f(1)))$ for $k \in \{1, 2\}$ while $\mathring{f}(t_1) = 0$. Formalized in `Papers.arxiv_2406_09886.baxter_corollary_closed_counterexample` and `Papers.arxiv_2406_09886.not_endpoint_mem_leftHalfSpaceOpen` ([BaxterLemma.lean](Papers/arxiv_2406_09886/BaxterLemma.lean)).
- **Formalized repair**: Both exact equivalences are proved: the open half-space equivalence `Papers.arxiv_2406_09886.baxter_corollary_open` ($\mathring{f}(t_k) > 0$ for $1 \le k \le n \iff (t_k, f(t_k)) \in H^\circ((1, f(1)))$ for $1 \le k \le n$) and the closed half-space equivalence `Papers.arxiv_2406_09886.baxter_corollary_closed` / `Papers.arxiv_2406_09886.baxter_corollary_closed_of_end` ($\mathring{f}(t_k) \ge 0$ for $1 \le k \le n \iff (t_k, f(t_k)) \in H((1, f(1)))$ for $1 \le k \le n + 1$ when $t_{n+1} = 1$) in [BaxterLemma.lean](Papers/arxiv_2406_09886/BaxterLemma.lean), yielding Theorem 4 (`thm:occupation_time_levy_bridge`) unconditionally in [LevyBridge.lean](Papers/arxiv_2406_09886/LevyBridge.lean).
