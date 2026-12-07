# Characterization of Weakly Porous Sets via Dyadic Coverings (`arXiv:2407.03675v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This formalization covers all definitions, propositions, lemmas, theorems, remarks, and corollaries of `arXiv:2407.03675v2`. Here we record four mathematical statement discrepancies identified while formalizing Andrei V. Vasin's preprint *"On characterization of weakly porous sets via dyadic coverings"* (`main.tex`, `arXiv:2407.03675v2`), together with explicit Lean 4 counterexamples on genuine subsets of $\mathbb{R}^1$ and $\mathbb{R}^5$ and the sharp amended statements proved in the formalization.

*(Standing nonemptiness $E \neq \emptyset$ from Definitions 1 and 2 of `main.tex` and standard totalized-arithmetic guards in Lean—such as restricting real-valued `sInf` away from $\overline{E}$ or working with `essInf` when $\mathrm{dist}(x, E) = 0$ on a null set—are treated quietly in the formalization rather than listed as paper discrepancies.)*

---

### 1. Omitted $R \cap E \neq \emptyset$ hypothesis in Proposition 2, Theorem 6(i), and Theorem 7(i)

- **Source location (`arXiv:2407.03675v2`)**: `main.tex`, Proposition 2 (eqs. (5) and (6), lines 185–196), Theorem 6(i) (lines 263–271), and Theorem 7(i) (lines 295–302).
- **Note**: In Definition 1 (`main.tex`, lines 156–158), the maximal free dyadic family is
  $$\mathcal{F}(R, E) = \{Q' \in \mathcal{D}(R) : Q' \neq R,\ Q' \cap E = \emptyset,\ \pi Q' \cap E \neq \emptyset\}.$$
  When a cube $R \subset \mathbb{R}^d$ is disjoint from $E$ ($R \cap E = \emptyset$), every dyadic subcube satisfies $\pi Q' \cap E = \emptyset$, so $\mathcal{F}(R, E) = \emptyset$ and the largest free dyadic subcube is $M(R) = R$. Consequently, the partition $\sum_{Q' \in \mathcal{F}(R, E)} |Q'| = |R|$ used in the proof of Proposition 2 (`main.tex`, line 397) and the parent-distance bound $\mathrm{dist}(x, E) \le 2\sqrt{d}\,\ell(Q')$ (`main.tex`, lines 391–392) do not apply when $R \cap E = \emptyset$. For any fixed nonempty porous set such as $E = \{0\} \subset \mathbb{R}^1$, translating $R$ sufficiently far from $0$ makes $\mathrm{dist}(x, E)$ arbitrarily large while keeping $\sum_{Q' \in \mathcal{F}(R, E)} |Q'|\log_2(1/\ell(Q')) = 0$:
  - In eq. (5), $\left|0 - \int_R \log_2(1/\mathrm{dist}(x, E))\,dx\right| \to \infty$ for unit cubes $[2^N, 2^N + 1)$.
  - In eq. (6), $\log_2(1/\ell(M(R))) = \log_2(1/\ell(R))$ stays fixed (or $-N$) while $\mathrm{essinf}_R \log_2(1/\mathrm{dist}(x, E))$ and $\inf_R \log_2(1/\mathrm{dist}(x, E))$ tend to $-\infty$.
  - In the forward directions of Theorem 6(i) and Theorem 7(i), for $R = [2^{2N}, 2^{2N} + 2^N)$, we have $M(R) = R$, $\ell(R) = \ell(M(R)) = 2^N$, and $\mathcal{F}(R, E) = \emptyset$, so the left-hand side is $0$ whereas $(\log_2(1/\ell(R)) + C)|R| = (-N + C)2^N < 0$ once $N > C$.
- **Lean counterexamples**: [`ErrataCounterexamples.lean`](Papers/arxiv_2407_03675/ErrataCounterexamples.lean) (`entropy_sum_dist_counterexample_singletonZero`, `largestFree_sInf_counterexample_singletonZero`, `largestFree_essInf_counterexample_singletonZero`, `farBigCube_simultaneous_counterexample`, and `dyadic_entropy_forward_counterexample_singletonZero` on `singletonZero = {0} : Set (EuclideanSpace ℝ (Fin 1))`).
- **Amended formal statements**: Explicit assumption `((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty` in Proposition 2 (`entropy_sum_dist_ennreal_le`, `dist_entropy_sum_ennreal_le`, `entropy_sum_dist_abs_lt`, `largestFree_logb_sub_essInf_abs_lt`, `largestFree_logb_sub_sInf_abs_lt`, `largestFree_logb_sub_logb_inv_sSup_abs_lt` in [`SummationAndEntropy.lean`](Papers/arxiv_2407_03675/SummationAndEntropy.lean)), `WeakPorosityCondI` ([`MainTheorems.lean`](Papers/arxiv_2407_03675/MainTheorems.lean)), and `PorousCondI` ([`PorosityCarleson.lean`](Papers/arxiv_2407_03675/PorosityCarleson.lean)). (Proposition 1 and conditions (ii)–(iii) of Theorems 6 and 7 require no $R \cap E \neq \emptyset$ hypothesis because both sides vanish when $R \cap E = \emptyset$.)

---

### 2. Omitted finite-entropy hypothesis in eq. (5) of Proposition 2

- **Source location (`arXiv:2407.03675v2`)**: `main.tex`, eq. (5) of Proposition 2 (lines 185–190).
- **Note**: Although the paragraph preceding Proposition 2 (`main.tex`, lines 182–184) mentions sets of finite entropy and claims that boundedness follows from Proposition 2 for general null-closure sets, eq. (5) of Proposition 2 omits a finite-entropy / local-integrability assumption. Even when $E \subset \mathbb{R}^1$ is closed, countable (hence $|\overline{E}| = 0$), and satisfies $R \cap E \neq \emptyset$, both the discrete entropy sum $\sum_{Q' \in \mathcal{F}(R, E)} |Q'|\log_2(1/\ell(Q'))$ and the integral $\int_R \log_2(1/\mathrm{dist}(x, E))\,dx$ can diverge to $+\infty$, leaving the real-valued difference in eq. (5) undefined unless extended arithmetic or finite entropy is assumed.
- **Lean counterexample**: [`ErrataCounterexamples.lean`](Papers/arxiv_2407_03675/ErrataCounterexamples.lean) constructs the closed countable null set `infiniteEntropySet` $= \{0\} \cup \{1/\log(n+4) : n \in \mathbb{N}\}$ inside `Cube.unit 1` (`[0, 1)`) and proves `infiniteEntropy_real_collapse`: the integrand fails `IntegrableOn` (`not_integrableOn_logb_infDist_infiniteEntropySet`), the series fails `Summable` (`not_summable_maximalFree_infiniteEntropySet`), and both extended `ℝ≥0∞` quantities equal `⊤` (`lintegral_ofReal_logb_infDist_infiniteEntropySet`, `tsum_ennreal_maximalFree_infiniteEntropySet`).
- **Amended formal statements**: In [`SummationAndEntropy.lean`](Papers/arxiv_2407_03675/SummationAndEntropy.lean), the two-sided comparison is proved unconditionally in `ℝ≥0∞` (`entropy_sum_dist_ennreal_le`, `dist_entropy_sum_ennreal_le`), yielding the equivalence `summable_maximalFree_entropy_iff_integrableOn` (`Summable ↔ IntegrableOn`) and the real-valued inequality `entropy_sum_dist_abs_lt` under an explicit `IntegrableOn` hypothesis.

---

### 3. Omitted $|\overline{E}| = 0$ assumption in the (i) converses of Theorem 6 and Theorem 7

- **Source location (`arXiv:2407.03675v2`)**: `main.tex`, Theorem 6 (lines 263–271) and Theorem 7 (lines 295–302).
- **Note**: In both Theorem 6 and Theorem 7, conditions (ii) and (iii) already force $|\overline{E}| = 0$ (since summability of $\sum_{Q \in \mathcal{D}(R, E)} |Q| < \infty$ implies $|\overline{E} \cap R| = 0$ on every cube $R$; `volume_closure_eq_zero_of_forall_summable_dyadicHit` in [`MainTheorems.lean`](Papers/arxiv_2407_03675/MainTheorems.lean)). By contrast, condition (i) only sums over $E$-free cubes $Q' \in \mathcal{F}(R, E)$, so Proposition 1 (`p_id`)—which assumes $|\overline{E}| = 0$—cannot be invoked in the converse `(i) ⇒ weak porosity / porosity` without first knowing $|\overline{E}| = 0$. For a closed nowhere-dense fat Cantor set $E \subset \mathbb{R}^1$ with $|E| = 1/2 > 0$, the Dyn'kin and weak-porosity dyadic inequalities in (i) hold for every cube $R$ meeting $E$ (with $C = 497$), even though $E$ is neither weakly porous (by Property W3) nor uniformly porous.
- **Lean counterexample**: [`ErrataCounterexamplesSVC.lean`](Papers/arxiv_2407_03675/ErrataCounterexamplesSVC.lean) constructs the closed nowhere-dense Smith–Volterra–Cantor fat Cantor set `svcSet` $\subset [0, 1] \subset \mathbb{R}^1$ (`isClosed_svcSet`, `isNowhereDense_svcSet`, `volume_svcSet_eq : volume svcSet = ENNReal.ofReal (1 / 2)`), proves `not_isUniformlyPorous_svcSet` and `not_weaklyPorous_dyadic_svcSet` (giving `not_isWeaklyPorous_svcSet` in [`WeakPorosity.lean`](Papers/arxiv_2407_03675/WeakPorosity.lean)), and proves that `svcSet` satisfies both `dynkin_ineq_svcSet` and `weakPorosity_dyadic_ineq_svcSet` (with `summable_maximalFree_svcSet`) on every cube $R$ meeting `svcSet`.
- **Amended formal statements**: Explicit `volume (closure E) = 0` hypothesis in `WeakPorosityCondI` ([`MainTheorems.lean`](Papers/arxiv_2407_03675/MainTheorems.lean)) and `PorousCondI` ([`PorosityCarleson.lean`](Papers/arxiv_2407_03675/PorosityCarleson.lean)).

---

### 4. Omitted $\mathrm{dist}(x, E) \le 1$ and finite-entropy hypotheses in Remark 1 (and natural vs. binary $\log$)

- **Source location (`arXiv:2407.03675v2`)**: `main.tex`, Remark 1 (lines 174–178) and Remark 2 (lines 179–181).
- **Note**: Remark 1 asserts that for any cube $R$ with $\ell(R) < 1$ and any closed set $E$ with $|E| = 0$,
  $$\int_0^1 \frac{\mu(\lambda)}{\lambda}\,d\lambda = \int_R \log \frac{1}{\mathrm{dist}(x, E)}\,dx,$$
  where $\mu(\lambda) = |\{x \in R : \mathrm{dist}(x, E) < \lambda\}|$. Because $\int_{\mathrm{dist}(x, E)}^1 \frac{d\lambda}{\lambda} = \ln^+ \frac{1}{\mathrm{dist}(x, E)}$, the identity omits three hypotheses (and uses natural logarithm $\ln$, whereas Remark 2 immediately afterwards adopts $\log = \log_2$ throughout the remainder of the paper):
  1. **Bounded distance $\mathrm{dist}(x, E) \le 1$ on $R$**: The hypothesis $\ell(R) < 1$ neither forces $R \cap E \neq \emptyset$ (for $E = \{0\}$ and $R = [2, 2.5) \subset \mathbb{R}^1$, LHS $= 0$ while RHS $< 0$) nor prevents $\mathrm{dist}(x, E) > 1$ when $d \ge 5$ even if $R \cap E \neq \emptyset$ (for $E = \{0\} \subset \mathbb{R}^5$ and $R = [0, 4/5)^5$, $\mathrm{diam}(R) = 4\sqrt{5}/5 > 1$, so LHS $= \int_R \ln^+(1/\mathrm{dist}(x, E))\,dx > \int_R \ln(1/\mathrm{dist}(x, E))\,dx$). Requiring $\mathrm{dist}(x, E) \le 1$ on $R$ (e.g. $R \cap E \neq \emptyset$ and $\sqrt{d}\,\ell(R) \le 1$) eliminates the negative-part discrepancy.
  2. **Finite entropy**: Even with $\ell(R) = 1/2 < 1$, $R \cap E \neq \emptyset$, and $\mathrm{dist}(x, E) \le 1$ on $R$, for `infiniteEntropySet` on $[0, 1/2)$ both sides diverge to $+\infty$ in `ℝ≥0∞` and fail integrability.
  3. **Natural vs. binary logarithm**: Under Remark 2's convention $\log = \log_2$, the left-hand side equals $\ln(2) \int_R \log_2(1/\mathrm{dist}(x, E))\,dx$.
- **Lean counterexamples**: [`ErrataCounterexamples.lean`](Papers/arxiv_2407_03675/ErrataCounterexamples.lean) (`distribution_integral_disjoint_cube_counterexample`, `distribution_integral_diam_gt_one_counterexample`, `distribution_integral_infinite_entropy_halfUnit_counterexample`).
- **Amended formal statements**: In [`SummationAndEntropy.lean`](Papers/arxiv_2407_03675/SummationAndEntropy.lean), `distribution_integral_ennreal` holds unconditionally in `ℝ≥0∞` (with $\ln^+$ on the right), `distribution_integral_real` and `distribution_integral_real_of_closed` add $\mathrm{dist}(\cdot, E) \le 1$ (or $R \cap E \neq \emptyset$ and $\sqrt{d}\,\ell(R) \le 1$) plus `IntegrableOn`, and `distribution_integral_logb_real` records the $\ln(2)$ conversion factor for $\log_2$.

## Source & Attribution

- **Title**: *Characterization of weakly porous sets via dyadic coverings* (compiled manuscript title in `main.tex`: *On characterization of weakly porous sets via dyadic coverings*)
- **Author(s)**: Andrei Vasin (Andrei V. Vasin in `main.tex`)
- **Copyright**: Copyright © 2024 Andrei Vasin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03675 (`arXiv:2407.03675v2`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, remarks, and corollaries of Andrei Vasin's preprint `main.tex` (`arXiv:2407.03675v2`), formalized for subsets $E \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)` with $d \ge 1$) equipped with Euclidean distance and $d$-dimensional Lebesgue measure.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no open-conjecture assumptions, and no unformalized sections. Where minor hypotheses omitted in `arXiv:2407.03675v2` are required for validity ($R \cap E \neq \emptyset$, $\mathrm{dist}(\cdot, E) \le 1$ on $R$ in Remark 1, finite entropy over $R$, and $|\overline{E}| = 0$ in the condition-(i) converses), both the amended statements and explicit formal counterexamples are included (see `## Formalization Notes`).

## Section-to-Module Map

| Paper section / items | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1.2, Def. 1 (half-open cubes, $\mathcal{D}(R)$, $\mathcal{D}(R, E)$, $\mathcal{F}(R, E)$, $M(R)$) | [`DyadicCube.lean`](Papers/arxiv_2407_03675/DyadicCube.lean) | `Cube`, `Cube.dyadicDecomp`, `Cube.dyadicParent`, `Cube.dyadicHit`, `Cube.maximalFree`, `Cube.IsLargestFreeCube` |
| §1.2 & §§2.1–2.2: Prop. 1 (`p_id`), Remarks 1–2, Lem. 9 (`l_ele`), Prop. 2 (`p_en`) | [`SummationAndEntropy.lean`](Papers/arxiv_2407_03675/SummationAndEntropy.lean) | `summation_identity_ennreal`, `summation_identity_real`, `distribution_integral_ennreal`, `distribution_integral_real`, `distribution_integral_real_of_closed`, `distribution_integral_logb_real`, `average_logb_infDist_frontier_eq`, `entropy_sum_dist_abs_lt`, `largestFree_logb_sub_essInf_abs_lt`, `largestFree_logb_sub_sInf_abs_lt`, `largestFree_logb_sub_logb_inv_sSup_abs_lt` |
| §1.2 & §2.3: Lem. 3 (`MC`), Prop. 4 (`p_carl`) + sharpness | [`CarlesonLog.lean`](Papers/arxiv_2407_03675/CarlesonLog.lean) | `meyer_coifman_carleson`, `carlesonLogConst`, `carleson_log_ineq_const`, `carleson_log_ineq`, `carleson_log_ineq_real`, `carleson_log_sharpness`, `carleson_log_sharpness_real` |
| §1.3, Def. 2, properties W1–W4, uniform porosity equivalence | [`WeakPorosity.lean`](Papers/arxiv_2407_03675/WeakPorosity.lean) | `IsWeaklyPorous`, `isWeaklyPorous_of_isUniformlyPorous`, `isWeaklyPorous_closure_iff`, `IsWeaklyPorous.volume_closure_eq_zero`, `IsWeaklyPorous.isNowhereDense`, `isUniformlyPorous_iff_largestFreeCube_bound` |
| §1.3, Prop. 5 (`p_blo`): $\mathrm{BLO}(\mathbb{R}^d)$ characterization | [`WeakPorosityBLO.lean`](Papers/arxiv_2407_03675/WeakPorosityBLO.lean) | `MemBLOLogInvDist`, `IsWeaklyPorous.memBLOLogInvDist`, `MemBLOLogInvDist.isWeaklyPorous`, `memBLOLogInvDist_iff_isWeaklyPorous` |
| §1.4 & §2.4: Theorem 6 (`t_main`) and Remark 3 | [`MainTheorems.lean`](Papers/arxiv_2407_03675/MainTheorems.lean) | `Cube.dyadicHitZero`, `WeakPorosityCondI`, `WeakPorosityCondII`, `WeakPorosityCondIII`, `weakPorosityCondI_iff_II`, `weakPorosityCondII_iff_III`, `isWeaklyPorous_dyadic_equiv` |
| §1.5 & §§2.5–2.6: Theorem 7 (`cor3`), Corollary 8 (`cor4`), non-vacuity witnesses | [`PorosityCarleson.lean`](Papers/arxiv_2407_03675/PorosityCarleson.lean) | `PorousCondI`, `PorousCondII`, `PorousCondIII`, `isUniformlyPorous_dyadic_equiv`, `dyadicSeqNorm`, `carleson_mixedNorm_top`, `carleson_mixedNorm`, `carleson_mixedNorm_lt_top`, `singleton_zero_witness`, `xAxis_plane_witness` |
| Statement discrepancies ($R \cap E \neq \emptyset$, $\mathrm{dist} \le 1$, finite entropy) | [`ErrataCounterexamples.lean`](Papers/arxiv_2407_03675/ErrataCounterexamples.lean) | `entropy_sum_dist_counterexample_singletonZero`, `largestFree_essInf_counterexample_singletonZero`, `dyadic_entropy_forward_counterexample_singletonZero`, `infiniteEntropy_real_collapse`, `distribution_integral_disjoint_cube_counterexample`, `distribution_integral_diam_gt_one_counterexample`, `distribution_integral_infinite_entropy_halfUnit_counterexample` |
| Statement discrepancy ($|\overline{E}| = 0$ in (i) converses) | [`ErrataCounterexamplesSVC.lean`](Papers/arxiv_2407_03675/ErrataCounterexamplesSVC.lean) | `svcSet`, `isNowhereDense_svcSet`, `volume_svcSet_eq`, `not_isUniformlyPorous_svcSet`, `not_weaklyPorous_dyadic_svcSet`, `dynkin_ineq_svcSet`, `weakPorosity_dyadic_ineq_svcSet` |

All submodules are re-exported by [`Papers/arxiv-2407.03675.lean`](Papers/arxiv_2407_03675/) inside `namespace Papers.arxiv_2407_03675`.
