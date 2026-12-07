# Strong Convergence of Path Sensitivities (`arXiv:2411.15930v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael B. Giles, *Strong convergence of path sensitivities* (`arXiv:2411.15930v1`), proving that the Euler–Maruyama discretization of pathwise parameter sensitivities (tangent and higher-order derivative processes) for autonomous parameter-dependent stochastic differential equations achieves $O(h^{1/2})$ strong convergence in $L^p$ running-supremum norm for every $p \ge 2$, covering scalar first-order sensitivities (Sections 1–3), vector-valued SDEs driven by multi-dimensional Brownian motion with vector parameters up to second-order Hessian sensitivities (Section 4.1), and general $k$-th order scalar parameter sensitivities with explicit unconditional $k = 2$ instantiation (Section 4.2).

## Formalization Notes

### Section 4.2 Statement Notes for `arXiv:2411.15930v1`

This document records two minor statement discrepancies identified in Section 4.2 (*Higher order sensitivities*) of Michael B. Giles, *Strong convergence of path sensitivities*, `arXiv:2411.15930v1` (`SDE_analysis.tex`), together with their formal counterexamples and resolutions in `namespace Papers.arxiv_2411_15930`. Neither discrepancy affects the validity of the paper's main $O(h^{1/2})$ strong convergence theorems once the standard Faà di Bruno index range and $(k + 1)$-st order state-derivative bounds are stated explicitly.

---

### 1. Nonnegative vs. Positive Exponent Indices in the $k$-th Order Forcing Sum (`SDE_analysis.tex:515-521`)

### Statement in the Source Paper

In Section 4.2 (`SDE_analysis.tex:511-521`), the $k$-th order pathwise sensitivity SDE is written as
$$\mathrm{d}S_t^{(k)} = \bigl(a_t^{(k)} + a'_t S_t^{(k)}\bigr)\,\mathrm{d}t + \bigl(b_t^{(k)} + b'_t S_t^{(k)}\bigr)\,\mathrm{d}W_t,$$
where $a_t^{(k)}$ (and analogously $b_t^{(k)}$) is described as a sum of terms of the form
$$\frac{\partial^{i+j} a}{\partial \theta^i \partial S^j} \prod_{l=1}^{k-1} \bigl(S_t^{(l)}\bigr)^{q_l}$$
"with positive integers $i, j, q_l$ satisfying $2 \le i + j \le k$ and $\sum_{l=1}^{k-1} q_l = j$."

### Mathematical Issue

Requiring $i, j, q_l$ to be strictly positive integers ($i \ge 1$, $j \ge 1$, $q_l \ge 1$) omits three classes of genuine Faà di Bruno terms:
1. **Pure parameter derivatives ($j = 0$, $q_l = 0$, $i = k$)**: e.g., $\ddot{a}_t = \partial^2 a / \partial \theta^2$ in the explicit $k = 2$ SDE displayed a few lines earlier in `SDE_analysis.tex:504-505`.
2. **Pure state-derivative terms ($i = 0$, $2 \le j \le k$)**: e.g., $a''_t (\dot{S}_t)^2$ in `SDE_analysis.tex:504-505`.
3. **Monomials omitting some lower-order sensitivities ($q_l = 0$ for some $l < k$)**: for $k \ge 3$, $q_l \ge 1$ for all $l \in \{1, \dots, k - 1\}$ forces $j = \sum_{l=1}^{k-1} q_l \ge k - 1$, which together with $i \ge 1$ and $i + j \le k$ leaves only $(i, j) = (1, k - 1)$ and excludes terms such as $a''_t \dot{S}_t \ddot{S}_t$ ($i = 0, j = 2, q_1 = 1, q_2 = 1$ at $k = 3$) or $\dot{a}''_t (\dot{S}_t)^2$ ($i = 1, j = 2, q_1 = 2, q_2 = 0$ at $k = 3$).

At $k = 2$, $i \ge 1$ and $j \ge 1$ with $2 \le i + j \le 2$ uniquely force $(i, j, q_1) = (1, 1, 1)$, so any sum restricted to positive indices reduces to a scalar multiple of $\dot{a}'(\theta, S)\,\dot{S}$ and cannot represent $\ddot{a}(\theta, S) + 2\dot{a}'(\theta, S)\,\dot{S} + a''(\theta, S)\,\dot{S}^2$ (`SDE_analysis.tex:504`).

### Formal Counterexample and Resolution

- **Formal counterexample**: `Papers.arxiv_2411_15930.not_exists_positive_index_secondOrderForcing` (in `Papers/arxiv-2411.15930/SecondOrderConvergence.lean`) proves that no finite sum of positive-index monomials ($1 \le i$, $1 \le j$, $2 \le i + j \le 2$, $\forall l,\,1 \le q_l$, $\sum_l q_l = j$) agrees identically with `secondOrderSensitivityDrift` even for constant $\ddot{a} = 1$, $\dot{a}' = 0$, $a'' = 0$, $a' = 0$.
- **Formal resolution**: `Papers.arxiv_2411_15930.HigherOrderForcingTerm` (in `Papers/arxiv-2411.15930/HigherOrderExtensions.lean`) indexes $i, j : \mathbb{N}$ and $q : \mathrm{Fin}\,(k - 1) \to \mathbb{N}$ over nonnegative integers satisfying $2 \le i + j \le k$ and $\sum_l q_l = j$. Under this indexing, `Papers.arxiv_2411_15930.secondOrderForcingTerms` and the equivalence theorems `Papers.arxiv_2411_15930.isHigherOrderSensitivitySDE_two_iff` and `Papers.arxiv_2411_15930.isEulerHigherOrderSensitivitySDE_two_iff` recover the exact $k = 2$ equations (`SDE_analysis.tex:504-505`).

---

### 2. $(k + 1)$-st Order State-Derivative Bounds Needed for $O(h^{1/2})$ Forcing Differences (`SDE_analysis.tex:526-539`)

### Statement in the Source Paper

In Section 4.2 (`SDE_analysis.tex:526-539`), the inductive $O(h^{1/2})$ convergence argument states:
> "proving that if all of the derivatives of $a$ and $b$ up to the $k$-th order are uniformly bounded, and there are constants $c_p^{(1,j)}, c_p^{(2,j)}, c_p^{(3,j)}$ for all $j < k$ such that [...] then there are constants $c_p^{(1,k)}, c_p^{(2,k)}, c_p^{(3,k)}$ such that similar bounds hold for $S_t^{(k)}$ and $\widehat{S}_t^{(k)}$. The critical step in the analysis is the bounding of terms such as $\mathbb{E}[|a_t^{(k)} - a_{\underline{t}}^{(k)}|^p]$ and $\mathbb{E}[|a_{\underline{t}}^{(k)} - \widehat{a}_{\underline{t}}^{(k)}|^p]$ which requires the following simple lemma."

### Mathematical Issue

In Section 2 (`SDE_analysis.tex:195-200`) and Section 3 (`SDE_analysis.tex:371-379`), the $k = 1$ strong convergence theorem assumes uniform bounds on all partial derivatives up to order $2 = k + 1$ (`SensitivityCoeffBounds`), because bounding $|\dot{a}(\theta, \widehat{S}_{\underline{t}}) - \dot{a}(\theta, S_{\underline{t}})| \le L_a |\widehat{S}_{\underline{t}} - S_{\underline{t}}|$ and $|a'(\theta, \widehat{S}_{\underline{t}}) - a'(\theta, S_{\underline{t}})| \le L_a |\widehat{S}_{\underline{t}} - S_{\underline{t}}|$ uses uniform bounds on the second-order state derivatives $\dot{a}' = \partial_S \dot{a}$ and $a'' = \partial_S a'$.

Analogously, at general order $k \ge 2$, $a_t^{(k)}$ contains factors $\partial_\theta^i \partial_S^j a(\theta, S_t)$ of total order $i + j = k$ (such as $\ddot{a}(\theta, S_t)$, $\dot{a}'(\theta, S_t)$, and $a''(\theta, S_t)$ at $k = 2$). Applying Lemma 4 (`SDE_analysis.tex:542-561`) to obtain $\mathbb{E}[|a_t^{(k)} - a_{\underline{t}}^{(k)}|^p] = O(h^{p/2})$ and $\mathbb{E}[|a_{\underline{t}}^{(k)} - \widehat{a}_{\underline{t}}^{(k)}|^p] = O(h^{p/2})$ requires $\mathbb{E}[|\partial_\theta^i \partial_S^j a(\theta, S_t) - \partial_\theta^i \partial_S^j a(\theta, S_{\underline{t}})|^q] = O(h^{q/2})$ for $i + j = k$, which requires uniform bounds on the $(k + 1)$-st order state partial derivatives $\partial_\theta^i \partial_S^{j+1} a$ and $\partial_\theta^i \partial_S^{j+1} b$ (making $\partial_\theta^i \partial_S^j a(\theta, \cdot)$ and $\partial_\theta^i \partial_S^j b(\theta, \cdot)$ globally Lipschitz in $S$).

Uniform bounds on partial derivatives up to total order $k$ alone do not imply global Lipschitz continuity in $S$ of the $k$-th order partial derivatives: for $k = 2$,
$$a(\theta, S) = \frac{1}{2}\theta^2 \exp\bigl(-\theta^2(1 + S^4)\bigr)\sin(S^2), \qquad b(\theta, S) = 0$$
is smooth on $\mathbb{R}^2$ with all first- and second-order partial derivatives ($a', \dot{a}, a'', \dot{a}', \ddot{a}$) globally bounded by $350$, yet $\ddot{a}(0, S) = \sin(S^2)$ is not globally Lipschitz on $\mathbb{R}$ and its third-order state derivative $\partial_S \ddot{a}(0, S) = 2S\cos(S^2)$ is unbounded on $\mathbb{R}$.

### Formal Counterexample and Resolution

- **Formal counterexample**: `Papers.arxiv_2411_15930.exists_sensitivityCoeffBounds_not_lipschitz_dda` (in `Papers/arxiv-2411.15930/SecondOrderConvergence.lean`) constructs the smooth coefficient family above satisfying `SensitivityCoeffBounds` (all partial derivatives up to order $k = 2$ uniformly bounded) while proving both `¬ ∃ K : ℝ≥0, LipschitzWith K (dda 0)` and `¬ ∃ C : ℝ, ∀ θ S, |ddda θ S| ≤ C`.
- **Formal resolution**: `Papers.arxiv_2411_15930.HigherOrderForcingTerm.BoundedCoeff` and `Papers.arxiv_2411_15930.SecondOrderForcingBounds` (in `Papers/arxiv-2411.15930/HigherOrderExtensions.lean`) include uniform bounds on the $(i + j + 1)$-st order state derivatives $\partial_S (\partial_\theta^i \partial_S^j f)$ alongside $\partial_\theta^i \partial_S^j f$. Under these sharp hypotheses, the full inductive $O(h^{1/2})$ strong convergence theorem `Papers.arxiv_2411_15930.eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le` (in `Papers/arxiv-2411.15930/HigherOrderConvergence.lean`) and its unconditional $k = 2$ instantiation `Papers.arxiv_2411_15930.eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le` + Wiener-space witness `Papers.arxiv_2411_15930.exists_nontrivial_secondOrder_sensitivity_strong_convergence` (in `Papers/arxiv-2411.15930/SecondOrderConvergence.lean`) hold under standard Lean axioms.

## Source & Attribution

- **Title**: *Strong convergence of path sensitivities*
- **Author(s)**: Michael B. Giles
- **Copyright**: Copyright © 2024 Michael B. Giles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.15930 (`arXiv:2411.15930v1`, `math.NA`, 2024-11-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2411.15930.lean` and `Papers/arxiv-2411.15930/*.lean`) and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, theorems, and Section 4 multi-dimensional and higher-order extensions in Sections 1–4 of `arXiv:2411.15930v1` (`SDE_analysis.tex`) are formalized in `namespace Papers.arxiv_2411_15930`. Two minor statement discrepancies in the prose summary of Section 4.2 (`SDE_analysis.tex:515-539`)—concerning nonnegative vs. positive multi-indices in the Faà di Bruno forcing sum and the $(k + 1)$-st order state-derivative bounds needed for $O(h^{1/2})$ forcing differences—are documented in `## Formalization Notes` alongside formal counterexamples (`Papers.arxiv_2411_15930.not_exists_positive_index_secondOrderForcing` and `Papers.arxiv_2411_15930.exists_sensitivityCoeffBounds_not_lipschitz_dda`) and complete proofs of the repaired statements.

General continuous-time maximal inequalities used across the development reside in `PaperLib`:
- `PaperLib.Probability.Martingale.ContinuousDoobLp`: continuous-time Doob $L^p$ maximal inequality ($p > 1$) for right-continuous martingales.
- `PaperLib.Probability.StochasticCalculus.ItoIntegral.BurkholderDavisGundy`: continuous-time Burkholder–Davis–Gundy $L^p$ maximal upper bound ($p \ge 2$) for Brownian Itô integrals.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2411_15930.Setup` | Sections 1–3 | Uniform grid floor $\underline{s} = \lfloor s/h \rfloor h$, uniform coefficient derivative bounds (`SensitivityCoeffBounds`), continuous and Euler–Maruyama state/sensitivity SDE predicates (`IsStateSDE`, `IsEulerStateSDE`, `IsSensitivitySDE`, `IsEulerSensitivitySDE`), and a nontrivial joint instantiation. |
| `Papers.arxiv_2411_15930.HigherOrderProduct` | Section 4.2 | Telescoping finite-product identities, generalized Hölder inequality for finite products (`integral_prod_le_prod_integral_rpow`), $L^p$ product-difference bounds (`integral_abs_prod_sub_prod_rpow_le` / Lemma 4), and parameter-dependent higher-order sensitivity forcing monomials (`higherOrderSensitivityMonomial`). |
| `Papers.arxiv_2411_15930.GronwallTools` | Sections 2–3 | $L^p$ power-of-sum inequalities, integral Grönwall lemma, and unlocalized linear Itô process $L^p$ supremum Grönwall estimate. |
| `Papers.arxiv_2411_15930.LocalizedGronwall` | Sections 2–3 | Level-hitting stopping-time localization removing a priori $L^p$ supremum integrability from the linear Itô process Grönwall bound. |
| `Papers.arxiv_2411_15930.HigherOrderExtensions` | Section 4 | Vector-valued SDE and multi-parameter sensitivity predicates (`IsVectorStateSDE`, `IsVectorFirstSensitivitySDE`, `IsVectorSecondSensitivitySDE`) and inductive $k$-th order sensitivity SDE predicates and forcing $O(h^{p/2})$ $L^p$ bounds (`IsHigherOrderSensitivitySDE`, `IsEulerHigherOrderSensitivitySDE`, `higherOrderForcing_floorStep_diff_rpow_le`, `higherOrderForcing_euler_diff_rpow_le`). |
| `Papers.arxiv_2411_15930.StateBounds` | Section 1 | Standard $L^p$ supremum moment bounds, $O(h^{p/2})$ short-time increments, Euler–Maruyama $L^p$ supremum bounds, and $O(h^{p/2})$ strong convergence for the scalar state SDE $S_t$. |
| `Papers.arxiv_2411_15930.SensitivityMoments` | Section 2 | Running-supremum and pointwise $L^p$ moment bounds (`sensitivitySDE_memLp_and_rpow_sSup_le`, Lemma 1) for $\dot{S}_t$. |
| `Papers.arxiv_2411_15930.SensitivityIncrement` | Section 2 | Short-time running-supremum and pointwise $O((t - t_0)^{p/2})$ increment bounds (`sensitivitySDE_rpow_sSup_sub_le`, `sensitivitySDE_rpow_sub_le`, Lemma 2) for $\dot{S}_t$. |
| `Papers.arxiv_2411_15930.EulerSensitivityMoments` | Section 3 | Uniform-in-$h$ $L^p$ supremum moment bound $\mathbb{E}[\sup_{0 \le t \le T} \lvert \widehat{\dot{S}}_t \rvert^p] \le c_p^{(2)}$ (`eulerSensitivitySDE_memLp_and_rpow_sSup_le`) for $\widehat{\dot{S}}_t$. |
| `Papers.arxiv_2411_15930.StrongConvergence` | Section 3 | Main strong convergence theorem $\mathbb{E}[\sup_{0 \le t \le T} \lvert \widehat{\dot{S}}_t - \dot{S}_t \rvert^p] \le c_p^{(3)} h^{p/2}$ (`eulerSensitivitySDE_memLp_and_rpow_sSup_sub_le`, Theorem 2) and nontrivial joint instantiation (`exists_nontrivial_sensitivity_strong_convergence`). |
| `Papers.arxiv_2411_15930.HigherOrderMoments` | Section 4.2 | Running-supremum $L^p$ moment bound (`higherOrderSensitivitySDE_memLp_and_rpow_sSup_le`) and $O((t - t_0)^{p/2})$ short-time increment bounds (`higherOrderSensitivitySDE_rpow_sSup_sub_le`, `higherOrderSensitivitySDE_rpow_sub_le`) for $S_t^{(k)}$. |
| `Papers.arxiv_2411_15930.EulerHigherOrderMoments` | Section 4.2 | Uniform-in-$h$ running-supremum $L^p$ moment bound (`eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_le`) for $\widehat{S}_t^{(k)}$. |
| `Papers.arxiv_2411_15930.HigherOrderConvergence` | Section 4.2 | Inductive strong $O(h^{p/2})$ convergence theorem (`eulerHigherOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le`) for $k$-th order sensitivities. |
| `Papers.arxiv_2411_15930.SecondOrderConvergence` | Section 4.2 | Unconditional $k = 2$ moment, increment, Euler moment, and $O(h^{p/2})$ strong convergence theorems (`eulerSecondOrderSensitivitySDE_memLp_and_rpow_sSup_sub_le`), nontrivial Wiener-space witness (`exists_nontrivial_secondOrder_sensitivity_strong_convergence`), and Section 4.2 errata counterexamples. |
| `Papers.arxiv_2411_15930.VectorItoTools` | Section 4.1 | Multi-Brownian component Itô processes, sum BDG maximal inequalities, and unlocalized coupled vector Grönwall bounds. |
| `Papers.arxiv_2411_15930.VectorGronwall` | Section 4.1 | Level-hitting localization for coupled linear multi-Brownian Itô systems (`localized_multiItoSystem_memLp_and_rpow_sSup_sub_le`) and short-time increment bounds. |
| `Papers.arxiv_2411_15930.VectorMoments` | Section 4.1 | Euler predicates (`IsEulerVectorStateSDE`, `IsEulerVectorFirstSensitivitySDE`, `IsEulerVectorSecondSensitivitySDE`), $d = m = r = 1$ equivalences, and continuous-time $L^p$ moment and $O((t - t_0)^{p/2})$ increment bounds for vector state, Jacobian, and Hessian processes. |
| `Papers.arxiv_2411_15930.EulerVectorMoments` | Section 4.1 | Uniform-in-$h$ running-supremum $L^p$ moment bounds for Euler vector state, Jacobian first sensitivities, and Hessian second sensitivities. |
| `Papers.arxiv_2411_15930.VectorConvergence` | Section 4.1 | Strong $O(h^{p/2})$ convergence for Euler vector state (`eulerVectorStateSDE_memLp_and_rpow_sSup_sub_le`) and Jacobian first sensitivities (`eulerVectorFirstSensitivitySDE_memLp_and_rpow_sSup_sub_le`). |
| `Papers.arxiv_2411_15930.VectorSecondConvergence` | Section 4.1 | Strong $O(h^{p/2})$ convergence for Euler Hessian second-order sensitivity tensors (`eulerVectorSecondSensitivitySDE_memLp_and_rpow_sSup_sub_le`). |
| `Papers.arxiv_2411_15930` | All | Root module exporting all paper declarations. |
