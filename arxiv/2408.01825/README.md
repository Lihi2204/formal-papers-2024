# On a Planar Random Motion with Asymptotically Correlated Components (`arXiv:2408.01825`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Manfred Marvin Marchione and Enzo Orsingher, *On a planar random motion with asymptotically correlated components* (`arXiv:2408.01825`), built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical discrepancy in the compiled preprint `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`) was identified during formalization:

### 1. Continuous Density of the Vertical Occupation Time $T(t)$ on $(0, t)$

- **Source location**: `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`), Section 1, Eq. (`introTdens`) (line 115), and Section 4, Eq. (`hdef`) and Theorem 7 (`verticaldistrthm`, lines 288 and 300).
- **Preprint Statement**: For $s \in (0, t)$, the preprint writes the continuous component of the probability density function of $T(t) = \int_0^t \mathds{1}_{\{D(\tau) \in \{d_1, d_3\}\}}\,d\tau$ as
  $$h(s, t) = e^{-\lambda t}\left[\lambda I_0\left(2\lambda\sqrt{s(t-s)}\right) + \frac{\partial}{\partial t} I_0\left(2\lambda\sqrt{s(t-s)}\right)\right] = e^{-\lambda t}\left[\lambda I_0\left(2\lambda\sqrt{s(t-s)}\right) + \frac{\lambda s}{\sqrt{s(t-s)}} I_1\left(2\lambda\sqrt{s(t-s)}\right)\right].$$
- **Note**: Because $T(t) = \frac{t + W(t)}{2}$ where $W(t)$ is a symmetric one-dimensional telegraph process on $(-t, t)$ with intensity $\lambda$ and unit speed, the distribution of $T(t)$ is symmetric under $s \mapsto t - s$. In the preprint's formula, differentiating $I_0(2\lambda\sqrt{s(t-s)})$ with respect to $t$ alone produces the factor $s$ in the numerator of the $I_1$ term, breaking symmetry around $s = t/2$. Note that the antisymmetric remainder $e^{-\lambda t} \frac{\lambda(s - t/2)}{\sqrt{s(t-s)}} I_1(2\lambda\sqrt{s(t-s)})$ happens to solve the same partial differential equation (`hpde`) and integrates to $0$ over $(0, t)$, so the total integral $\int_0^t h(s, t)\,ds = 1 - e^{-\lambda t}$ still agrees with the total continuous probability mass, even though $h(s, t)$ is not the density of $T(t)$ on $(0, t)$.
- **Counterexample in Lean**: `Papers.arxiv_2408_01825.map_verticalTime_restrict_Ioo_ne_verticalTimeDensity` in `Papers/arxiv_2408_01825/VerticalTime.lean` proves that for every $\lambda > 0$, $t > 0$, and $p \in \mathbb{R}$, the restricted pushforward law of $T(t)$ on $(0, t)$ under `motionMeasure lam p t` is strictly unequal to the measure with density `verticalTimeDensity lam s t` (specifically, on the subinterval $(5t/8, 7t/8) \subset (0, t)$, `verticalTimeDensity` assigns strictly larger probability mass).
- **Adjusted formulation in Lean**: `Papers.arxiv_2408_01825.map_verticalTime_restrict_Ioo` (together with `two_mul_telegraphKernel_eq_bessel` in `Papers/arxiv_2408_01825/VerticalTime.lean`) proves that the exact Radon–Nikodym density of $T(t)$ on $(0, t)$ is the symmetric kernel
  $$h_{\mathrm{exact}}(s, t) = 2\,k_{\mathrm{tel}}(\lambda, 1, t, 2s - t) = e^{-\lambda t}\left[\lambda I_0\left(2\lambda\sqrt{s(t-s)}\right) + \frac{\lambda(t/2)}{\sqrt{s(t-s)}} I_1\left(2\lambda\sqrt{s(t-s)}\right)\right], \qquad s \in (0, t),$$
  equivalently obtained by replacing $\frac{\partial}{\partial t}$ with $\frac{\partial}{\partial t} + \frac{1}{2}\frac{\partial}{\partial s}$ in Eq. (`introTdens`) and Theorem 7 (`verticaldistrthm`).

## Source & Attribution

- **Title**: *On a planar random motion with asymptotically correlated components*
- **Author(s)**: Manfred Marvin Marchione, Enzo Orsingher
- **Copyright**: Copyright © 2024 Manfred Marvin Marchione, Enzo Orsingher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01825 (`arXiv:2408.01825v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization constructs the finite-velocity planar random motion $(X(t), Y(t))$ moving at constant speed $c > 0$ along the four orthogonal directions $d_j = (\cos(\pi j / 2), \sin(\pi j / 2))$ ($j = 0, 1, 2, 3$) with direction switches governed by a homogeneous Poisson process $N(t)$ of rate $\lambda > 0$ and direction-dependent turn parameter $p \in (0, 1)$, and proves all eight numbered theorems and hydrodynamic limits of `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`) under standard Lean axioms.

One formula discrepancy in Section 4 / Theorem 7 (the coefficient of $I_1(2\lambda\sqrt{s(t-s)})$ in the continuous density of the vertical occupation time $T(t)$ on $(0, t)$) is documented with a compiling disproof and sharp correction in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2408_01825/Process.lean` — Orthogonal directions `direction`, Markov generator `directionGenerator`, support square `supportSquare`, concrete probability space `(MotionSampleSpace, motionMeasure lam p t)`, planar coordinates `(posX, posY)`, vertical occupation time `verticalTime`, and pathwise decomposition `X(t) = U(t) + V(t)`, `Y(t) = U(t) - V(t)`.
- `Papers/arxiv_2408_01825/InteriorPDE.lean` — Directional transport-switching PDE system (`SatisfiesDirSystem`) and fourth-order interior telegraph equation (`fourthOrderPdeOp`).
- `Papers/arxiv_2408_01825/InteriorCharFunc.lean` — Fourth-order characteristic ODE (`eulerOdeOp`), Vandermonde initial-value inversion (`vandermondeCoeffMatrix_mul_inv`, `vandermondeInvMatrix_mul_init`), hydrodynamic correlated diffusion equation (`hydroDiffusionOp`), and limiting bivariate Gaussian density (`hydroGaussianDensity`).
- `Papers/arxiv_2408_01825/TelegraphLaw.lean` — Kac's one-dimensional telegraph distribution (`telegraphLaw`), its characteristic function (`charFun_telegraphLaw`), and single-step direction transition probabilities (`directionStep_coin_law`).
- `Papers/arxiv_2408_01825/PoissonThinning.lean`, `Papers/arxiv_2408_01825/PoissonThinningCharFun.lean`, `Papers/arxiv_2408_01825/PoissonThinningLaw.lean` — Exact Poisson thinning proving that $(U(t), V(t))$ are independent one-dimensional telegraph processes with intensities $\lambda(1 - p)$ and $\lambda p$ and speed $c/2$ (`map_telegraphU_and_telegraphV_eq_prod`, `indepFun_telegraphU_telegraphV`), and identifying the vertical velocity sign integral as a unit-speed telegraph process of intensity $\lambda$ (`map_verticalTelegraph_eq_telegraphLaw`).
- `Papers/arxiv_2408_01825/InteriorDistribution.lean` — Joint characteristic function of $(X(t), Y(t))$ (**Theorem 1**, `integral_cexp_posX_posY`), independent telegraph decomposition (**Theorem 2**, `planarMotion_uv_decomposition`), exact interior joint density (**Theorem 3**, `map_pos_restrict_interiorDiamond`), and hydrodynamic convergence to the correlated bivariate Brownian density (`tendsto_interiorJointDensity_hydrodynamic`).
- `Papers/arxiv_2408_01825/BoundaryPDE.lean` — Boundary directional system, second-order telegraph PDE on the top-right edge, Bessel series normalization (`integral_boundarySideDensity`), and boundary characteristic ODE (`boundaryChfFormula_solves_ode`).
- `Papers/arxiv_2408_01825/BoundaryDistribution.lean` — Boundary side probabilities (**Theorem 4**, `prob_posX_add_posY_eq`), whole boundary mass `prob_pos_mem_boundarySquare`, open-edge Bessel density (**Theorem 5**, `map_pos_topRightOpenEdge`), and boundary characteristic function (**Theorem 6**, `integral_cexp_topRightBoundary`).
- `Papers/arxiv_2408_01825/VerticalPDE.lean` — Vertical occupation time PDE (`verticalPdeOp`), Bessel normalization (`integral_verticalTimeDensity`), characteristic ODE (`verticalChfFormula_solves_ode`), and hydrodynamic limits (`tendsto_verticalPdeOp_div_lam`, `tendsto_verticalChfFormula_hydrodynamic`).
- `Papers/arxiv_2408_01825/VerticalTime.lean` — Endpoint point masses of $T(t)$ at $0$ and $t$ (`prob_verticalTime_eq_zero`, `prob_verticalTime_eq_time`), exact continuous density on $(0, t)$ (**Theorem 7**, `map_verticalTime_restrict_Ioo`, together with the counterexample `map_verticalTime_restrict_Ioo_ne_verticalTimeDensity`), characteristic function (**Theorem 8**, `charFun_verticalTime`), and weak convergence $T(t) \Rightarrow \delta_{t/2}$ as $\lambda \to +\infty$ (`tendsto_charFun_verticalTime_hydrodynamic`).

## Main Source Correspondence

| Source Reference (`MarchioneOrsingher_-_Arxiv.tex`) | Lean Declaration(s) (`Papers.arxiv_2408_01825`) |
|:--- |:--- |
| Section 1, $d_j$ & generator $G$ | `direction`, `directionInt_add_four_mul`, `directionGenerator`, `directionStep_coin_law` |
| Section 1, $S_{ct}$ & $\partial S_{ct}$ | `supportSquare`, `interiorDiamond`, `boundarySquare`, `pos_mem_supportSquare` |
| Section 1, Eq. (`introdecomp`) | `posX_eq_telegraphU_add_telegraphV`, `posY_eq_telegraphU_sub_telegraphV` |
| Section 2, Eqs. (`fsystem`), (`fourthpde`), (`hydropde`) | `satisfiesDirSystem_imp_fourthOrderPde`, `tendsto_fourthOrderPdeOp_div_cube` |
| Section 2, Theorem 1 (`thm:interiorchf`) | `integral_cexp_posX_posY`, `integral_cexp_posX_posY_eq_div` |
| Section 2, Theorem 2 (`thm:decomp`) | `planarMotion_uv_decomposition`, `indepFun_telegraphU_telegraphV`, `charFun_pos_eq_mul_charFun_uv` |
| Section 2, Theorem 3 (`fexact`) | `interiorJointDensity`, `interiorJointDensity_eq_half_mul_telegraphKernel`, `map_pos_restrict_interiorDiamond` |
| Section 2, Eq. (`hydrotransition`) | `tendsto_interiorJointDensity_hydrodynamic`, `hydroGaussianDensity_eq_prod_at_half` |
| Section 3, Theorem 4 (`thm:probboundary`) & Eq. (`intro:boundarymass`) | `prob_posX_add_posY_eq`, `prob_pos_mem_boundarySquare`, `prob_topRightOpenEdge` |
| Section 3, Theorem 5 (`thm:gsol`) | `boundarySideDensity`, `boundarySideDensity_solves_boundaryPde`, `map_pos_topRightOpenEdge` |
| Section 3, Theorem 6 (`boundarychf`) | `integral_cexp_topRightBoundary`, `integral_cexp_topRightBoundary_eq_div` |
| Section 4, Eq. (`verticalboundary`) | `prob_verticalTime_eq_zero`, `prob_verticalTime_eq_time`, `prob_verticalTime_mem_Ioo` |
| Section 4, Theorem 7 (`verticaldistrthm`) & Eq. (`introTdens`) | `map_verticalTime_restrict_Ioo`, `map_verticalTime_restrict_Ioo_ne_verticalTimeDensity` |
| Section 4, Theorem 8 (`italo70`) | `charFun_verticalTime`, `integral_cexp_verticalTime`, `charFun_verticalTime_eq_div` |
| Section 4, Eq. (`gpdelimit`) | `tendsto_verticalPdeOp_div_lam`, `tendsto_charFun_verticalTime_hydrodynamic` |
