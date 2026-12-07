# On the BCSS Proof of the Fundamental Theorem of Algebra

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. Maurice Rojas, *On the BCSS Proof of the Fundamental Theorem of Algebra* (`arXiv:2406.12198`), following the homotopy continuation proof of Blum, Cucker, Shub, and Smale (*Complexity and Real Computation*, Section 10.4).

## Formalization Notes

The notes below record two minor boundary hypotheses noted while formalizing J. Maurice Rojas, *On the BCSS Proof of the Fundamental Theorem of Algebra* (`arXiv:2406.12198v2`, submitted 2024-06-17, updated 2024-06-19). Neither affects the validity of the BCSS homotopy continuation proof of the Fundamental Theorem of Algebra or any subsequent result in the paper.

---

### 1. Pure-Monomial Boundary Case in Lemma 1.6

- **Source location**: `main.tex`, lines 294–300 (Lemma 1.6):
  > If $f(x) = \gamma_0 + \cdots + \gamma_d x^d \in \mathbb{C}[x]$ is a univariate polynomial of degree $d \geq 1$ then all the complex roots of $f$ lie in the open disk of radius $2 \max_{i \in \{0,\ldots,d-1\}} \left\lvert \frac{\gamma_i}{\gamma_d} \right\rvert^{\frac{1}{d-i}}$ centered at $0$.

- **Note**: When $f(x) = \gamma_d x^d$ is a pure monomial of degree $d \geq 1$ (for instance $f(x) = x^d$, so $\gamma_0 = \cdots = \gamma_{d-1} = 0$ and $\gamma_d = 1$), the formula gives radius
  $$C = \max_{i \in \{0,\ldots,d-1\}} \left\lvert \frac{\gamma_i}{\gamma_d} \right\rvert^{\frac{1}{d-i}} = 0, \qquad 2C = 0.$$
  In the proof (lines 321–325), dividing by $C^d$ in $g(x) := f(Cx) / (\gamma_d C^d)$ implicitly assumes $C > 0$. When $C = 0$, the open disk $\{z \in \mathbb{C} : \lvert z \rvert < 0\}$ is empty, whereas $\zeta = 0$ is a root of $f(x) = \gamma_d x^d$.

- **Machine-checked counterexample**: `Papers.arxiv_2406_12198.not_mem_ball_rojasRootRadius_X_pow` in `Papers/arxiv-2406.12198/AnalyticPreliminaries.lean` verifies that for every $d \geq 1$, the polynomial $X^d \in \mathbb{C}[X]$ has `natDegree = d` and root $0 \in \mathbb{C}$, while `rojasRootRadius d (X ^ d) = 0` and $(0 : \mathbb{C}) \notin \mathrm{Metric.ball}\;0\;(\mathrm{rojasRootRadius}\;d\;(X^d))$.

- **Adjusted formulations formalized**: `Papers/arxiv-2406.12198/AnalyticPreliminaries.lean` proves both natural formulations:
  1. **Strict open-disk bound whenever $f$ is not a pure monomial** (`norm_lt_rojasRootRadius_of_isRoot_of_pos`, `mem_ball_rojasRootRadius_of_exists_coeff_ne_zero`) and **for every nonzero root $\zeta \neq 0$ unconditionally** (`norm_lt_rojasRootRadius_of_isRoot_of_ne_zero`).
  2. **Unconditional closed-disk bound for all polynomials of degree $d \geq 1$** (`norm_le_rojasRootRadius_of_isRoot`, `mem_closedBall_rojasRootRadius_of_isRoot`): every complex root $\zeta$ of $f$ satisfies $\lvert \zeta \rvert \leq \mathrm{rojasRootRadius}\;d\;f$.
  3. **Uniform open-disk bound for Section 2.1** (`norm_lt_two_mul_max_of_isRoot`): whenever $\lvert \gamma_d \rvert \geq m > 0$ and $\lvert \gamma_i \rvert \leq M$ for $i < d$, every root satisfies $\lvert \zeta \rvert < 2 \max(1, M/m)$, which directly establishes boundedness of the homotopy incidence graph $\mathcal{I}$ in Section 2.1.

---

### 2. Nonemptiness Hypothesis in the Extreme Value Theorem

- **Source location**: `main.tex`, lines 352–357 (The Extreme Value Theorem):
  > If $S \subset \mathbb{R}^N$ is closed and bounded and $f : S \longrightarrow \mathbb{R}$ is continuous, then there exist $a_1, a_2 \in S$ with $f(a_1) = \inf_{x \in S} f(x)$ and $f(a_2) = \sup_{x \in S} f(x)$. In particular, $f$ is bounded.

- **Note**: The empty set $S = \emptyset \subset \mathbb{R}^N$ is closed and bounded, and the empty function $f : \emptyset \to \mathbb{R}$ is continuous, yet there exist no points $a_1, a_2 \in S$ attaining $\inf_{x \in S} f(x)$ and $\sup_{x \in S} f(x)$. Thus nonemptiness $S \neq \emptyset$ is required for extrema $a_1, a_2 \in S$ to exist (note that Munkres, *Topology*, 2nd ed., §27, Theorem 27.4, cited at line 353, likewise leaves nonemptiness implicit in its proof rather than stating it as an explicit hypothesis). In Section 2.1 (lines 460–468), the theorem is applied only to $S = [0, 1] \subset \mathbb{R}$, which is nonempty.

- **Machine-checked counterexample and repair**: `Papers.arxiv_2406_12198.not_exists_extreme_values_empty` in `Papers/arxiv-2406.12198/AnalyticPreliminaries.lean` instantiates $S = \emptyset \subseteq \mathbb{R}^N$ and the continuous map $f : S \to \mathbb{R}$, $x \mapsto 0$, verifying `IsClosed S ∧ Bornology.IsBounded S ∧ Continuous f` while disproving `∃ a₁ a₂ : S, f a₁ = sInf (Set.range f) ∧ f a₂ = sSup (Set.range f)`; `extreme_value_theorem` and `extreme_value_theorem_on` include the explicit `S.Nonempty` hypothesis, and `extreme_value_theorem_Icc` discharges nonemptiness automatically on $[0, 1]$.

## Source & Attribution

- **Title**: *On the BCSS Proof of the Fundamental Theorem of Algebra*
- **Author(s)**: J. Maurice Rojas
- **Copyright**: Copyright © 2024 J. Maurice Rojas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12198 (`arXiv:2406.12198`); arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, lemma, theorem, section construction, and appendix proof of `arXiv:2406.12198` is formalized inside `namespace Papers.arxiv_2406_12198` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproved hypotheses.

To ensure that the proof of the Fundamental Theorem of Algebra is genuinely non-circular, none of the modules in `Papers/arxiv-2406.12198/` import `Mathlib.Analysis.Complex.Polynomial.Basic`, and every module verifies `assert_not_exists Complex.isAlgClosed`.

Two minor boundary conditions encountered in the preliminaries — the pure-monomial boundary case $f(x) = x^d$ in Lemma 1.6, where the stated open disk has radius $0$, and explicit nonemptiness $S \neq \emptyset$ in the Extreme Value Theorem — are documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Structure & Main Results

- `Papers/arxiv-2406.12198/SylvesterDiscriminant.lean` (**Section 1 & Appendix — Algebraic Preliminaries**):
  - `IsRootOfMult`, `IsNonDegenerateRoot`, `IsDegenerateRoot`, `rootMultiplicity_tfae_of_natDegree_pos` (Proposition 1.1): equivalence between polynomial-division multiplicity, `Polynomial.rootMultiplicity`, and vanishing of iterated derivatives up to order $m - 1$.
  - `sylMatrix`, `sylResultant`, `vecMul_sylMatrix_iff_poly_eq` (Proposition 4.1): row-based Sylvester matrix $\mathrm{Syl}_{d,e}(f,g)$ and resultant $\mathrm{Res}_{d,e}(f,g)$, bridged to `Polynomial.sylvester` and `Polynomial.resultant`, together with the Bézout row-vector identity.
  - `discrMvPoly`, `sigmaMvPoly`, `sigmaSet`, `sylResultant_X_pow_sub_one_deriv` (Proposition 1.2): universal integer discriminant polynomial $\Delta_d \in \mathbb{Z}[a_0,\dots,a_d]$ satisfying $\mathrm{Res}_{d,d-1}(f,f') = a_d \Delta_d(a_0,\dots,a_d)$, upper-triangular evaluation $\mathrm{Res}_{d,d-1}(x^d - 1, d x^{d-1}) = (-1)^{d-1} d^d$, and discriminant locus $\Sigma_d \subset \mathbb{C}^{d+1}$.
  - `sylResultant_ne_zero_no_common_root`, `discrMvPoly_ne_zero_all_roots_nonDegenerate` (Lemma 1.3), and `finite_roots_card_le_natDegree` (Proposition 1.4).

- `Papers/arxiv-2406.12198/AnalyticPreliminaries.lean` (**Section 1 — Analytic & Topological Preliminaries**):
  - `exists_analyticPath_compl_complexZeroSet`, `analyticPathConnected_compl_complexZeroSet` (Proposition 1.5): real-analytic path-connectedness of $\mathbb{C}^N \setminus Z(g)$ for any nonzero $g \in \mathbb{C}[x_1,\dots,x_N]$ via real parabolae avoiding finite planar sets and complex line pullbacks.
  - `rojasRootRadius`, `not_mem_ball_rojasRootRadius_X_pow`, `norm_lt_rojasRootRadius_of_isRoot_of_pos`, `mem_ball_rojasRootRadius_of_exists_coeff_ne_zero`, `norm_lt_rojasRootRadius_of_isRoot_of_ne_zero`, `mem_closedBall_rojasRootRadius_of_isRoot` (Lemma 1.6): Cauchy–Fujiwara root radius $2 \max_{i < d} \lvert \gamma_i / \gamma_d \rvert^{1/(d-i)}$, monomial boundary counterexample, and sharp open/closed-disk bounds.
  - `extreme_value_theorem` (The Extreme Value Theorem) and `complex_implicit_function_theorem`, `exists_analyticOnNhd_polyOfCoeffs_root_branch` (The Implicit Function Theorem).

- `Papers/arxiv-2406.12198/HomotopyCurves.lean` (**Section 2.1 — Non-Discriminant Homotopy Continuation**):
  - `fundamental_theorem_of_algebra_deg_one`, `rootOfUnity`, `card_roots_X_pow_sub_one`: degree-one base case and explicit $d$-th roots of unity $e^{2\pi i j / d}$.
  - `homotopyGraph`, `fullRootParamSet`, `isOpen_fullRootParamSet`, `isClosed_fullRootParamSet`, `fullRootParamSet_eq_Icc`, `fundamental_theorem_of_algebra_notMem_sigmaSet`: compactness of the incidence graph $\mathcal{I} \subset [0,1] \times \mathbb{C}$, openness $(P_1)$ via local implicit-function root branches, closedness $(P_2)$ via uniform root separation along convergent sequences, and the connected-interval proof that every $f \notin \Sigma_d$ has $d$ distinct simple complex roots.

- `Papers/arxiv-2406.12198/FundamentalTheorem.lean` (**Section 2.2 & Headline Theorem — The Fundamental Theorem of Algebra**):
  - `exists_global_analytic_root_curves_Icc`, `exists_global_analytic_root_curves_Ico`: gluing local branches into $d$ pairwise-disjoint global real-analytic root curves on $[a,b]$ and $[0,1)$.
  - `exists_perturbation_path_avoiding_sigmaSet`, `exists_root_of_mem_sigmaSet`: rescaled straight-line perturbation $L(t,x) = (1-t)(\gamma_d x^d - \gamma_d) + t f(x)$ avoiding $\Sigma_d$ on $[0,1)$ and producing a complex root as $t \to 1^-$.
  - `fundamental_theorem_of_algebra`, `fundamental_theorem_of_algebra_sum_rootMultiplicity`, `fundamental_theorem_of_algebra_factorization` (The Fundamental Theorem of Algebra): every $f \in \mathbb{C}[X]$ of degree $d \ge 1$ has `f.roots.card = d`, $\sum_{\zeta} \mathrm{mult}(\zeta, f) = d$, and factors completely into $d$ linear factors over $\mathbb{C}$.

- `Papers/arxiv-2406.12198/IntersectionAndResultants.lean` (**Section 3 & Appendix — Intersection Multiplicity & Resultant Converse**):
  - `geomIntersectionMult`, `geomIntersectionMult_eq_rootMultiplicity`, `geomIntersectionMult_path_independent`: geometric intersection multiplicity defined by counting root curves converging to $(1, \rho)$, proved equal to algebraic `f.rootMultiplicity ρ` and independent of the analytic deformation path in $\mathbb{C}^{d+1} \setminus \Sigma_d$.
  - `sylResultant_eq_zero_exists_common_root` (Lemma 3.1), `sylResultant_eq_zero_iff_exists_common_root`, `discrMvPoly_eq_zero_iff_exists_isDegenerateRoot`, `mem_sigmaSet_iff_leading_zero_or_degenerate`.

- `Papers/arxiv-2406.12198/HomotopyAlgorithm.lean` (**Section 4 — Euler–Newton Homotopy Continuation & Smale Approximate Roots**):
  - `linearHomotopy`, `incidenceVariety`, `homotopyNewtonStep`, `homotopyNewtonIter`, `newtonIter`, `IsSmaleApproxRoot`, `tendsto_newtonIter_of_isSmaleApproxRoot`.
  - `exists_smaleApproxRoot_ball_of_isNonDegenerateRoot`, `homotopyNewtonIter_wellDefined_and_smaleApproxRoot`: when the straight-line homotopy segment avoids $\Sigma_d$, for all sufficiently large step counts $N \ge N_0$ every Euler–Newton step has nonvanishing $x$-derivative and every terminal iterate $z_N^{(j)}$ is a Smale approximate root of $f$ associated to the $j$-th root curve endpoint $\chi_j(1)$.
  - `example_X_sq_sub_four_line_avoids_sigmaSet`, `example_X_sub_one_sq_mem_sigmaSet`: concrete intended-domain demonstrations on $f(x) = x^2 - 4$ and $f(x) = (x - 1)^2$.
