# Stability of additive-quadratic functional equation in modular space (`arXiv:2406.15436v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Stability of additive-quadratic functional equation in modular space* by Abderrahman Baza, Mohamed Rossafi, and Choonkil Park (`arXiv:2406.15436v1`).

## Formalization Notes

The notes below record minor statement discrepancies and clarified hypotheses in *Stability of additive-quadratic functional equation in modular space* by Abderrahman Baza, Mohamed Rossafi, and Choonkil Park (`arXiv:2406.15436v1`), together with their repairs and compiling witnesses in `Papers/arxiv_2406_15436/`, an observation on exact solutions of Equation `(1.1)`, and a note on the proof route for `Corollary 3.2`.

### 1. Scalar weight hypotheses in Proposition 1.3 (`main.tex`, line 87)

- **Source statement**: The second bullet of Proposition 1.3 states that if $u_n \overset{\rho}{\to} u$ and $v_n \overset{\rho}{\to} v$, then $\alpha u_n + \beta v_n \overset{\rho}{\to} \alpha u + \beta v$ *"where $\alpha + \beta \leq 1$ and $\alpha, \beta \geq 1$"*.
- **Note**: The inequalities $\alpha \geq 1$, $\beta \geq 1$, and $\alpha + \beta \leq 1$ are mutually inconsistent over $\mathbb{R}$, since $\alpha, \beta \geq 1$ implies $\alpha + \beta \geq 2 > 1$.
- **Counterexample**: `Papers.arxiv_2406_15436.erratum_prop1_3_weights_empty` in [`Examples.lean`](Papers/arxiv_2406_15436/Examples.lean) proves `∀ α β : ℝ, ¬ (1 ≤ α ∧ 1 ≤ β ∧ α + β ≤ 1)`.
- **Formalization**: `Papers.arxiv_2406_15436.modular_tendsto_smul_add_smul` in [`Defs.lean`](Papers/arxiv_2406_15436/Defs.lean) uses the intended nonnegativity condition $0 \leq \alpha$, $0 \leq \beta$, and $\alpha + \beta \leq 1$.

### 2. Missing absolute value in Remark 1.4 (`main.tex`, line 94)

- **Source statement**: Remark 1.4 states that if $\rho$ is a convex modular on $Y$ and $|\alpha| \leq 1$, then $\rho(\alpha u) \leq \alpha \rho(u)$.
- **Note**: For $-1 \leq \alpha < 0$ and $u \neq 0$, the right-hand side $\alpha \rho(u)$ is strictly negative whereas $\rho(\alpha u) = \rho(u) > 0$.
- **Counterexample**: `Papers.arxiv_2406_15436.erratum_remark1_4_smul_bound` in [`Examples.lean`](Papers/arxiv_2406_15436/Examples.lean) exhibits $\rho(u) = |u|$ on $Y = \mathbb{R}$ (`FunctionModular.normModular ℝ ℝ`) with $\alpha = -1$ and $u = 1$, where $|\alpha| = 1 \leq 1$ yet $\alpha \rho(1) = -1 < 1 = \rho((-1)\cdot 1)$.
- **Formalization**: `Papers.arxiv_2406_15436.modular_map_smul_le` in [`Defs.lean`](Papers/arxiv_2406_15436/Defs.lean) states $\rho(\alpha \cdot u) \leq |\alpha| \rho(u)$ for $|\alpha| \leq 1$.

### 3. Missing weight-sum bound in Remark 1.4 (`main.tex`, line 96)

- **Source statement**: Remark 1.4 states that for a convex modular $\rho$, if $\lambda_i \geq 0$ ($i = 1, \dots, n$) and $\lambda_1, \lambda_2, \dots, \lambda_n \leq 1$, then $\rho(\lambda_1 u_1 + \dots + \lambda_n u_n) \leq \lambda_1 \rho(u_1) + \dots + \lambda_n \rho(u_n)$.
- **Note**: Without the convexity weight-sum condition $\sum_{i=1}^n \lambda_i \leq 1$, the inequality fails whenever $\rho$ is strictly superlinear (for instance, $\rho(u) = |u|^2$).
- **Counterexample**: `Papers.arxiv_2406_15436.erratum_remark1_4_sum_bound` in [`Examples.lean`](Papers/arxiv_2406_15436/Examples.lean) takes $\rho(u) = |u|^2$ on $Y = \mathbb{R}$ (`FunctionModular.powerNormModular 2`), $n = 2$, $\lambda_1 = \lambda_2 = 1 \in [0, 1]$, and $u_1 = u_2 = 1$, giving $\rho(\lambda_1 u_1 + \lambda_2 u_2) = \rho(2) = 4 > 2 = \lambda_1 \rho(1) + \lambda_2 \rho(1)$.
- **Formalization**: `Papers.arxiv_2406_15436.modular_map_sum_real_smul_le` in [`Defs.lean`](Papers/arxiv_2406_15436/Defs.lean) includes the hypothesis $\sum_{i \in s} w_i \leq 1$.

### 4. Nontriviality hypothesis for $\tau \geq 2$ in Remark 1.4 (`main.tex`, lines 101–102)

- **Source statement**: Remark 1.4 observes that if a convex modular $\rho$ satisfies the $\Delta_2$-condition with constant $0 < \tau < 2$, then $\rho = 0$, and concludes that $\tau \geq 2$.
- **Note**: On the trivial modular space $Y_\rho = \{0\}$, $\rho(u) = 0$ for all $u \in Y_\rho$, so $\rho(2u) \leq \tau \rho(u)$ holds for every $\tau > 0$ (including $0 < \tau < 2$). Ruling out $\rho = 0$ requires $Y_\rho$ to be nontrivial.
- **Counterexample**: `Papers.arxiv_2406_15436.erratum_remark1_4_delta2_trivial` in [`Examples.lean`](Papers/arxiv_2406_15436/Examples.lean) exhibits the trivial convex modular `FunctionModular.normModular ℝ PUnit`, which satisfies `HasDelta2 1` with `1 < 2`.
- **Formalization**: `Papers.arxiv_2406_15436.modular_eq_zero_of_delta2_lt_two` in [`Defs.lean`](Papers/arxiv_2406_15436/Defs.lean) records the vanishing $\rho = 0$ on $Y_\rho$ for $0 < \tau < 2$, and `Papers.arxiv_2406_15436.modular_delta2_two_le` includes the explicit typeclass hypothesis `[Nontrivial ρ.space]`. In Section 3 (`stability_delta2`, `stability_delta2_left`, `stability_delta2_right`, `stability_delta2_rpow`), the trivial `Subsingleton ρ.space` case is handled directly so those stability theorems require no nontriviality assumption.

### 5. Exact solutions of Equation `(1.1)` on real vector spaces (`main.tex`, lines 41–43, 115–117, and Lemma 2.1, lines 120–126)

- **Note**: The functional equation $\phi(x+y, z+w) + \phi(x-y, z-w) - 2\phi(x, z) - 2\phi(x, w) = 0$ is displayed as Equation `(0.1)` in the abstract and repeated as Equation `(1.1)` at the end of Section 1. On any real vector space $X$ (more generally, any $2$-divisible additive group), substituting $x = 0$ and $z = w = \frac{1}{2}u$ into Equation `(1.1)` together with the axis conditions $\phi(0, \cdot) = \phi(\cdot, 0) = 0$ yields $\phi(y, u) = 0$ for all $y, u \in X$. Consequently, every exact solution of `IsAddQuadEq` on a real vector space vanishes identically, and the unique `IsAdditiveQuadratic` approximant $H$ produced by the stability theorems of Sections 2–3 is $H = 0$ (hyperstability). Lemma 2.1 (`IsAddQuadEq.isAdditiveQuadratic`, formalized over an arbitrary `[AddCommGroup X]`) and all five stability results (`Theorem 2.2`, `Corollary 2.3`, `Corollary 2.4`, `Theorem 3.1`, `Corollary 3.2`) remain valid as stated: approximate mappings $\phi$ can be genuinely nonzero (for instance, `indicatorPerturbation` in [`Examples.lean`](Papers/arxiv_2406_15436/Examples.lean)), while uniqueness of $H$ is established over the full class `IsAdditiveQuadratic` (which contains nonzero maps such as $(x, z) \mapsto x z^2$).

### 6. Clarified hypotheses in Corollary 2.3 (`main.tex`, lines 327–343) and Corollary 2.4 (`main.tex`, lines 351–361)

- **Source statement**: Corollary 2.3 introduces $X$ as "a vector space" while using norms $\|x\|^r$ in Equation `(2.12)` and omits the Fatou property from its statement even though its proof (`main.tex`, line 346) applies Theorem 2.2. Corollary 2.4 likewise omits the Fatou property from its statement and states $\varepsilon > 0$ in the sentence immediately preceding the corollary (`main.tex`, line 351).
- **Formalization**: `Papers.arxiv_2406_15436.stability_fatou_rpow` in [`FatouStability.lean`](Papers/arxiv_2406_15436/FatouStability.lean) explicitly includes `[NormedAddCommGroup X] [NormedSpace ℝ X]` and `(hFatou : ρ.HasFatouProperty)`. Likewise, `Papers.arxiv_2406_15436.stability_fatou_const` explicitly includes `(hFatou : ρ.HasFatouProperty)` and `(hε : 0 < ε)`.

### 7. Clarified hypotheses and proof route in Corollary 3.2 (`main.tex`, lines 565–586)

- **Note**: As in Corollary 2.3, Corollary 3.2 refers to $X$ as "a vector space" before using $\|x\|^r$, so `Papers.arxiv_2406_15436.stability_delta2_rpow` in [`Delta2Stability.lean`](Papers/arxiv_2406_15436/Delta2Stability.lean) explicitly includes `[NormedAddCommGroup X] [NormedSpace ℝ X]`. Furthermore, Corollary 3.2 assumes $r > \log_2(\tau^2 / 2)$ and deduces Equation `(3.7)`, $\rho(\phi(x, z) - H(x, z)) \leq \frac{\theta \tau^2 \|x\|^r \|z\|^r}{2^{r+1} - \tau^2}$, by invoking Theorem 3.1. While Theorem 3.1 additionally requires convergence of the right-hand series $\psi(z, z)$ (Equation `(3.2)`, which holds for $r > \log_2(\tau^3 / 2)$), the stated conclusion of Corollary 3.2 is valid as stated for all $r > \log_2(\tau^2 / 2)$: the left dyadic branch (`Papers.arxiv_2406_15436.stability_delta2_left` in [`Delta2Stability.lean`](Papers/arxiv_2406_15436/Delta2Stability.lean)) uses only the series $\varphi$ (Equation `(3.1)`) and directly yields existence, uniqueness, and the stated error bound for every $r > \log_2(\tau^2 / 2)$.

## Source & Attribution

- **Title**: *Stability of additive-quadratic functional equation in modular space*
- **Author(s)**: Abderrahman Baza, Mohamed Rossafi, Choonkil Park
- **Copyright**: Copyright © 2024 Abderrahman Baza, Mohamed Rossafi, Choonkil Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15436 (`arXiv:2406.15436v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, preliminary properties, lemmas, theorems, and corollaries in `arXiv:2406.15436v1`, built on Nakano–Musielak function modulars (`FunctionModular` in `PaperLib.Analysis.ModularSpace.Basic`) and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Preliminaries)**: Nakano–Musielak modulars, convex modulars, Fatou property, modular space $Y_\rho$, $\Delta_2$-condition, $\rho$-convergence, $\rho$-Cauchy sequences, $\rho$-completeness (`Definition 1.1`, `Definition 1.2`), algebraic/order properties of modulars and $\rho$-limits (`Proposition 1.3`, `Remark 1.4`), and a concrete witness showing that $\rho$-convergence $u_n \to u$ does not imply $\alpha u_n \to \alpha u$ when $|\alpha| > 1$. Three minor typographical slips in `Proposition 1.3` and `Remark 1.4` (accompanied by compiling counterexamples) and the nontriviality condition in `Remark 1.4` are addressed in the formalized statements; see `## Formalization Notes`.
- **Section 2 (Stability under the Fatou property)**:
  - Algebraic characterization (`Lemma 2.1`): every solution of $\phi(x+y, z+w) + \phi(x-y, z-w) - 2\phi(x, z) - 2\phi(x, w) = 0$ vanishing on the axes is additive in the first variable and quadratic in the second (`IsAddQuadEq.isAdditiveQuadratic`).
  - Generalized Hyers–Ulam stability (`Theorem 2.2`, `stability_fatou`): existence, uniqueness, and sharp modular error bound $\min\{\varphi(x, x)\alpha(z, 0), \alpha(x, 0)\psi(z, z)\}$ in $\rho$-complete convex modular spaces satisfying the Fatou property.
  - Power-norm and constant-bound specializations (`Corollary 2.3`, `stability_fatou_rpow`; `Corollary 2.4`, `stability_fatou_const`).
- **Section 3 (Stability under the $\Delta_2$-condition)**:
  - Generalized Hyers–Ulam stability (`Theorem 3.1`, `stability_delta2`): existence, uniqueness, and modular error bound $\min\{\frac{1}{2}\varphi(x, x)\alpha(z, 0), \frac{1}{2\tau}\psi(z, z)\alpha(x, 0)\}$ in $\rho$-complete convex modular spaces satisfying the $\Delta_2$-condition.
  - Power-norm specialization (`Corollary 3.2`, `stability_delta2_rpow`) for $r > \log_2(\tau^2 / 2)$, established directly via the left dyadic branch (`stability_delta2_left`).

## Module Map

- [`Papers/arxiv_2406_15436/Defs.lean`](Papers/arxiv_2406_15436/Defs.lean): additive-quadratic operators (`addQuadDiff`, `IsAddQuadEq`, `IsAdditiveQuadratic`), `Lemma 2.1` (`IsAddQuadEq.isAdditiveQuadratic`), dyadic scaling lemmas, control series (`fatouPhi`, `fatouPsi`, `delta2Phi`, `delta2Psi`), and Section 1 modular-space preliminary propositions (`Proposition 1.3`, `Remark 1.4`, including `modular_eq_zero_of_delta2_lt_two`).
- [`Papers/arxiv_2406_15436/FatouStability.lean`](Papers/arxiv_2406_15436/FatouStability.lean): left and right dyadic limit constructions (`stability_fatou_left`, `stability_fatou_right`), `Theorem 2.2` (`stability_fatou`), `Corollary 2.3` (`stability_fatou_rpow`), and `Corollary 2.4` (`stability_fatou_const`).
- [`Papers/arxiv_2406_15436/Delta2Stability.lean`](Papers/arxiv_2406_15436/Delta2Stability.lean): left and right $\Delta_2$ dyadic limit constructions (`stability_delta2_left`, `stability_delta2_right`), `Theorem 3.1` (`stability_delta2`), and `Corollary 3.2` (`stability_delta2_rpow`).
- [`Papers/arxiv_2406_15436/Examples.lean`](Papers/arxiv_2406_15436/Examples.lean): Remark 1.4 scaling non-continuity witness (`not_tendsto_smul_of_one_lt`), compiling counterexamples for the Section 1 statement discrepancies (`erratum_prop1_3_weights_empty`, `erratum_remark1_4_smul_bound`, `erratum_remark1_4_sum_bound`, `erratum_remark1_4_delta2_trivial`), and joint non-vacuity instantiations (`intended_domain_instantiation`).
- `## Formalization Notes`: detailed documentation of the Section 1 statement discrepancies, clarified hypotheses in Remark 1.4 and Corollaries 2.3, 2.4, and 3.2, the Equation `(1.1)` exact-solution observation, and the `Corollary 3.2` proof route.
