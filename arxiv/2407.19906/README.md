# Reverse Map Projections as Equivariant Quantum Embeddings (`arXiv:2407.19906v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, and theorems in Max Arnott, Dimitri Papaioannou, Kieran McDowall, Phalgun Lolur, and Bambordé Baldé, *Reverse Map Projections as Equivariant Quantum Embeddings* (`arXiv:2407.19906v2`).

## Formalization Notes

The following notes record three discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2407.19906v2`) during formalization, together with their amended formulations and Lean 4 counterexample witnesses in `Papers/arxiv_2407_19906/ExamplesAndErrata.lean`.

### 1. Hyperplane Projection Formula vs. Central Projection (Definitions 3.1 and 3.3, pp. 3–4)

- **Source location**: `main.tex`, Definition 3.1 (lines 202–209) and Definition 3.3 (lines 218–221).
- **Note**: Definition 3.1 writes the orthogonal affine projection formula
  $$P_0^W(x) = x - \frac{\langle a, x \rangle - b}{\|a\|^2} a, \qquad P_p^W(x) = P_0^{W - p}(x) + p$$
  for a hyperplane $W = \{x \in \mathcal{H} : \langle a, x \rangle = b\}$, and Definition 3.3 states $P_\alpha \in \mathscr{B}(\mathbb{R}^{n+1}; \mathbb{R}^n)$ with $P_\alpha x = (P_p^W x)_{i=0}^{n-1}$ for $\alpha \in (-\infty, 1)$. For $W = \{z \in \mathbb{R}^{n+1} : z_n = 1\}$ and $p = (0, \dots, 0, \alpha)$, the orthogonal formula yields $(P_p^W x)_{i=0}^{n-1} = (x_0, \dots, x_{n-1})$ independently of $\alpha$ and $x_n$, whereas Lemma 3.4 and Proposition 3.5 use the geometric central (perspective) projection from $p$ onto $W$:
  $$P_{p,\mathrm{central}}^W(x) = p + \frac{b - \langle a, p \rangle}{\langle a, x - p \rangle}(x - p), \qquad P_\alpha(x) = \frac{1 - \alpha}{x_n - \alpha}(x_0, \dots, x_{n-1}).$$
  In addition, for finite $\alpha \in (-\infty, 1)$, $P_\alpha$ is nonlinear and singular on the hyperplane $\{x_n = \alpha\}$, so it belongs to $\mathscr{B}(\mathbb{R}^{n+1}; \mathbb{R}^n)$ only for $\alpha = -\infty$.
- **Lean witness**: `Papers.arxiv_2407_19906.counterexample_defnPWp_not_central` (on $\mathcal{H} = \mathbb{R}^2$, $W = \{x_1 = 1\}$, $p = (0, 0)$, $\alpha = 0$, and $x = (\sqrt{3}/2, 1/2) \in \mathbb{S}_{\mathbb{R}^2}$), `Papers.arxiv_2407_19906.initCoords_orthoHyperplaneProj` (showing that the literal orthogonal formula drops $x_n$ identically for every $n$, $\alpha$, and $x$), and `Papers.arxiv_2407_19906.counterexample_mapProj_not_linear` (showing that $P_\alpha$ fails homogeneity, hence linearity, for every finite $\alpha \in (-\infty, 1)$).
- **Amended formalization**: `MapProjections.lean` formalizes both the literal orthogonal hyperplane projection (`orthoHyperplaneProjZero`, `orthoHyperplaneProj`) and the geometric central hyperplane projection (`centralHyperplaneProjZero`, `centralHyperplaneProj`), defines `mapProj` using the central projection formula for $\alpha \in (-\infty, 1)$, and packages the bounded linear map `mapProjNegInftyCLM` for $\alpha = -\infty$.

### 2. Linear Coefficient $B$ in the Quadratic Formula for $E_\alpha(x)_n$ (Lemma 4.2, p. 5)

- **Source location**: `main.tex`, Lemma 4.2 (lines 360–365).
- **Note**: Expanding $E_\alpha(x)_n^2 = 1 - \frac{(E_\alpha(x)_n - \alpha)^2}{(1 - \alpha)^2} s^2$ yields the quadratic equation
  $$(s^2 + (1 - \alpha)^2)\, E_\alpha(x)_n^2 - 2\alpha s^2\, E_\alpha(x)_n + \bigl(s^2\alpha^2 - (1 - \alpha)^2\bigr) = 0,$$
  so the linear coefficient is $B = -2\alpha s^2$ rather than $B = -2\alpha s$ as printed on line 364.
- **Lean witness**: `Papers.arxiv_2407_19906.counterexample_firstcoordinate_B_formula` (for $n = 1$, $\alpha = -1$, and $x = (3) \in \mathbb{R}^1$ with $s = \|x\| = 3$, the printed coefficient $B_{\mathrm{paper}} = 6$ gives negative discriminant $B_{\mathrm{paper}}^2 - 4AC = -224 < 0$ with no real root, whereas the true coordinate is $E_{-1}(x)_1 = -5/13$) and `Papers.arxiv_2407_19906.counterexample_firstcoordinate_B_formula_pos_disc` (for $x = (1/2) \in \mathbb{R}^1$, the printed discriminant $B_{\mathrm{paper}}^2 - 4AC = 259/4 > 0$ is strictly positive, yet the printed formula evaluates to $(-2 + \sqrt{259})/17 \neq 15/17 = E_{-1}(x)_1$).
- **Amended formalization**: `Papers.arxiv_2407_19906.reverseMapProj_lastCoord_real` proves the quadratic root formula with $B = -2\alpha s^2$.

### 3. Boundary Value of $E_{-\infty}(x)_n$ Outside $R_{-\infty}$ (Lemma 4.2, p. 5)

- **Source location**: `main.tex`, Lemma 4.2 (line 366).
- **Note**: For $\alpha = -\infty$ and $x \in \mathbb{R}^n \setminus R_{-\infty}$ (so $\|x\| > 1$), Definition 4.1 sets $\beta = \|x\|^{-1}$, giving $\|\beta x\| = 1$ and
  $$E_{-\infty}(x)_n = \sqrt{1 - \|\beta x\|^2} = \sqrt{1 - 1^2} = 0$$
  rather than $E_{-\infty}(x)_n = 1$ as printed on line 366 (which would give $\|E_{-\infty}(x)\|^2 = \|\beta x\|^2 + 1^2 = 2 \neq 1$). The radial-dependence conclusion of Lemma 4.2 used in Theorem 5.5 remains valid.
- **Lean witness**: `Papers.arxiv_2407_19906.counterexample_firstcoordinate_negInfty_outside` (for $n = 1$, $\alpha = -\infty$, and $x = (2) \in \mathbb{R}^1 \setminus R_{-\infty}$, $E_{-\infty}(x)_1 = 0 \neq 1$).
- **Amended formalization**: `Papers.arxiv_2407_19906.reverseMapProj_lastCoord_negInfty` proves $E_{-\infty}(x)_n = \sqrt{1 - \|x\|^2}$ when $\|x\| \le 1$ and $E_{-\infty}(x)_n = 0$ when $\|x\| > 1$.

## Source & Attribution

- **Title**: *Reverse Map Projections as Equivariant Quantum Embeddings*
- **Author(s)**: Max Arnott, Dimitri Papaioannou, Kieran McDowall, Phalgun Lolur, Bambordé Baldé
- **Copyright**: Copyright © 2024 Max Arnott, Dimitri Papaioannou, Kieran McDowall, Phalgun Lolur, Bambordé Baldé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19906 (`arXiv:2407.19906v2`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, lemmas, propositions, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalizes Sections 2–5 and the mathematical constructions in Section 6 (the four named cartographic embeddings—reverse gnomonic, stereographic, twilight, and orthographic—and the $\mathbb{Z}_2$ horizontal pixel-flip unitary representation on $8$ qubits).
- Empirical machine-learning training runs and Qiskit/COBYLA simulation experiments on Fashion-MNIST in Section 6 and Appendix A are outside the scope of formal mathematical proof.
- Minor source discrepancies in Definitions 3.1 and 3.3 and Lemma 4.2 are documented with amended statements and compiling counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_19906/MapProjections.lean` | Sections 2–3 (Definitions 3.1 & 3.3, Lemma 3.4, Proposition 3.5) | `orthoHyperplaneProj`, `initCoords_orthoHyperplaneProj`, `centralHyperplaneProj`, `mapProj`, `mapProjNegInftyCLM`, `mapProj_sphere_eq`, `projDomain`, `projRange`, `mapProj_bijOn` |
| `Papers/arxiv_2407_19906/ReverseEmbeddings.lean` | Section 4 (Definition 4.1, Lemma 4.2, Equation (2)) | `projScaleFactor`, `reverseMapProj`, `reverseMapProj_mem_sphere`, `reverseMapProj_lastCoord_real`, `reverseMapProj_lastCoord_negInfty`, `reverseMapProj_lastCoord_eq_of_norm_eq`, `complexEmbed`, `quantumReverseMapProj`, `qubitReverseMapProj` |
| `Papers/arxiv_2407_19906/Equivariance.lean` | Sections 2.3 & 5 (Definition 5.1, Proposition 5.2, Lemma 5.3, Proposition 5.4, Theorem 5.5, Remark 5.6) | `unitaryRep_norm`, `unitaryRep_adjoint`, `directSumUnitaryRep`, `snocUnitaryRep`, `IsEquivariant`, `IsEquivariant.comp`, `isEquivariant_listFold`, `finChainComp`, `isEquivariant_finChainComp`, `leftMul_bijective`, `twirlingOp`, `twirlingOp_isEquivariant`, `twirlingOp_idem`, `isEquivariant_iff_twirlingOp_eq`, `reverseMapProj_isEquivariant`, `quantumReverseMapProj_isEquivariant` |
| `Papers/arxiv_2407_19906/ExamplesAndErrata.lean` | Sections 3 & 6 | `reverseGnomonic`, `reverseStereographic`, `reverseTwilight`, `reverseOrthographic`, `namedReverseMapProj_isEquivariant`, `qubitHorizFlipRep`, `rxGate_isEquivariant_qubitHorizFlip`, `twirlingOp_rxGate_eq_self`, `counterexample_defnPWp_not_central`, `counterexample_mapProj_not_linear`, `counterexample_firstcoordinate_B_formula`, `counterexample_firstcoordinate_B_formula_pos_disc`, `counterexample_firstcoordinate_negInfty_outside` |
