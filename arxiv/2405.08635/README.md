# Approaches to Iterative Algorithms for Solving Nonlinear Equations with an Application in Tomographic Absorption Spectroscopy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2405.08635v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The mathematical developments in `arXiv:2405.08635v1` (`COT_tem-_Rev_AFP_110524.tex`) hold cleanly once two standard boundary conditions in the descent-pair statements of Sections 3 and 4.3 — excluding exact solution points where the residual vanishes and requiring a strict minimum lower-state energy $E_t < E_k$ for $k \neq t$ — are made explicit. Each item below cites the exact compiled `.tex` location in `arXiv:2405.08635v1` and references a compiling Lean witness on genuine positive-orthant spectroscopic carriers.

### 1. Non-zero residual condition at solution points and ratio indexing in Definition 3.1(ii), Assumption 2, Lemma 4.1, and Lemma 4.2

- **Source location**: `COT_tem-_Rev_AFP_110524.tex` (`arXiv:2405.08635v1`), Definition 3.1(ii) (lines 478–488), Assumption 2 (lines 491–505), Lemma 4.1 (lines 865–877), and Lemma 4.2 (lines 899–909).
- **Note**:
  1. Definition 3.1(i) defines a descent direction $v \in \mathbb{R}^M$ for $g : \mathbb{R}^M \to \mathbb{R}$ at $x$ via the strict inequality $g'(x; v) = \nabla g(x)^T v < 0$. Definition 3.1(ii) then states that $(f, u)$ (with codomain dimension matching the domain dimension $N = M$ so $v(x) = u - f(x) \in \mathbb{R}^M$) is a descent pair if $v(x) = u - f(x)$ is a descent direction for $g(\cdot) = \frac{1}{2}\|u - f(\cdot)\|^2$ at *every* $x \in \mathbb{R}^M$. Likewise, Lemma 4.1 claims that $v^k = \mathrm{diag}(a^t)^{-1} a^k - f_k(\bar{x})$ is a descent direction for $g_k$ at *every* $\bar{x} \in \mathbb{R}_{++}^M$, and Lemma 4.2 claims that $w^k = a^k - \beta_k(\bar{x}, \bar{y})$ is a descent direction for $h_k$ at *every* $\bar{x}, \bar{y} \in \mathbb{R}_{++}^M$. At any solution point where $f(x^*) = u$ (in particular, at the true gas state $(x^*, y^*) \in \mathbb{R}_{++}^M \times \mathbb{R}_{++}^M$ solving $\beta_k(x^*, y^*) = a^k$), the residual vanishes ($v^k = 0$, $w^k = 0$) and the directional derivative equals $0$ rather than $< 0$.
  2. In Assumption 2 (line 497), the display $f_k(\cdot) := \mathrm{diag}(\widetilde{\beta}_t(\cdot))\widetilde{\beta}_k(\cdot)$ omits the matrix-inversion exponent $^{-1}$ on $\mathrm{diag}(\widetilde{\beta}_t(\cdot))$ (which is referenced in prose on line 499 and written explicitly in Lemma 3.2 on line 523, Eq. (3.10) on line 553, Algorithm 2 on line 578, and Section 4.3 Remark 2 on line 851), and quantifies over all $k \in \{1, \dots, W\}$ rather than $k \neq t$ (at $k = t$, both $\mathrm{diag}(\widetilde{\beta}_t(x))^{-1}\widetilde{\beta}_t(x)$ and $\mathrm{diag}(b^t)^{-1}b^t$ equal the all-ones vector identically).
- **Lean counterexamples**:
  - `Papers.arxiv_2405_08635.not_isEverywhereDescentPair_of_eq` (`Papers/arxiv_2405_08635/DescentPairs.lean`)
  - `Papers.arxiv_2405_08635.not_isDescentDirection_tasTempObj_at_solution_fin2` (`Papers/arxiv_2405_08635/Spectroscopy.lean`)
  - `Papers.arxiv_2405_08635.not_isDescentDirection_tasConcObj_at_solution_fin2` (`Papers/arxiv_2405_08635/Spectroscopy.lean`)
  - `Papers.arxiv_2405_08635.ratioOp_self_eq_ratioTarget_self` (`Papers/arxiv_2405_08635/DescentPairs.lean`)
- **Amended formalization**: `Papers.arxiv_2405_08635.IsDescentPair` and `Papers.arxiv_2405_08635.IsDescentPairOn` require strict descent at all non-solution points $f(x) \neq u$; `Papers.arxiv_2405_08635.ratioOp` and `Papers.arxiv_2405_08635.IsRatioDescentFamilyOn` include the inverse $\mathrm{diag}(\widetilde{\beta}_t(x))^{-1}$ and restrict ratio pairs to $k \neq t$; and `Papers.arxiv_2405_08635.isDescentDirection_tasTempObj` and `Papers.arxiv_2405_08635.isDescentDirection_tasConcObj` include the explicit nonzero-residual hypotheses `tasTempResidual a S E T0 t k xBar ≠ 0` and `tasConcResidual βTilde a k xBar yBar ≠ 0`.

### 2. Strict lower-state energy ordering $E_t < E_k$ and derivative prefactor in Lemma 4.1

- **Source location**: `COT_tem-_Rev_AFP_110524.tex` (`arXiv:2405.08635v1`), Lemma 4.1 (lines 865–898).
- **Note**:
  1. Lemma 4.1 assumes only that $t$ attains the minimum $E_t = \min\{E_1, \dots, E_W\}$ and asserts strict descent for every $k \in \{1, \dots, W\} \setminus \{t\}$, whereas line 896 of its proof uses the strict inequality $E_k - E_t > 0$. If another wavelength $k \neq t$ shares the minimum lower-state energy ($E_k = E_t$), then $f_k(x) = (S_k / S_t)\mathbf{1}$ is constant on $\mathbb{R}_{++}^M$, so $\nabla g_k(\bar{x}) = 0$ and $\langle \nabla g_k(\bar{x}), v^k \rangle = 0$ even when $v^k \neq 0$.
  2. In the proof displays on lines 882–895, substituting $(f_k(x))_j = \frac{S_k}{S_t}\exp(-(E_k - E_t)(x_j^{-1} - T_0^{-1}))$ into $\frac{\partial (f_k(x))_j}{\partial x_j}$ retains a duplicate outside factor of $\frac{S_k}{S_t}$ (and lines 894 and 917 write $\mathrm{diag}(\dots)\|v^k\|^2$ in place of the scalar quadratic form $\sum_j d_j (v_j^k)^2$). Because $S_k / S_t > 0$, this extra positive scalar factor does not alter the sign of $\langle \nabla g_k(\bar{x}), v^k \rangle$ when $E_t < E_k$ and $v^k \neq 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2405_08635.not_isDescentDirection_tasTempObj_of_tied_min_fin2` (`Papers/arxiv_2405_08635/Spectroscopy.lean`)
  - `Papers.arxiv_2405_08635.boltzmannRatio_deriv_ne_double_prefactor` (`Papers/arxiv_2405_08635/Spectroscopy.lean`)
- **Amended formalization**: `Papers.arxiv_2405_08635.deriv_boltzmannRatio_scalar`, `Papers.arxiv_2405_08635.gradient_tasTempObj`, and `Papers.arxiv_2405_08635.inner_gradient_tasTempObj` establish the exact derivative $(E_k - E_t)(f_k(\bar{x}))_j / \bar{x}_j^2$ and weighted-sum inner product, and `Papers.arxiv_2405_08635.isDescentDirection_tasTempObj` and `Papers.arxiv_2405_08635.isRatioDescentFamilyOn_boltzmannBeta` assume the strict ordering `E t < E k` for $k \neq t$.

### 3. Grid boundary convention and step-length notation in Section 4.4

- **Source location**: `COT_tem-_Rev_AFP_110524.tex` (`arXiv:2405.08635v1`), Eq. (4.22) (line 984) and Algorithm 4 (lines 1009–1026, 1086, 1094).
- **Note**:
  1. The Total Variation sum $\psi_{TV}(Z)$ in Eq. (4.22) writes forward differences $Z(i, j) - Z(i+1, j)$ and $Z(i, j) - Z(i, j+1)$ over the $n \times n$ pixel grid without specifying the boundary rule at $i = n$ or $j = n$.
  2. Algorithm 4 initializes $\eta_x, \eta_y$ and contracts $\eta_x = \gamma\eta_x$, $\eta_y = \gamma\eta_y$ inside the backtracking loops, whereas the loop guards on lines 1015 and 1020 and experimental initializations on lines 1086 and 1094 print $\beta_x, \beta_y$.
- **Formalization convention**: `Papers.arxiv_2405_08635.gridTV` and `Papers.arxiv_2405_08635.smoothedGridTV` (`Papers/arxiv_2405_08635/Superiorization.lean`) clamp forward indices via `Papers.arxiv_2405_08635.finClampSucc` ($\min(i + 1, n - 1)$, homogeneous Neumann boundary differences), and `Papers.arxiv_2405_08635.supPerturb`, `Papers.arxiv_2405_08635.supDpaStep`, and `Papers.arxiv_2405_08635.supDpaIter` consistently use the step-length variables $\eta_x, \eta_y$ described in Section 4.4.

## Source & Attribution

- **Title**: Approaches to iterative algorithms for solving nonlinear equations with an application in tomographic absorption spectroscopy
- **Authors**: Francisco J. Aragón-Artacho, Weiwei Cai, Yair Censor, Aviv Gibali, Chongyuan Shui, and David Torregrosa-Belén
- **Copyright**: Copyright © 2024 Francisco J. Aragón-Artacho, Weiwei Cai, Yair Censor, Aviv Gibali, Chongyuan Shui, and David Torregrosa-Belén (retained under license; compiled `.tex` footnote also carries `© 2022 Communications in Optimization Theory`)
- **Source**: https://arxiv.org/abs/2405.08635v1 (formalized version: `arXiv:2405.08635v1`, submitted May 14, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available" basis without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2405_08635/`, together with this `README.md`, constitute an AI-generated formal mathematical adaptation translating the definitions, algorithms, statements, and proofs of `arXiv:2405.08635v1` into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, structural assumptions, lemmas, proofs, algorithmic recurrences, physical absorption models, regularization priors, and reconstruction metrics in Sections 2, 3, and 4.1–4.5 of `arXiv:2405.08635v1` on Euclidean $L^2$ spaces (`EuclideanSpace ℝ (Fin M)` and `EuclideanSpace ℝ (Fin n × Fin n)`), proved under standard Lean axioms and zero external axiomatized theorems:

1. **Product-space common fixed-point reformulation (Section 2)**: Translation of self-mapping equations $\Gamma(x) = c$ to fixed-point problems $T(x) = c + (x - \Gamma(x))$, product-space doubling $B_k(x, y) = (\beta_k(x, y), \beta_k(x, y))$ and $T_k = (b^k, b^k) + (\mathrm{Id} - B_k)$ reducing $\beta_k(x, y) = b^k$ ($k = 1, \dots, W$) to the Common Fixed Point Problem $(x^*, y^*) \in \bigcap_{k=1}^W \mathrm{Fix}(T_k)$, the Cyclic Sequential Algorithm (Algorithm 1) and Alternating Common Fixed Points Algorithm, invariance of the coordinate difference $x^\ell - y^\ell = x^0 - y^0$ under identical-block updates, and verification of the cutter ("directed operator") and demiclosedness-at-zero properties for orthogonal projection onto the diagonal subspace.
2. **Diagonal-linear decoupling and the Descent Pairs Algorithm (Section 3)**: Formalization of diagonal-linear operators $\beta_k(x, y) = \mathrm{diag}(\widetilde{\beta}_k(x)) y$ with $\widetilde{\beta}_k(x) \in \mathbb{R}_{\neq 0}^M$, directional derivatives and Euclidean descent directions, descent pairs for half-squared residual objectives, exact equivalence between coupled solvability of $\beta_k(x, y) = b^k$ and the single-variable pivot-ratio system $\mathrm{diag}(\widetilde{\beta}_t(x))^{-1}\widetilde{\beta}_k(x) = \mathrm{diag}(b^t)^{-1}b^k$ ($k \neq t$, Lemma 3.2), characterization of global minimizers of the reduced least-squares problem, and the Descent Pairs Algorithm (Algorithm 2, DPA) with solution stationarity and linear convergence of the concentration sweep.
3. **Multi-spectral tomographic absorption spectroscopy (Sections 4.1–4.3)**: Continuous Beer–Lambert absorbance and line-of-sight integrals, discretized beam–pixel tomographic forward equations $b^k = L \alpha_k(x, y)$, one-step nonlinear TAS least-squares minimization, two-stage linear TAS decomposition and pixelwise Nonlinear Fitting (Algorithm 3, NF) trust-region step acceptance, positive-orthant Boltzmann/Arrhenius absorption operators and pivot ratios, exact Fréchet derivatives and gradients for the temperature and concentration least-squares summands, sharp descent-direction theorems (Lemmas 4.1 and 4.2), two-wavelength spectroscopic identifiability, and a multi-wavelength ($M = 2, W = 3$) intended-domain benchmark.
4. **Superiorized DPA and experimental metrics (Sections 4.4–4.5)**: Discrete isotropic Total Variation, $\varepsilon$-smoothed Total Variation (everywhere differentiable for $\varepsilon > 0$ with explicit $O(\sqrt{\varepsilon})$ approximation bounds), and Tikhonov neighborhood smoothness priors on $n \times n$ pixel grids; finite termination and target-reduction guarantees for the geometric backtracking loop in Superiorized DPA (Algorithm 4, SUP-DPA) together with exact reduction to DPA at zero perturbation; and the multiplicative absorbance noise, stopping-residual, and relative $L^2$ reconstruction error formulas from Section 4.5. The numerical MATLAB simulations and runtime tables on Phantoms 1 and 2 in Section 4.5 are empirical experiments outside the scope of formal proof.

Minor statement and proof-algebra refinements needed for strict descent at non-solution points and strict minimum-energy ordering in Sections 3 and 4.3 are documented with compiling intended-domain counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2405_08635/FixedPoint.lean` | Problem 1, `fixedPointShiftOp`, `doubledFixedPointOp`, CFPP equivalence, CSA (Algorithm 1), alternating CFPP iteration, `IsCutter`, `diagSubspaceProj` |
| Section 3 | `Papers/arxiv_2405_08635/DescentPairs.lean` | `nonzeroVec`, `diagLin`, `diagInvLin`, `IsDiagLinearSecond`, `IsDescentDirection`, `IsDescentPairOn`, Lemma 3.2 (`exists_sol_iff_forall_ratioOp_eq`), DPA (Algorithm 2) |
| Sections 4.1–4.3 | `Papers/arxiv_2405_08635/Spectroscopy.lean` | Beer–Lambert law, `tasForwardOp`, nonlinear/linear TAS, NF (Algorithm 3), `boltzmannBeta`, `boltzmannRatio`, Lemmas 4.1 & 4.2, identifiability & benchmark |
| Sections 4.4–4.5 | `Papers/arxiv_2405_08635/Superiorization.lean` | `gridTV`, `smoothedGridTV`, `gridTikhonov`, backtracking termination, SUP-DPA (Algorithm 4), `noisyAbsorbance`, `stoppingResidual`, `relativeError` |
