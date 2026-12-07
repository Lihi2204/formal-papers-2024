# Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qinian Jin and Yanjun Liu, *"Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems"* (`arXiv:2406.16814v1`).

## Formalization Notes

None. Every compiled theorem, lemma, algorithmic recursion, and variational identity in Qinian Jin and Yanjun Liu, *"Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems"* (`arXiv:2406.16814v1`, `main-2024.tex`), holds as stated under the paper's standing hypotheses.

## Source & Attribution

- **Title**: *Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems*
- **Author(s)**: Qinian Jin, Yanjun Liu
- **Copyright**: Copyright © 2024 Qinian Jin, Yanjun Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16814 (`arXiv:2406.16814v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All theorems, lemmas, algorithmic recursions, and variational carriers in Sections 1–4 of `arXiv:2406.16814v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hilbert-space stochastic heavy-ball method (Sections 1–2)**:
   - Bundled linear system $A : X \to \bigoplus_{i=1}^p Y_i$, componentwise Hilbert adjoint $A^* v = \sum_{i=1}^p A_i^* v_i$, existence and uniqueness of the $x_0$-minimal norm solution $x^\dagger$, and orthogonal-complement range approximation $x^\dagger - x_0 \in (\ker A)^\perp = \overline{\mathrm{Ran}(A^*)}$.
   - Algorithm 1 with $\alpha_n = 1/(n+2)$ and $\beta_n = n/(n+2)$, its moving-average auxiliary sequence $\{z_n\}$, its dual sequence $\{\lambda_n\}$ ($x_n = x_0 + A^*\lambda_n$, $u_n = \lambda_n + n(\lambda_n - \lambda_{n-1})$), its natural filtration $\{\mathcal{F}_n\}$ on uniform i.i.d. index processes (inhabited on the canonical product probability space `samplePathMeasure p`), and the discrepancy-principle adaptive step rule (eq. (2.20)).
   - **Stability estimate (Lemma 2.1)**: $\mathbb{E}[\|z_n^\delta - z_n\|^2] \le \frac{\bar\eta}{c_0 p} n \delta^2$ and $\mathbb{E}[\|x_n^\delta - x_n\|^2] \le \frac{\bar\eta}{c_0 p} n \delta^2$ for $0 < \eta_i < 1/\|A_i\|^2$.
   - **Rate of convergence under source condition (Lemma 2.2, Lemma 2.3, Lemma 2.4, and Theorem 2.5)**: under $x^\dagger - x_0 = A^* \lambda^\dagger$, $\mathbb{E}[\|x_n - x^\dag\|^2] \le \frac{p M_0}{c_0 (n+1)}$, $\mathbb{E}[\|x_n^\delta - x^\dag\|^2] \le \frac{2 p M_0}{c_0 (n+1)} + \frac{2\bar\eta}{c_0 p} n \delta^2$, and the *a priori* $O(\delta)$ rate when $(n_\delta + 1)/p \sim \delta^{-1}$.
   - **Strong convergence without source conditions (Theorem 2.6, Lemma 2.7, Lemma 2.8, and Theorem 2.9)**: perturbation rate for $\hat x_0$ with $x^\dagger - \hat x_0 \in \mathrm{Ran}(A^*)$, initial-guess mean-square non-expansiveness $\mathbb{E}[\|x_n - \hat x_n\|^2] \le \|x_0 - \hat x_0\|^2$, $\lim_{n\to\infty}\mathbb{E}[\|x_n - x^\dagger\|^2] = 0$, and $\mathbb{E}[\|x_{n_\delta}^\delta - x^\dagger\|^2] \to 0$ as $\delta \to 0$ when $n_\delta \to \infty$ and $\delta^2 n_\delta \to 0$.
2. **Banach-space extension with strongly convex regularization (Section 3)**:
   - General Banach-space strongly convex conjugate duality and Zălinescu's global Fréchet differentiability and $(2\mu)^{-1}$-Lipschitz gradient theorem (`Optimization.BanachConjugate`).
   - Existence and uniqueness of $\mathcal{R}$-minimizing solutions (eq. (3.1)), Algorithm 2 and its discrepancy-principle step variant (Section 3, Remark 3.2), subgradient Bregman gap identities, the nonlinear discrete Gronwall inequality (Lemma 3.1), and the explicit and *a priori* $O(\delta)$ convergence rate bounds under $A^* \lambda^\dagger \in \partial \mathcal{R}(x^\dagger)$ (Section 3, Theorem 3.2).
3. **Fredholm integral-equation carrier & joint non-vacuity (Section 4)**:
   - Discretized first-kind Fredholm integral operators $A_i x = \int_a^b \kappa(s_i, t) x(t)\,dt$ on $L^2([a,b])$ and $L^1([a,b])$ (eq. (4.1)), the Boltzmann–Shannon negative entropy functional on the $L^1([a,b])$ probability simplex (eq. (4.4)), and concrete joint non-vacuity witnesses on $\mathbb{R}^2$.

*Scope note*: Remark 3.1 explicitly notes an unproved conjecture without source conditions in Banach spaces, and Section 4 Examples 4.1–4.2 present trapezoidal-rule numerical simulations and empirical error plots; these non-theorem remarks and numerical experiments are outside the proved theorem scope.

## Module Map

- `Papers/arxiv_2406_16814.lean` — Root umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2406_16814/Basic.lean` — Bundled operators and adjoints, minimal-norm solutions, Algorithm 1 sequences, discrepancy-principle step rule, natural filtration, and canonical sample-path probability space.
- `Papers/arxiv_2406_16814/HilbertConvergence.lean` — Stability estimate, convergence rates under benchmark source conditions, and strong mean-square convergence without source conditions.
- `Papers/arxiv_2406_16814/BanachExtension.lean` — $\mathcal{R}$-minimizing solutions, Algorithm 2 dual/primal sequences, prefix measurability, Lemma 3.1 nonlinear discrete Gronwall inequality, and Remark 3.2 discrepancy-principle step rule.
- `Papers/arxiv_2406_16814/BanachConvergence.lean` — Explicit expected error bound and *a priori* $O(\delta)$ convergence rate for Algorithm 2 in Banach spaces.
- `Papers/arxiv_2406_16814/FredholmCarrier.lean` — Discretized Fredholm integral operators on $L^2([a,b])$ and $L^1([a,b])$, Boltzmann–Shannon negative entropy functional, and joint non-vacuity witnesses.
- `PaperLib/Optimization/BregmanMirror/BanachConjugate.lean` — Banach-space $\mu$-strong convexity, constrained unique minimization, Zălinescu's conjugate differentiability theorem, and subgradient Bregman identities.
