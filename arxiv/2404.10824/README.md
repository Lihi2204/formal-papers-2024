# Decoupled Weight Decay for Any $p$ Norm

Lean 4 formalization of the mathematical theory in Nadav Joseph Outmezguine and Noam Levi, *Decoupled Weight Decay for Any $p$ Norm* (`arXiv:2404.10824v1`).

## Source & Attribution

- **Title**: *Decoupled Weight Decay for Any $p$ Norm*
- **Author(s)**: Nadav Joseph Outmezguine, Noam Levi
- **Copyright**: Copyright © 2024 Nadav Joseph Outmezguine, Noam Levi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.10824 (`arXiv:2404.10824v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2404_10824` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

The formalization covers every mathematical definition, proposition, lemma, theorem, and asymptotic stability claim in Sections 3–5 and Appendices A–D of `arXiv:2404.10824v1`:

- **Biconvex lift & problem equivalence (Section 3, Appendix A, Theorem A.1)**: strict convexity of the auxiliary-variable kernel $K_p(s) = \frac{2-p}{p} s^{p/(p-2)}$ on $(0, \infty)$ for $0 < p < 2$, exact infimum equivalence $\inf_{\boldsymbol{s} \in (0,\infty)^n} R_p(\boldsymbol{w}, \boldsymbol{s}) = R_p(\boldsymbol{w})$ across all $\boldsymbol{w} \in \mathbb{R}^n$ (attained uniquely at $s_i^* = |w_i|^{p-2}$ when $w_i \neq 0$), and equivalence of local and global minima between $\mathcal{L}(\boldsymbol{w}) + R(\boldsymbol{w}, \hat{s}(\boldsymbol{w}))$ and $\mathcal{L}(\boldsymbol{w}) + R(\boldsymbol{w}, \boldsymbol{s})$.
- **Proximal operators, Algorithm 1, & elastic extension (Sections 4.1, 4.3, 5, Appendix B)**: variational characterization of proximal maps and fixed-point optimality, closed-form $L_2$, coordinatewise weighted-$L_2$, and $L_1$ soft-thresholding proximal operators, equivalence of the $p$WD update forms, zero-coordinate fixed-point invariance for $p < 2$, multi-$p$ elastic weight decay, and nonzero fixed-point stationarity.
- **Monotone loss descent (Appendix C, Lemma C.1 & Theorem C.2)**: proximal-gradient step bound for $L$-smooth objectives with convex regularizers, and monotone descent of $\mathcal{L}(\boldsymbol{w}) + \frac{\lambda_p}{p}\|\boldsymbol{w}\|_p^p$ under $p$WD for $0 < p \le 2$ and step sizes $0 < \alpha_t \le 1/L$ (including iterates with vanishing coordinates).
- **One-dimensional benchmark & fixed-point stability (Section 4.2, Appendix D)**: global minimizer localization in $[0, 1]$ (and uniqueness at $w = 0$ for $0 < p \le 1$, $\lambda_p \ge 1$), sign-flip instability of direct gradient descent versus $[0, 1]$-invariance and monotonicity of $p$WD, and local stability/instability of the $w = 0$ fixed point across $0 < p < 1$, $p = 1$, and $1 < p < 2$.

Empirical neural-network benchmarks (ResNet18 on CIFAR-10 and nanoGPT on Tiny Shakespeare) and reference PyTorch code in Section 5 and Appendices E–F are experimental evaluations rather than mathematical theorems and are outside the formal scope.

## Module Map

- `Papers/arxiv_2404_10824.lean`: root export module importing all formalization leaves.
- `Papers/arxiv_2404_10824/Defs.lean`: $L_p$ and biconvex regularizers, optimal auxiliary weights, 1D/vector $p$WD steps and Algorithm 1 iterates, multi-$p$ elastic weight decay, and the 1D benchmark loss.
- `Papers/arxiv_2404_10824/Equivalence.lean`: biconvexity, infimum and minimizer equivalence (`Theorem A.1`), and specialization to $R_p$.
- `Papers/arxiv_2404_10824/ProximalAndDescent.lean`: proximal operator derivations, Algorithm 1 coordinate invariance, elastic $p$WD, proximal step bound (`Lemma C.1`), and monotone loss descent (`Theorem C.2`).
- `Papers/arxiv_2404_10824/ToyExampleAndStability.lean`: 1D regularized quadratic analysis and local fixed-point stability at $w = 0$.
