# Formalization of `arXiv:2405.14429`: *Invariance of Gaussian RKHSs under Koopman Operators of Stochastic Differential Equations with Constant Matrix Coefficients*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Invariance of Gaussian RKHSs under Koopman operators of stochastic differential equations with constant matrix coefficients*
- **Author(s)**: Friedrich Philipp, Manuel Schaller, Karl Worthmann, Sebastian Peitz, Feliks Nüske
- **Copyright**: Copyright © 2024 Friedrich Philipp, Manuel Schaller, Karl Worthmann, Sebastian Peitz, Feliks Nüske (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14429 (`arXiv:2405.14429v1`, submitted 2024-05-23; arXiv math.PR, math.DS (2024))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0) — applies to the Lean 4 formalization code and documentation in this repository.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2405_14429.lean` and `Papers/arxiv_2405_14429/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2405.14429v1` (`main.tex`) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Ornstein–Uhlenbeck process, Markov transition kernel, and Koopman semigroup (`OrnsteinUhlenbeck.lean`)**:
  - Infinite- and finite-horizon controllability Gramians $\Sigma = \int_0^\infty e^{sA} B B^\top e^{sA^\top}\,\mathrm{d}s$ and $\Sigma(t) = \int_0^t e^{sA} B B^\top e^{sA^\top}\,\mathrm{d}s$, symmetry, positive semidefiniteness, strict positive definiteness under controllability of $(A, B)$, the continuous Lyapunov equation $A\Sigma + \Sigma A^\top = -B B^\top$, and the semigroup covariance identity $\Sigma(s+t) = \Sigma(s) + e^{sA}\Sigma(t)e^{sA^\top}$ (Section 2, Eq. (2.1)).
  - The stationary Gaussian law $\mu = \mathcal{N}(0, \Sigma)$ on $\mathbb{R}^d$, its strictly positive Lebesgue density, full topological support, uniqueness among stationary probability laws of the Ornstein–Uhlenbeck transition semigroup, the Markov transition kernel $\rho_t(x, \cdot) = \mathcal{N}(e^{At}x, \Sigma(t))$, Dirac evaluation at $t = 0$, Chapman–Kolmogorov composition $\rho_s \circ \rho_t = \rho_{s+t}$, stationarity $\rho_t \circ \mu = \mu$, and the mild-solution single-step transition law (Section 2).
  - Pointwise conditional-expectation Koopman action $(K^t f)(x) = \int_{\mathbb{R}^d} f(y)\,\rho_t(x, \mathrm{d}y)$ (Section 2, Eq. (2.2)), bounded linear extension to $L^2(\mu)$, strongly continuous contraction semigroup structure (`TauCeti.Semigroups.ContractionSemigroup`), and the Remark 2.2(a, b) Lyapunov solvability, $C = \alpha \Sigma^{1/2}$ construction, and invertible-$B$ rescaling results for Eq. (2.3) (Section 2, Remark 2.2).
- **Scalar RKHS inclusions, tensor products, and 1D Gaussian kernels (`RKHSInclusion.lean`)**:
  - The scalar kernel Loewner partial order $k_1 \preceq k_2$ (`Matrix.PosSemidef (k₂ - k₁)`), quadratic-form equivalence, scaling and pullback properties, set-theoretic and continuous RKHS embeddings $\mathbb{H}_1 \subset \mathbb{H}_2$ and $\mathbb{H}_1 \hookrightarrow \mathbb{H}_2$, Aronszajn's inclusion theorem (Appendix A, Theorem A.1), tensor-product (Appendix A, Eq. (A.1)) and finite-product kernel order monotonicity (Appendix A, Lemma A.2), and sharp one-dimensional Gaussian kernel inclusion bounds and strict non-inclusion for $\sigma_1 < \sigma_2$ (Section 3, Lemma 3.2 and converse).
- **Multi-dimensional Gaussian kernels, Loewner characterization, and convolutions (`GaussianKernels.lean`)**:
  - Multi-dimensional Gaussian kernels $k^C(x, y) = \exp(-\|C^{-1}(x - y)\|^2)$, strict positive definiteness for $C > 0$, reproducing kernel Hilbert spaces $\mathbb{H}_C$ and isotropic specializations $\mathbb{H}_\sigma$, the exact characterization $\mathbb{H}_{C_1} \hookrightarrow \mathbb{H}_{C_2} \iff C_1^2 \ge C_2^2$ with norm bound $(\det C_1 / \det C_2)^{1/2}$ (Section 3, Proposition 3.3 and Eq. (3.1)), the $2 \times 2$ counterexample to squaring monotonicity alongside operator monotonicity of square roots and operator antitonicity of inverses (Section 3, Remark 3.4), and the closed-form $L^2(\mathbb{R}^d)$ convolution of two Gaussian kernel sections (Section 3, Lemma 3.5).
- **Dense $L^2(\mu)$ embedding and propagated-covariance Koopman action (`PropagatedKoopman.lean`)**:
  - Injective, dense, continuous embedding $\iota_C : \mathbb{H}_C \to L^2(\mu)$ of operator norm at most $1$ (Section 3, Lemma 3.1) and bounded Koopman action $K^t : \mathbb{H}_C \to \mathbb{H}_{C_t}$ into the propagated-covariance RKHS with $C_t = [e^{-At}(C^2 + 2\Sigma(t))e^{-A^\top t}]^{1/2}$ and norm bound $\tau_t^{1/2}$ for $\tau_t = \det C / \det(C^2 + 2\Sigma(t))^{1/2}$ (Section 4, Proposition 4.1 and Eq. (4.1)).
- **Lyapunov matrix-inequality equivalence, main invariance theorem, corollaries, and remarks (`MainTheorem.lean`)**:
  - Equivalence $(\forall t \ge 0,\ C_t^2 \ge C^2) \iff \frac{1}{2}(A C^2 + C^2 A^\top) \le B B^\top$, Koopman invariance of $\mathbb{H}_C$ for all $t \ge 0$ with sharp norm bound $\|K^t f\|_C \le e^{t \cdot \mathrm{Tr}(-A)/2} \|f\|_C$ (Section 2, Theorem 2.1 and Eq. (2.3); Section 4, Proof of Theorem 2.1), isotropic and dissipative-drift specializations (Section 2, Corollary 2.3), the necessity observations connecting Koopman invariance of $\mathbb{H}_C$ to $\mathbb{H}_{0, C_t} \subset \mathbb{H}_C$ and $\mathbb{H}_{C_t} \hookrightarrow \mathbb{H}_C$ (Section 4, Remark 4.2), and an explicit underactuated ($m = 1 < d = 2$) joint non-vacuity witness.

## Module Mapping

| Source Item (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 2, Eqs. (2.1)–(2.2) | Controllability Gramians $\Sigma, \Sigma(t)$, stationary Gaussian measure $\mu$, Markov transition kernel $\rho_t$, and Koopman $C_0$-contraction semigroup on $L^2(\mu)$ | [`OrnsteinUhlenbeck.lean`](Papers/arxiv_2405_14429/OrnsteinUhlenbeck.lean) |
| Section 2, Remark 2.2 | Lyapunov solvability, $C = \alpha\Sigma^{1/2}$ construction, and invertible-$B$ rescaling for Eq. (2.3) | [`OrnsteinUhlenbeck.lean`](Papers/arxiv_2405_14429/OrnsteinUhlenbeck.lean) |
| Section 2 (kernel notation) | Kernel Loewner order $k_1 \preceq k_2$ and continuous RKHS embeddings $\mathbb{H}_1 \hookrightarrow \mathbb{H}_2$ | [`RKHSInclusion.lean`](Papers/arxiv_2405_14429/RKHSInclusion.lean) |
| Appendix A, Theorem A.1 | Aronszajn's inclusion theorem ($\mathbb{H}_1 \subset \mathbb{H}_2 \iff \mathbb{H}_1 \hookrightarrow \mathbb{H}_2$, norm bound $\iff k_1 \preceq c^2 k_2$) | [`RKHSInclusion.lean`](Papers/arxiv_2405_14429/RKHSInclusion.lean) |
| Appendix A, Eq. (A.1) & Lemma A.2 | Tensor-product kernel definition and Loewner order monotonicity (including finite products) | [`RKHSInclusion.lean`](Papers/arxiv_2405_14429/RKHSInclusion.lean) |
| Section 3, Lemma 3.2 | One-dimensional Gaussian kernel inclusion bounds for $\sigma_1 \ge \sigma_2 > 0$ and strict non-inclusion converse | [`RKHSInclusion.lean`](Papers/arxiv_2405_14429/RKHSInclusion.lean) |
| Section 2 (Gaussian kernels) | Multi-dimensional Gaussian kernels $k^C$, RKHSs $\mathbb{H}_C$, and isotropic specializations $\mathbb{H}_\sigma$ | [`GaussianKernels.lean`](Papers/arxiv_2405_14429/GaussianKernels.lean) |
| Section 3, Proposition 3.3 & Eq. (3.1) | Characterization $\mathbb{H}_{C_1} \hookrightarrow \mathbb{H}_{C_2} \iff C_1^2 \ge C_2^2$ with norm bound $(\det C_1 / \det C_2)^{1/2}$ | [`GaussianKernels.lean`](Papers/arxiv_2405_14429/GaussianKernels.lean) |
| Section 3, Remark 3.4 | $2 \times 2$ counterexample to squaring monotonicity, operator monotonicity of square roots, and operator antitonicity of inverses | [`GaussianKernels.lean`](Papers/arxiv_2405_14429/GaussianKernels.lean) |
| Section 3, Lemma 3.5 | Closed-form $L^2(\mathbb{R}^d)$ convolution integral of two Gaussian kernel sections | [`GaussianKernels.lean`](Papers/arxiv_2405_14429/GaussianKernels.lean) |
| Section 3, Lemma 3.1 | Injective, dense, continuous embedding $\iota_C : \mathbb{H}_C \to L^2(\mu)$ of operator norm at most $1$ | [`PropagatedKoopman.lean`](Papers/arxiv_2405_14429/PropagatedKoopman.lean) |
| Section 4, Proposition 4.1 & Eq. (4.1) | Propagated covariance $C_t$, norm factor $\tau_t$, and bounded Koopman map $K^t : \mathbb{H}_C \to \mathbb{H}_{C_t}$ | [`PropagatedKoopman.lean`](Papers/arxiv_2405_14429/PropagatedKoopman.lean) |
| Section 2, Theorem 2.1 & Eq. (2.3); Section 4 (Proof) | Equivalence $C_t^2 \ge C^2 \iff \frac{1}{2}(AC^2 + C^2A^\top) \le BB^\top$, Koopman invariance of $\mathbb{H}_C$, norm bound $\|K^t f\|_C \le e^{t \cdot \mathrm{Tr}(-A)/2} \|f\|_C$, and $d = 2, m = 1$ joint witness | [`MainTheorem.lean`](Papers/arxiv_2405_14429/MainTheorem.lean) |
| Section 2, Corollary 2.3 | Isotropic ($\frac{1}{2}(A + A^\top) \le \frac{1}{\sigma^2} B B^\top$) and dissipative-drift ($A + A^\top \le 0$) specializations for $\mathbb{H}_\sigma$ | [`MainTheorem.lean`](Papers/arxiv_2405_14429/MainTheorem.lean) |
| Section 4, Remark 4.2 | Necessity observations connecting $K^t \mathbb{H}_C \subset \mathbb{H}_C$ to $\mathbb{H}_{0, C_t} \subset \mathbb{H}_C$ and $\mathbb{H}_{C_t} \hookrightarrow \mathbb{H}_C$ | [`MainTheorem.lean`](Papers/arxiv_2405_14429/MainTheorem.lean) |
| Umbrella re-export | Re-exports all five modules under `namespace Papers.arxiv_2405_14429` | [`Papers/arxiv_2405_14429.lean`](Papers/arxiv_2405_14429/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2405_14429
lake exe module-system Papers.arxiv_2405_14429
```
