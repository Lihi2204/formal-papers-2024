# A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yao Yao, Qihang Lin, and Tianbao Yang, *A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional Optimization* (`arXiv:2411.14342v1`).

## Module Map

| Module | Source Reference | Contents |
| --- | --- | --- |
| [`Subdifferential.lean`](Papers/arxiv_2411_14342/Subdifferential.lean) | Section 3 (Preliminaries) | Primal Riesz-identified Fréchet regular subdifferential $\hat{\partial} f(x)$, Mordukhovich limiting subdifferential $\partial f(x)$, Lipschitz bounds, finite-dimensional nonemptiness, and quadratic Taylor remainder bounds |
| [`MoreauProximal.lean`](Papers/arxiv_2411_14342/MoreauProximal.lean) | Section 3 (Moreau Envelope & Proximal Map) | Real-valued Moreau envelope $f_\mu(x)$, proximal set $\mathrm{prox}_{\mu f}(x)$, subdifferential optimality $\mu^{-1}(x - \hat{x}) \in \partial f(\hat{x})$, and uniform finite-index sampling expectations |
| [`SmoothingCompositional.lean`](Papers/arxiv_2411_14342/SmoothingCompositional.lean) | Section 4 (Assumption 4.1, Lemma 4.2, Lemma 4.3, Lemma 4.4, Definition 4.5, Algorithm 1, Theorem 4.7) | Structural assumptions for $h(g(x))$, proximal subgradient & compactness bounds, compositional chain rule $\partial(h \circ g)(x) \subseteq \nabla g(x)^* \partial h(g(x))$, $(\delta, \varepsilon)$-chain-rule stationarity, SCGM trajectory existence, and $O(\varepsilon^{-4})$ iteration complexity |
| [`WeakConvexProximal.lean`](Papers/arxiv_2411_14342/WeakConvexProximal.lean) | Section 5 (Assumption 5.1, Lemma 5.2, Definition 5.3, Lemma 5.5, Eq. (19)) | Structural assumptions for $h_2(g_2(x)) - h_1(g_1(x))$, $(L\beta)$-weak convexity of $h \circ g$, nearly $\varepsilon$-critical points, proximal point Lipschitz bound $(1 - \mu\rho)^{-1}$, and $L_\mu$-smoothness of $f_\mu = f_{2,\mu} - f_{1,\mu}$ |
| [`ProxLinearDC.lean`](Papers/arxiv_2411_14342/ProxLinearDC.lean) | Section 5 (Lemma 5.6, Algorithm 2, Proposition 5.7, Theorem 5.8) | Linearized composite model, subproblem strong convexity and unique solvability, PAGM trajectory existence, one-step proximal contraction $(1 - tc)$, Lyapunov telescoping, and $O(\varepsilon^{-2})$ stochastic nearly $2\varepsilon$-criticality complexity |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2411_14342/ErrataCounterexamples.lean) | Sections 4–5 (Formalization notes & Non-Vacuity) | Non-degenerate instantiations on $(\mathbb{R}, \mathbb{R})$ with $h(y) = |y|$ and $g(x) = \sin x$, plus formal counterexamples to the three algebraic formalization notes in `arXiv:2411.14342v1` |

## Verification & Scope

- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: Formalizes all definitions, assumptions, lemmas, propositions, and theorems in Sections 3–5 of `arXiv:2411.14342v1` (Sections 1–2 contain introductory motivation and related-work discussion with no numbered theorems). Three minor algebraic/constant slips in the preprint's complexity proofs are amended in the formal statements and documented with compiling counterexamples in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical and algebraic formalization notes identified in Yao Yao, Qihang Lin, and Tianbao Yang, *A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional Optimization* (`arXiv:2411.14342v1`). Each item is accompanied by a compiling counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2411_14342/ErrataCounterexamples.lean) and its amended bound in the main formalization.

---

### 1. Descent Constant $C$ in Section 4, Equation (11) and Theorem 4.7

- **Source Location**: `arXiv:2411.14342v1`, Section 4, Theorem 4.7 (line 310) and Equation (11) (line 335).
- **Compiled Claim**: The preprint states the numerator constant $C$ in the average stationarity bound as
  $$C_{\text{paper}} = L_g^2 + \beta C_g + C_v L_g,$$
  where Lemma 4.3 defines $C_v = C_g + \sqrt{2\mu\left(\sup_x h(g(x)) - \underline{h}\right)}$ (written with $\max_x$ in the preprint).
- **Note**: In deriving Equation (11), bounding the second-order Taylor remainder $\|g(u) - g(x_k) - \nabla g(x_k)(u - x_k)\| \le \frac{\beta}{2}\|u - x_k\|^2$ for $x \mapsto \frac{1}{\mu} v(g(x_k))^\top g(x)$ uses the Jacobian Lipschitz constant $\beta$ of $\nabla g$, not the function Lipschitz constant $L_g$ of $g$. Thus $G(x)$ is $\frac{C_v \beta}{\mu}$-weakly convex rather than $\frac{C_v L_g}{\mu}$-weakly convex, and substituting into the descent inequality yields $C_v \beta$ rather than $C_v L_g$, so the true constant is
  $$C_{\text{true}} = L_g^2 + \beta C_g + C_v \beta.$$
  Whenever $C_v > 0$ and $\beta > L_g$, $C_{\text{paper}} < C_{\text{true}}$.
- **Counterexample and formalization**:
  - Formalized in `erratum_eq13_paper_const_lt_true_const` and `erratum_eq13_sin2x_counterexample` (`ErrataCounterexamples.lean`): taking $E = F = \mathbb{R}$, $h(y) = |y|$ ($L_h = 1$, $\underline{h} = 0$), $g(x) = \sin(2x)$ ($L_g = 2$, $\beta = 4$, $C_g = 1$), and $\mu = 1$ satisfies Assumption 4.1 (`IsCompositionalObj`) with $\beta = 4 > 2 = L_g$. Lemma 4.3's bound (`proximalBoundConst`) gives $C_v = 1 + \sqrt{2} > 0$, yielding $C_{\text{paper}} = 10 + 2\sqrt{2} < 12 + 4\sqrt{2} = C_{\text{true}}$ by `erratum_eq13_paper_const_lt_true_const`; `erratum_eq13_sin2x_counterexample` certifies Assumption 4.1 for $(|y|, \sin(2x))$, illustrates the strict constant gap at the positive value $C_v = 2$ ($12 < 16$), and proves that the second-order Taylor remainder $|g(1) - g(0) - g'(0)\cdot 1| = 2 - \sin 2 > 1 = \frac{L_g}{2}\cdot 1^2$.
  - `scgm_stochastic_stationary` (`SmoothingCompositional.lean`) proves the sharp bound with $C_{\text{true}} = L_g^2 + \beta C_g + C_v \beta$, and `scgm_stochastic_stationary_paper_const` deduces the preprint's formula $C_{\text{paper}}$ under the additional hypothesis $\beta \le L_g$.

---

### 2. Step-Size Upper Bound on $\gamma$ in Section 5, Theorem 5.8

- **Source Location**: `arXiv:2411.14342v1`, Section 5, Theorem 5.8 (line 686) and proof lines 729–745.
- **Compiled Claim**: The preprint sets
  $$\gamma \le \min\left\{\frac{1}{4L_\mu},\, \sqrt{\frac{t^3 c^4 \mu^3}{48(1 - t^2 c^2)}}\right\}$$
  where $c = \mu^{-1} - \rho$ and $\rho = L\beta$.
- **Note**: In line 729 of the proof, Lemma 5.5 ($\|x_i^*(z^{k-1}) - x_i^*(z^k)\| \le \sigma \|z^{k-1} - z^k\|$ with $\sigma = (\mu c)^{-1}$) is applied to the **squared** norm $\|x_i^*(z^{k-1}) - x_i^*(z^k)\|^2$. Squaring the Lipschitz bound produces $\sigma^2 = (\mu c)^{-2}$, whereas lines 729–745 retain only a single power $\sigma = (\mu c)^{-1}$. Solving $\frac{1 - \theta^2}{\theta} \sigma^2 \frac{\gamma^2}{\mu^2} 2(1 + \alpha) \le \frac{\theta^2}{3}$ with $\alpha = 7$ and $\theta = tc$ yields
  $$\gamma^2 \le \frac{\theta^3 \mu^2}{48(1 - \theta^2)\sigma^2} = \frac{t^3 c^5 \mu^4}{48(1 - t^2 c^2)},$$
  which has an extra factor of $\mu c = 1 - \mu\rho < 1$ inside the square root whenever $\rho > 0$.
- **Counterexample and formalization**:
  - Formalized in `erratum_thm56_gamma_true_lt_paper` (`ErrataCounterexamples.lean`, corresponding to Theorem 5.8): for every $\rho > 0$ and admissible $(\mu, t)$, $\sqrt{t^3 c^5 \mu^4 / (48(1 - t^2 c^2))} < \sqrt{t^3 c^4 \mu^3 / (48(1 - t^2 c^2))}$, so the preprint's range permits $\gamma$ values that violate the Lyapunov contraction step.
  - `pagm_stochastic_nearly_critical` (`ProxLinearDC.lean`) uses the corrected upper bound $\sqrt{t^3 c^5 \mu^4 / (48(1 - t^2 c^2))}$.

---

### 3. Iteration Complexity Constant $96\mu^2 C / \gamma$ vs. $128\mu^2 C / \gamma$ in Section 5, Theorem 5.8

- **Source Location**: `arXiv:2411.14342v1`, Section 5, Theorem 5.8 proof, Equation (32) (lines 816–818) and line 819.
- **Compiled Claim**: From Equation (32) (lines 816–818),
  $$\mathbb{E}[\Delta_\tau + \delta_\tau] \le \frac{1}{K}\left(\frac{147\delta_0}{\theta^2} + 7\Delta_0 + 392\mu C_1 + \frac{32\mu^2 C}{\gamma}\right),$$
  line 819 sets
  $$K = \max\left\{\frac{704\delta_0}{\theta^2},\, 28\Delta_0,\, 1568\mu C_1,\, \frac{96\mu^2 C}{\gamma}\right\}\frac{1}{\mu^2 \varepsilon^2}$$
  to make each of the four terms in the sum at most $\frac{1}{4}\mu^2 \varepsilon^2$.
- **Note**: Multiplying the fourth term $\frac{32\mu^2 C}{\gamma}$ by $4$ gives $4 \times 32 = 128$, i.e., $\frac{128\mu^2 C}{\gamma}$, rather than $\frac{96\mu^2 C}{\gamma}$ ($3 \times 32 = 96$). (Similarly, $4 \times 147 = 588 \le 704$, whereas $96 < 128$ is strictly smaller than required.)
- **Counterexample and formalization**:
  - Formalized in `erratum_thm56_const_96_lt_128` (`ErrataCounterexamples.lean`, corresponding to Theorem 5.8): for all $\mu, C, \gamma > 0$, $96\mu^2 C / \gamma < 128\mu^2 C / \gamma$.
  - `pagm_stochastic_nearly_critical` (`ProxLinearDC.lean`) uses the corrected fourth branch $128\mu^2 C / \gamma$.

## Source & Attribution

- **Title**: *A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional Optimization*
- **Authors**: Yao Yao, Qihang Lin, and Tianbao Yang
- **Identifier & URL**: `arXiv:2411.14342v1` (<https://arxiv.org/abs/2411.14342>)
- **Copyright Notice**: Copyright © 2024 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), available at <https://creativecommons.org/licenses/by/4.0/> (Legal Code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint; mathematical statements and proofs were translated into Lean 4 and corrected where noted in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by the original authors or licensors is implied.
