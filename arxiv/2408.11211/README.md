# Approximation of the Proximal Operator of the $\ell_\infty$ Norm Using a Neural Network

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kathryn Linehan and Radu Balan, *Approximation of the Proximal Operator of the $\ell_\infty$ Norm Using a Neural Network* (`arXiv:2408.11211v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record a hypothesis omission identified while formalizing Kathryn Linehan and Radu Balan, *Approximation of the Proximal Operator of the $\ell_\infty$ Norm Using a Neural Network* (`arXiv:2408.11211v1`), together with minor boundary conventions resolved in the Lean 4 formalization.

### 1. Non-Negativity Guard in Theorem 4.1

- **Source location**: `main.tex`, Theorem 4.1 (`main.tex:290–293`) and Appendix D (`main.tex:748–763`), `arXiv:2408.11211v1`.
- **Published statement**: For $\alpha > 0$, $\mu \in \mathbb{R}$, and $\mathbf{x} \in \mathbb{R}^m$ with $\|\mathbf{x}\|_1 > \alpha$, if $\tau = \|\mathbf{prox}_{\alpha \|\cdot\|_\infty}(\mathbf{x})\|_\infty$, then
  $$\|\mathbf{prox}_{\|\cdot\|_\infty}(|\mathbf{x}|/\alpha + \mu)\|_\infty = \tau/\alpha + \mu.$$
- **Note**: The proof in Appendix D defines $\widehat{\mathbf{x}} = |\mathbf{x}|/\alpha + \mu$ and $\widehat{\mathbf{s}} = \mathbf{s}/\alpha + \mu$ (where $\mathbf{s}$ is a non-increasing permutation of $|\mathbf{x}|$ with sentinel $\mathbf{s}_{m+1} = 0$) and applies Algorithm 1 directly to $\widehat{\mathbf{s}}$. That step implicitly assumes that all entries of $\widehat{\mathbf{x}}$ remain non-negative (so $|\widehat{\mathbf{x}}| = \widehat{\mathbf{x}}$ in the same sorted order) and that $\tau/\alpha + \mu \ge 0$ (as well as $\tau/\alpha + \mu > 0$ when $i = m$, where the true sentinel is $0$ rather than $\mathbf{s}_{m+1}/\alpha + \mu = \mu$). For negative shifts $\mu < 0$ large enough to flip the signs of entries in $|\mathbf{x}|/\alpha + \mu$ or to make $\tau/\alpha + \mu < 0$, the identity fails.
- **Concrete counterexample**: Take $m = 2$, $\alpha = 1$, $\mathbf{x} = (4, 1) \in \mathbb{R}^2$, and $\mu = -5/2$.
  1. We have $\|\mathbf{x}\|_1 = 5 > 1 = \alpha$, and $\mathbf{s} = (4, 1, 0)$ yields $\tau = \|\mathbf{prox}_{\|\cdot\|_\infty}(\mathbf{x})\|_\infty = (4 - 1)/1 = 3 \in (1, 4]$, so $\tau/\alpha + \mu = 3 - 5/2 = 1/2$.
  2. On the other hand, $\widehat{\mathbf{x}} = |\mathbf{x}|/\alpha + \mu = (3/2, -3/2)$ has $|\widehat{\mathbf{x}}| = (3/2, 3/2)$ and $\|\widehat{\mathbf{x}}\|_1 = 3 > 1$, so $\|\mathbf{prox}_{\|\cdot\|_\infty}(\widehat{\mathbf{x}})\|_\infty = (3/2 + 3/2 - 1)/2 = 1 \neq 1/2$.
- **Lean formalization**:
  - Counterexample proved in `Papers.arxiv_2408_11211.tau_linop_counterexample` and `Papers.arxiv_2408_11211.not_tau_linop_unrestricted` (`Papers/arxiv_2408_11211/NeuralApproxAndInvariance.lean`).
  - Amended statements proved in `Papers.arxiv_2408_11211.tau_affine_equivariance_of_nonneg` (assuming $\forall k,\, 0 \le |\mathbf{x}_k|/\alpha + \mu$ and $0 \le \tau/\alpha + \mu$) and `Papers.arxiv_2408_11211.tau_affine_equivariance` (assuming $0 \le \mu$, which covers the scaling step $\mu = 0$ in `tau_scale_equivariance`).

### 2. Boundary Conventions Resolved in Formalization

1. **Minimal minimizer at $\alpha = 0$ in Theorem 3.1 (`main.tex:118–125`)**:
   When $\alpha = 0$, the reduced objective $\psi(t) = \frac{1}{2}\sum_{k \in I_t}(|\mathbf{x}_k| - t)^2$ vanishes identically on $[\|\mathbf{x}\|_\infty, \infty)$. Consistent with Appendix A (`main.tex:641`, selecting the smallest $t \ge 0$ attaining the minimum), `optTau` is defined as $\inf \{t \ge 0 \mid \psi(t) = \min_{s \ge 0} \psi(s)\}$, which equals the unique minimizer for $\alpha > 0$ and equals $\|\mathbf{x}\|_\infty$ for $\alpha = 0$.
2. **Strict block-length bound $j < r$ in Lemma C.1 (`main.tex:703–709`)**:
   When $\alpha > 0$ and $\tau = \mathbf{s}_r = (\sum_{k=1}^r \mathbf{s}_k - \alpha)/r$ with $\mathbf{s}_r = \mathbf{s}_{r-1} = \cdots = \mathbf{s}_{r-(j-1)}$, all $r$ entries cannot be equal (otherwise $\tau = \mathbf{s}_r - \alpha/r < \mathbf{s}_r$), so $j < r$ holds automatically and every denominator $r - d$ for $d \le j$ is strictly positive. `lem_repeat_t` establishes $j < r$ explicitly alongside the repeated-peeling identities.
3. **Real odd roots in Algorithm 3 (`main.tex:314–341`)**:
   For odd moment orders $j \ge 3$, the centered empirical moment $\frac{1}{m}\sum_{i=1}^m \widehat{\mathbf{x}}_i^j$ can be negative; `realNthRoot` defines $\sqrt[j]{z} = \mathrm{sgn}(z)\,|z|^{1/j}$ on all of $\mathbb{R}$.

## Source & Attribution

- **Title**: *Approximation of the Proximal Operator of the $\ell_\infty$ Norm Using a Neural Network*
- **Author(s)**: Kathryn Linehan, Radu Balan
- **Copyright**: Copyright © 2024 Kathryn Linehan, Radu Balan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11211 (`arXiv:2408.11211v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical theorems, lemmas, and algorithmic correctness results in `arXiv:2408.11211v1`:

- **Variational reduction and 1D objective calculus (Section 3 & Appendix A)**: reduction of $\mathbf{prox}_{\alpha \|\cdot\|_\infty}(\mathbf{x}) = \arg\min_{\mathbf{y} \in \mathbb{R}^m} \left(\frac{1}{2}\|\mathbf{y} - \mathbf{x}\|_2^2 + \alpha \|\mathbf{y}\|_\infty\right)$ to coordinatewise clamping $\sigma_\tau(\mathbf{x}_k)$ and 1D minimization of $\psi(t)$; continuity of $\psi$ on $[0, \infty)$ (Lemma A.1), $\mathcal{C}^1$ differentiability on $(0, \infty)$, strict convexity on $[0, \|\mathbf{x}\|_\infty]$, attainment $\tau \le \|\mathbf{x}\|_\infty$, and the zero-threshold characterization $\tau = 0 \iff \|\mathbf{x}\|_1 \le \alpha$ (Theorem 3.1).
- **Exact algorithms and Moreau decomposition (Section 3, Appendix B & Appendix C)**: exactness of the sorting-based threshold algorithm (Algorithm 1), repeated-entry prefix-average invariance (Lemma C.1), equality of the $\ell_\infty$-proximal and $\alpha$-simplex projection thresholds $\tau = \tau_{\text{simplex}}$ (Theorem 3.2), Moreau decomposition identities connecting $\mathbf{prox}_{\alpha \|\cdot\|_\infty}(\mathbf{x})$ to the variational Euclidean projections onto the simplex (`BoxProjection.boxSimplexProj`) and the $\ell_1$ ball (`l1BallProj`, proved equivalent to Condat's simplex-projection formula in `l1BallProj_eq_condat`), and correctness of the pivot-based divide-and-conquer threshold algorithm (Algorithm 5) for arbitrary valid pivot selectors.
- **Invariance, continuity, preprocessing, and neural network realizations (Section 4, Appendix D & Appendix E)**: affine equivariance of $\tau$ under non-negative shifts (Theorem 4.1, with a formal counterexample to unrestricted negative shifts documented in `## Formalization Notes`), $1$-Lipschitz continuity of $\mathbf{x} \mapsto \tau(|\mathbf{x}|)$ (Theorem 4.2), zero-padding invariance (Theorem 4.3), permutation and positive-scaling invariance of moment-based preprocessing (Algorithm 3, for all $k \ge 0$), zero-padding invariance of vanilla preprocessing (Algorithm 4), feedforward ReLU network realizations (`NeuralNetwork.ANN`) matching the paper's architectures, and non-negativity of relative proximal and objective errors.

Every mathematical definition, lemma, theorem, and algorithm in Sections 1–4 and Appendices A–E is formalized completely; the empirical portions of Section 4.2 and Appendix F report PyTorch numerical experiments, training curves, saliency plots, and wall-clock benchmarks.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2408_11211/Defs.lean` | Norms (`l1Norm`, `linftyNorm`), proximal objective (`proxObj`, `IsProxLinfty`), soft-clipping (`sigmaClamp`, `vecSigmaClamp`), 1D objective (`psi`, `optTau`, `proxLinfty`), sorted sequences, variational $\ell_1$-ball projection (`l1Ball`, `l1BallProj`), and Algorithms 1–5. |
| `Papers/arxiv_2408_11211/PsiProperties.lean` | Continuity of $\psi$ (Lemma A.1), $\mathcal{C}^1$ regularity, strict convexity, and $\tau$ characterization (Theorem 3.1), and global optimality/uniqueness of `proxLinfty` (Equations (1)–(3)). |
| `Papers/arxiv_2408_11211/AlgorithmsAndMoreau.lean` | Exactness of Algorithm 1 (`algBaseMin_eq_proxLinfty`), repeated-entry invariance (Lemma C.1), threshold equality with simplex projection (Theorem 3.2), Condat equivalence (`l1BallProj_eq_condat`) and Moreau decomposition identities, and divide-and-conquer correctness (Algorithm 5). |
| `Papers/arxiv_2408_11211/NeuralApproxAndInvariance.lean` | Repaired affine equivariance and counterexample (Theorem 4.1), $1$-Lipschitz continuity (Theorem 4.2), zero-padding invariance (Theorem 4.3), preprocessing invariances (Algorithms 3–4), ReLU network realizations (`NeuralNetwork.ANN`), and relative error bounds. |
| `## Formalization Notes` | Statement discrepancy in Theorem 4.1 with counterexample, plus formalization notes on boundary conventions. |

## Source-to-Lean Correspondence

| Source Item (`arXiv:2408.11211v1`) | Lean Declaration(s) (`Papers.arxiv_2408_11211.*`) |
|:--- |:--- |
| Equations (1)–(3) (`main.tex:73–115`) | `proxObj`, `sigmaClamp`, `vecSigmaClamp`, `optTau`, `proxLinfty`, `norm_vecSigmaClamp_sub_sq_le`, `proxObj_vecSigmaClamp_eq_psi`, `proxLinfty_isProxLinfty`, `proxLinfty_unique`, `linftyNorm_proxLinfty` |
| Lemma A.1 (`main.tex:574–577`) | `continuous_psi`, `continuousOn_psi` |
| Theorem 3.1 (`main.tex:118–125`) | `psi_eq_activeSet_sum`, `hasDerivAt_psi`, `contDiffOn_psi`, `strictMonoOn_deriv_psi`, `strictConvexOn_psi`, `optTau_le_linftyNorm`, `optTau_eq_zero_iff`, `unique_isMinOn_psi_of_pos`, `hasDerivAt_psi_optTau_eq_zero` |
| Algorithm 1 (`main.tex:133–167`) | `algBaseMinTau`, `algBaseMin`, `algBaseMinTau_eq_optTau`, `algBaseMin_eq_proxLinfty`, `algBaseMin_isProxLinfty` |
| Lemma C.1 (`main.tex:703–709`) | `lem_repeat_t` |
| Theorem 3.2 (`main.tex:222–225`) | `thm_same_t`, `algBaseMinTau_eq_algSimplexTau` |
| Algorithm 2 & Moreau decomposition (Sections 2–3, `main.tex:85–92, 170–218`) | `algSimplexTau`, `algSimplexProj`, `simplexProj`, `l1Ball`, `l1BallProj`, `l1BallProj_mem`, `isMinOn_half_norm_sq_l1BallProj`, `l1BallProj_eq_condat`, `algSimplexProj_eq_simplexProj`, `proxLinfty_eq_moreau_simplex`, `proxLinfty_eq_sub_l1BallProj`, `proxLinfty_eq_moreau_l1Ball`, `optTau_eq_mul_algSimplexTau_unit`, `simplexProj_unit_sum_eq_one` |
| Theorem 4.1 (`main.tex:290–293`) | `tau_affine_equivariance_of_nonneg`, `tau_affine_equivariance`, `tau_scale_equivariance`, `tau_linop_counterexample`, `not_tau_linop_unrestricted` |
| Theorem 4.2 (`main.tex:301–304`) | `lipschitzWith_optTau`, `continuous_optTau`, `continuous_optTau_absVec` |
| Theorem 4.3 (`main.tex:408–411`) | `optTau_zeroPad`, `proxLinfty_zeroPad` |
| Algorithms 3–4, Tables 1 and 3, Section 4.2.2 (`main.tex:314–476`) | `algFeaturesPre`, `algFeaturesPre_isNone_iff`, `algFeaturesPre_centered_sum_zero`, `algFeaturesPre_recover_tau`, `algFeaturesPre_zero_moments_log`, `algFeaturesPre_perm_invariant`, `algFeaturesPre_scale_invariant`, `algVanillaPre`, `algVanillaPre_zeroPad_invariant`, `algVanillaPre_recover_tau`, `IsFeatureApproxANN`, `IsVanillaApproxANN`, `proxRelError_nonneg`, `objRelError_nonneg` |
| Algorithm 5 (Appendix B, `main.tex:652–690`) | `algDivideConquerTau`, `algDivideConquer`, `algDivideConquerTau_eq_optTau`, `algDivideConquer_eq_proxLinfty`, `algDivideConquer_isProxLinfty` |
