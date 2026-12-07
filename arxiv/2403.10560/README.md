# Holographic Phase Retrieval via Wirtinger Flow: Cartesian Form with Auxiliary Amplitude (`arXiv:2403.10560v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`arXiv:2403.10560v3`) during formalization in Lean 4, together with formal counterexamples on genuine domain carriers in [`Counterexamples.lean`](Papers/arxiv_2403_10560/Counterexamples.lean) and sharp amended theorems in [`WirtingerGradient.lean`](Papers/arxiv_2403_10560/WirtingerGradient.lean) and [`GeometryAndBounds.lean`](Papers/arxiv_2403_10560/GeometryAndBounds.lean).

---

### 1. Scalar Prefactor in the Wirtinger Gradient (Eqs. (27), (37), and (39), Appendix A)

- **Compiled location**: Section 3.1 (referencing Eq. (39)) and Appendix A (Eq. (27), Eq. (37), and Eq. (39)).
- **Statement in source**: Starting from the empirical loss (Eq. (9))
  $$L(\boldsymbol{c}) = \frac{1}{8 N^2} \sum_{m=0}^{M-1} \left( |p_m(\boldsymbol{c})|^2 - |i_m|^2 \right)^2,$$
  Eq. (27) states
  $$\frac{\partial}{\partial \bar{c}_n} L = \frac{1}{2 N^2} \sum_{m=0}^{M-1} \left( |p_m(\boldsymbol{c})|^2 - |i_m|^2 \right) \frac{\partial}{\partial \bar{c}_n} |p_m(\boldsymbol{c})|^2,$$
  and Eq. (39) states
  $$\frac{\partial L(\boldsymbol{c})}{\partial \bar{c}_n} = \frac{i}{2 N^2} \frac{1}{|c_n|} \frac{c_n}{|c_n|} \operatorname{Im}\!\left[ \sum_{m=0}^{M-1} \left( |p_m(\boldsymbol{c})|^2 - |i_m|^2 \right) p_m(\boldsymbol{c}) \bar{w}_{mn} \frac{\bar{c}_n}{|\bar{c}_n|} \right].$$
- **Mathematical issue**: Differentiating $\frac{1}{8 N^2} (|p_m(\boldsymbol{c})|^2 - |i_m|^2)^2$ with respect to $\bar{c}_n$ yields an outer factor $\frac{2}{8 N^2} = \frac{1}{4 N^2}$ (not $\frac{1}{2 N^2}$ as written in Eq. (27)), and Lemma 1 (Eq. (19)) and Lemma 2 (Eq. (23)) introduce an additional factor of $\frac{1}{2}$ each:
  $$\frac{1}{4 N^2} \left( p_m \bar{w}_{mn} \frac{\bar{c}_n}{2 |c_n|} - \bar{p}_m w_{mn} \frac{c_n}{2 |c_n|} \right) = \frac{1}{8 N^2} \left( z - \bar{z} \right) = \frac{i}{4 N^2} \operatorname{Im}\!\left( p_m(\boldsymbol{c}) \bar{w}_{mn} \frac{\bar{c}_n}{|c_n|} \right),$$
  where $z = p_m(\boldsymbol{c}) \bar{w}_{mn} \bar{c}_n / |c_n|$ and $z - \bar{z} = 2 i \operatorname{Im}(z)$. Thus Eqs. (27) and (39) overstate the true partial Wirtinger derivative by a factor of $2$.
- **Formal counterexample**: [`erratum_grad_prefactor_counterexample`](Papers/arxiv_2403_10560/Counterexamples.lean) constructs $N = 2, M = 1$, $w = \begin{pmatrix} 1 & 1 \end{pmatrix}$, $i = (0)$, and $\boldsymbol{c} = (1, i)$, for which the true conjugate Wirtinger derivative `coordConjWirtinger (cartLoss w i) c 0` equals $i / 8$ (`cartGradExact w i c 0`), whereas the paper's formula `cartGradPaper w i c 0` evaluates to $i / 4 \neq i / 8$.
- **Amended formalization**: [`coordConjWirtinger_cartLoss`](Papers/arxiv_2403_10560/WirtingerGradient.lean) proves the exact identity $\partial L(\boldsymbol{c}) / \partial \bar{c}_n = \text{cartGradExact } w\, i\, \boldsymbol{c}\, n$ with prefactor $\frac{i}{4 N^2}$, while `cartGradPaper_eq_two_mul_cartGradExact` records the exact factor-of-2 relation.

---

### 2. Stationary-Point Degeneracy in Theorem 1 (Eq. (12))

- **Compiled location**: Section 3.2, Theorem 1 (Eq. (12)).
- **Statement in source**: Theorem 1 asserts unconditionally for every $n \in \{0, \dots, N-1\}$ that
  $$\arg\!\left(\frac{\partial}{\partial \bar{c}_n} L(\boldsymbol{c}[\tau])\right) = \arg(c_n[\tau]) \pm \frac{\pi}{2}.$$
- **Mathematical issue**: Whenever the partial gradient vanishes ($\partial L(\boldsymbol{c}[\tau]) / \partial \bar{c}_n[\tau] = 0$, e.g. at any global minimizer where $|p_m(\boldsymbol{c})|^2 = |i_m|^2$), the complex argument $\arg(0) = 0$ is degenerate and need not equal $\arg(c_n[\tau]) \pm \pi / 2$ (for instance when $c_n[\tau] = 1$, so $\arg(c_n[\tau]) = 0$ and $0 \neq \pm \pi / 2$).
- **Formal counterexample**: [`erratum_thm1_stationary_counterexample`](Papers/arxiv_2403_10560/Counterexamples.lean) constructs $N = M = 2$, $w = \text{unitaryDftKernel } 2$, $i = p(\boldsymbol{C})$ for $\boldsymbol{C} = (1, 1)$, and the global minimizer $\boldsymbol{c} = (1, 1)$, proving `cartLoss w i c = 0`, `cartGradExact w i c 0 = 0`, and $\arg(\partial L / \partial \bar{c}_0) = 0 \neq \arg(c_0) \pm \pi/2$ in both $\mathbb{R}$ and $\mathbb{R} / 2\pi\mathbb{Z}$ (`Real.Angle`).
- **Amended formalization**: In [`GeometryAndBounds.lean`](Papers/arxiv_2403_10560/GeometryAndBounds.lean), `re_star_mul_cartGradExact` and `self_mul_star_grad_add_star_mul_grad` prove the algebraic orthogonality $\operatorname{Re}(\bar{c}_n \frac{\partial L}{\partial \bar{c}_n}) = 0$ unconditionally, while `arg_cartGradExact_div_eq_pi_div_two` and `arg_cartGradExact_coe_angle` establish the phase identity $\arg(\partial L / \partial \bar{c}_n) = \arg(c_n) \pm \pi/2$ under the explicit non-degeneracy hypotheses $c_n \neq 0$ and $\partial L(\boldsymbol{c}) / \partial \bar{c}_n \neq 0$.

---

### 3. Unitary DFT Normalization Required in Theorem 2 (Eq. (13)) and Appendix B

- **Compiled location**: Section 3.2, Theorem 2 (Eq. (13)) and Appendix B (specifically Eq. (45) and Eqs. (44)–(48)).
- **Statement in source**: Under far-field Fraunhofer propagation ($z = \infty$) with target intensity $|i_m|^2 = |p_m(\boldsymbol{C})|^2$, Theorem 2 states
  $$\left| \frac{\partial}{\partial \bar{c}_n} L(\boldsymbol{c}[\tau]) \right| \le \frac{1}{|c_n[\tau]|}.$$
  Appendix B writes the Wiener–Khinchin relation (Eq. (45))
  $$|p_m|^2 = \sum_{n=0}^{N-1} w_{mn} (\bar{\boldsymbol{h}} * \boldsymbol{h})_n$$
  and passes from Eq. (44) to Eq. (47) (bounded in Eq. (48))
  $$\frac{1}{2 N^2} \frac{1}{|c_n|} \left| \sum_{m=0}^{M-1} |p_m(\boldsymbol{c})|^2 p_m(\boldsymbol{c}) \bar{w}_{mn} - \sum_{m=0}^{M-1} |i_m|^2 p_m(\boldsymbol{c}) \bar{w}_{mn} \right| = \frac{1}{2 N^2} \frac{1}{|c_n|} \left| (\bar{\boldsymbol{h}} * \boldsymbol{h} * \boldsymbol{h})_n - (\bar{\boldsymbol{H}} * \boldsymbol{H} * \boldsymbol{h})_n \right|$$
  treating $\bar{w}_{mn}$ directly as the inverse Fourier transform.
- **Mathematical issue**: For the unnormalized DFT kernel $w_{mn} = e^{-2\pi i m n / N}$ (`unnormalizedDftKernel N`), Eq. (45) holds without prefactor, so $\sum_{m=0}^{N-1} |p_m(\boldsymbol{c})|^2 = N \sum_{n=0}^{N-1} |h_n(c_n)|^2 = N^2$, but the inverse DFT satisfies $\sum_{m=0}^{N-1} \mathrm{DFT}(x)_m \bar{w}_{mn} = N x_n$ rather than $x_n$. Omitting the $1/N$ inverse-DFT factor in Eq. (47) drops a factor of $N$, so the true upper bound under unnormalized DFT propagation scales as $\frac{N}{2 |c_n|}$ (`norm_cartGradExact_le_unnormalized_dft`), which exceeds $1 / |c_n|$ for $N \ge 3$. Conversely, for a square ($M = N$) **unitary** DFT kernel $w_{mn} = N^{-1/2} e^{-2\pi i m n / N}$ (`unitaryDftKernel N`), $\sum_{m=0}^{N-1} |p_m(\boldsymbol{c})|^2 = \sum_{n=0}^{N-1} |h_n(c_n)|^2 = N$ and $|p_m(\boldsymbol{c})|^2 = N^{-1/2} \sum_{n=0}^{N-1} w_{mn} (\bar{\boldsymbol{h}} * \boldsymbol{h})_n$, which cancels the $N$ factor in $\sum_{m=0}^{N-1} \widehat{x}_m \bar{w}_{mn} = x_n$ and yields the sharper bound $\frac{1}{2 N |c_n|} \le \frac{1}{|c_n|}$.
- **Formal counterexample**: [`erratum_unnormalized_dft_bound_counterexample`](Papers/arxiv_2403_10560/Counterexamples.lean) constructs $N = M = 16$ with `w = unnormalizedDftKernel 16`, realizable target intensity $i = p(\boldsymbol{C})$ for $C_k = 1$, and unit-modulus iterate $c_k = 1$ ($k < 8$), $c_k = i$ ($k \ge 8$), proving $1 / |c_0| = 1 < |\partial L(\boldsymbol{c}) / \partial \bar{c}_0|$.
- **Amended formalization**: [`norm_cartGradExact_le_unitary_dft`](Papers/arxiv_2403_10560/GeometryAndBounds.lean) (and [`norm_cartGradPaper_le_unitary_dft`](Papers/arxiv_2403_10560/GeometryAndBounds.lean)) proves the sharp bound $|\partial L(\boldsymbol{c}) / \partial \bar{c}_n| \le \frac{1}{2 N |c_n|} \le \frac{1}{|c_n|}$ under `w = unitaryDftKernel N` (`M = N`, `[NeZero N]`).

## Source & Attribution

- **Title**: *Holographic Phase Retrieval via Wirtinger Flow: Cartesian Form with Auxiliary Amplitude*
- **Author(s)**: Ittetsu Uchiyama, Chihiro Tsutake, Keita Takahashi, Toshiaki Fujii
- **Copyright**: Copyright © 2024 Ittetsu Uchiyama, Chihiro Tsutake, Keita Takahashi, Toshiaki Fujii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10560 (`arXiv:2403.10560v3`); DOI: https://doi.org/10.1364/OE.523855; Optics Express 32 (2024) 20600-20617
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework, definitions, lemmas, theorems, corollary, and FFT-based algorithm in `arXiv:2403.10560v3`, all enclosed in `namespace Papers.arxiv_2403_10560`.

In phase-only computer-generated holography (CGH), Wirtinger flow in polar form (WFPF) optimizes phase angles $\boldsymbol{\phi} \in \mathbb{R}^N$ directly on a circle of fixed amplitude $A$, whereas Wirtinger flow in Cartesian form with auxiliary amplitude (WFCF) parameterizes the unit-modulus hologram via $h_n(c_n) = c_n / |c_n|$ for $c_n \in \mathbb{C} \setminus \{0\}$. Every gradient step of WFCF is orthogonal to the current complex iterate $c_n[\tau]$, increasing the auxiliary amplitude $|c_n[\tau]|$ monotonically and thereby inducing an adaptive decay of the effective angular step size without manual step-size scheduling.

## Module Map

- [`Papers/arxiv_2403_10560.lean`](Papers/arxiv_2403_10560/) — Top-level umbrella importing and re-exporting all modules below.
- [`Papers/arxiv_2403_10560/PolarForm.lean`](Papers/arxiv_2403_10560/PolarForm.lean) — Polar-form hologram (Eq. (1)), linear wavefront propagation (Eq. (2)), empirical intensity loss (Eq. (4)), exact angular partial derivative and WFPF iteration (Eq. (5)), and auxiliary-amplitude hologram (Eq. (7)) from Sections 2 and 3.1.
- [`Papers/arxiv_2403_10560/WirtingerGradient.lean`](Papers/arxiv_2403_10560/WirtingerGradient.lean) — Cartesian-form hologram (Eq. (8)), equivalence with polar and auxiliary-amplitude holograms, scaled empirical loss (Eq. (9)), partial conjugate Wirtinger derivative (Definition 1, Eq. (10)), Lemmas 1–2 (Eqs. (19) and (23)), exact gradient derivation (Eq. (39)), and angular gradient alignment (Remark 1) from Section 3.1 and Appendix A.
- [`Papers/arxiv_2403_10560/GeometryAndBounds.lean`](Papers/arxiv_2403_10560/GeometryAndBounds.lean) — WFCF update rule (Eq. (11)), orthogonality and phase theorem (Theorem 1, Eq. (12)), monotone amplitude growth and convergence (Corollary 1, Eq. (14); Remarks 2 and 5), far-field gradient upper bound via discrete Young inequalities and Wiener–Khinchin autocorrelation (Theorem 2, Eq. (13); Appendix B), and FFT-based implementation (Algorithm 1).
- [`Papers/arxiv_2403_10560/Counterexamples.lean`](Papers/arxiv_2403_10560/Counterexamples.lean) — Joint intended-domain non-vacuity witness (`joint_intended_domain_witness`) and compiling counterexamples on genuine carriers for the formalization notes documented in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper Location | Mathematical Result | Lean Declaration (`Papers.arxiv_2403_10560.*`) |
|:--- |:--- |:--- |
| Sec. 2, Eq. (1) | Polar hologram $h_n(\phi_n) = A e^{i\phi_n}$ | `polarHologram`, `unitPolarHologram`, `norm_polarHologram` |
| Sec. 2, Eq. (2) | Wavefront propagation $p_m(\boldsymbol{h}) = \sum_{n=0}^{N-1} w_{mn} h_n$ | `propagate`, `propagate_apply` |
| Sec. 2, Eq. (4) | Polar empirical intensity loss $L_{\mathrm{PF}}(\boldsymbol{\phi})$ | `polarLoss`, `polarLoss_nonneg`, `polarLoss_eq_zero_iff` |
| Sec. 2, Eq. (5) | WFPF partial derivative & circle-preserving iteration | `polarPartialDeriv`, `hasDerivAt_polarLoss_update`, `wfpfStep`, `wfpfIter`, `norm_polarHologram_wfpfIter` |
| Sec. 3.1, Eq. (7) | Auxiliary-amplitude hologram $A_n e^{i\phi_n} / |A_n e^{i\phi_n}|$ | `auxPolarHologram`, `auxPolarHologram_eq_unitPolarHologram`, `propagate_auxPolarHologram` |
| Sec. 3.1, Eq. (8) | Cartesian hologram $h_n(c_n) = c_n / |c_n|$ | `cartHologram`, `norm_cartHologram`, `cartHologram_eq_unitPolarHologram`, `cartHologram_eq_auxPolarHologram` |
| Sec. 3.1, Eq. (9) | Cartesian empirical intensity loss $L(\boldsymbol{c})$ | `cartLoss`, `cartLoss_nonneg`, `polarLoss_eq_eight_mul_sq_cartLoss` |
| Sec. 3.1, Def. 1 (Eq. (10)) | Partial conjugate Wirtinger derivative $\partial / \partial \bar{c}_n$ | `coordConjWirtinger`, `coordConjWirtinger_eq_conjWirtingerDeriv`, `coordConjWirtinger_eq_oneVar` |
| App. A, Lemmas 1–2 (Eqs. (19), (23)) | $\partial (z/|z|)/\partial \bar{z}$ and $\partial (\bar{z}/|\bar{z}|)/\partial \bar{z}$ | `conjWirtinger_unitVec`, `conjWirtinger_star_unitVec`, `coordConjWirtinger_cartHologram` |
| Sec. 3.1 & App. A, Eq. (39) | Exact Wirtinger gradient $\partial L / \partial \bar{c}_n$ & Remark 1 | `cartGradExact`, `coordConjWirtinger_cartLoss`, `cartGradExact_eq_polarPartialDeriv` |
| Sec. 3.2, Eq. (11) | WFCF gradient descent iteration $c_n[\tau+1] = c_n[\tau] - \alpha \partial L / \partial \bar{c}_n$ | `wfcfStep`, `wfcfIter`, `wfcfIter_zero`, `wfcfIter_succ` |
| Sec. 3.2, Thm. 1 (Eq. (12)) | Gradient orthogonality and phase $\arg(\partial L/\partial \bar{c}_n) = \arg(c_n) \pm \frac{\pi}{2}$ | `cartGradExact_eq_real_mul_I_mul_self`, `re_star_mul_cartGradExact`, `arg_cartGradExact_div_eq_pi_div_two`, `arg_cartGradExact_coe_angle` |
| Sec. 3.2, Cor. 1 (Eq. (14)), Rems. 2, 5 | Monotone amplitude growth, non-vanishing, and radial convergence | `norm_sq_wfcfStep`, `norm_wfcfStep_ge`, `norm_wfcfIter_mono`, `wfcfIter_ne_zero`, `tendsto_norm_wfcfIter_of_bddAbove` |
| Sec. 3.2 & App. B, Thm. 2 (Eq. (13)) | Far-field unitary DFT bound $|\partial L / \partial \bar{c}_n| \le \frac{1}{2 N |c_n|} \le \frac{1}{|c_n|}$ | `norm_cartGradExact_le_unitary_dft`, `norm_cartGradPaper_le_unitary_dft`, `norm_cartGradExact_le_unnormalized_dft` |
| Sec. 3.2, Alg. 1 | FFT-based WFCF gradient and step equivalence | `wfcfFftGrad`, `wfcfFftStep`, `wfcfFftGrad_eq_cartGradExact`, `wfcfFftStep_eq_wfcfStep` |

## Scope

- All mathematical definitions, lemmas, theorems, corollary, and algorithmic identities in Sections 2–3 and Appendices A–B of `arXiv:2403.10560v3` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.
- Section 4 and Appendix C of the preprint present numerical optical simulations and hardware spatial-light-modulator (SLM) experiments (PSNR/SSIM benchmarks and optical reconstructions), which are empirical evaluations rather than mathematical theorems and are outside the scope of this formalization.
- Three minor mathematical discrepancies in `arXiv:2403.10560v3` (a factor-of-2 scalar prefactor in Eqs. (27) and (39), stationary-point degeneracy in Theorem 1, and the unitary DFT normalization $w_{mn} = N^{-1/2} e^{-2\pi i m n / N}$ required in Theorem 2 / Appendix B) are documented with formal counterexamples and amended statements in `## Formalization Notes`.
