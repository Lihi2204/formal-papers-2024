# ROM inversion of monostatic data lifted to full MIMO (`arXiv:2407.00822v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of V. Druskin, S. Moskow, and M. Zaslavsky, *ROM inversion of monostatic data lifted to full MIMO*, `arXiv:2407.00822v3` (`math.NA`, June 30, 2024), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Scope

This formalization covers the forward scattering model, reduced-order model (ROM) data completion, Lippmann–Schwinger–Lanczos (LSL) inversion steps, and iterative lifting loop developed in Sections 1–6 and Algorithm 1 of `arXiv:2407.00822v3`:

- **Acoustic wave model & time-domain Lippmann–Schwinger equation (Sections 1–2)**: Spectral propagators $\cos(\sqrt{A}t)$ and $\int_0^t \cos(\sqrt{A}s)\,ds$ for the homogeneous Neumann Schrödinger operator $A = -\Delta_N + q$ ($q \ge 0$) on $L^2(\Omega)$, symmetry/reciprocity of the MIMO transfer function $F^{ij}(t) = \langle g_i, \cos(\sqrt{A}t)g_j\rangle$, monostatic (SISO) diagonal restriction $F^{ii}(t)$, and the time-domain Lippmann–Schwinger convolution identity.
- **Step 1 — SISO LSL algorithm (Section 3)**: SISO mass matrices $M^{(j)}_{kl} = \frac{1}{2}(F^{jj}((k-l)\tau) + F^{jj}((k+l)\tau))$ from $2n - 1$ monostatic samples, canonical upper-triangular Cholesky factorization $M = U^\top U$ and uniqueness, sequential causal orthogonalization $\vec{v}^{(j)} = \vec{u}^{(j)}(U^{(j)})^{-1}$, data-generated internal snapshots $\vec{\mathbf{u}}^{(j)} = \vec{u}^{(j),0}(U^{(j),0})^{-1}U^{(j)}$, piecewise-linear time interpolation, Born reduction, quadratic-in-time residual defect bounds, and Tikhonov-regularized Galerkin inversion.
- **Step 2 — Lippmann–Schwinger data completion & mass-matrix regularization (Section 4)**: Off-diagonal data lifting $\mathbf{F}^{ij}(k\tau) = F^{ij}_0(k\tau) - \int_0^{k\tau}\int_\Omega w^{(j),0}(x, k\tau - t)\mathbf{u}^{(i)}(x,t)\mathbf{q}(x)\,dx\,dt$ for $i \ne j$ while preserving true diagonal data $\mathbf{F}^{ii} = F^{ii}$, halved-horizon MIMO block mass matrices $\mathbf{M}_{kl}$ on `Lex (Fin (N + 1) × Fin K)`, symmetric-part eigenvalue thresholding regularization at $\varepsilon_0 > 0$, Frobenius optimality, and the geometric-mean double-precision threshold $\varepsilon_0 = \sqrt{10^{-12}\lambda^+_{\max}\lambda^+_{\min}}$.
- **Steps 3–4 & Algorithm 1 — MIMO LSL & iterative lifting loop (Sections 5–6)**: Block upper-triangular Cholesky decomposition on `Lex (Fin (N + 1) × Fin K)` with block-diagonal orthogonal gauge characterization and invariance, MIMO LSL internal field construction and multi-source causal subspace preservation, SISO-only Lippmann–Schwinger update and off-diagonal obliviousness, iterative horizon-halving loop (`N_r = N_0 / 2^r`), zero-potential fixed-point preservation, and a concrete 2D PDE non-vacuity witness on $\Omega = (0, 1)^2 \subset \mathbb{R}^2$.

Section 7 presents finite-difference and quadrature numerical experiments on 2D and 2.5D test configurations and contains no formal mathematical propositions or proofs.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2407_00822.lean` | Umbrella re-exporting all five submodules |
| `Papers/arxiv_2407_00822/WaveModel.lean` | Real-Hilbert spectral wave propagators, Neumann Schrödinger operator $-\Delta_N + q$, reciprocity, and time-domain Lippmann–Schwinger equation |
| `Papers/arxiv_2407_00822/SisoLsl.lean` | SISO snapshots, mass matrix from monostatic samples, upper Cholesky uniqueness, sequential causal orthogonalization, and time interpolation |
| `Papers/arxiv_2407_00822/SisoInversion.lean` | SISO Lippmann–Schwinger operator, Born limit, residual defect bounds, and Tikhonov Galerkin system |
| `Papers/arxiv_2407_00822/DataCompletion.lean` | Off-diagonal Lippmann–Schwinger data lifting, MIMO block mass matrix, symmetrization, eigenvalue thresholding, and double-precision threshold |
| `Papers/arxiv_2407_00822/MimoLsl.lean` | Block Cholesky orthogonal gauge, MIMO LSL internal fields, SISO-only update, iterative loop (Algorithm 1), and 2D unit-square witness |

## Source & Attribution

- **Title**: *ROM inversion of monostatic data lifted to full MIMO*
- **Author(s)**: V. Druskin, S. Moskow, M. Zaslavsky
- **Copyright**: Copyright © 2024 V. Druskin, S. Moskow, M. Zaslavsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00822 (`arXiv:2407.00822v3`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
