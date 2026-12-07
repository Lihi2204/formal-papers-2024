# Neumann Series-based Neural Operator for Solving Inverse Medium Problem (`arXiv:2409.09480v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Neumann Series-based Neural Operator for Solving Inverse Medium Problem*
- **Author(s)**: Ziyang Liu, Fukai Chen, Junqing Chen, Lingyun Qiu, Zuoqiang Shi
- **Copyright**: Copyright © 2024 Ziyang Liu, Fukai Chen, Junqing Chen, Lingyun Qiu, Zuoqiang Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09480 (`arXiv:2409.09480v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical and operator-theoretic definitions, lemmas, propositions, and theorems in `arXiv:2409.09480v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-dimensional Helmholtz integral equation and conjugate-adjoint symmetry** (Sections 1–2, eq. `(4)`, Appendix A):
   - Incident plane wave $u^i(x) = \exp(i k \langle d, x \rangle)$ and two-dimensional outgoing Helmholtz Green's kernel $G(x, y) = -\frac{i}{4} H_0^{(1)}(k \|x - y\|)$ with spatial symmetry $G(x, y) = G(y, x)$.
   - Pointwise scatterer multiplication operator $M_q : L^2(\mu; \mathbb{C}) \to_L L^2(\mu; \mathbb{C})$ for $q \in L^\infty(\mu; \mathbb{C})$, complex-conjugate operator $\overline{A}(g) = \overline{A(\overline{g})}$, and Hilbert-space conjugate-adjoint symmetry $T^\dagger = \overline{T}$ for symmetric Hilbert–Schmidt integral operators $T_K$ and the constant-coefficient Helmholtz operator $\hat{\mathcal{S}}$.
2. **Lippmann–Schwinger equation, weak-scattering Neumann series, and NSNO architectures** (Sections 2–3, eqs. `(1)–(7)`):
   - Forward scattering operator $\mathcal{S}(q) = (I - \hat{\mathcal{S}} M_q)^{-1} \hat{\mathcal{S}}$, Lippmann–Schwinger fixed-point identity $\mathcal{S}(q) f = \hat{\mathcal{S}}(q \mathcal{S}(q) f + f)$, and solution uniqueness.
   - Neumann series iterates $u^{(0)} = u^i$, $u^{(j+1)} = \hat{\mathcal{S}}(q u^{(j)})$, weak-scattering contraction $\|\hat{\mathcal{S}}(q f)\|_{L^2} \le C_1 \|q\|_{L^\infty} \|f\|_{L^2} < \frac{1}{2} \|f\|_{L^2}$ when $\|q\|_{L^\infty} < 1 / (2 C_1)$, and geometric convergence of the partial sums $U^{(L)} = \sum_{j=1}^L u^{(j)}$ to $u^s = \mathcal{S}(q)(q u^i)$ with explicit error bound $\|U^{(L)} - u^s\|_{L^2} \le \frac{r^{L+1}}{1 - r} \|u^i\|_{L^2}$ for $r = \|\hat{\mathcal{S}} \circ_L M_q\| < 1$.
   - Implicit (NSFNO, Fig. 2) and explicit (FNONS, Fig. 3) $L^\infty$-normalized multi-stage operator recurrences and exact recovery theorems when the subnetworks are positively homogeneous (and agree with a $\mathbb{C}$-linear operator on real inputs for the explicit scheme).
3. **Adjoint-state method and Theorem A.1** (Section 1 eq. `(3)`, Appendix A Theorem A.1 & Algorithm 1):
   - **Theorem A.1**: $\mathcal{S}^*(q) = \overline{\mathcal{S}(q)}$ proved directly via the Lippmann–Schwinger equation and Hermitian inner products.
   - Second-resolvent variational identity $\mathcal{S}(q + \delta q)((q + \delta q) u^i) - \mathcal{S}(q)(q u^i) = \mathcal{S}(q + \delta q)(\delta q \, u^i) + \mathcal{S}(q)(\delta q \, \mathcal{S}(q + \delta q)(q u^i))$ and Fréchet derivative $D_q[\mathcal{S}(q)(q u^i)](\delta q) = \mathcal{S}(q)((u^i + \mathcal{S}(q)(q u^i)) \delta q)$.
   - **Algorithm 1**: Single-source and multi-source inverse-medium least-squares misfit functionals $J_j(q) = \frac{1}{2} \|T \mathcal{S}(q)(q u_j^i) - \bm{d}_j\|_2^2$ and $J(q) = \sum_{j=1}^M J_j(q)$, adjoint-state gradient $\nabla_q J_j(q) = \operatorname{Re}(u_2 (u_j^i + u_1))$ with $u_1 = \mathcal{S}(q)(q u_j^i)$ and $u_2 = \mathcal{S}(q)(\overline{T^\dagger(T u_1 - \bm{d}_j)})$, and Fréchet differentiability of $J_j$ and $J$ on $L^\infty(\mu; \mathbb{R})$.
4. **Perfectly Matched Layer (PML) stretching functions and domain witness** (Appendix B, eq. `(12)`):
   - Complex PML stretching functions $e_x, e_y$ on $(-L_{\text{PML}}, 1 + L_{\text{PML}})$, interior reduction $e_x = e_y = 1$ on $(0, 1]^2$, unit real part, non-vanishing, and continuity across the interfaces $x = 0$ and $x = 1$.
   - Explicit non-degenerate witness on $\Omega = (0, 1) \times (0, 1)$ simultaneously inhabiting Lippmann–Schwinger invertibility, weak-scattering Neumann convergence, Theorem A.1, and Algorithm 1.

Sections 4 and 5 report PyTorch/CUDA and MUMPS numerical experiments on synthetic Gaussian scatterers and MNIST phantoms rather than mathematical theorems and are therefore outside the formal scope.

## Module Structure

| Source Section (`arXiv:2409.09480v1`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1, Section 2 eq. `(4)`, Appendix A | `Papers/arxiv_2409_09480/HelmholtzIntegral.lean` | `incidentPlaneWave`, `helmholtzGreenKernel2D`, `mulOp`, `conjOp`, `symmKernelOp`, `adjoint_symmKernelOp`, `helmholtzBaseOp`, `adjoint_helmholtzBaseOp` |
| Section 2 eqs. `(1)–(7)`, Section 3.1–3.2 | `Papers/arxiv_2409_09480/NeumannSeries.lean` | `IsLippmannSchwingerInvertible`, `scatteringOp`, `scatteringOp_lippmannSchwinger`, `scatteringOp_unique`, `neumannTerm`, `neumannPartialSum`, `tendsto_neumannPartialSum`, `norm_neumannPartialSum_sub_le`, `implicitNSNOStep`, `explicitNSNOStep` |
| Section 1 eq. `(3)`, Appendix A (Theorem A.1, Algorithm 1) | `Papers/arxiv_2409_09480/AdjointTheorem.lean` | `scatteringOp_adjoint`, `scatteringOp_perturbation`, `hasFDerivAt_forwardState`, `singleSourceMisfit`, `multiSourceMisfit`, `adjointStateGradient`, `hasFDerivAt_singleSourceMisfit`, `hasFDerivAt_multiSourceMisfit` |
| Appendix B eq. `(12)`, Domain Witness | `Papers/arxiv_2409_09480/PmlAndBenchmarks.lean` | `pmlStretch`, `pmlStretch_eq_one_of_mem_Ioc`, `continuousOn_pmlStretch`, `pmlCoeff_interior`, `unitSquare`, `exists_nondegenerate_scattering_model` |
| Root Umbrella | `Papers/arxiv_2409_09480.lean` | Public re-export of all four modules |
