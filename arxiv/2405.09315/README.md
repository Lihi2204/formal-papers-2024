# Operator-Valued Kernels, Machine Learning, and Dynamical Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two discrepancies were identified in `cp.tex` (`arXiv:2405.09315v2`) while formalizing the statements and proofs in Lean 4:

### 1. Codomain and Square-Root Exponent in Theorem 3.4, Eq. (3.5)

- **Source location**: `cp.tex`, Section 3, Theorem 3.4, Eqs. (3.4)–(3.5) (lines 456–468).
- **Note**: For operator-valued positive definite kernels $K \le L$, Theorem 3.4 asserts that the factorization $K(s, t) = V_L(s)^* T V_L(t)$ (Eq. (3.4), with $0 \le T \le I_{H_{\tilde{L}}}$) is equivalent to
  $$V_K(t) = T^{1/2} V_L(t) \qquad (3.5).$$
  First, $V_K(t) : H \to H_{\tilde{K}}$ and $T^{1/2} V_L(t) : H \to H_{\tilde{L}}$ have distinct Hilbert-space codomains $H_{\tilde{K}}$ and $H_{\tilde{L}}$ (even when realized as spaces of functions on $S \times H$, their inner products differ). Second, after composing $V_K(t)$ with the Aronszajn contractive inclusion $j : H_{\tilde{K}} \hookrightarrow H_{\tilde{L}}$ from Theorem 3.1, Proposition 3.2 gives $T = j j^*$, so
  $$j(V_K(t) a) = j \tilde{K}_{(t, a)} = j j^* \tilde{L}_{(t, a)} = T V_L(t) a$$
  rather than $T^{1/2} V_L(t) a$.
- **Compiling counterexample**: `Papers.arxiv_2405_09315.exists_factorOp_ne_sqrt_factorOp` in [`Papers/arxiv_2405_09315/RadonNikodym.lean`](Papers/arxiv_2405_09315/RadonNikodym.lean) constructs $S = \{0\}$, $H = \mathbb{C}$, $L(0, 0) = I_{\mathbb{C}}$, and $K(0, 0) = \frac{1}{4} I_{\mathbb{C}}$. Here $0 \le K \le L$, $T = \frac{1}{4} I$, $T^{1/2} = \frac{1}{2} I$, and
  $$j(V_K(0) 1) = \tfrac{1}{4} V_L(0) 1 \neq \tfrac{1}{2} V_L(0) 1 = T^{1/2} V_L(0) 1.$$
- **Formalized statement**: [`Papers/arxiv_2405_09315/RadonNikodym.lean`](Papers/arxiv_2405_09315/RadonNikodym.lean) proves both $j \circ V_K(t) = T \circ V_L(t)$ (`aronszajn_comp_factorOp`) and the exact unitary-intertwining equivalence (`opKernelLe_tfae`, condition 3): $K \le L$ holds if and only if there exist $0 \le T \le I_{H_{\tilde{L}}}$ and a linear isometry $U : H_{\tilde{K}} \to_{\mathrm{li}} H_{\tilde{L}}$ (mapping $H_{\tilde{K}}$ unitarily onto $\overline{\mathrm{ran}(T^{1/2})}$) such that $U \circ V_K(t) = T^{1/2} V_L(t)$ for all $t \in S$.

### 2. Trace-Class Requirement for $H$-Valued Gaussian Process Realizations

- **Source location**: `cp.tex`, Section 2, Theorem 2.3 (Eq. (2.6)), Definition 2.5 (Eq. (2.8)), Theorem 2.6 (Eq. (2.9)), lines 293–342; Section 3, Corollary 3.5 (Eq. (3.8)), lines 508–565; and Section 4, Corollary 4.3 (Eq. (4.7)), lines 725–756.
- **Note**: The paper states that every operator-valued positive definite kernel $K : S \times S \to \mathcal{L}(H)$ is realized by an $H$-valued Gaussian process
  $$W(t) = \sum_i \bigl(V(t)^* \varphi_i\bigr) Z_i \qquad (2.8)$$
  on $(\Omega, \mathbb{P})$ without explicitly stating a trace-class hypothesis on $K(t, t)$. When $\dim H = \infty$ and $K(t, t)$ is not trace-class, Parseval's identity yields
  $$\sum_i \|V(t)^* \varphi_i\|_H^2 = \mathrm{Tr}(K(t, t)) = +\infty,$$
  so the series $\sum_i (V(t)^* \varphi_i) Z_i$ diverges almost surely and in $L^2(\Omega, \mathbb{P}; H)$.
- **Compiling counterexample**: `Papers.arxiv_2405_09315.not_summable_adjoint_factorOp_id` in [`Papers/arxiv_2405_09315/CompletelyPositive.lean`](Papers/arxiv_2405_09315/CompletelyPositive.lean) proves that for the identity kernel $K((), ()) = I_H$ on any complex Hilbert space $H$ admitting an infinite orthonormal basis $(e_j)_{j \in \kappa}$ (such as $\ell^2(\mathbb{N}, \mathbb{C})$), the Hilbert–Schmidt norm sum $\sum_i \|V(())^* \varphi_i\|_H^2$ diverges for every orthonormal basis $(\varphi_i)$ of $H_{\tilde{K}}$.
- **Formalized statement**:
  - Under the Hilbert–Schmidt / trace-class condition $\sum_i \|V(t)^* \varphi_i\|_H^2 < \infty$ (equivalently $\mathrm{Tr}(K(t, t)) < \infty$, automatic whenever $\dim_{\mathbb{C}} H < \infty$), [`Papers/arxiv_2405_09315/GaussianProcess.lean`](Papers/arxiv_2405_09315/GaussianProcess.lean) and [`Papers/arxiv_2405_09315/CompletelyPositive.lean`](Papers/arxiv_2405_09315/CompletelyPositive.lean) construct the $L^2(\Omega, \mathbb{P}; H)$-convergent Gaussian process `gaussianKernelProcess` (and `dominatedGaussianKernelProcess`, `cpGaussianProcess`) and prove Theorem 2.3 (Eq. (2.6)), Theorem 2.6 (Eq. (2.9)), Corollary 3.5 (Eq. (3.8)), and Corollary 4.3 (Eq. (4.7)).
  - Without any trace-class assumption on $K(t, t)$, `cylindricalGaussianKernelProcess` in [`Papers/arxiv_2405_09315/GaussianProcess.lean`](Papers/arxiv_2405_09315/GaussianProcess.lean) realizes $K$ unconditionally as a scalar-valued Gaussian process indexed by $S \times H$ with covariance $\mathbb{E}[W_{(s, a)} \overline{W_{(t, b)}}] = \langle a, K(s, t) b \rangle_H$.

## Source & Attribution

- **Title**: *Operator-Valued Kernels, Machine Learning, and Dynamical Systems*
- **Author(s)**: Palle E. T. Jorgensen, James Tian
- **Copyright**: Copyright © 2024 Palle E. T. Jorgensen, James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09315 (`arXiv:2405.09315v2`); arXiv math.OA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, propositions, theorems, and corollaries in Sections 2, 3, and 4 of `arXiv:2405.09315v2` (`cp.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_09315`:

- **Section 1 (Introduction)**: motivational background on Bayesian kernel optimization (Eq. (1.1)) and classical scalar RKHS notation (Eqs. (1.2)–(1.6)), with operator-valued positive definiteness formalized in `IsOpPosDefKernel`.
- **Section 2 ($\mathcal{L}(H)$-valued kernels and $H$-valued Gaussian processes)**: universal RKHS factorization $K(s, t) = V(s)^* V(t)$ and unitary uniqueness (`Theorem 2.1`), i.i.d. standard Gaussian series realizations $W(t) = \sum_i (V(t)^* \varphi_i) Z_i$ (`Definition 2.5`), covariance and rank-one Bochner integral formulas (`Theorem 2.3`, `Theorem 2.6`), trace-class/finite-dimensional existence, converse covariance kernel theorem, and unconditional cylindrical realizations.
- **Section 3 (Dynamics and a non-commutative Radon–Nikodym theorem)**: Aronszajn's contractive inclusion theorem (`Theorem 3.1`), scalar kernel Radon–Nikodym derivative (`Proposition 3.2`), operator-valued kernel order (`Definition 3.3`), non-commutative Radon–Nikodym theorem (`Theorem 3.4`), and dominated Gaussian process realizations (`Corollary 3.5`).
- **Section 4 (Completely positive maps, quantum channels)**: Stinespring dilation via operator-valued kernels (`Corollary 4.1`), Belavkin's non-commutative Radon–Nikodym theorem for completely positive maps (`Corollary 4.2`), and direct-integral Gaussian representations of completely positive maps (`Corollary 4.3`).

Two minor mathematical discrepancies identified during formalization (codomain/square-root phrasing in Eq. (3.5) of Theorem 3.4, and the trace-class hypothesis on $K(t, t)$ required for $H$-valued Gaussian series convergence in Sections 2–4) are documented with compiling Lean counterexamples and sharp statements in `## Formalization Notes`.

## Module Map

| Source Reference | Lean Module | Key Declarations (`Papers.arxiv_2405_09315`) |
|:--- |:--- |:--- |
| Section 2.1, Eq. (1.6), Eqs. (2.4)–(2.5), Theorem 2.1 | [`Papers/arxiv_2405_09315/UniversalFactorization.lean`](Papers/arxiv_2405_09315/UniversalFactorization.lean) | `IsOpPosDefKernel`, `scalarKernel`, `IsOpPosDefKernel.posSemidef_scalarKernel`, `KernelFactorSpace`, `kernelFeature`, `factorOp`, `adjoint_factorOp_apply`, `adjoint_factorOp_comp_factorOp`, `dense_span_factorOp`, `universalFactorEquiv`, `exists_isOpPosDefKernel_fin_two` |
| Section 2.2, Theorem 2.3 (Eq. (2.6)), Definition 2.5 (Eq. (2.8)), Theorem 2.6 (Eq. (2.9)) | [`Papers/arxiv_2405_09315/GaussianProcess.lean`](Papers/arxiv_2405_09315/GaussianProcess.lean) | `StdGaussianSpace`, `stdGaussianMeasure`, `stdNormalCoord`, `gaussianSeries`, `isGaussianProcess_gaussianSeries`, `gaussianKernelProcess`, `integral_inner_gaussianKernelProcess`, `integral_rankOne_gaussianKernelProcess`, `exists_gaussianKernelProcess_of_traceClass`, `exists_gaussianKernelProcess_of_finiteDimensional`, `isOpPosDefKernel_of_gaussianProcess`, `cylindricalGaussianKernelProcess`, `exists_cylindricalGaussianKernelProcess` |
| Section 3, Theorem 3.1, Proposition 3.2, Definition 3.3, Theorem 3.4 | [`Papers/arxiv_2405_09315/RadonNikodym.lean`](Papers/arxiv_2405_09315/RadonNikodym.lean) | `IsScalarKernelLe`, `aronszajnInclusion`, `norm_aronszajnInclusion_le`, `adjoint_aronszajnInclusion_kerFun`, `scalarRadonNikodymOp`, `existsUnique_scalarRadonNikodymOp`, `IsOpKernelLe`, `isOpKernelLe_iff_scalarKernel`, `opRadonNikodymOp`, `aronszajn_comp_factorOp`, `opKernelLe_tfae`, `exists_factorOp_ne_sqrt_factorOp` |
| Section 3, Corollary 3.5 (Eqs. (3.8)–(3.10)) | [`Papers/arxiv_2405_09315/CompletelyPositive.lean`](Papers/arxiv_2405_09315/CompletelyPositive.lean) | `dominatedGaussianKernelProcess`, `summable_dominated_of_summable`, `isGaussianProcess_dominatedGaussianKernelProcess`, `integral_inner_dominatedGaussianKernelProcess`, `integral_rankOne_dominatedGaussianKernelProcess` |
| Section 4, Corollary 4.1 (Eq. (4.1)) | [`Papers/arxiv_2405_09315/CompletelyPositive.lean`](Papers/arxiv_2405_09315/CompletelyPositive.lean) | `cpKernel`, `isOpPosDefKernel_cpKernel`, `stinespringFactorEquiv`, `kernelStinespringRep`, `kernelStinespringOp`, `kernelStinespringOp_adjoint_comp_rep_comp_op`, `kernelStinespringDilation`, `isMinimal_kernelStinespringDilation`, `isometry_kernelStinespringOp_iff`, `existsUnique_minimal_stinespring_intertwiner` |
| Section 4, Corollary 4.2 (Eq. (4.2)) | [`Papers/arxiv_2405_09315/CompletelyPositive.lean`](Papers/arxiv_2405_09315/CompletelyPositive.lean) | `IsCPMapLe`, `isCPMapLe_iff_isOpKernelLe`, `belavkinRadonNikodym_iff` |
| Section 4, Corollary 4.3 (Eq. (4.7)) | [`Papers/arxiv_2405_09315/CompletelyPositive.lean`](Papers/arxiv_2405_09315/CompletelyPositive.lean) | `cpGaussianProcess`, `cpGaussianProcess_eq_rep_op`, `isGaussianProcess_cpGaussianProcess`, `integral_inner_cpGaussianProcess`, `integral_rankOne_cpGaussianProcess`, `exists_cpGaussianProcess_of_traceClass`, `exists_cpGaussianProcess_of_finiteDimensional`, `exists_unital_cpMap_fin_two`, `not_summable_adjoint_factorOp_id` |
