# Convex Constrained Controller Synthesis for Evolution Equations (`arXiv:2410.02658`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Lauren Conger, Antoine P. Leeman, and Franca Hoffmann, *Convex Constrained Controller Synthesis for Evolution Equations* (`arXiv:2410.02658`, June 2025 submission).

## Formalization Notes

The notes below record mathematical statement discrepancies and typographical slips observed while formalizing Lauren Conger, Antoine P. Leeman, and Franca Hoffmann, *Convex Constrained Controller Synthesis for Evolution Equations* (`arXiv:2410.02658`, June 2025 submission), together with the corresponding Lean 4 theorems and counterexamples in `Papers/arxiv_2410_02658/`.

---

### 1. Convolution Operator Domain in Example 2 (`arXiv:2410.02658`, Section 2.2, `example:H1`, `arxiv.tex` lines 123–129)

- **Source statement**: Example 2 considers $\mathcal{X} = \mathcal{U} = L^2(\mathbb{R})$ with $B^* u^t = b * u^t$ and $\mathscr{D}(B^*) = \mathcal{U}$ for $b \in L^2(\mathbb{R})$ satisfying $b(-z) = b(z)$.
- **Note**: For general even $b \in L^2(\mathbb{R})$, the convolution $b * u^t$ need not belong to $L^2(\mathbb{R})$, so $\mathscr{D}(B^*) = L^2(\mathbb{R})$ does not hold without an integrability hypothesis such as $b \in L^1(\mathbb{R})$ (by Young's convolution inequality).
- **Counterexample and formalization**:
  - `Papers.arxiv_2410_02658.exists_even_memLp_two_conv_not_memLp_two` ([`PDEExamples.lean`](Papers/arxiv_2410_02658/PDEExamples.lean)) constructs the explicit even continuous function $b(z) = (1 + |z|)^{-3/4} \in L^2(\mathbb{R})$ and proves $b * b \notin L^2(\mathbb{R})$.
  - Under $b \in L^1(\mathbb{R})$, `Papers.arxiv_2410_02658.convL2CLM` ([`PDEExamples.lean`](Papers/arxiv_2410_02658/PDEExamples.lean)) defines $B = B^* : L^2(\mathbb{R}) \to L^2(\mathbb{R})$ as an everywhere-defined bounded self-adjoint operator, and `Papers.arxiv_2410_02658.example_h1_weakStateDynamics_iff` establishes the weak advection-convolution equivalence on $\mathscr{D}(A) = H^1(\mathbb{R})$.

---

### 2. Domain/Range Conditions in Theorem 1 (`arXiv:2410.02658`, Section 3.1, `root_thm:state_fb`, `arxiv.tex` lines 226–243, and Appendix A, lines 497–539)

- **Source statement (Part I)**: Line 229 assumes $\mathscr{R}(\mathcal{A}), \mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\mathcal{K}_x)$ and $\mathscr{R}(\mathcal{K}_x) \subseteq \bar{\mathcal{D}}$, and line 507 deduces $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\mathcal{K}_x) \subseteq \bar{\mathcal{D}}$.
- **Note**: Because $\mathcal{K}_x : \mathscr{D}(\mathcal{K}_x) \subseteq \mathscr{U} \to \mathscr{X}$ while $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{X}$, the inclusion $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\mathcal{K}_x)$ compares subspaces of different spaces whenever $\mathcal{X} \neq \mathcal{U}$. Even when $\mathcal{X} = \mathcal{U}$, $\mathscr{D}(\mathcal{K}_x)$ need not be contained in $\bar{\mathcal{D}}$ (for instance, $\mathcal{K}_x = 0$ has $\mathscr{D}(\mathcal{K}_x) = \mathscr{U}$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2410_02658.not_exists_slp_of_literal_range_le_controller_domain` ([`StateFeedback.lean`](Papers/arxiv_2410_02658/StateFeedback.lean)) exhibits a finite-dimensional system on $\mathcal{X} = \mathcal{U} = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) at horizon $T = 2$ with $\mathcal{K}_x = 0$ where $\mathscr{R}(\mathcal{A}), \mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\mathcal{K}_x)$ and $\mathscr{R}(\mathcal{K}_x) \subseteq \bar{\mathcal{D}}$ hold, yet no closed-loop maps satisfy the SLP-SF identity on $\bar{\mathcal{D}}$.
  - Replacing $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\mathcal{K}_x)$ with $\mathscr{R}(\mathcal{A}) \subseteq \bar{\mathcal{D}}$ (keeping $\mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\mathcal{K}_x)$ and $\mathscr{R}(\mathcal{K}_x) \subseteq \bar{\mathcal{D}}$) restores Part (I) in full generality (`Papers.arxiv_2410_02658.slp_state_feedback_of_controller`, `Papers.arxiv_2410_02658.exists_slp_state_feedback_of_controller`).
- **Source statement (Part II)**: Line 240 takes arbitrary causal upper block-triangular partial operators $(\theta_x, \theta_u)$ satisfying (8) with $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\theta_x)$ and $\mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\theta_u)$, concluding $\theta_x^{t,0} = \mathrm{Id}$ on $\mathcal{X}$.
- **Formalization note**: For partially defined operators, (8) determines $\theta_x^{t,0}$ only on vectors in $\bar{\mathcal{D}}$ (`Papers.arxiv_2410_02658.slp_diag_eq_self_of_mem_jointDomain`). Assuming $\mathscr{D}(\theta_x) = \bar{\mathcal{D}}$ (`closed_loop_of_slp_state_feedback`), or dense $\mathscr{D}(\theta_x)$ with bounded $\theta_x$ (`closed_loop_of_slp_state_feedback_of_dense`), or $\ker \theta_x = \{0\}$ (`closed_loop_of_slp_state_feedback_of_ker_eq_bot`) ensures $\theta_x$ is injective and recovers Part (II) completely ([`StateFeedback.lean`](Papers/arxiv_2410_02658/StateFeedback.lean)).

---

### 3. Range Conditions in Theorem 2 (`arXiv:2410.02658`, Section 3.2, `root_thm:output_fb`, `arxiv.tex` lines 270–305, and Appendix A, lines 540–639)

- **Source statement (Part I)**: Lines 276–279 state $\mathscr{R}(\theta_{xx}) = \mathscr{R}(\theta_{ux}) = \bar{\mathcal{D}}$ and $\mathscr{R}(\theta_{xy}) = \mathscr{R}(\theta_{uy}) = \mathscr{R}(\mathcal{K}_y)$.
- **Note**: Because the superdiagonal shift operators $\mathcal{A}$ and $\mathcal{B}$ vanish at the terminal step $t = T$, any causal upper block-triangular solution to the second SLP-OF equation (`eq:SLP_OFb`) satisfies $(\theta_{xy}\hat{f})^T = 0$ for every $\hat{f} \in \bar{\mathcal{D}}$, so $\mathscr{R}(\theta_{xy})$ cannot equal $\mathscr{R}(\mathcal{K}_y)$ when $\mathscr{R}(\mathcal{K}_y)$ has non-zero terminal components. Similarly, when $\mathcal{K}_y = 0$, the fourth SLP-OF equation (`eq:SLP_OFd`) forces $\theta_{ux} = 0$, so $\mathscr{R}(\theta_{ux}) = \perp \neq \bar{\mathcal{D}}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2410_02658.last_coord_zero_of_slp_ofb` ([`OutputFeedbackConverse.lean`](Papers/arxiv_2410_02658/OutputFeedbackConverse.lean)) proves $(\theta_{xy}\hat{f})^T = 0$ unconditionally.
  - `Papers.arxiv_2410_02658.not_exists_slp_of_range_pxy_eq_range_ky` and `Papers.arxiv_2410_02658.not_exists_slp_of_range_pux_eq_jointDomain` ([`OutputFeedbackConverse.lean`](Papers/arxiv_2410_02658/OutputFeedbackConverse.lean)) provide explicit counterexamples on $\mathcal{X} = \mathcal{U} = \mathcal{Y} = \mathbb{R}$ with $T = 1$ and $A = B = C = \mathrm{Id}_{\mathbb{R}}$ (for $\mathcal{K}_y = \mathrm{Id}_{\mathscr{U}}$ and $\mathcal{K}_y = 0$, respectively).
  - Replacing the over-specified range equalities with the inclusions $\mathscr{R}(\mathcal{C}) \subseteq \bar{\mathcal{D}}$, $\mathscr{R}(\theta_{ux}) \subseteq \bar{\mathcal{D}}$, and $\mathscr{R}(\theta_{xy}), \mathscr{R}(\theta_{uy}) \subseteq \mathscr{R}(\mathcal{K}_y) \subseteq \mathscr{D}(\mathcal{C})$ yields the exact forward theorem `Papers.arxiv_2410_02658.slp_output_feedback_of_controller` ([`OutputFeedback.lean`](Papers/arxiv_2410_02658/OutputFeedback.lean)).
- **Source statement (Part II)**: Lines 295–303 assume $\mathscr{R}(\theta_{xy}) = \mathscr{R}(\theta_{uy}) = \mathscr{D}(\mathcal{C})$ and deduce both the weak observation equation $\langle y, g \rangle_{\mathscr{Y}} = \langle x, \mathcal{C}g \rangle_{\mathscr{X}} + \langle w_y, g \rangle_{\mathscr{Y}}$ and the feedback law from the feedback law alone.
- **Discrepancy, counterexamples & repair**:
  - By `last_coord_zero_of_slp_ofb`, $\mathscr{R}(\theta_{xy}) = \mathscr{D}(\mathcal{C})$ is impossible whenever $\mathscr{D}(\mathcal{C}) = \mathscr{X}$ (`Papers.arxiv_2410_02658.not_exists_causal_slp_of_range_pxy_eq_domain_c`).
  - Furthermore, when $\mathscr{R}(\mathcal{K}_y) \subsetneq \mathscr{D}(\mathcal{C})$ (for instance $\mathcal{K}_y = 0$), the feedback law $\langle u, h \rangle_{\mathscr{U}} = \langle y, \mathcal{K}_y h \rangle_{\mathscr{Y}}$ leaves $y$ unconstrained outside $\mathscr{R}(\mathcal{K}_y)$ (`Papers.arxiv_2410_02658.exists_output_not_fullHorizonOutputDynamics_of_feedback_only`).
  - Replacing the range equalities by $\mathscr{R}(\theta_{xx}) \subseteq \bar{\mathcal{D}}$ and $\mathscr{R}(\theta_{ux}) \subseteq \bar{\mathcal{D}}$ yields the fundamental output-feedback identity $\langle u, h \rangle_{\mathscr{U}} = \langle x, \mathcal{C}\mathcal{K}_y h \rangle_{\mathscr{X}} + \langle w_y, \mathcal{K}_y h \rangle_{\mathscr{Y}}$ on $\mathscr{D}(\mathcal{K}_y)$, so every weak plant output satisfies the feedback law (`Papers.arxiv_2410_02658.closed_loop_of_slp_output_feedback`), and conversely the weak observation equation holds whenever $\mathscr{R}(\mathcal{K}_y) = \mathscr{D}(\mathcal{C})$ (`Papers.arxiv_2410_02658.output_dynamics_of_slp_output_feedback_of_range_eq`).

---

### 4. Trigonometric and Convolution Prefactors in Appendix B (`arXiv:2410.02658`, `sec:implementation_details`, `arxiv.tex` lines 717, 725–730, 752–754, 769, 778)

- **Cosine difference identity (line 717 & lines 725–730)**: Line 717 repeats $\cos(\dots)\cos(\dots) + \cos(\dots)\cos(\dots)$ instead of $\cos(\dots)\cos(\dots) + \sin(\dots)\sin(\dots)$, with minor subscript slips in lines 725–730. The $4 \times 4$ shift matrix $\bar{A}_{mn}$ in lines 757–762 uses the exact trigonometric expansion, formalized in `Papers.arxiv_2410_02658.fourierBasis_sub_sum_eq` ([`FourierImplementation.lean`](Papers/arxiv_2410_02658/FourierImplementation.lean)).
- **2D convolution integral prefactor (lines 752–754 and eq. (2), line 769)**: The 2D convolution integral over $[-\lambda_1/2, \lambda_1/2] \times [-\lambda_2/2, \lambda_2/2]$ is written with prefactor $4\lambda_1\lambda_2 \bar{A}_{mn}[i,:] \alpha_{mn}^{(t)}(\tilde z)$. Because active basis functions $\varphi_{mnl}$ satisfy $\|\varphi_{mnl}\|_{L^2}^2 = \lambda_1\lambda_2 / \kappa_{mn}$ ($= \lambda_1\lambda_2 / 4$ for interior modes $m, n \ge 1$) and inactive modes vanish identically, the exact convolution integral equals $(\lambda_1\lambda_2 / 4)\bar{A}_{mn}\alpha_{mn}^{(t)}$ for $m, n \ge 1$ (`Papers.arxiv_2410_02658.fourierBasis_conv_integral_eq`, `Papers.arxiv_2410_02658.fourierBasis_conv_integral_interior_eq`), differing by a factor of $16$ from $4\lambda_1\lambda_2$ (`Papers.arxiv_2410_02658.fourierBasis_conv_integral_ne_paper_factor`, [`FourierImplementation.lean`](Papers/arxiv_2410_02658/FourierImplementation.lean)).
- **Quadratic objective normalization (line 778)**: Equation (line 778) treats $\varphi_{mni}$ as unit-norm and writes $R|\vartheta_u^{t,\tau}(\tilde z)|^2$ inside $\sum_{m,n,i}$. Unit $L^2$ norm holds for `normalizedFourierBasis2D`, and both the unweighted quadratic objective `fourierQPCost` and the exact $L^2$-weighted quadratic objective `fourierL2QPCost` are formalized in [`FourierImplementation.lean`](Papers/arxiv_2410_02658/FourierImplementation.lean).

## Source & Attribution

- **Title**: *Convex Constrained Controller Synthesis for Evolution Equations*
- **Author(s)**: Lauren Conger, Antoine P. Leeman, Franca Hoffmann
- **Copyright**: Copyright © 2025 Lauren Conger, Antoine P. Leeman, Franca Hoffmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02658 (`arXiv:2410.02658v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all definitions, examples, theorems, and proofs from Sections 2, 3, and 4 and Appendices A and B of `arXiv:2410.02658`:
  - **Section 2 (`Problem Setup`)**: Strong and weak discrete-time evolution and observation equations on real Hilbert spaces (`StrongDynamics`, `WeakDynamics`), densely defined strong-to-weak implication, finite-dimensional Euclidean equivalence (`Example 1`), whole-line $H^1(\mathbb{R}) \subseteq L^2(\mathbb{R})$ weak advection-convolution (`Example 2`, with an explicit non-differentiable step-function weak solution), and weak causal feedback laws.
  - **Section 3 & Appendix A (`Results` & `Theorem Proofs`)**: Full-horizon $\ell^2$-product Hilbert spaces $\mathscr{H} = \mathcal{H}^{\otimes(T+1)}$, superdiagonal shift operators $\mathcal{A}, \mathcal{B}$ and block-diagonal $\mathcal{C}$, causal upper block-triangular partial linear operators (`LinearPMap`), constructive Neumann-series invertibility, State-Feedback System Level Parameterization (`Theorem 1`), Output-Feedback System Level Parameterization (`Theorem 2`), convexity of constrained state- and output-feedback SLP sets (`Section 3.3`), planar linear Boltzmann integral dynamics and locality kernel subspaces (`Example 3`), and disturbance- / $xuy$-parallelizable synthesis (`Definitions 1–2`, `Section 3.4`).
  - **Section 4 & Appendix B (`Control Implementation` & `Implementation Details`)**: Disturbance-parallelizability of the planar Boltzmann LQR problem on $\overline{B}(0, R_0) \subseteq \mathbb{R}^2$, real 2D Fourier basis orthogonality and Parseval identities, $4 \times 4$ convolution shift matrices $\bar{A}_{mn}$, and convex quadratic program reduction.
  - **Empirical simulations (Section 4.1)**: The Python/CVXPY numerical simulation plots and benchmark tables in Section 4.1 (`arxiv.tex` lines 422–484) are empirical computational experiments rather than mathematical theorems and are not formalized.
- **Statement discrepancies**: Minor domain/range over-specifications in `Theorem 1` and `Theorem 2`, the $L^1$ vs. $L^2$ kernel integrability condition in `Example 2`, and the Appendix B convolution/objective prefactors are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Guide

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2410_02658.lean`](Papers/arxiv_2410_02658/) | Root export importing all six paper modules |
| [`Dynamics.lean`](Papers/arxiv_2410_02658/Dynamics.lean) | `HorizonSpace`, strong/weak dynamics, finite-dimensional equivalence, lifted operators $\mathcal{A}, \mathcal{B}, \mathcal{C}$, causal upper block-triangular operators, adjoint duality, and Neumann-series invertibility |
| [`StateFeedback.lean`](Papers/arxiv_2410_02658/StateFeedback.lean) | State-feedback SLP (`SatisfiesSLPSF`), forward parameterization `slp_state_feedback_of_controller`, converse synthesis `closed_loop_of_slp_state_feedback`, and $\ell^2(\mathbb{N})$ witness (`Theorem 1`) |
| [`OutputFeedback.lean`](Papers/arxiv_2410_02658/OutputFeedback.lean) | Four-equation output-feedback SLP (`SatisfiesSLPOF`), return-difference operator $\tilde{\mathcal{A}}$, and forward parameterization `slp_output_feedback_of_controller` (`Theorem 2 (I)`) |
| [`OutputFeedbackConverse.lean`](Papers/arxiv_2410_02658/OutputFeedbackConverse.lean) | Converse output-feedback synthesis `closed_loop_of_slp_output_feedback`, range-equality counterexamples (`Theorem 2`), and $\ell^2(\mathbb{N})$ witness |
| [`FourierImplementation.lean`](Papers/arxiv_2410_02658/FourierImplementation.lean) | Radial cosine-bump kernel, actuator profiles, real 2D Fourier basis orthogonality and Parseval identities, $4 \times 4$ convolution matrices $\bar{A}_{mn}$, and QP reduction (`Section 4` & `Appendix B`) |
| [`PDEExamples.lean`](Papers/arxiv_2410_02658/PDEExamples.lean) | Whole-line $H^1(\mathbb{R}) \subseteq L^2(\mathbb{R})$ advection-convolution (`Example 2`), constrained SLP convexity (`Section 3.3`), planar Boltzmann dynamics and locality subspaces (`Example 3`), and disturbance- / $xuy$-parallelizability (`Section 3.4` & `Section 4`) |
