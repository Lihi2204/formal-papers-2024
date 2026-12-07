# Full- and Low-Rank Exponential Euler Integrators for the Lindblad Equation (`arXiv:2408.13601`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, structure-preserving exponential integrators,
Schatten-$1$ convergence analysis, and multi-qudit spin-chain models of Chen, Borzì, Janković,
Hartmann, and Hervieux (`arXiv:2408.13601`).

## Formalization Notes

- **Title**: *Full- and Low-Rank Exponential Euler Integrators for the Lindblad Equation*
- **Author(s)**: Hao Chen, Alfio Borzì, Denis Janković, Jean-Gabriel Hartmann, Paul-Antoine Hervieux
- **Source**: https://arxiv.org/abs/2408.13601 (`arXiv:2408.13601v1`); DOI: https://doi.org/10.1137/24m1690795

None.

## Source & Attribution

- **Title**: *Full- and Low-Rank Exponential Euler Integrators for the Lindblad Equation*
- **Author(s)**: Hao Chen, Alfio Borzì, Denis Janković, Jean-Gabriel Hartmann, Paul-Antoine Hervieux
- **Copyright**: Copyright © 2026 Hao Chen, Alfio Borzì, Denis Janković, Jean-Gabriel Hartmann, Paul-Antoine Hervieux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13601 (`arXiv:2408.13601`); DOI: https://doi.org/10.1137/24m1690795; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, remarks with mathematical claims, and theorems in Sections 1–5, together
with the analytical multi-qudit X-X Ising chain Hamiltonian, Greenberger–Horne–Zeilinger (GHZ)
initial state, rank-$2$ orthonormal mixed initial states, and $\delta$-sharpness claims in
Section 6 of `arXiv:2408.13601`, are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2408_13601`. Empirical runtime
measurements and numerical error plots comparing Python/SciPy implementations against QuTiP ODE
solvers (`adams`, `bdf`, `lsoda`, `dop853`, `vern9`) in Section 6 are computational experiments and
are outside the scope of formal proof.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Sections 1–3 (`equ1.1`–`equ2.7`, `thm3.1`, `lem3.1`, `thm3.2`) | `Papers/arxiv_2408_13601/LindbladFree.lean` | GKSL master equation, Kronecker vectorization, effective generator $A$, exact and iterated variation-of-constants formulas, Full-Rank Exponential Euler (FREE) integrator, standard and time-dependent exponential Euler schemes (including a $2 \times 2$ witness showing standard exponential Euler need not preserve unit trace), algebraic Lyapunov formulation and positive-definite uniqueness, and unconditional positive-semidefiniteness and unit-trace preservation. |
| Sections 3–5 (`lem4.2`, `equ5.4b`–`equ5.5`, `equ5.7b`) | `Papers/arxiv_2408_13601/ColumnCompression.lean` | Matrix modulus $\lvert\varrho\rvert = \sqrt{\varrho^\dagger \varrho}$, Hermitian congruence Schatten-$1$ inequality $\lVert B \varrho B^\dagger \rVert_1 \le \lVert B \lvert\varrho\rvert B^\dagger \rVert_1$, Schatten-$1$ submultiplicativity and Bochner `intervalIntegral` triangle inequality, Frobenius-norm and Gram-trace identities, Eckart–Young–Mirsky best rank-$r$ Frobenius approximation, tolerance-truncated SVD column compression $\mathcal{T}_{\mathrm{tol}_2}$, and horizontal block concatenation. |
| Section 4 (`lem4.1`, `lem4.3`, `equ4.1`) | `Papers/arxiv_2408_13601/FullRankContraction.lean` | Dissipative Euclidean operator-norm contraction $\lVert \mathrm{e}^{t A} \rVert \le 1$ ($t \ge 0$), Hermitian Schatten-$1$ contraction of $\mathrm{e}^{t A}(\cdot)\mathrm{e}^{t A^\dagger}$ and of the FREE step map, structural constants $C_1, C_2, c_1$, and right-endpoint quadrature error bounds. |
| Section 4 (`thm4.1`, `equ4.2`–`equ4.7`) | `Papers/arxiv_2408_13601/FullRankError.lean` | Local truncation decomposition $R_n = \sum_{j=1}^4 R_{n,j}$, individual Schatten-$1$ remainder bounds, global first-order convergence $\lVert \rho(t_n) - \rho_n \rVert_1 \le c_1 t_n \tau$ for both semigroup and classical differential solutions, and a $2 \times 2$ bit-flip strict-error witness. |
| Section 5 (`equ5.1`–`equ5.12`, `thm5.0`, `thm5.1`) | `Papers/arxiv_2408_13601/LowRankIntegrator.lean` | Dynamic-rank Low-Rank Exponential Euler (LREE) scheme $Z_n \in \mathbb{C}^{m \times r_n}$, equivalence with normalized perturbed FREE stepping, positivity and unit-trace preservation, single-step Schatten-$1$ perturbation estimate $\lVert \vartheta_{n+1} \rVert_1 \le C_1 C_2 \tau^2 + c_2 \mathrm{tol}_1 + \mathrm{tol}_2$, global LREE convergence $\lVert \rho(t_n) - \varrho_n \rVert_1 \le \tilde{c}_1 t_n \tau + \delta + 2 c_2 t_n \varepsilon_1 + 2 t_n \varepsilon_2$, and truncated Taylor matrix-exponential approximants. |
| Section 6 (`equ6.1`) | `Papers/arxiv_2408_13601/SpinChainExamples.lean` | $d$-level spin operators $J_x, J_z$, $K$-qudit iterated Kronecker lifts $J_w^{(k)}$, X-X Ising chain Hamiltonian, $K$-qudit GHZ factor and density state, and orthonormal rank-$2$ mixed states satisfying $\lVert \rho_0 - q_1 q_1^\dagger \rVert_1 = \delta$. |
| Section 6 (`fig6.1`, `fig6.3`–`fig6.5`) | `Papers/arxiv_2408_13601/SpinChainConvergence.lean` | Joint FREE and LREE convergence on the $256 \times 256$ four-qudit ($d = 4$, $K = 4$) X-X Ising chain with GHZ initial state (both exact and truncated Taylor matrix exponentials), and exact identity $\lVert \rho(n\tau) - \varrho_n \rVert_1 = \delta$ on the $K$-qudit dephasing Ising chain proving sharpness of the additive initial error $\delta$. |

## Main Declarations

All declarations reside in `namespace Papers.arxiv_2408_13601` and are re-exported by
`Papers.arxiv_2408_13601` (`Papers/arxiv_2408_13601.lean`):

- **Lindblad equation and FREE integrator** (`LindbladFree.lean`):
  `lindbladRhs`, `lindbladSuperop`, `lindbladExactSol`, `lindbladVecMatrix`, `vec_lindbladRhs`,
  `effGen`, `lindbladExactSol_add_eq_variation_of_constants`, `lindbladExactSol_add_eq_iterated_voc`,
  `freeStep`, `freeIter`, `stdExpEulerStep`, `freeStepTimeDep`, `freeLyapunovIntegral`,
  `posSemidef_freeIter`, `trace_freeStep`, `trace_freeIter_eq_one`, `traceNorm_freeIter_eq_one`.
- **Modulus inequality and SVD column compression** (`ColumnCompression.lean`):
  `matrixModulus`, `traceNorm_mul_conjTranspose_le_matrixModulus`, `frobeniusNorm`,
  `svdTailEnergy`, `truncSvdRank`, `bestRankApprox`, `frobeniusNorm_sub_bestRankApprox_le`,
  `colCompressSVD`, `traceNorm_sub_colCompressSVD_gram_le`, `lreeConcatFactor`.
- **FREE contraction and first-order convergence** (`FullRankContraction.lean`,
  `FullRankError.lean`):
  `l2_opNorm_exp_smul_effGen_le_one`, `traceNorm_exp_effGen_conj_le`, `traceNorm_freeStep_le`,
  `jumpTraceNormConst`, `effGenTraceNormConst`, `freeErrorConst`, `freeTotalRemainder`,
  `traceNorm_lindbladExactSol_sub_freeIter_le`, `traceNorm_sol_sub_freeIter_le`,
  `exists_pos_const_traceNorm_sol_sub_freeIter_le`.
- **LREE integrator and global convergence** (`LowRankIntegrator.lean`):
  `LowRankMatrix`, `lreeStep`, `lreeIter`, `lreeDensityIter`, `lreePerturbation`,
  `lreeDensityIter_succ_eq_inv_trace_smul`, `posSemidef_lreeDensityIter`,
  `trace_lreeDensityIter_succ_eq_one`, `lreeExpConst`, `traceNorm_lreePerturbation_le`,
  `lreeTotalConst`, `traceNorm_lindbladExactSol_sub_lreeDensityIter_le`,
  `traceNorm_sol_sub_lreeDensityIter_le`, `taylorExpApprox`.
- **Multi-qudit X-X Ising chain and $\delta$-sharpness** (`SpinChainExamples.lean`,
  `SpinChainConvergence.lean`):
  `quditJx`, `quditJz`, `localQuditOp`, `isingChainHamiltonian`, `ghzFactor`, `ghzState`,
  `mixedTwoRankState`, `isingFourQudit_free_and_lree_convergence`,
  `traceNorm_ising_dephasing_lree_error_eq_delta`, `sharpness_initial_error_delta_lree`.
