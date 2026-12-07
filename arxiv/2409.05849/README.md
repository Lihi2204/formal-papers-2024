# Quantum Wasserstein Compilation (`arXiv:2409.05849`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, inequalities, linear-program
properties, and analytical gradient derivations in *Quantum Wasserstein Compilation: Unitary
Compilation using the Quantum Earth Mover's Distance* (`arXiv:2409.05849`).

All mathematical results from Sections 2, 4, Appendix A, and Appendix B are formalized in
`namespace Papers.arxiv_2409_05849` and verified unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Section 5
consists of classical simulator experiments on 3–8 qubit hardware-efficient ansätze and is outside
the scope of formal proof.

## Source & Attribution

- **Title**: *Quantum Wasserstein Compilation: Unitary Compilation using the Quantum Earth Mover's Distance*
- **Author(s)**: Marvin Richter, Abhishek Y. Dubey, Axel Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann
- **Copyright**: Copyright © 2024 Marvin Richter, Abhishek Y. Dubey, Axel Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05849 (`arXiv:2409.05849`); arXiv:2409.05849
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2409_05849.Defs` | Core `n`-qubit Hilbert-space types, Fubini–Study measure, fidelity/HST/LET/QWC costs, quantum Lipschitz norm, primal/dual `W₁`, Pauli strings, `k`-local observables, discriminator LP, and Euler `U₃` gates |
| `Papers.arxiv_2409_05849.WassersteinDuality` | Trace-norm containment (Eq. (8)), `W₁` norm properties, and Proposition 1 (Eq. (7)) strong duality |
| `Papers.arxiv_2409_05849.WassersteinProperties` | Super-additivity across subsystem splits and 3-qubit GHZ non-unitary-invariance separation (Section 2.3) |
| `Papers.arxiv_2409_05849.FidelityBounds` | Pure-state trace norm/distance, Fuchs–van de Graaf and mixed/pure Wasserstein–fidelity bounds (Appendix A), Nielsen's average-fidelity formula (Eq. (5)), and Proposition 2 (Eq. (12)) |
| `Papers.arxiv_2409_05849.PauliAndKLocal` | Pauli basis orthogonality/completeness, `k`-local observable compactness and attainment (Eq. (17)), monotonicity, exactness for `k ≥ n`, and the `< 1` discrepancy witness/repair |
| `Papers.arxiv_2409_05849.DiscriminatorLP` | Discriminator LP soundness, attainment, basic-feasible-solution sparsity (`≤ n` active Pauli strings), and Euler `U₃` ZYZ surjectivity onto `SU(2)` (Eq. (21)) |
| `Papers.arxiv_2409_05849.Gradients` | Empirical QWC cost bounds, Fubini–Study Strong Law of Large Numbers, Proposition 3 (Envelope and Danskin forms), Eq. (19), and Proposition 4 (Eq. (B1)) |
| `Papers.arxiv_2409_05849.GradientWitnesses` | 1-qubit and 2-qubit non-differentiability counterexamples without uniqueness/differentiability hypotheses, plus an explicit non-degenerate joint non-vacuity witness |

## Correspondence with `arXiv:2409.05849`

All Lean declarations below live in `namespace Papers.arxiv_2409_05849`.

| Paper item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Def. 1 (Average Fidelity), Eq. (2) (Section 2.1) | `fubiniStudyMeasure`, `averageFidelity` | Fubini–Study integral on the complex unit sphere via `TauCeti.Probability.uniformSphereMeasure` |
| Eq. (3) (Section 2.1) | `setAverageFidelity` | Empirical average fidelity over a finite probe ensemble |
| Eq. (4), Eq. (5) (Section 2.2) | `hstCost`, `averageFidelity_eq_trace_formula`, `averageFidelity_eq_trace_formula_qubits`, `averageFidelity_eq_of_hstCost` | Nielsen's exact formula proved for arbitrary finite dimension `d ≥ 1` and specialized to `d = 2^n` |
| Eq. (6) (Section 2.2) | `letCost` | Local Loschmidt echo test cost `1 - F̄_A(U, V)` |
| Prop. 1, Eq. (7) (Section 2.3) | `quantumW1Norm`, `quantumW1Dist`, `quantumW1Dual`, `isGreatest_quantumW1Dual`, `quantumW1Dist_eq_dual` | Strong primal–dual equivalence proved via finite-dimensional Hahn–Banach / convex duality (`Mathlib`) |
| Non-unitary invariance & GHZ example (Section 2.3) | `stateZeroThree`, `stateGhzZero`, `stateGhzOne`, `quantumW1Dist_stateGhzZero_stateGhzOne`, `two_le_quantumW1Dist_stateZeroThree_stateGhzOne`, `quantumW1Dist_ghz_strict_lt`, `exists_unitary_ghz_equivalence`, `exists_unitary_quantumW1Dist_ne` | Also documents orthogonality nuance (`inner_stateZeroThree_stateGhzZero_ne_zero`); see Formalization Notes |
| Super-additivity (Section 2.3) | `quantumW1Dist_superadditive` | Valid for all `n` and all `k ≤ n` across first-`k` / last-`(n-k)` marginals |
| Eq. (8) / Eq. (A1) (Section 2.3, Appendix A) | `half_traceNorm_le_quantumW1Dist_le` | `(1/2) ‖ρ - σ‖₁ ≤ W₁(ρ, σ) ≤ (n/2) ‖ρ - σ‖₁` |
| Mixed-state Wasserstein–fidelity bounds (Section 2.3, Appendix A) | `fuchs_van_de_graaf`, `one_sub_quantumW1Dist_le_rootFidelity`, `one_sub_quantumW1Dist_sq_le_quantumFidelity`, `one_sub_two_mul_quantumW1Dist_le_quantumFidelity` | Fuchs–van de Graaf + quadratic and linear mixed-state bounds for `W₁ ≤ 1` |
| Pure-state trace norm & fidelity bounds (Section 2.3, Appendix A) | `traceNorm_pureState_sub_eq`, `traceDistance_pureState_eq`, `sqrt_one_sub_pureFidelity_le_quantumW1Dist`, `one_sub_pureFidelity_le_quantumW1Dist_sq` | Exact factor `2` in trace norm (`traceNorm_pureState_ne_sqrt_one_sub_fidelity` documents Eq. (A5)); downstream bounds hold unconditionally |
| Def. 2, Eq. (11) (Section 4.1) | `qwcCost`, `qwcCost_nonneg`, `qwcCost_self`, `qwcCost_comm`, `qwcCost_eq_zero_iff` | Exact Fubini–Study integral of `W₁(U|ψ⟩, V|ψ⟩)²` and faithfulness up to global phase |
| Prop. 2, Eq. (12) (Section 4.1) | `one_sub_averageFidelity_le_qwcCost` | `1 - F̄(U, V) ≤ C_{QW}(U, V)` |
| Pauli Hamiltonian ansatz & `k`-local count (Eq. (16), Section 4.2) | `pauliString`, `pauliHamiltonian`, `card_pauliString`, `card_kLocalPauli`, `exists_pauliHamiltonian_eq_of_isHermitian` | Complete orthonormal Hermitian basis of size `4^n` and `k`-local count `∑_{j=0}^k C(n, j) 3^j` |
| Eq. (17) (Section 4.2) | `IsKLocalObservable`, `kLocalW1Dist`, `isGreatest_kLocalW1Dist`, `isGreatest_kLocalW1Dist_traceless`, `kLocalW1Dist_mono`, `kLocalW1Dist_eq_quantumW1Dist_of_le`, `sSup_kLocalW1Dist_strict_eq` | Closed ball `‖H‖_L ≤ 1` attains maximum; open ball `< 1` discrepancy documented in Formalization Notes |
| Eq. (18) & infinite-sample limit (Section 4.2) | `empiricalQwcCost`, `empiricalQwcCostFull`, `empiricalQwcCost_eq_full_of_le`, `letCost_le_empiricalQwcCostFull`, `letCost_le_empiricalQwcCost_of_le`, `integral_sample_qwc_eq_qwcCost`, `tendsto_empiricalQwcCostFull_ae_qwcCost`, `tendsto_empiricalQwcCost_ae_qwcCost` | Strong Law of Large Numbers for pairwise independent Fubini–Study probe states |
| Eq. (19) (Section 4.2) | `hasDerivAt_empiricalQwcCost` | Exact derivative of `k`-local empirical QWC cost |
| Prop. 3, Eq. (20) (Section 4.2) | `HasMatrixDerivAt`, `hasDerivAt_kLocalW1Dist_of_differentiableAt`, `deriv_kLocalW1Dist_eq_deriv_trace_of_differentiableAt`, `hasDerivAt_quantumW1Dist_of_differentiableAt`, `hasDerivAt_kLocalW1Dist_of_unique`, `deriv_kLocalW1Dist_eq_deriv_trace_of_unique`, `hasDerivAt_quantumW1Dist_of_unique` | Formalized under both Envelope Theorem (differentiability) and Danskin's Theorem (unique traceless maximizer); see Formalization Notes |
| Eq. (21) (Section 4.3) | `rotZ`, `rotY`, `u3Gate`, `u3Gate_mem_specialUnitaryGroup`, `exists_u3Gate_eq_of_mem_specialUnitaryGroup` | Exact ZYZ Euler parameterization onto `SU(2)` |
| Discriminator LP & sparsity (Eq. (22), Section 4.4) | `IsLpFeasible`, `lpHamiltonian`, `lpW1Dist`, `quantumLipschitzNorm_lpHamiltonian_le_one`, `lpW1Dist_le_kLocalW1Dist`, `isGreatest_lpW1Dist`, `exists_optimal_sparse_lp_solution`, `lp_optimal_zero_support_of_eq` | Basic feasible solution with `≤ n` active Pauli operators via `CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution` |
| Prop. 4, Eq. (B1) (Appendix B) | `hasDerivAt_empiricalQwcCostFull`, `hasDerivAt_empiricalQwcCostFull_zero`, `hasDerivAt_empiricalQwcCost_of_unique_maximizers`, `joint_nonvacuity_witness` | Exact gradient at general `t` and `t = 0`, end-to-end Danskin corollary, and explicit non-degenerate witness |

## Formalization Notes

During formalization of `arXiv:2409.05849` (`main.tex`), we noted five places where the literal compiled text admits a slight precision gap or omitted side condition. In each case, we formalize both a public standard-Lean-axioms witness of the literal discrepancy and the sharp true mathematical statement (preserving all downstream results):

1. **Missing factor of `1/2` in the pure-state trace-norm formula (Appendix A, Eq. (A5))**:
   The text states $\lVert \lvert\psi\rangle\langle\psi\rvert - \lvert\phi\rangle\langle\phi\rvert \rVert_1 = \sqrt{1 - F(\lvert\psi\rangle, \lvert\phi\rangle)}$, omitting the standard factor of $1/2$ that converts the trace norm into the trace distance. For orthogonal pure states such as $\lvert 0\rangle$ and $\lvert 1\rangle$, the trace norm equals $2$ while the right-hand side equals $1$; this is witnessed by `Papers.arxiv_2409_05849.traceNorm_pureState_ne_sqrt_one_sub_fidelity`. The exact identities $\lVert \lvert\psi\rangle\langle\psi\rvert - \lvert\phi\rangle\langle\phi\rvert \rVert_1 = 2\sqrt{1 - F(\lvert\psi\rangle, \lvert\phi\rangle)}$ and $\frac{1}{2}\lVert \lvert\psi\rangle\langle\psi\rvert - \lvert\phi\rangle\langle\phi\rvert \rVert_1 = \sqrt{1 - F(\lvert\psi\rangle, \lvert\phi\rangle)}$ are proved in `Papers.arxiv_2409_05849.traceNorm_pureState_sub_eq` and `Papers.arxiv_2409_05849.traceDistance_pureState_eq`. Because Eq. (A1) carries the matching $1/2$ factor, all subsequent bounds (Eqs. (A6)–(A7) and Eq. (10)) and Proposition 2 (`one_sub_averageFidelity_le_qwcCost`) hold unchanged.

2. **Strict inequality $\lVert H\rVert_L < 1$ inside $\max$ in Eq. (17) (Section 4.2)**:
   Equation (17) writes $W_1^{(k)} = \max(\mathrm{Tr}[H(\rho - \sigma)] : H \in \mathcal{O}_n^{(k)},\, \lVert H\rVert_L < 1)$. Whenever $W_1^{(k)}(\rho, \sigma) > 0$, linearity in $H$ implies that no maximum is attained on the open Lipschitz ball $\lVert H\rVert_L < 1$, as proved in `Papers.arxiv_2409_05849.not_isGreatest_kLocalW1Dist_strict` and concretely witnessed on $\lvert 0\rangle, \lvert 1\rangle$ by `Papers.arxiv_2409_05849.exists_not_isGreatest_kLocalW1Dist_strict`. Replacing $\max$ on $\lVert H\rVert_L < 1$ by $\sup$ gives the exact same value as the attained maximum over the closed ball $\lVert H\rVert_L \le 1$, proved in `Papers.arxiv_2409_05849.sSup_kLocalW1Dist_strict_eq` and `Papers.arxiv_2409_05849.isGreatest_kLocalW1Dist`.

3. **Unstated differentiability and uniqueness hypotheses in Proposition 3 (Section 4.2) and Proposition 4 (Appendix B)**:
   The statements of Propositions 3 and 4 do not explicitly assume differentiability of $\rho(\bm\theta)$ / $U(t)$ or either differentiability of $W_1^{(k)}$ or uniqueness of the maximizing observable $H_W$. Without such a hypothesis, $W_1$—and even $W_1^2$ and the empirical cost $\tilde{C}_{QW}$—can fail to be differentiable even for smooth unitary curves and strictly separated states:
   - On 1 qubit, the smooth curve $\rho(\theta) = \lvert\psi(\theta)\rangle\langle\psi(\theta)\rvert$ with $\lvert\psi(\theta)\rangle = \cos\theta\lvert 0\rangle + \sin\theta\lvert 1\rangle$ and $\sigma = \lvert 0\rangle\langle 0\rvert$ yields $W_1(\rho(\theta), \sigma) = \lvert\sin\theta\rvert$, which is not differentiable at $\theta = 0$ (`Papers.arxiv_2409_05849.not_differentiableAt_quantumW1Dist_without_uniqueness`).
   - On 2 qubits, the smooth unitary family $U(t) = R_Y(2t) \otimes X$, target $V = I \otimes I$, and probe state $\lvert 00\rangle$ satisfy $W_1(U(t)\lvert 00\rangle, V\lvert 00\rangle) = 1 + \lvert\sin t\rvert$ for all $t$. At $t = 0$, the states are distinct ($\rho(0) \neq \sigma$, $W_1(0) = 1 > 0$), yet neither $t \mapsto W_1(t)$ nor $t \mapsto W_1(t)^2 = \tilde{C}_{QW}(U(t), V, \{\lvert 00\rangle\})$ is differentiable at $t = 0$ (`Papers.arxiv_2409_05849.not_differentiableAt_quantumW1Dist_sq_nonzero`).

   We formalize Proposition 3 in both sharp forms—the Envelope Theorem assuming `DifferentiableAt` (`hasDerivAt_kLocalW1Dist_of_differentiableAt`, `hasDerivAt_quantumW1Dist_of_differentiableAt`) and Danskin's Theorem assuming a unique traceless maximizer (`hasDerivAt_kLocalW1Dist_of_unique`, `hasDerivAt_quantumW1Dist_of_unique`)—together with Proposition 4 (`hasDerivAt_empiricalQwcCost`, `hasDerivAt_empiricalQwcCostFull`, `hasDerivAt_empiricalQwcCostFull_zero`, `hasDerivAt_empiricalQwcCost_of_unique_maximizers`) and a concrete non-degenerate witness (`joint_nonvacuity_witness`).

4. **Sparsity count in the discriminator LP (Section 4.4)**:
   The prose notes that the optimal LP weights have "only $n$ non-zero entries." Because the linear program has $n$ inequality constraints, basic feasible solutions have **at most** $n$ non-zero entries (`Papers.arxiv_2409_05849.exists_optimal_sparse_lp_solution`), and can have strictly fewer (e.g., $0 < n$ non-zero entries when $\rho = \sigma$ and $n \ge 1$, witnessed by `Papers.arxiv_2409_05849.lp_optimal_zero_support_of_eq`).

5. **Pairwise orthogonality wording in the 3-qubit GHZ illustration (Section 2.3)**:
   In describing the states $\lvert 000\rangle$, $\lvert\mathrm{GHZ}_2\rangle\lvert 0\rangle$, and $\lvert\mathrm{GHZ}_2\rangle\lvert 1\rangle$, the text calls them "the three pair-wise orthogonal states." While both $\lvert 000\rangle$ and $\lvert\mathrm{GHZ}_2\rangle\lvert 0\rangle$ are orthogonal to $\lvert\mathrm{GHZ}_2\rangle\lvert 1\rangle$ (`inner_stateZeroThree_stateGhzOne`, `inner_stateGhzZero_stateGhzOne`), which suffices to construct a unitary mapping $\lvert\mathrm{GHZ}_2\rangle\lvert 0\rangle \mapsto \lvert 000\rangle$ while fixing $\lvert\mathrm{GHZ}_2\rangle\lvert 1\rangle$ (`exists_unitary_ghz_equivalence`), the first two states have overlap $\langle 000 \mid \mathrm{GHZ}_2, 0\rangle = 1/\sqrt{2} \neq 0$ (`Papers.arxiv_2409_05849.inner_stateZeroThree_stateGhzZero_ne_zero`). The strict $W_1$ separation (`quantumW1Dist_ghz_strict_lt`) and non-unitary invariance (`exists_unitary_quantumW1Dist_ne`) hold unconditionally.
