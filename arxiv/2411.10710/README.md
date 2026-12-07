# Local Operations in Multiparty Quantum Systems (`arXiv:2411.10710v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mithilesh Kumar, *"Local Operations in Multiparty Quantum Systems"* (`arXiv:2411.10710v1`), covering all four theorems and the lemma of `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or megatheorems.

## Formalization Notes

The following discrepancies were identified in the compiled source `main.tex` (`arXiv:2411.10710v1`, Mithilesh Kumar, *"Local Operations in Multiparty Quantum Systems"*). Each substantive discrepancy is accompanied by a compiling Lean 4 counterexample on genuine finite-dimensional Hilbert spaces satisfying all standing assumptions of the paper, together with the repaired characterization.

### 1. Theorem 1 — Full-Schmidt-Rank Condition for $U_A = U_B^{\mathsf{T}}$ (lines 124–178)

- **Source location**: `main.tex` (`arXiv:2411.10710v1`), Theorem 1, lines 124–178 (proof step $V_A = D U_B D^{-1}$ at line 161, and minor exponent typo $\lambda_i^2 u^B_{ij} = \lambda_j u^B_{ij}$ at line 169 for $\lambda_i^2 u^B_{ij} = \lambda_j^2 u^B_{ij}$).
- **Note**: Theorem 1 states that a local unitary $U_B$ of Bob can be simulated by a local unitary $U_A$ of Alice on an arbitrary bipartite state $\lvert \psi \rangle$ if and only if $U_A = U_B^{\mathsf{T}}$ and $U_B = U_1 \oplus \cdots \oplus U_d$ across the eigenspaces of $\rho_B$. The proof inverts the diagonal matrix $D$ of Schmidt coefficients (line 161), which requires $D$ to be nonsingular (full Schmidt rank, $\ker(\rho_B) = \{0\}$). When $\rho_B$ is singular (i.e., has a zero eigenvalue), the action of $U_A$ and $U_B$ on the zero-eigenvalue subspace does not affect $\lvert \psi \rangle$, so simulation can hold with $U_A \ne U_B^{\mathsf{T}}$ (and in fact $U_A$ and $U_B$ may live on spaces of different dimensions).
- **Counterexample**: `Papers.arxiv_2411_10710.bipartiteUnitary_singular_counterexample` (`Papers/arxiv_2411_10710/BipartiteCommutation.lean`). On $\mathbb{C}^2 \otimes \mathbb{C}^2$ with the normalized product state $\lvert \psi \rangle = \lvert 0 \rangle \otimes \lvert 0 \rangle$, $U_A = I_2$, and $U_B = \mathrm{diag}(1, -1)$, we have $(U_A \otimes I_B)\lvert \psi \rangle = (I_A \otimes U_B)\lvert \psi \rangle$ and $[U_B, \rho_B] = 0$, while $M_A \ne M_B^{\mathsf{T}}$.
- **Amended statements**:
  - For arbitrary bipartite states (including singular $\rho_B$), `bipartiteUnitary_eq_iff_support` characterizes $(U_A \otimes I_B)\lvert \psi \rangle = (I_A \otimes U_B)\lvert \psi \rangle$ by transpose equality on the Schmidt support together with support invariance and vanishing between distinct positive Schmidt coefficients, and `exists_bipartiteUnitary_eq_iff_commute_reducedDensityRight` proves $(\exists U_A,\, (U_A \otimes I_B)\lvert \psi \rangle = (I_A \otimes U_B)\lvert \psi \rangle) \iff [U_B, \rho_B] = 0$.
  - Under full Schmidt rank ($\lambda_i > 0$ for all $i$), `bipartiteUnitary_eq_iff_of_pos` and `bipartiteUnitary_eq_iff_blockDiagonal` recover the exact statement $M_A = M_B^{\mathsf{T}}$ and block-diagonal unitary decomposition $U_B = \bigoplus_\mu U_\mu$ across the eigenspaces of $\rho_B$.

### 2. Theorem 2 — Orthogonality Condition for $N \ge 3$ and Normalization Exponent (lines 181–209)

- **Source location**: `main.tex` (`arXiv:2411.10710v1`), Theorem 2, lines 181–209 (normalization formulas at lines 201–202, and unitary step at line 208).
- **Note**:
  1. Theorem 2 states that in any Schmidt-decomposable multipartite state, any local quantum operation performed by one party can be simulated by any other party up to local unitaries. In the proof (line 208), the constructed local unitaries $U_A : \lvert k_A \rangle \mapsto \lvert \ell_A \rangle$ and $U_B : \lvert \ell_B \rangle \mapsto \lvert k_B \rangle$ attempt to swap the independent summation indices $k$ and $\ell$, which is not a well-defined linear operator when a single operator $B_j$ produces overlapping outputs $B_j \lvert \ell_B \rangle$ across different $\ell$. For $N = 2$ parties, arbitrary local operations and complete measurements are indeed simulable by the Lo–Popescu argument via the reduced density matrix (`bipartite_localOp_simulable`, `bipartite_measurement_simulation`). For $N \ge 3$ parties, however, applying $B_j$ at site $q$ and applying any $A_j$ at site $p \ne q$ leave the purity of the remaining site $c \notin \{p, q\}$ invariant under local unitaries, which forces the single-site purity at site $q$ to match that at site $c$ — equivalently, $\langle B_j \lvert \ell_q \rangle, B_j \lvert \ell'_q \rangle \rangle = 0$ for all $\ell \ne \ell'$.
  2. At lines 201–202, the normalization constants $a, b$ multiplying the unnormalized post-measurement states at lines 196–197 are written as $a = \sum_{k,\ell} \lambda_\ell^2 \lvert A^j_{k\ell} \rvert^2$ rather than $a^{-2} = \sum_{k,\ell} \lambda_\ell^2 \lvert A^j_{k\ell} \rvert^2$ (the squared norm of the unnormalized post-measurement state; compare Theorem 4, lines 268–269, where the $-2$ exponent is written correctly).
- **Counterexample**: `Papers.arxiv_2411_10710.multipartite_measurement_non_simulable_counterexample` (`Papers/arxiv_2411_10710/MultipartiteOperations.lean`). On the $3$-qubit space `MultiTensor (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 2))` with the normalized Schmidt-decomposable state $\lvert \psi \rangle = \frac{3}{5}\lvert 000 \rangle + \frac{4}{5}\lvert 111 \rangle$ and Bob's complete projective Hadamard measurement $\{ \lvert + \rangle\langle + \rvert, \lvert - \rangle\langle - \rvert \}$, no local operator $A$ on Alice and local unitaries $U_0 \otimes U_1 \otimes U_2$ satisfy $(I \otimes B_0 \otimes I)\lvert \psi \rangle = (U_0 \otimes U_1 \otimes U_2)(A \otimes I \otimes I)\lvert \psi \rangle$.
- **Amended statements**:
  - `norm_sq_localMultiOp_schmidt` (`Papers/arxiv_2411_10710/MultipartiteTensor.lean`) proves the exact squared-norm identity $\lVert (I \otimes \cdots \otimes A_p \otimes \cdots \otimes I)\lvert \psi \rangle \rVert^2 = \sum_{k,\ell} \lambda_\ell^2 \lvert \langle e_k, A u_{p,\ell} \rangle \rvert^2$ over heterogeneous party spaces `H : Fin N → Type u`.
  - `bipartite_localOp_simulable` and `bipartite_measurement_simulation` (`Papers/arxiv_2411_10710/BipartiteMeasurement.lean`) establish simulation of arbitrary local operators and complete measurements for $N = 2$.
  - For $N \ge 3$ over heterogeneous party spaces `H : Fin N → Type u`, `multipartite_localOp_simulable_iff` proves that local-operator simulation holds if and only if $\langle B u_{q,\ell_1}, B u_{q,\ell_2} \rangle = 0$ for all $\ell_1 \ne \ell_2$, and `multipartite_complete_measurement_simulation` establishes complete-measurement simulation under this sharp orthogonality condition (with non-vacuity verified on $\mathbb{C}^2 \otimes \mathbb{C}^3 \otimes \mathbb{C}^4$ by `exists_multipartite_measurement_simulation_witness`).

## Source & Attribution

- **Title**: *Local Operations in Multiparty Quantum Systems*
- **Author(s)**: Mithilesh Kumar
- **Copyright**: Copyright © 2024 Mithilesh Kumar (retained by the author under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10710 (`arXiv:2411.10710v1`, arXiv quant-ph, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The licensed material is provided as-is without warranties, per Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This repository directory contains an AI-generated Lean 4 adaptation translating and formalizing the mathematical statements and proofs of the source paper, including the explicit repaired statements and counterexamples documented in `## Formalization Notes`. No endorsement by or affiliation with the original author is implied.

## Formalization Context

All results are formalized on finite-dimensional complex Hilbert spaces (`InnerProductSpace ℂ`, `TensorProduct`, `LinearIsometryEquiv`, `Matrix`, `QuantumInformation.IsNormalizedState`, and `QuantumInformation.IsDensityOperator`), isolated inside `namespace Papers.arxiv_2411_10710`.

Two statements in `arXiv:2411.10710v1` require explicit additional conditions to hold as stated (Theorems 1 and 2); for each case, this formalization proves both a compiling counterexample to the literal statement and the sharp repaired characterization, documented in `## Formalization Notes`.

## Source-to-Module Map

| Source item (`main.tex`, `arXiv:2411.10710v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Bipartite Schmidt decomposition & reduced density operators (lines 124–178) | `Papers/arxiv_2411_10710/SchmidtAndDensity.lean` | `exists_orthonormalBasis_of_orthonormal`, `exists_bipartite_schmidt_decomposition`, `sliceLeft`, `sliceRight`, `reducedDensityLeft`, `reducedDensityRight`, `isDensityOperator_reducedDensityLeft`, `isDensityOperator_reducedDensityRight` |
| Theorem 1: Bipartite local unitary simulation (lines 124–178) | `Papers/arxiv_2411_10710/BipartiteUnitary.lean`, `Papers/arxiv_2411_10710/BipartiteCommutation.lean` | `bipartiteUnitary_eq_iff_support`, `bipartiteUnitary_eq_iff_of_pos`, `blockDiagonal_submatrix_mem_unitaryGroup`, `commute_diagonal_iff_blockDiagonal`, `bipartiteUnitary_eq_iff_blockDiagonal`, `exists_bipartiteUnitary_eq_iff_commute_reducedDensityRight`, `bipartiteUnitary_singular_counterexample`, `exists_bipartiteUnitary_simulation_witness` |
| Theorem 2: Multipartite setup, local operators, and normalization (lines 181–209) | `Papers/arxiv_2411_10710/MultipartiteTensor.lean` | `MultiTensor`, `pureMultiTensor`, `factorMultiMap`, `localMultiOp`, `factorMultiUnitary`, `localMultiUnitary`, `IsSchmidtDecomposable`, `IsCompleteMeasurement`, `norm_sq_localMultiOp_schmidt` |
| Theorem 2: Local operation and measurement simulation for $N \ge 3$ (lines 181–209) | `Papers/arxiv_2411_10710/MultipartiteOperations.lean` | `multipartite_localOp_simulable_iff`, `multipartite_complete_measurement_simulation`, `multipartite_measurement_non_simulable_counterexample`, `exists_multipartite_measurement_simulation_witness` |
| Theorem 2: Bipartite ($N = 2$) local operation and measurement simulation (lines 179–209) | `Papers/arxiv_2411_10710/BipartiteMeasurement.lean` | `bipartite_localOp_simulable`, `bipartite_measurement_simulation` |
| Theorem 3 & Lemma 1: Tripartite Schmidt decomposition and matricization identities (lines 211–257) | `Papers/arxiv_2411_10710/TripartiteSchmidt.lean` | `assocA_BC`, `assocB_AC`, `tripartiteReducedA`, `tripartiteReducedB`, `tripartiteReducedC`, `exists_tripartite_schmidt_decomposition`, `tripartite_schmidt_decomposition`, `tripartite_schmidt_basis_decomposition`, `tripartite_reducedDensity_and_matrix_mul` |
| Theorem 4: Tripartite local measurement simulation (lines 259–330) | `Papers/arxiv_2411_10710/TripartiteMeasurement.lean` | `partialSwapAB`, `partialSwapABInv`, `leftMeasNormSq`, `midMeasNormSq`, `tripartite_matrix_simulation_iff`, `tripartite_measurement_simulation`, `tripartite_complete_measurement_simulation`, `exists_tripartite_measurement_simulation_witness` |
| Root re-export | `Papers/arxiv_2411_10710.lean` | Re-exports all eight modules above |

## Building

```bash
lake build
```
