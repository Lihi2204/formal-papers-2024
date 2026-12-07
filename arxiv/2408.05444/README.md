# Greedy Randomized Block Kaczmarz Method for Matrix Equation $AXB=C$ (`arXiv:2408.05444v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wenli Wang, Duo Liu, and Gangrong Qu, *"Greedy randomized block Kaczmarz method for matrix equation $AXB=C$ and its applications in color image restoration"* (`arXiv:2408.05444v2`). All declarations live under `namespace Papers.arxiv_2408_05444` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2408.05444.lean`](Papers/arxiv_2408_05444/) | Public umbrella | Re-exports all submodules below |
| [`Defs.lean`](Papers/arxiv_2408_05444/Defs.lean) | Sections 1–4 (eqs. (1.1), (2.2), (2.3), (3.1), (4.1)–(4.3), (4.13)–(4.16)) | `IsConsistent`, `leastNormSol`, `generalSol`, `initProjectedSol`, `frobCondNumber`, `rowNormSq`, `rowBlockStep`, `mebkIter`, `merbkStepPMF`, `megrbkStepPMF`, `mergrbkStepPMF`, `IsMemwrbkTrajectory`, `kaczmarzTrajPMF`, `kaczmarzExpectation` |
| [`MatrixPreliminaries.lean`](Papers/arxiv_2408_05444/MatrixPreliminaries.lean) | Section 2 (eqs. (2.1)–(2.2), Lemma 2.1) | `isConsistent_iff_mul_pinv_mul`, `leastNormSol_mul_eq_of_isConsistent`, `generalSol_mul_eq_of_isConsistent`, `eq_generalSol_of_mul_eq`, `norm_sq_eq_norm_leastNormSol_sq_add`, `leastNormSol_eq_of_fullColumnRowRank`, `leastNormSol_eq_of_fullRowColumnRank`, `lemma_2_1`, `norm_mul_mul_sq_ge_of_mem_range_kronecker` |
| [`StepPreliminaries.lean`](Papers/arxiv_2408_05444/StepPreliminaries.lean) | Section 2 (Lemma 2.2, eq. (2.3)) & Section 3 (eqs. (3.4)–(3.7)) | `rowBlockStep_sub_pinv_invariant`, `vec_mem_range_kronecker_transpose_iff`, `rowBlockStep_vec_mem_range_kronecker`, `norm_rowBlockStep_sub_sq_le`, `kaczmarzExpectation_succ_tower`, `lemma_2_2_merbk_convergence` |
| [`CyclicBlockKaczmarz.lean`](Papers/arxiv_2408_05444/CyclicBlockKaczmarz.lean) | Section 3 (Algorithm 3.1, Remark 3.1, Lemma 3.2, Theorem 3.3, eqs. (3.1)–(3.16)) & Section 5 (Example 5.1) | `mebkIndex_add_card`, `mebkIndex_cycle`, `lemma_3_2_mebk_invariant`, `theorem_3_3_mebk_convergence`, `example_5_1_rrn_tendsto_zero` |
| [`GreedyBlockKaczmarz.lean`](Papers/arxiv_2408_05444/GreedyBlockKaczmarz.lean) | Section 4 (Algorithms 4.1–4.2, Remarks 4.1–4.6, Theorems 4.2 & 4.5, eqs. (4.1)–(4.15)) | `megrbkIndexSet_nonempty`, `mergrbkIndexSet_nonempty`, `megrbkThreshold_ge_inv_frobenius_sq`, `megrbkThreshold_ge_half_inv_active`, `megrbk_rate_le_merbk`, `mergrbk_rate_le_merbk`, `mergrbk_rate_antitone_theta`, `theorem_4_2_megrbk_convergence`, `theorem_4_5_mergrbk_convergence` |
| [`MaxWeightedBlockKaczmarz.lean`](Papers/arxiv_2408_05444/MaxWeightedBlockKaczmarz.lean) | Section 4 (Algorithm 4.3, Remark 4.7, Theorem 4.8, eqs. (4.16)–(4.18)) | `theorem_4_8_memwrbk_convergence`, `memwrbk_eq_4_16_literal_counterexample` |
| [`ColorImageRestoration.lean`](Papers/arxiv_2408_05444/ColorImageRestoration.lean) | Section 6 (RGB color image blur model $B = A X A_c^T$) | `colorImageMatrix`, `colorImageBlurForward`, `colorImageCrossChannelMatrix`, `colorImageCrossChannelMatrix_det`, `colorImageDeblur_leastNormSol_eq` |

## Scope

- All theoretical definitions, algebraic invariants, singular-value and Kronecker bounds, conditional and unconditional expectation convergence theorems, deterministic convergence theorems, rate comparisons, and the noiseless three-channel RGB color image forward model $B = A X A_c^T$ from `arXiv:2408.05444v2` are formalized and proved under standard Lean axioms.
- Empirical timing/iteration tables and experimental PSNR/SSIM image restoration benchmarks in Sections 5 and 6 (Tables 1–9, Figures 1–8) are numerical MATLAB experiments rather than mathematical theorems; the analytical RRN convergence in Example 5.1 (`example_5_1_rrn_tendsto_zero`) and the noiseless RGB blur model in Section 6 (`colorImageDeblur_leastNormSol_eq`) are formalized.

## Formalization Notes

Source: Wenli Wang, Duo Liu, Gangrong Qu, *"Greedy randomized block Kaczmarz method for matrix equation $AXB=C$ and its applications in color image restoration"*, `arXiv:2408.05444v2` (`Greedy_randomized_block_Kaczmarz.tex`).

### 1. Off-by-one product upper limit and subscript typo in Theorem 4.8, eq. (4.16)

- **Location**: Section 4, Theorem 4.8, eq. (4.16) (`Greedy_randomized_block_Kaczmarz.tex`, lines 1189–1195).
- **Compiled text**: States
  $$\|X^k - X_*\|_F^2 \le \left(\prod_{l=0}^k \widetilde{\rho}_l\right) \|X^0 - X_*\|_F^2$$
  where $\widetilde{\rho}_0 = 1 - \frac{(2\alpha - \alpha^2\|B\|_2^2)\|B\|_F^2}{\kappa_{F,2}^2(B^T \otimes A)}$ and $\rho_l = 1 - \frac{2\alpha - \alpha^2\|B\|_2^2}{\gamma_k}\sigma_{\min}^2(A)\sigma_{\min}^2(B)$ for $l = 1, 2, \dots, k$.
- **Note**:
  1. For $k = 0$, the product $\prod_{l=0}^0 \widetilde{\rho}_l = \widetilde{\rho}_0$ has $1$ factor and bounds $\|X^0 - X_*\|_F^2 \le \widetilde{\rho}_0 \|X^0 - X_*\|_F^2$, which is false whenever $X^0 \ne X_*$ and $0 < \widetilde{\rho}_0 < 1$. The induction from eqs. (4.17) and (4.18) ($k+1$ steps from $X^0$ to $X^{k+1}$) bounds $\|X^{k+1} - X_*\|_F^2$ by the $k+1$ factors $l = 0, \dots, k$ (equivalently, $\|X^k - X_*\|_F^2$ is bounded by $\prod_{l=0}^{k-1} \widetilde{\rho}_l$).
  2. In the formula defining $\widetilde{\rho}_l$ for $l \ge 1$, the denominator is written $\gamma_k$ (and the symbol $\rho_l$ is written instead of $\widetilde{\rho}_l$) rather than the step-$l$ active row energy $\gamma_l$.
- **Formal counterexample and repair**:
  - Counterexample: [`Papers.arxiv_2408_05444.memwrbk_eq_4_16_literal_counterexample`](Papers/arxiv_2408_05444/MaxWeightedBlockKaczmarz.lean) instantiates $A = I_2$, $B = I_2$, $C = 0$, $X^0 = I_2$, $\alpha = 1$, where all hypotheses of Theorem 4.8 hold, $X_* = 0$, $\|X^0 - X_*\|_F^2 = 2$, and $\widetilde{\rho}_0 = 1/2$, giving $\widetilde{\rho}_0 \|X^0 - X_*\|_F^2 = 1 < 2 = \|X^0 - X_*\|_F^2$.
  - Repair: [`Papers.arxiv_2408_05444.theorem_4_8_memwrbk_convergence`](Papers/arxiv_2408_05444/MaxWeightedBlockKaczmarz.lean) proves the $k+1$-step product bound
    $$\|X^{k+1} - X_*\|_F^2 \le \left(\prod_{l=0}^k \widetilde{\rho}_l\right) \|X^0 - X_*\|_F^2 \le \widetilde{\rho}_0^{k+1} \|X^0 - X_*\|_F^2$$
    with step-dependent active row energy $\gamma_l$ in $\widetilde{\rho}_l$.

### 2. Random step-dependent contraction factors in Theorems 4.2 and 4.5, eqs. (4.3), (4.12), and (4.15)

- **Location**: Section 4, Theorem 4.2, eqs. (4.3) and (4.12) (`Greedy_randomized_block_Kaczmarz.tex`, lines 858–862 and 1009–1015), and Theorem 4.5, eq. (4.15) (`Greedy_randomized_block_Kaczmarz.tex`, lines 1103–1107).
- **Compiled text**: Takes full expectation of the conditional bound $E_k[\|X^{k+1} - X_*\|_F^2] \le \rho_k \|X^k - X_*\|_F^2$ to write $E[\|X^{k+1} - X_*\|_F^2] \le \rho_k E[\|X^k - X_*\|_F^2]$ and $E[\|X^{k+1} - X_*\|_F^2] \le \left(\prod_{l=0}^k \rho_l\right) \|X^0 - X_*\|_F^2$ (and analogously with $\rho_{l,\theta}$ in eq. (4.15)), treating $\rho_l$ and $\rho_{l,\theta}$ as deterministic constants outside $E[\cdot]$.
- **Note**: Because the zero-residual row set $\Omega_l = \{i \mid \|R^l_{i,:}\|_2^2 = 0\}$ depends on the random iterate $X^l$, the scalars $\gamma_l$, $\varphi_l$, $\phi_l$, $\rho_l$, and $\rho_{l,\theta}$ are trajectory-dependent random variables (and $\gamma_l = 0$ on trajectories that reach $R^l = 0$ in finite time) rather than deterministic constants that factor outside $E[\cdot]$.
- **Formal repair**: [`Papers.arxiv_2408_05444.theorem_4_2_megrbk_convergence`](Papers/arxiv_2408_05444/GreedyBlockKaczmarz.lean) and [`Papers.arxiv_2408_05444.theorem_4_5_mergrbk_convergence`](Papers/arxiv_2408_05444/GreedyBlockKaczmarz.lean) prove the exact full-expectation step bound $E[\|X^{k+1} - X_*\|_F^2] \le E[\rho_k(X^k) \|X^k - X_*\|_F^2]$ (and $E[\rho_{k,\theta}(X^k) \|X^k - X_*\|_F^2]$) together with the deterministic geometric convergence bound $E[\|X^{k+1} - X_*\|_F^2] \le \rho_0^{k+1} \|X^0 - X_*\|_F^2$ derived from $\rho_l \le \rho_0$ and $\rho_{l,\theta} \le \rho_0$.

### 3. Matrix dimension typo $B \in \mathbb{R}^{n \times q}$ in Lemma 2.2 and Theorems 3.3, 4.2, 4.5, and 4.8

- **Location**: Section 2 (Lemma 2.2), Section 3 (Theorem 3.3), and Section 4 (Theorems 4.2, 4.5, and 4.8).
- **Compiled text**: Writes $B \in \mathbb{R}^{n \times q}$ in the statement hypotheses, whereas eq. (1.1) and Section 1 specify $A \in \mathbb{R}^{m \times p}$, $B \in \mathbb{R}^{q \times n}$, and $C \in \mathbb{R}^{m \times n}$ with $X \in \mathbb{R}^{p \times q}$.
- **Formalization**: All Lean declarations consistently use `B : Matrix q n ℝ`, matching eq. (1.1), the matrix product $A X B = C$, and the Kronecker product $B^T \otimes A$.

## Source & Attribution

- **Title**: Greedy randomized block Kaczmarz method for matrix equation $AXB=C$ and its applications in color image restoration
- **Authors**: Wenli Wang, Duo Liu, Gangrong Qu
- **Source**: `arXiv:2408.05444v2` (<https://arxiv.org/abs/2408.05444>), source archive `Greedy_randomized_block_Kaczmarz.tex` (initial preprint 2024; v2 updated 2026-02-05)
- **Copyright**: Copyright © 2024–2026 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical license summary at <https://creativecommons.org/licenses/by/4.0/> and full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Warranty Disclaimer**: As provided in Section 5 of the CC BY 4.0 legal code, the source work and this adaptation are provided as-is without warranties of any kind.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adapted work translating the definitions, theorem statements, and proofs of the source preprint into Lean 4. No endorsement by the original authors is implied.
