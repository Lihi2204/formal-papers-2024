# Formalization of `arxiv-2407.13066`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Sreeram Venkat, Milinda Fernando, Stefan Henneking, and Omar Ghattas,
> *Fast And Scalable FFT-Based GPU-Accelerated Algorithms for Block-Triangular Toeplitz Matrices With
> Application to Linear Inverse Problems Governed by Autonomous Dynamical Systems*
> (`arXiv:2407.13066`).

## Source & Attribution

- **Title**: *Fast and Scalable FFT-Based GPU-Accelerated Algorithms for Block-Triangular Toeplitz Matrices with Application to Linear Inverse Problems Governed by Autonomous Dynamical Systems*
- **Author(s)**: Sreeram Venkat, Milinda Fernando, Stefan Henneking, Omar Ghattas
- **Copyright**: Copyright © 2025 Sreeram Venkat, Milinda Fernando, Stefan Henneking, Omar Ghattas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13066 (`arXiv:2407.13066v2`; upstream `NOTICE` records the SISC 2025-10-09 revision with no separate `vN` version suffix); DOI: https://doi.org/10.1137/24m1683172; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all formalizable mathematical definitions, algorithms, spectral/Toeplitz equivalences, Tikhonov variational and effective-rank theorems, FLOP/storage complexity bounds, communication-grid optimization theorems, weak-scaling dichotomies, and arithmetic-intensity asymptotics in `background.tex`, `methods.tex`, `conclusions.tex`, `appendix.tex`, and Sections 4.1–4.2. Formalization of the dynamical system begins at the time-discretized LTI model (`eq:LTI-time-stepping`, motivated by the illustrative continuous PDE `eq:LTI`), integer-divisor selection and hardware-topology perturbation checks in `alg:grid` are practical heuristics paired with the formalized continuous optimization, and empirical GPU wall-clock benchmarks and roofline plots in `numerical_results.tex` and `appendix.tex` are represented via their analytical FLOP, communication, and arithmetic-intensity formulas rather than hardware measurements.

## Module Overview

### Reusable Library Extensions (`PaperLib/`)

- `PaperLib.Analysis.Fourier.CirculantToeplitz` (`PaperLib/Analysis/Fourier/CirculantToeplitz.lean`): 1D unitary DFT circulant diagonalization, `unitaryDFT1D`/`posDFTMatrix`/`ZMod.dft` bridges, `zeroPadFin`/`headFin`, `2n × 2n` `toeplitzCirculant` and `circulantEmbed`, and exact FFT Toeplitz forward/transpose/adjoint matvecs.
- `PaperLib.LinearAlgebra.Matrix.BlockSwap` (`PaperLib/LinearAlgebra/Matrix/BlockSwap.lean`): Product-index transposition `Matrix.prodSwap` (TOSI ↔ SOTI), `prodSwapLinearEquiv`, `prodSwapRingEquiv`, TOSI ↔ SOTI bridge for `Matrix.blockDiagRect` (from `PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT`), `Matrix.blockFourierBlocks`, bridge to `Matrix.blockCirculantFreq` and `Matrix.blockCirculant`, and Kronecker negative-phase unitary DFT block-diagonalization and converse characterization for `Matrix.IsBlockCirculant`.

### Paper Formalization (`Papers/arxiv_2407_13066/`)

Package target: `Papers_arxiv_2407_13066` (modules under `Papers/arxiv_2407_13066/`), with all paper declarations isolated inside `namespace Papers.arxiv_2407_13066`.

| Module | Paper Sections | Highlights |
| :--- | :--- | :--- |
| `DiscreteLTI` | §§2.1–2.3 (`background.tex`, `conclusions.tex`) | `ltiKernel`, `ltiP2O`, `ltiFeedthroughP2O` (via `Matrix.blockLowerToeplitz`), `IsBlockToeplitz` & `IsBlockLowerTriangular`, `controlTrajectory` equivalence, SOTI `IsToeplitz` blocks, solve-count/FLOP/storage/grid-parameter identities, `1000×`/`750×` speedups, parametric bounds, LTI/LTV witnesses |
| `RegularizedInverseProblem` | §2.2 (`background.tex`) | `regMisfitFunctional`, `regHessian`, `regNormalRHS`, `regMinimizer`, variational iff & uniqueness, Hilbert-space `tikhonovMinimizer` bridge, `precondMisfitHessian` compact perturbation & `rank ≤ N_d * N_t`, matrix-free forward/adjoint action |
| `BlockToeplitzFFT` | §§2.4, 3.1, 3.3–3.5, App. A (`background.tex`, `methods.tex`, `appendix.tex`) | `sotiKernelBlock`, `p2oBlockSpectrum`, Algorithms 1–3 exact local forward & adjoint FFT matvecs over `Matrix.blockLowerToeplitz` and `Matrix.blockDiagRect`, cross-bridges to `BlockToeplitzDFT`, Appendix A EWP+reduction equivalence & `1M + 4V < 3M + 2V` I/O inequality, all-`n ≥ 1` DFT errata & `Fin 2` witnesses |
| `ProcessorGridFFT` | §§3.2–3.5 (`methods.tex`) | `fiberProcMat`, `procLocalMat`, `procLocalParam`, `procLocalData`, `procLocalKernel`, broadcast-compute-reduce identities, non-divisible ceiling-padded 2D processor-grid FFT matvecs, non-divisible & non-Toeplitz witnesses |
| `LtiInverseFFT` | §§2.1–2.4, §§3.1–3.5 (`background.tex`, `methods.tex`) | End-to-end LTI ↔ `Matrix.blockLowerToeplitz` ↔ FFT forward/adjoint ↔ `controlTrajectory` ↔ distributed grid ↔ matrix-free `regHessian` / variational FFT normal equations & `rank ≤ N_d * N_t` bridge + joint `Fin 2` witness |
| `CommunicationScaling` | §§3.6–3.7, §4 (`methods.tex`, `numerical_results.tex`) | `commCost`, `modGridCost`, `modCommCost`, exact derivatives & strict convexity, unique minimizer & optimal aspect-ratio trichotomy (`alg:grid`), integer square-grid impossibility, weak-scaling `L < 1`/`L = 1`/`L > 1` dichotomy, SBGEMV arithmetic intensity `→ 1/2` & vector-work dominance, `N_t^2/2` vs `2 N_t log(2 N_t)` scaling, `p = 80`/`48` benchmarks & column-broadcast witness |

## Source Correspondence

| Paper Location | Label(s) | Lean Module(s) |
| :--- | :--- | :--- |
| `background.tex` §§2.1, 2.3 | `eq:LTI-time-stepping`, `eq:LTI-time-discrete`, `eq:LTI-matrix`, `eq:ShiftInvariance`, `eq:p2o` | `DiscreteLTI`, `LtiInverseFFT` |
| `background.tex` §2.2 | `eq:ObjectiveFunctional`, `eq:LinearInverseProblem`, effective rank & matrix-free Hessian | `RegularizedInverseProblem`, `DiscreteLTI`, `LtiInverseFFT` |
| `background.tex` §2.4 | `eq:ToeplitzMatrix`, `eq:CirculantMatrix`, `eq:FFTMatrixVectorProduct` | `CirculantToeplitz`, `BlockToeplitzFFT` |
| `methods.tex` §3.1 | `eq:BlockToeplitzMatrix`, `sec:IndexTransformation` | `BlockSwap`, `BlockToeplitzDFT`, `BlockToeplitzFFT`, `LtiInverseFFT` |
| `methods.tex` §3.2 | `sec:ReadingBlockToeplitz`, `eq:ProcToeplitzBlocks`, `eq:ProcParamVec`, `eq:ProcDataVec`, `eq:BlockMatvec`, `eq:BlockTransMatvec` | `ProcessorGridFFT`, `LtiInverseFFT` |
| `methods.tex` §§3.3–3.5 | `alg:setup`, `alg:matvec`, `alg:matvec2`, `sec:LocalMatvec`, `sec:MatvecWithBlockToeplitzConjugateTranspose`, `eq:AdjointFFTMatvec`, `sec:ReductionOverMultipleGPUs` | `BlockToeplitzFFT`, `ProcessorGridFFT`, `LtiInverseFFT` |
| `methods.tex` §§3.6–3.7 | `sec:ComputationalCost`, `tab:ComputationalCost`, `sec:gpu-grid`, `eq:modcost`, `eq:comm-cost`, `alg:grid`, `sec:scaling-remark` | `CommunicationScaling` |
| `numerical_results.tex` §4, `conclusions.tex` | `sec:SingleGPU`, `sec:MultiGPU` | `CommunicationScaling`, `DiscreteLTI` |
| `appendix.tex` App. A | `sec:appendix-alt-matvec` | `BlockToeplitzFFT` |

## Formalization Notes

Three formula/table discrepancies in `arXiv:2407.13066` were identified, disproved via explicit Lean counterexamples, and repaired — see [Formalization Notes](#formalization-notes):

1. **`eq:FFTMatrixVectorProduct` (`background.tex:305–308`)**: writes $(2n)^{-1/2}$ instead of $\sqrt{2n}$, failing for all $n \ge 1$ (`1/2 ≠ n` in `Papers.arxiv_2407_13066.toeplitz_inv_sqrt_unitaryDFT1D_ne_mulVec`, `Papers.arxiv_2407_13066.toeplitz_inv_sqrt_posDFTMatrix_ne_mulVec`).
2. **`eq:AdjointFFTMatvec` (`methods.tex:192–198`)**: repeats $(2n)^{-1/2}$, failing for all $n \ge 1$ (`1/2 ≠ n` in `Papers.arxiv_2407_13066.toeplitz_conjTranspose_inv_sqrt_unitaryDFT1D_ne_mulVec`).
3. **`tab:ComputationalCost` (`methods.tex:222`)**: forward Broadcast Vector writes $\log c$ instead of $\log r$ (`Papers.arxiv_2407_13066.commCost_four_one_pos_of_log_col_zero`).

Statement and formula discrepancies identified while formalizing `arXiv:2407.13066`
(`arXiv:2407.13066`, DOI `10.1137/24m1683172`; Venkat, Fernando, Henneking, and Ghattas,
*Fast And Scalable FFT-Based GPU-Accelerated Algorithms for Block-Triangular Toeplitz Matrices With
Application to Linear Inverse Problems Governed by Autonomous Dynamical Systems*).

---

### Discrepancy 1 — `1 / sqrt(2n)` DFT Eigenvalue Prefactor in `eq:FFTMatrixVectorProduct`

1. **Source location**: `background.tex`, lines 305–308.
2. **Discrepancy and mathematical explanation**: The text writes that for an `n × n` Toeplitz
   matrix `M_toep` embedded in its `2n × 2n` circulant extension `M_circ` and a DFT matrix `D`,
   $$M_{\mathrm{circ}} = (2n)^{-1/2} D^{-1} \mathrm{diag}((\widehat{M}_{\mathrm{circ}})_{0:}) D,
   \qquad
   M_{\mathrm{circ}} u = \mathrm{IFFT}\!\left(\frac{1}{\sqrt{2n}} (\widehat{M}_{\mathrm{circ}})_{0:} \odot \hat{u}\right),$$
   while treating `D` as unitary (`D^{-1} = D^*` in `methods.tex`, line 192). With unitary DFT
   normalization $D_{k,j} = (2n)^{-1/2} \exp(\mp 2\pi i k j / (2n))$, transforming the first column
   $(M_{\mathrm{circ}})_{0:}$ already divides by $\sqrt{2n}$, so the eigenvalues of $M_{\mathrm{circ}}$
   are $\sqrt{2n}\,(D(M_{\mathrm{circ}})_{0:})_k$ rather than
   $(2n)^{-1/2}\,(D(M_{\mathrm{circ}})_{0:})_k$.
   Using $(2n)^{-1/2}$ introduces an extra factor of $1/(2n)$.
   Counterexample (for every `n ≥ 1`): take `M_toep = Matrix.of (fun _ _ ↦ 1)` (the all-ones
   `n × n` Toeplitz matrix) and `x = fun _ ↦ 1`. The true product at index `0` is
   `(M_toep *ᵥ x) 0 = n`, whereas the `(2n)^{-1/2}` formula evaluates to `(2n)^{-1} * n = 1/2 ≠ n`.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2407_13066/BlockToeplitzFFT.lean`):
   - `Papers.arxiv_2407_13066.toeplitz_inv_sqrt_unitaryDFT1D_ne_mulVec` (standard `-2πi` unitary
     DFT `Matrix.unitaryDFT1D`): for all `n : ℕ` with `0 < n`, proves `M_toep.IsToeplitz`, the
     `(2n)^{-1/2}` formula evaluates to `(1 / 2 : ℂ)`, `(M_toep *ᵥ x) ⟨0, hn⟩ = (n : ℂ)`, and
     `(1 / 2 : ℂ) ≠ (n : ℂ)`.
   - `Papers.arxiv_2407_13066.toeplitz_inv_sqrt_posDFTMatrix_ne_mulVec` (`+2πi` unitary DFT
     `Matrix.posDFTMatrix`): proves the same `(1 / 2 : ℂ) ≠ (n : ℂ)` discrepancy for all `n ≥ 1`.
4. **Repaired Lean theorems**:
   - `Matrix.IsToeplitz.mulVec_eq_headFin_unitaryDFT1D` and
     `Matrix.IsToeplitz.mulVec_eq_headFin_posDFTMatrix`
     (`PaperLib/Analysis/Fourier/CirculantToeplitz.lean`),
   - `Matrix.mulVec_blockToeplitz_complex_eq_fft` (`PaperLib/LinearAlgebra/Matrix/BlockToeplitzDFT.lean`),
   - `Papers.arxiv_2407_13066.p2oBlockSpectrum` and
     `Papers.arxiv_2407_13066.p2oFFTForwardVec_eq_mulVec`
     (`Papers/arxiv_2407_13066/BlockToeplitzFFT.lean`),
   all of which multiply `(Matrix.unitaryDFT1D (2 * n) *ᵥ Matrix.circulantEmbedVec T) k` (or the
   `posDFTMatrix` analogue) by `(Real.sqrt (2 * n) : ℂ)` and hold unconditionally for all `n : ℕ`
   and all `T : Matrix (Fin n) (Fin n) ℂ` with `T.IsToeplitz`.

---

### Discrepancy 2 — `1 / sqrt(2n)` Prefactor Repeated in `eq:AdjointFFTMatvec`

1. **Source location**: `methods.tex`, lines 192–198.
2. **Discrepancy and mathematical explanation**: Immediately after explicitly stating unitarity
   `D^{-1} = D^*`, line 196 writes
   $$M_{\mathrm{circ}}^* = \frac{1}{\sqrt{2n}} D^{-1} \mathrm{diag}((\widehat{M}_{\mathrm{circ}})_{0:})^* D.$$
   As in Discrepancy 1, under unitary DFT normalization the circulant eigenvalues are
   $\sqrt{2n}\,(D(M_{\mathrm{circ}})_{0:})_k$, so the factor `(2n)^{-1/2}` again introduces an
   extra $1/(2n)$ factor (`1/2 ≠ n` for every `n ≥ 1` on `M_toep = Matrix.of (fun _ _ ↦ 1)`,
   `x = fun _ ↦ 1`).
3. **Compiling Lean counterexample** (`Papers/arxiv_2407_13066/BlockToeplitzFFT.lean`):
   - `Papers.arxiv_2407_13066.toeplitz_conjTranspose_inv_sqrt_unitaryDFT1D_ne_mulVec`: for all
     `n : ℕ` with `0 < n`, proves `M_toep.IsToeplitz`, the `(2n)^{-1/2}` formula with conjugated
     spectrum yields `(1 / 2 : ℂ)`, `(M_toepᴴ *ᵥ x) ⟨0, hn⟩ = (n : ℂ)`, and
     `(1 / 2 : ℂ) ≠ (n : ℂ)`.
4. **Repaired Lean theorems**:
   - `Matrix.IsToeplitz.conjTranspose_mulVec_eq_headFin_unitaryDFT1D` and
     `Matrix.IsToeplitz.conjTranspose_mulVec_eq_headFin_posDFTMatrix`
     (`PaperLib/Analysis/Fourier/CirculantToeplitz.lean`),
   - `Matrix.conjTranspose_mulVec_blockToeplitz_complex_eq_fft` (`PaperLib/LinearAlgebra/Matrix/BlockToeplitzDFT.lean`),
   - `Papers.arxiv_2407_13066.p2oFFTAdjointVec_eq_conjTranspose_mulVec`
     (`Papers/arxiv_2407_13066/BlockToeplitzFFT.lean`).

---

### Discrepancy 3 — Logarithm Dimension (`log c` instead of `log r`) in Table 1 Forward Broadcast Row

1. **Source location**: `methods.tex`, line 222
   (Table 1, row `F Matvec / Broadcast Vector`).
2. **Discrepancy and mathematical explanation**: On an `r × c` processor grid, Section 3.2
   (`methods.tex`, lines 70, 81–94, and 108–109; `preamble.tex`, lines 146–147) sets local row and
   column block dimensions $n_d = \lceil N_d / r \rceil$ (`b_r` in `ProcessorGridFFT.lean`) and
   $n_m = \lceil N_m / c \rceil$ (`b_c` in `ProcessorGridFFT.lean`), stores local parameter segments
   $\tilde{\mathbf{m}}^{\mathrm{L};0,j}$ of length $N_t n_m$ (`= N_t b_c`) on processor row `0`, and
   broadcasts each segment down its processor column across all **`r` processor rows** (`log r`),
   before reducing data segments of length $N_t n_d$ (`= N_t b_r`) across each processor row of
   **`c` columns** (`log c`). For the adjoint pass, $\tilde{\mathbf{d}}^{\mathrm{L};i,0}$ is
   broadcast across `c` columns (`log c`, line 231) and $\tilde{\mathbf{m}}^{\mathrm{L};i,j}$ is
   reduced across `r` rows (`log r`, line 239). Table 1 line 222 writes
   `(\ell + 8 N_t n_m / \beta) \log c` instead of `\log r`, whereas Section 3.7 (`methods.tex`,
   line 257) pairs `n_m` (`= b_c`) with `\log r` and `n_d` (`= b_r`) with `\log c`.
   On any `r × 1` processor grid with `r > 1, c = 1`, Table 1 line 222 predicts zero forward
   broadcast communication cost (`log 1 = 0`), whereas the column broadcast across `r` rows
   has strictly positive cost `(ℓ + 8 N_t n_m / β) log r > 0`.
3. **Compiling Lean counterexample** (`Papers/arxiv_2407_13066/CommunicationScaling.lean`):
   - `Papers.arxiv_2407_13066.commCost_four_one_pos_of_log_col_zero`: on `(r, c) = (4, 1)` with
     `N_t = 1`, `N_m = 1`, `N_d = 4` (`n_m = b_c = 1, n_d = b_r = 1`), `ell = 1`, `beta = 1`, shows
     replacing `log r` by `log c` makes the forward communication expression evaluate to `0`,
     whereas `commCost 1 1 4 1 1 4 1 = 9 * Real.log 4 > 0`.
4. **Repaired Lean formalization** (`Papers/arxiv_2407_13066/CommunicationScaling.lean`):
   - `Papers.arxiv_2407_13066.commCost` and all downstream reductions
     (`commCost_eq_add_mul_modGridCost`, `modGridCost_eq_mul_modCommCost`, convexity, and optimal
     grid theorems `existsUnique_isMinOn_modCommCost_Icc`, `div_lt_of_isMinOn_modCommCost_pos`,
     `lt_div_of_isMinOn_modCommCost_neg`, `div_le_of_isMinOn_modCommCost_nonneg`) use the model
     matching `methods.tex` line 257.

---

### Minor Index and Typographical Notes in `methods.tex`

The following notational slips in `methods.tex` do not affect the
theorems formalized in Lean:

- **`eq:BlockMatvec` and `eq:BlockTransMatvec` (lines 101–102, 114–115)**: the inner summation
  index is written `k` (colliding with the free row index `k`; the column index is `l`), and the
  processor loops write upper limits `c` and `r` instead of `c - 1` and `r - 1`. Formalized via
  `Fin` sums in `Papers.arxiv_2407_13066.procLocalMat_broadcast_reduce_forward` and
  `Papers.arxiv_2407_13066.procLocalMat_broadcast_reduce_adjoint`
  (`Papers/arxiv_2407_13066/ProcessorGridFFT.lean`).
- **Section 3.2 (lines 108, 111)**: processor index ranges write `0 ≤ i ≤ r` and `0 ≤ j ≤ r` instead
  of `0 ≤ i ≤ r - 1` and `0 ≤ j ≤ c - 1`.
- **`alg:matvec2` (lines 162, 169)**: line 162 lists input parameter `\tilde{m}` instead of
  `\tilde{d}`, and line 169 comment writes "reduce each processor row" instead of "processor column"
  (cf. Section 3.2 line 111 and Section 3.5 line 202). Formalized as column-wise reduction in
  `Papers.arxiv_2407_13066.procLocalParam_blockLowerToeplitz_fft_adjoint`
  (`Papers/arxiv_2407_13066/ProcessorGridFFT.lean`).
- **Section 3.7 (line 257)**: `C(r, c)` sums one forward-broadcast/adjoint-reduce term (`log r`)
  and one forward-reduce/adjoint-broadcast term (`log c`), omitting an overall factor of `2` across
  one `F` plus one `F*` matvec; removing this positive constant factor preserves all minimizers and
  monotonicity theorems. `Papers.arxiv_2407_13066.commCost` matches line 257 verbatim.
