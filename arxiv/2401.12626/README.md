# Formalization of `arXiv:2401.12626v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ammari, Barandun, De Bruijn, Liu, and Thalhammer, *Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz matrices and the topological origin of the non-Hermitian skin effect*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled TeX source of `arXiv:2401.12626v1` (*Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz matrices and the topological origin of the non-Hermitian skin effect*), together with formal counterexamples under the paper's standing assumptions and proved repairs.

### Note A.1 — Subdiagonal Indexing in Lemma A.1 (`Appendix.tex`, Equation `(A.2)`)

- **Location**: `Appendix.tex`, Lemma A.1, Equation `(A.2)`.
- **Issue**: For $k \ge 3$, the paper writes the constant-in-$z$ polynomial $g(\lambda) = \det(A_0 - \lambda I_k) - b_k c_k p(\lambda)$ using a $(k - 2) \times (k - 2)$ tridiagonal minor $p(\lambda)$ whose subdiagonal entries are listed as $c_3, \dots, c_{k-1}$ instead of $c_2, \dots, c_{k-2}$ (in $1$-based notation; `c (j + 2)` instead of `c (j + 1)` in $0$-based indexing).
- **Counterexample**: [`erratum_lemmaA1_k4`](Papers/arxiv_2401_12626/Determinant.lean) with $k = 4$, $a = (10, 10, 10, 10)$, $b = (1, 1, 1, 1)$, $c = (1, 1, 2, 1)$, $\lambda = 0$, and $z = 1$ (satisfying $\prod b_i \neq 0$, $\prod c_i \neq 0$, and $0 \notin \sigma_{\det}(f)$): the literal `(A.2)` formula (`rawDetConstPoly`) evaluates to $9501$, whereas $\det(f(1) - 0 I_4) = 9500$.
- **Formalization**: Using subdiagonal entries $c_2, \dots, c_{k-2}$ (`innerMinorPoly` and `detConstPoly`), [`det_tridiagSymbol_sub`](Papers/arxiv_2401_12626/Determinant.lean) holds identically for all $k \ge 1$, all $a, b, c : \mathrm{Fin}\,k \to \mathbb{C}$, all $\lambda \in \mathbb{C}$, and all $z \neq 0$.

### Note 3.1 — Infinite-Spectrum Pseudospectral Inclusion (`Pseudo_spectra.tex`, Theorem 3.2, `(3.3)`)

- **Location**: `Pseudo_spectra.tex`, Theorem 3.2, Equation `(3.3)`.
- **Issue**: Equation `(3.3)` asserts $\Omega_r \cup \Omega^{1/r} \cup (\sigma(T(f)) + \Delta_\varepsilon) \subseteq \sigma_\varepsilon(\mathbf{A}_N)$ for $\varepsilon = \max(C_1, \lceil N/k \rceil C_2)\rho^{\lceil N/k \rceil - 1}$ and every $N \ge 1$, placing the full infinite-operator spectrum $\sigma(T(f))$ inside the finite-matrix $\varepsilon$-pseudospectrum $\sigma_\varepsilon(\mathbf{A}_N)$. (In addition, Definition 3.1 mixes strict `< ε` and non-strict `≤ ε` resolvent conventions; [`pseudospectrum_ssubset_closedPseudospectrum`](Papers/arxiv_2401_12626/PseudospectraTheorem.lean) proves `A.pseudospectrum ε ⊂ closedPseudospectrum A ε` for every $N \ge 1$ and $\varepsilon > 0$. The inclusion fails even for the larger `closedPseudospectrum`.)
- **Counterexample**: [`erratum_pseudospectrum_infinite_spectrum_inclusion`](Papers/arxiv_2401_12626/Pseudospectra.lean) takes $k = 1$, $a = [0]$, $b = [1]$, $c = [1]$, where $\prod b_i \neq 0$, $\prod c_i \neq 0$, and $2 \in \sigma(T(f))$ ($[-2, 2]$), while $\|\mathbf{A}_N\|_2 < 2$ for every $N \ge 1$. Thus:
  1. $2 + \varepsilon \in \sigma(T(f)) + \overline{\Delta_\varepsilon}$ yet $2 + \varepsilon \notin \sigma_\varepsilon^{\mathrm{cl}}(\mathbf{A}_N)$ for every $N \ge 1$ and $\varepsilon > 0$;
  2. at $N = 1$, $2 + \max(C_1, C_2) \notin \sigma_{\max(C_1, C_2)}^{\mathrm{cl}}(\mathbf{A}_1)$; and
  3. for any $0 < r < \rho < 1$ and $C_1, C_2$, we have $2 \notin \sigma_{\max(C_1, N C_2)\rho^{N-1}}^{\mathrm{cl}}(\mathbf{A}_N)$ for all sufficiently large $N$, since $\|(2I_N - \mathbf{A}_N)^{-1}\|_2 \le (N+1)^2$ while $\varepsilon_N \to 0$ exponentially.
- **Formalization**: Replacing $\sigma(T(f))$ in `(3.3)` with the finite-matrix spectrum $\sigma(\mathbf{A}_N)$ gives [`thm_exponential_decay_tridiag_k_matrices`](Papers/arxiv_2401_12626/PseudospectraTheorem.lean), establishing both the closed inclusion (with `closedBall`) and the open inclusion (with `ball`), together with the uniform pseudoeigenvector decay bounds `(3.4)`–`(3.5)` for all $N \ge 1$.

### Note 4.1 — Gauge Capacitance Matrix Indexing and Row Lengths (`Topological_origin.tex`, Definition 4.1, `(4.3)`)

- **Location**: `Topological_origin.tex`, Definition 4.1, Equation `(4.3)`.
- **Issue**: Literal `(4.3)` has two indexing discrepancies:
  1. the subdiagonal clause is printed as $2 < i = j + 1 \le N$, omitting the active entry $(2, 1)$ (in $1$-based indexing; `(1, 0)` in $0$-based indexing); and
  2. both off-diagonal denominators use $\ell_j$ instead of $\ell_i$ in $(1 - e^{\pm \gamma \ell_j})$, violating row-sum-zero conservation $C^\gamma \mathbf{1} = \mathbf{0}$ whenever adjacent resonator lengths differ.
- **Counterexamples**: In [CapacitanceMatrix.lean](Papers/arxiv_2401_12626/CapacitanceMatrix.lean):
  1. [`erratum_rawGaugeCapacitanceMatrix_two_eq`](Papers/arxiv_2401_12626/CapacitanceMatrix.lean) ($N = 2, \gamma = 1, \ell = (1, 1), s = (1)$) shows `(rawGaugeCapacitanceMatrix 2 1 ℓ s) 1 0 = 0 ≠ 1 / (1 - exp 1)` and row $1$ has nonzero sum;
  2. [`erratum_rawGaugeCapacitanceMatrix_two_distinct`](Papers/arxiv_2401_12626/CapacitanceMatrix.lean) ($N = 2, \gamma = 1, \ell = (1, 2), s = (1)$) shows row $0$ has nonzero sum due to $\ell_j$ on the superdiagonal `(0, 1)`; and
  3. [`erratum_rawGaugeCapacitanceMatrix_three`](Papers/arxiv_2401_12626/CapacitanceMatrix.lean) ($N = 3, \gamma = 1, \ell = (1, 2, 1), s = (1, 1)$) shows row $2$ has nonzero sum due to $\ell_j$ on the active subdiagonal `(2, 1)`.
- **Formalization**: Using $2 \le i = j + 1 \le N$ and $\ell_i$ in all row-$i$ denominators (`gaugeCapacitanceMatrix`), [`gaugeCapacitanceMatrix_mulVec_one`](Papers/arxiv_2401_12626/CapacitanceMatrix.lean) proves $C^\gamma \mathbf{1} = \mathbf{0}$ for all $N \ge 1, \gamma \neq 0, \ell > 0, s > 0$, and [`map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix`](Papers/arxiv_2401_12626/CapacitanceMatrix.lean) proves exact equality `(4.4)` with $A_{nk}^{(a, b)}$.

## Source & Attribution

- **Title**: *Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz matrices and the topological origin of the non-Hermitian skin effect*
- **Author(s)**: Habib Ammari, Silvio Barandun, Yannick De Bruijn, Ping Liu, Clemens Thalhammer
- **Copyright**: Copyright © 2024 Habib Ammari, Silvio Barandun, Yannick De Bruijn, Ping Liu, Clemens Thalhammer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12626 (`arXiv:2401.12626v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, lemma, proposition, theorem, corollary, and proof in the source archive (`main.tex` through `Appendix.tex`, including `comands.tex`, `Introduction.tex`, `spectrum_tridiag.tex`, `Pseudo_spectra.tex`, and `Topological_origin.tex`) is formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.
- Three literal typographical or mathematical statement discrepancies in the source preprint are documented with formal counterexamples and amended statements in `## Formalization Notes`.
- Numerical plots and visualization figures (Figures 2 and 3 in `Topological_origin.tex`) are outside theorem scope as empirical plots, while Figure 1 and the analytical statements—region `G`, Remark 4.3 (`regionG_eq_laurent_detConstPoly`), and a joint physical `k = 2`, `s = (1, 2)` dimer chain verification (`dimerSkin_nonvacuity`)—are fully proved.

## Module Architecture

Root umbrella: [`Papers/arxiv_2401_12626.lean`](Papers/arxiv_2401_12626/) (`namespace Papers.arxiv_2401_12626`).

### Shared Toeplitz Infrastructure (`PaperLib.Analysis.Toeplitz`)

- `PaperLib.Analysis.Toeplitz.BlockOperator` — `HardyVecSpace`, `CircleL2VecSpace`, isometric `lp` equivalences, `blockToeplitz`, `blockLaurent`, Hilbert adjoints, and `blockLaurent` / `blockToeplitz` spectra (`spectrum_blockLaurentLp`, `essentialSpectrum_blockLaurentLp`).
- `PaperLib.Analysis.Toeplitz.LoopWinding` — integer winding number `unitCircleWinding` on `C(UnitAddCircle, ℂ)`, homotopy invariance, product additivity, conjugation/reversal symmetries, contour-winding bridge, and Laurent quadratic winding formula.
- `PaperLib.Analysis.Toeplitz.BlockIndex` — Fredholmness and Gohberg index `index_blockToeplitzLp = -unitCircleWinding (det ∘ φ)` via finite-rank shifts and polynomial factorization.

### Paper Modules (`Papers/arxiv_2401_12626/`)

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2401_12626/Defs.lean) | Sec. 2.1, 3, 4 | `blockA0`, `blockAMinus1`, `blockAPlus1`, `leadingMinorB0`, `tridiagSymbol`, `tridiagSymbolCircle`, `tridiagSymbolScaledCircle`, `tridiagToeplitzOp`, `perturbedTridiagToeplitzOp`, `tridiagLaurentOp`, `tridiagToeplitzMatrix`, `perturbedTridiagMatrix`, `sigmaDet`, `sigmaWind`, `omegaLower`, `omegaUpper`, `closedPseudospectrum` |
| [`Determinant.lean`](Papers/arxiv_2401_12626/Determinant.lean) | App. A, Sec. 2.2 | `det_tridiagSymbol_sub` (Lemma A.1), `erratum_lemmaA1_k4`, `ncard_admitsDoubleRoot_le`, `mem_sigmaWind_iff_contour_windingNumber`, `unitCircleWinding_det_eq_sum_eigenvalue{Loops,Branches}`, `exists_roots_norm_{lt,gt}_of_mem_omega*`, `isCompact_closure_*` |
| [`Spectra.lean`](Papers/arxiv_2401_12626/Spectra.lean) | Sec. 2.2–2.3 | `thm_F_M_riesz*` (Thm 2.2), `thm_coburn_tridiagonal` (Thm 2.3), `thm_essential_spectrum` (Thm 2.4), `thm_winding_number`, `thm_winding_number_block` (Thm 2.5), `thm_winding_spectrum` (Thm 2.6), `optimality_example_*`, `thm_laurent_spectrum` (Thm 2.8) |
| [`Eigenvectors.lean`](Papers/arxiv_2401_12626/Eigenvectors.lean) | Sec. 2.4 | `thm_exponential_decay_k_operators*` (Thm 2.9), `adjoint_tridiagToeplitzOp`, `adjoint_perturbedTridiagToeplitzOp`, `remark_positive_winding_adjoint_eigenvector` (Rmk 2.11) |
| [`Pseudospectra.lean`](Papers/arxiv_2401_12626/Pseudospectra.lean) | Sec. 3 | `mem_closedPseudospectrum_iff_*`, `IsPseudoeigenvector`, `mem_pseudospectrum_iff_exists_isPseudoeigenvector` (Def. 3.1), `erratum_pseudospectrum_infinite_spectrum_inclusion` |
| [`TransferMatrix.lean`](Papers/arxiv_2401_12626/TransferMatrix.lean) | Sec. 3 | `stepTransferMatrix`, `periodTransferMatrix`, `transferSeq`, `charpoly_periodTransferMatrix_eq` |
| [`PseudospectraDecay.lean`](Papers/arxiv_2401_12626/PseudospectraDecay.lean) | Sec. 3 | `nat_ceil_div_eq`, `l2_opNorm_conj_unitary`, `omegaUpper_uniform_decay` |
| [`PseudospectraTheorem.lean`](Papers/arxiv_2401_12626/PseudospectraTheorem.lean) | Sec. 3 | `mem_omegaLower_iff_mem_omegaUpper_revShift`, `disjoint_omegaLower_omegaUpper`, `omegaLower_uniform_decay`, `thm_exponential_decay_tridiag_k_matrices*` (Thm 3.2), `pseudospectrum_ssubset_closedPseudospectrum` (Def. 3.1 strict inclusion) |
| [`CapacitanceMatrix.lean`](Papers/arxiv_2401_12626/CapacitanceMatrix.lean) | Sec. 4 | `resonator_disjoint`, `periodicLength`, `periodicSpacing`, `rawGaugeCapacitanceMatrix`, `gaugeCapacitanceMatrix`, `gaugeCapacitanceMatrix_mulVec_one`, `erratum_rawGaugeCapacitanceMatrix_*`, `capDiag`, `capSuper`, `capSub`, `capDiag_zero_add_capTopPert`, `map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix*` `(4.4)` |
| [`TopologicalOrigin.lean`](Papers/arxiv_2401_12626/TopologicalOrigin.lean) | Sec. 4 | `thm_exponential_decay_capacitance_operators*` (Thm 4.2), `regionG`, `thm_skin_effect_regionG`, `regionG_eq_laurent_detConstPoly` (Rmk 4.3), `mem_regionG_iff_exists_winding_ne_zero_of_sameSign`, `dimerSkin_nonvacuity` |
