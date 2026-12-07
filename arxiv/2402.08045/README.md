# Triangular projection on $\mathbf{S}_p$, $0 < p < 1$, as $p$ approaches $1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. B. Aleksandrov and V. V. Peller,
*Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1*,
[`arXiv:2402.08045`](https://arxiv.org/abs/2402.08045) (arXiv math.FA, submitted 2024-02-12).

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, corollaries, and
remarks of `treugol_proektor_p-1.tex` (`arXiv:2402.08045`) are
formalized in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom or external axioms.

In Section 4 (`treugol_proektor_p-1.tex`, lines 404–418), the authors recall Nehari's boundedness
criterion and Peller's infinite-dimensional Schatten–Besov equivalence
$\Gamma_\varphi \in \mathbf{S}_p \iff \varphi \in (B_p^{1/p})_+$ as historical background from
[Pe1, Pe2, Pe3] without using them in the proofs of Sections 5–7; all definitions and estimates
needed for the paper's results—including the analytic Besov class $(B_p^{1/p})_+$, the finite
polynomial Hankel estimates `(4.1)`, `(4.3)`, `(4.4)`, Theorem 3, and the dyadic Besov block
Schatten sum bound—are formalized and proved directly.

## Source & Attribution

- **Title**: *Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1*
- **Author(s)**: A. B. Aleksandrov, V. V. Peller
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2402.08045 (`arXiv:2402.08045v1`); arXiv math.FA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv-2402.08045.lean` | Umbrella export | Imports all eight modules in `Papers.arxiv_2402_08045` |
| `SchattenQuasiNorm.lean` | Section 1 finite Schatten–von Neumann $p$-quasinorms, Rotfel'd inequality, Schur multipliers, $\chi_n$, $\mathcal{P}_n$, $\Delta_n$, continuity at $p = 1$ | `schattenNorm_rpow_add_le`, `schattenNorm_hadamard_le`, `schurMultiplierPNorm`, `transformerPNorm`, `upperTriangularMask`, `upperTriangularProj`, `antiTriangularMask`, `transformerPNorm_upperTriangularProj_eq`, `tendsto_transformerPNorm_one` |
| `TrigPolyLp.lean` | Section 3 $L^p(\mathbb{T})$ quasinorms, Hardy-space bridges, coefficient bounds, sampled polynomials $Q_m$ | `circleLpQuasinorm`, `norm_coeff_le_circleLpQuasinorm`, `trigPolyOfSamples`, `circleLpQuasinorm_trigPolyOfSamples_le`, `bddAbove_rpow_mul_circleLpQuasinorm_trigPolyOfSamples`, `exists_const_le_rieszProjPlus_div_trigPolyOfSamples` |
| `BesovAndBumps.lean` | Section 2 Besov classes $(B_p^{1/p})_+$, Section 6 smooth even partition bump decomposition | `IsSmoothDyadicPartition`, `exists_isSmoothDyadicPartition`, `besovDyadicKernel`, `besovDyadicBlock`, `MemBesovOneDivP`, `exists_smooth_even_partition_bump`, `rieszProjStrictPlus_add_rieszProjMinus_trigPolyOfSamples` |
| `DirichletKernelHp.lean` | Section 5 $H^p$ estimates for $D_n^+$ and Section 6 dyadic comparison | `diskDirichletKernelPlus`, `iSup_diskIntegralMeanLp_diskDirichletKernelPlus`, `circleLpQuasinorm_dirichletKernelPlus_bounds`, `circleLpQuasinorm_dirichletKernelPlus_one_bounds`, `exists_const_dirichletKernelPlus_natLog_le` |
| `HankelToeplitz.lean` | Section 4 finite Hankel and lower-triangular Toeplitz matrices, sharp polynomial $\mathbf{S}_p$ bound | `hankelMatrix`, `lowerToeplitzMatrix`, `schattenNorm_hankelMatrix_le`, `schattenNorm_hankelMatrix_le_two_rpow_mul` |
| `HankelSchatten.lean` | Section 4 Hankel Schur multiplier bound, 16-block DFT lower bound, dyadic Besov block bounds | `schurMultiplierPNorm_hankelMatrix_le`, `exists_const_hankelMatrix_schattenNorm_bounds`, `exists_const_two_pow_mul_circleLpPow_besovDyadicBlock_le`, `tsum_schattenNorm_hankelMatrix_besovDyadicBlock_le` |
| `SchattenInfinite.lean` | Infinite-dimensional Rotfel'd inequality, $\ell^2(\mathbb{N}, \mathbb{C})$ Schur multipliers, `TauCeti.classicalHankel` bridge, block projection $\mathcal{P}_n^{\mathcal{K}}$ | `schattenQuasiGauge_rpow_add_le`, `IsInfSchurMultiplier`, `infSchurMultiplierPNorm`, `infAntiTriangularMask`, `infSchurMultiplierPNorm_infAntiTriangularMask`, `blockUpperTriangularProj`, `blockTransformerPNorm`, `blockTransformerPNorm_blockUpperTriangularProj_eq` |
| `TriangularProjection.lean` | Sections 6 & 7 main theorems, logarithmic/$p=1$ corollaries, Eq. `(1.1)`, block projection bounds | `transformerPNorm_upperTriangularProj_le_dirichletKernelPlus`, `exists_const_transformerPNorm_upperTriangularProj_dirichletKernelPlus`, `exists_const_transformerPNorm_upperTriangularProj_bounds`, `exists_const_transformerPNorm_upperTriangularProj_log_bounds`, `exists_const_transformerPNorm_one_upperTriangularProj_log_bounds`, `exists_const_schurMultiplierPNorm_one_upperTriangularMask_bounds`, `exists_const_blockTransformerPNorm_blockUpperTriangularProj_bounds` |

## Key Theorems and Source Correspondence

- **Section 1 (Introduction) and Eq. `(1.1)`**:
  - Rotfel'd $p$-triangle inequality (`0 < p ≤ 1`), finite and infinite-dimensional: `schattenNorm_rpow_add_le`, `schattenQuasiGauge_rpow_add_le`.
  - $\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} = \|\chi_n\|_{\mathfrak{M}_p} = \|\Delta_n\|_{\mathfrak{M}_p}$: `transformerPNorm_upperTriangularProj_eq`, `infSchurMultiplierPNorm_infAntiTriangularMask`.
  - Eq. `(1.1)`, $k \log(1 + n) \le \|\chi_n\|_{\mathfrak{M}_1} \le K \log(1 + n)$ for $n \ge 1$: `exists_const_schurMultiplierPNorm_one_upperTriangularMask_bounds`.
- **Section 2 (Besov classes $B_p^{1/p}$)**:
  - Smooth dyadic partitions and $(B_p^{1/p})_+$: `IsSmoothDyadicPartition`, `exists_isSmoothDyadicPartition`, `besovDyadicKernel`, `besovDyadicBlock`, `MemBesovOneDivP`.
- **Section 3 ($L^p$ estimates for trigonometric polynomials)**:
  - Endpoint Fourier coefficient bound: `norm_coeff_le_circleLpQuasinorm`.
  - Theorem 1 (uniform $L^p$ bound for sampled polynomials $Q_m$): `circleLpQuasinorm_trigPolyOfSamples_le`.
  - Corollary 1 (uniform boundedness of $m^{1/p-1}\|Q_m\|_{L^p(\mathbb{T})}$ on $[p_0, 1]$): `bddAbove_rpow_mul_circleLpQuasinorm_trigPolyOfSamples`.
  - Theorem 2 (lower bound for $\|\mathbb{P}_+ Q_m\|_{L^p} / \|Q_m\|_{L^p}$): `exists_const_le_rieszProjPlus_div_trigPolyOfSamples`.
- **Section 4 (Hankel matrices in $\mathbf{S}_p$)**:
  - Sharp polynomial Hankel bound & Eq. `(4.1)`: `schattenNorm_hankelMatrix_le`, `schattenNorm_hankelMatrix_le_two_rpow_mul`.
  - Theorem 3 and Eq. `(4.2)`: `exists_const_hankelMatrix_schattenNorm_bounds`.
  - Eq. `(4.3)`: `exists_const_two_pow_mul_circleLpPow_besovDyadicBlock_le`.
  - Eq. `(4.4)`: `schurMultiplierPNorm_hankelMatrix_le`.
- **Section 5 ($H^p$ norms of the analytic Dirichlet kernel)**:
  - Theorem 4 and Eq. `(5.1)`: `circleLpQuasinorm_dirichletKernelPlus_bounds` (and $p = 1$ version `circleLpQuasinorm_dirichletKernelPlus_one_bounds`).
- **Section 6 (Reduction of $\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)}$ to $\|D_n^+\|_{H^p}$)**:
  - Eqs. `(6.1)`–`(6.2)` (smooth partition bump and analytic Dirichlet kernel decomposition): `exists_smooth_even_partition_bump`, `rieszProjStrictPlus_add_rieszProjMinus_trigPolyOfSamples`.
  - Theorem 5: `exists_const_transformerPNorm_upperTriangularProj_dirichletKernelPlus`.
- **Section 7 (Main result)**:
  - Main result Theorem 6: `exists_const_transformerPNorm_upperTriangularProj_bounds`.
  - Logarithmic regime ($1 - (\log n)^{-1} \le p < 1$, $n \ge 3$) and $p \to 1^-$ corollaries: `exists_const_transformerPNorm_upperTriangularProj_log_bounds`, `exists_const_transformerPNorm_one_upperTriangularProj_log_bounds`.
  - Remark on block triangular projections $\mathcal{P}_n^{\mathcal{K}}$: `blockTransformerPNorm_blockUpperTriangularProj_eq`, `exists_const_blockTransformerPNorm_blockUpperTriangularProj_bounds`.

## Formalization Notes

- In the proof of Theorem 4 (`treugol_proektor_p-1.tex`, line 633), the step $(\log n)^{1/p} \ge \log n$ uses $n \ge 3$ ($\log n > 1$), while $n = 1, 2$ follow directly from $\|D_n^+\|_{H^p} \ge 1$.
- In Section 6 (`treugol_proektor_p-1.tex`, line 702 and lines 764–770), the source prints $\Delta_{2^k - 1}$ in place of $\Delta_{2^k}$ and writes $D_{2^{k-1}}^+$ where the polynomial identity `(6.3)` produces $D_{2^{k-1}-1}^+$. The formalization keeps the exact indices $\Delta_{2^k}$ and $D_{2^{k-1}-1}^+$ and establishes the uniform dyadic comparison $\|D_n^+\|_{H^p} \lesssim \|D_{2^{\lfloor \log_2 n \rfloor - 1}-1}^+\|_{H^p}$ (`exists_const_dirichletKernelPlus_natLog_le`).

All compiled theorem statements in `treugol_proektor_p-1.tex`
(`arXiv:2402.08045`) hold as formalized. Minor index clarifications inside proofs are recorded in
`Papers/arxiv-2402.08045/README.md`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_08045'
lake exe axioms --module 'Papers.arxiv_2402_08045'
```
