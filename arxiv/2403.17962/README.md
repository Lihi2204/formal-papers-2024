# X-matrices (`arXiv:2403.17962`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *X-matrices* (`XMatrices240219.tex`).

## Formalization Notes

The notes below record five formula, hypothesis, or index-bound discrepancies encountered while formalizing `XMatrices240219.tex` (*X-matrices*, `arXiv:2403.17962v1`, dated 2024-03-14). Every item below includes a compiling Lean witness on genuine matrix carriers in [ErrataWitnesses.lean](Papers/arxiv_2403_17962/ErrataWitnesses.lean) alongside the repaired formalization.

### 1. Subsection 4.2: Second Double-Diagonal Inverse Formula and Index Bound

- **Source location**: `XMatrices240219.tex`, Subsection 4.2, lines 555 and 573–577.
- **Note**:
  1. For `A = D I + E J` with `G = \mathrm{diag}(d_{i,i} / e_{i,i})` and `E` invertible, equation (line 575) writes
     $$A^{-1} = J (I - G G^{\AT})^{-1} (I - G J) E$$
     omitting the inverse on `E` (it should be `E^{-1}`, as follows from the preceding line `J A^{-1} E = (I - G G^{\AT})^{-1} (I - G J)`).
  2. Line 577 states the hypothesis `a_{i,i} = e_{i,i} \neq 0` instead of `a_{i, n-i+1} = e_{i,i} \neq 0` (the diagonal entry `a_{i,i} = d_{i,i}` may be zero when `E` is invertible, e.g., `A = J`).
  3. Lines 555 and 577 write `e_{i,i} e_{n-i,n-i} \neq d_{i,i} d_{n-i,n-i}` (1-based index `n - i`) instead of `n - i + 1`.
- **Witnesses**:
  - `Matrix.errata_sec4_2_missing_E_inv` (`A = I + 2 J` over `ℝ`: all hypotheses hold, yet the literal formula with `E` gives `4 • A⁻¹ ≠ A⁻¹`, whereas `E⁻¹` gives `A⁻¹`).
  - `Matrix.errata_sec4_2_diag_vs_antiDiag_hyp` (`A = J` over `ℝ`: `E` is invertible and `A` is invertible, yet `A 0 0 = 0 ≠ e 0`).
  - `Matrix.errata_sec4_2_index_shift` (`n = 4`, `d = ![1, 2, 2, 1]`, `e = ![1, 1, 1, 1]`: all 1-based `n - i` checks for `i = 1, 2, 3` pass, yet `det A = 0`).
- **Amended formalization**: `Matrix.xMatrix_inv_eq_of_antiDiag_ne_zero` in [XMatrixInverse.lean](Papers/arxiv_2403_17962/XMatrixInverse.lean) (and paired condition `e i * e i.rev ≠ d i * d i.rev` in `Matrix.xMatrix_inv_eq_of_diag_ne_zero`).

### 2. Section 5: Common Eigenbasis Bounds and Characteristic `2`

- **Source location**: `XMatrices240219.tex`, Section 5, lines 661–665.
- **Note**:
  1. For odd `n`, the index range `i = 1, \dots, (n + 1) / 2` for `e_i \pm e_{n-i+1}` includes the center index `i = (n + 1) / 2`, where `n - i + 1 = i` and hence `e_i - e_{n-i+1} = 0` (giving a zero column in `C`). The off-center paired vectors run over `i = 1, \dots, (n - 1) / 2` (`i.val < n / 2` in 0-based indexing).
  2. Over a field of characteristic `2`, `e_i + e_{n-i+1} = e_i - e_{n-i+1}`, so `C` is singular (`det C = 0`). Moreover, the `2 × 2` bi-symmetric X-matrix `J_2` over `ZMod 2` satisfies `(J_2 - I)^2 = 0` with `J_2 ≠ I`, so it is defective (not diagonalizable over `ZMod 2`).
- **Witnesses**:
  - `Matrix.errata_sec5_odd_dim_center_minus_eq_zero` (`Pi.single c 1 - Pi.single c.rev 1 = 0` at the odd-`n` center `c`).
  - `Matrix.errata_sec5_char_two_not_invertible_and_defective` (`bisymmetricEigenMatrix 2 (ZMod 2)` has determinant `0`, and `¬ (antiIdentity 2 (ZMod 2)).IsNondefective`).
- **Amended formalization**: `Matrix.bisymmetricEigenbasis` and `Matrix.isUnit_bisymmetricEigenMatrix` in [Bisymmetric.lean](Papers/arxiv_2403_17962/Bisymmetric.lean), explicitly assuming `(2 : K) ≠ 0` and restricting pairs to `i.val < i.rev.val`.

### 3. Subsection 6.1: `2 × 2` Companion Block Parameter Placement

- **Source location**: `XMatrices240219.tex`, Subsection 6.1, Theorem proof (lines 779–784 and 795–805) and Remark (lines 816–829).
- **Note**: For a quadratic factor `t^2 + \beta_j t + \gamma_j`, the text sets
  $$C_j = \begin{bmatrix} 0 & -\beta_j \\ 1 & -\gamma_j \end{bmatrix},$$
  whose characteristic polynomial is `t^2 + \gamma_j t + \beta_j` rather than `t^2 + \beta_j t + \gamma_j` (`\beta_j` and `\gamma_j` are transposed relative to `[[0, -\gamma_j], [1, -\beta_j]]`). (The proof and Remark still stand once `-\gamma_j` is placed in the `(1, 2)` entry and `-\beta_j` in the `(2, 2)` entry.)
- **Witness**: `Matrix.errata_sec6_1_swapped_companion_block` (for `f = X^2 + X`, `β = 1`, `γ = 0`, the literal block `[[0, -1], [1, 0]]` has characteristic polynomial `X^2 + 1 ≠ X^2 + X`).
- **Amended formalization**: `Matrix.xCompanionHybrid`, `Matrix.xCompanionBlock`, `Matrix.exists_isXMatrix_charpoly_eq_of_isRealClosed`, and `Matrix.exists_xCompanionBlock_charpoly_eq_of_isRealClosed` in [Companion.lean](Papers/arxiv_2403_17962/Companion.lean).

### 4. Subsection 6.2 Remark: Isospectral Companion Transform Index Bound and Odd Center

- **Source location**: `XMatrices240219.tex`, Subsection 6.2, Remark (lines 896–906).
- **Note**:
  1. The transform defines `f_i = 1, g_i = 0` for `i < n / 2` (1-based) and `f_{n-i+1}, g_{n-i+1}` otherwise. For even `n = 4`, `i = 2` fails `i < n / 2`, which would apply the `else` branch at both `i = 2` and `i = 3` (`Y_{2,3} = 62` instead of `1`), altering the spectrum and differing from the `4 × 4` matrix `C` in line 903 of the same Remark (which uses `i ≤ n / 2`, i.e., `i.val < i.rev.val` in 0-based indexing).
  2. For odd `n`, no separate branch preserves the center entry `i = (n + 1) / 2`: applying the `else` branch sets `g_c = 2 d_c` and `f_c = -d_c^2 + e_c^2`, which alters the center eigenvalue from `d_c` to `2 d_c - d_c^2` (even under `e_c = 0`).
- **Witnesses**:
  - `Matrix.errata_sec6_2_even_half_index_omitted` (literal `j.val + 1 < 4 / 2` on the `4 × 4` example data gives `Y 1 2 = 62 ≠ 1` and `Y.charpoly ≠ X.charpoly`).
  - `Matrix.errata_sec6_2_odd_center_clobbered` (`n = 3`, `d = ![0, 2, 0]`, `e = 0` gives `Y 1 1 = 0 ≠ 2 = X 1 1` and `Y.charpoly ≠ X.charpoly`).
- **Amended formalization**: `Matrix.isospectralCompanionTransform` and `Matrix.charpoly_isospectralCompanionTransform` in [Eigenvalues.lean](Papers/arxiv_2403_17962/Eigenvalues.lean).

### 5. Section 8 Appendix: Quadratic Radicand Sign and Degenerate Eigenvector Collapse

- **Source location**: `XMatrices240219.tex`, Section 8 (Appendix), lines 937–938 and 945–949.
- **Note**:
  1. For roots of `\delta_i - \theta_i t + t^2 = 0`, lines 937–938 write `\lambda_{i,1}, \lambda_{i,2} = \frac{\theta_i}{2} \pm \frac{1}{2} \sqrt{4 \delta_i - \theta_i^2}`, negating the discriminant `\theta_i^2 - 4 \delta_i`.
  2. Lines 945–949 select `(\alpha_i, \beta_i) = (a_{i, n-i+1}, \frac{a_{n-i+1,n-i+1} - a_{i,i} + \sqrt{\theta_i^2 - 4 \delta_i}}{2})` for `\lambda_{i,1}` and `(\frac{a_{i,i} - a_{n-i+1,n-i+1} - \sqrt{\theta_i^2 - 4 \delta_i}}{2}, a_{n-i+1,i})` for `\lambda_{i,2}` (likewise with `\sqrt{4 \delta_i - \theta_i^2}` in the text). When an off-diagonal entry vanishes (`a_{i, n-i+1} = 0` or `a_{n-i+1, i} = 0`) and the branch equals the corresponding diagonal entry (`\lambda_{i,1} = a_{i,i}` or `\lambda_{i,2} = a_{n-i+1,n-i+1}`), this produces `(\alpha_i, \beta_i) = (0, 0)`, i.e., the zero vector.
- **Witnesses**:
  - `Matrix.errata_sec8_sqrt_sign` (`A = diagonal ![1, 0]` over `ℂ`: `(1 + √(0 - 1)) / 2 = (1 + i) / 2` is not a root of `A.charpoly`).
  - `Matrix.errata_sec8_degenerate_eigenvector_vanishes` (`A = diagonal ![2, 1]` over `ℂ`: both `v₁` and `v₂` equal `0`).
- **Amended formalization**: `Matrix.xMatrixEigvalPos`, `Matrix.xMatrixEigvalNeg`, `Matrix.mulVec_xMatrix_eigenvector_pos`, `Matrix.mulVec_xMatrix_eigenvector_neg`, and `Matrix.IsXMatrix.exists_block_eigenvector` in [Eigenvalues.lean](Papers/arxiv_2403_17962/Eigenvalues.lean).

## Source & Attribution

- **Title**: *X-matrices*
- **Authors / Creators**: Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò
- **Preprint Source**: [`arXiv:2403.17962`](https://arxiv.org/abs/2403.17962) (arXiv `math.RA`, publication date `2024-03-14`; source file `XMatrices240219.tex`)
- **Copyright Notice**: Copyright © 2024 Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò (retained under the license; no separate copyright line appears in `XMatrices240219.tex`).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL <https://creativecommons.org/licenses/by/4.0/> and full legal text at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The source material and this adaptation are provided as-is without warranties under Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of CC BY 4.0.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2403_17962/` and `Papers/arxiv_2403_17962.lean`, together with `README.md`, constitute an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement of this formalization or adaptation by the original authors is implied.

## Scope

All formalizable definitions, examples, remarks, lemmas, propositions, corollaries, and theorems in Sections 2–6 and Section 8 (Appendix) of `XMatrices240219.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Five literal formula or index-bound discrepancies in the preprint are documented with concrete Lean counterexamples and amended statements in `## Formalization Notes` and [ErrataWitnesses.lean](Papers/arxiv_2403_17962/ErrataWitnesses.lean).

## Section-to-Module Mapping

| Source section | Module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 (*Notation and preliminary remarks*) | [Antitranspose.lean](Papers/arxiv_2403_17962/Antitranspose.lean) | Anti-identity `Matrix.antiIdentity`, `A^{\AT} = (J A J)^T`, symmetry preservation `IsSymm.antitranspose` / `IsSymm.mul_antiIdentity`, power/inverse relations, `3 × 3` concrete example. |
| Section 3 (*X-matrices*) | [XMatrixRing.lean](Papers/arxiv_2403_17962/XMatrixRing.lean) | `Matrix.IsXMatrix`, double-diagonal decomposition `D * I + E * J` (unique for even `n`, non-unique for odd `n`), `Matrix.xMatrixSubring` / `Matrix.xMatrixSubalgebra`, non-commutativity for `n ≥ 2`, closure under convergent power series and `NormedSpace.exp`. |
| Section 4 (*The inverse of an X-matrix*) & Cayley transform | [XMatrixInverse.lean](Papers/arxiv_2403_17962/XMatrixInverse.lean) | Non-invertible nonzero witness, `2 × 2` corner block peeling (`det` and `charpoly` factorizations over commutative rings), `Xˣ = GL(n, K) ∩ X`, Cayley transform, `Mat(n, ℤ) ⊆ Mat(n, ℚ)` contrast, repaired explicit double-diagonal inverse formulas, Neumann series. |
| Section 5 (*The bi-symmetry condition*) | [Bisymmetric.lean](Papers/arxiv_2403_17962/Bisymmetric.lean) | Center of `xMatrixSubring` (anti-transpose-invariant diagonals), `Matrix.IsBisymmetric`, commutative inverse-closed `Matrix.bisymmetricXSubring` and `Matrix.bisymmetricXSubalgebra`, explicit common eigenbasis `Matrix.bisymmetricEigenbasis` when `(2 : K) ≠ 0`, commutativity iff common eigenbasis for nondefective subalgebras (`Matrix.comm_iff_exists_common_eigenbasis`). |
| Subsection 6.1 (*Companion Matrices in X-form*) | [Companion.lean](Papers/arxiv_2403_17962/Companion.lean) | Frobenius companion matrix obstruction for `n ≥ 3`, diagonal realization over algebraically closed fields, odd-degree rational obstruction (`X^3 - 2` over `ℚ`), repaired real X-companion realization over real closed fields (`Matrix.xCompanionHybrid`, `Matrix.xCompanionBlock`), bi-symmetric split-spectrum obstruction over `ℝ`. |
| Subsection 6.2 (*Eigenvalue Inclusion*) & Section 8 (*Appendix*) | [Eigenvalues.lean](Papers/arxiv_2403_17962/Eigenvalues.lean) | `Matrix.cassiniOval` and exact boundary `frontier (cassiniOval z₁ z₂ d)`, Gershgorin/Brauer identities for X-matrices, eigenvalues on Cassini/Brauer boundaries, repaired `Matrix.isospectralCompanionTransform` and `4 × 4` example, repaired quadratic Vieta eigenvalues and eigenvectors, bi-symmetric `(1, ±1)` eigenvectors. |
| Source discrepancy witnesses | [ErrataWitnesses.lean](Papers/arxiv_2403_17962/ErrataWitnesses.lean) | Concrete Lean counterexamples on genuine matrix carriers for all five documented discrepancies in `XMatrices240219.tex`. |
| Umbrella re-export | [arxiv-2403.17962.lean](Papers/arxiv_2403_17962/) | Public re-export of all seven modules. |
