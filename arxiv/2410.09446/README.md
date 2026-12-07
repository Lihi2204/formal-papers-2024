# Operators for Matrix-Valued Riesz Bases over LCA Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Jyoti and Lalit Kumar Vashisht
* **Source**: `arXiv:2410.09446v1` (2024-10-12), DOI `10.1007/s00025-025-02541-z`
* **Entrypoint**: `Papers/arxiv_2410_09446.lean` (`Papers.arxiv_2410_09446`)

## Formalization Notes

* **Paper**: Jyoti and Lalit Kumar Vashisht, *Operators for matrix-valued Riesz bases over LCA groups*, `arXiv:2410.09446v1` (2024-10-12), DOI `10.1007/s00025-025-02541-z`.

All core theorems of `arXiv:2410.09446v1` hold under natural hypotheses and are formalized in Lean 4 under standard Lean axioms inside `namespace Papers.arxiv_2410_09446`. During formalization, three boundary points in `main.tex` required explicit clarification; each is documented below together with its compiling witness and amended statement.

---

### 1. Non-Surjectivity of the Position Operator on $(0, 1)$ (Section 3, Example 3.8, `main.tex` lines 302–372)

* **Source statement (`arXiv:2410.09446v1`, `main.tex` lines 303–315 and 361–371)**:
  Defines $(\Theta \mathbf{f})(\xi) = \xi \mathbf{f}(\xi)$ and $(\mathcal{W} \mathbf{f})(\xi) = \sqrt{\xi}\,\mathbf{f}(\xi)$ on $L^2((0, 1), \mathbb{C}^{2 \times 2})$, states that $\Theta$ is a linear, bounded, and bijective operator on $L^2((0, 1), \mathbb{C}^{2 \times 2})$, and concludes via Theorem 3.6 that both $\{\mathrm{diag}(\xi e^{2\pi i k \xi}, \xi e^{2\pi i k \xi})\}_{k \in \mathbb{Z}}$ and $\{\mathrm{diag}(\sqrt{\xi} e^{2\pi i k \xi}, \sqrt{\xi} e^{2\pi i k \xi})\}_{k \in \mathbb{Z}}$ are matrix-valued Riesz bases for $L^2((0, 1), \mathbb{C}^{2 \times 2})$.
* **Mathematical clarification**:
  On $(0, 1)$, $\Theta$ and $\mathcal{W}$ are bounded, linear, positive, and adjointable with respect to the matrix-valued inner product, with $\mathcal{W}^2 = \Theta$ and $\mathcal{W} = \Theta^{1/2}$ (`isPositive_posOpZeroOne`, `isMatrixAdjointable_posOpZeroOne`, `sqrtPosOpZeroOne_eq_cfcSqrt`), and the diagonal Fourier family $\{E_k\}_{k \in \mathbb{Z}}$ is a matrix-valued orthonormal basis (`isMatrixOrthonormalBasis_diag_unitIntervalFourierBasis`). However, because $\xi \to 0^+$ at the left endpoint of $(0, 1)$, $0$ belongs to the spectrum $[0, 1]$ of $\Theta$: neither $\Theta$ nor $\mathcal{W}$ is surjective (or bijective) on $L^2((0, 1), \mathbb{C}^{2 \times 2})$, and neither $\{\Theta E_k\}_{k \in \mathbb{Z}}$ nor $\{\mathcal{W} E_k\}_{k \in \mathbb{Z}}$ satisfies a positive lower frame bound.
* **Lean witnesses and amended statement (`DualRieszAndExamples.lean`, inside `Papers.arxiv_2410_09446`)**:
  * Disproofs on $(0, 1)$: `not_surjective_posOpZeroOne`, `not_bijective_posOpZeroOne`, `not_isMatrixFrame_posOpZeroOne`, `not_isMatrixRieszBasis_posOpZeroOne`, `not_surjective_sqrtPosOpZeroOne`, `not_bijective_sqrtPosOpZeroOne`, `not_isMatrixFrame_sqrtPosOpZeroOne`, and `not_isMatrixRieszBasis_sqrtPosOpZeroOne`.
  * Repaired construction on $(1, 2)$: restricting Lebesgue measure to $(1, 2)$, where $\xi \ge 1$ is bounded strictly away from $0$, makes both `posOpOneTwo` and `sqrtPosOpOneTwo` bijective (`bijective_posOpOneTwo`, `bijective_sqrtPosOpOneTwo`) and yields genuine matrix-valued Riesz bases (`isMatrixRieszBasis_posOpOneTwo`, `isMatrixRieszBasis_sqrtPosOpOneTwo`).

---

### 2. Nonvanishing Conditions in Norm-Normalized Unitary Constructions (Section 3, Theorems 3.16–3.17, `main.tex` lines 439–459)

* **Source statements (`arXiv:2410.09446v1`, `main.tex` lines 439–445 and 451–459)**:
  * Theorem 3.16 states that for every bounded, linear, self-adjoint, matrix-adjointable operator $T$ on $L^2(G, \mathbb{C}^{s \times r})$ and matrix-valued orthonormal basis $\{E_k\}_{k \in \mathbb{N}}$, the families $\{\|T\|^{-1}[T \pm i(\|T\|^2 I - T^2)^{1/2}] E_k\}_{k \in \mathbb{N}}$ are matrix-valued Riesz bases.
  * Theorem 3.17 states that for every bounded, linear, matrix-adjointable operator $T$ on $L^2(G, \mathbb{C}^{s \times r})$, all four families $\{\Omega_i E_k\}_{k \in \mathbb{N}}$ ($1 \le i \le 4$) obtained by applying Theorem 3.16 to $T + T^*$ ($\Omega_1, \Omega_2$) and to $-i(T - T^*)$ ($\Omega_3, \Omega_4$) are matrix-valued Riesz bases.
* **Mathematical clarification**:
  Normalizing by $\|T\|^{-1}$ in Theorem 3.16 requires $T \neq 0$; likewise, normalizing by $\|T + T^*\|^{-1}$ in $\Omega_1, \Omega_2$ requires $T + T^* \neq 0$ (i.e. $T$ is not skew-adjoint), and normalizing by $\|T - T^*\|^{-1}$ in $\Omega_3, \Omega_4$ requires $T - T^* \neq 0$ (i.e. $T$ is not self-adjoint). In particular, on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$, the nonzero invertible self-adjoint operator $T = I$ satisfies $T - T^* = 0$, and the nonzero invertible skew-adjoint operator $T = i I$ satisfies $T + T^* = 0$. At $T = 0$ in Theorem 3.16, at $T = I$ in $\Omega_3, \Omega_4$, and at $T = i I$ in $\Omega_1, \Omega_2$, the unnormalized operator numerators inside the parentheses vanish identically, so no scalar prefactor $c \in \mathbb{C}$ can produce a matrix-valued Riesz basis.
* **Lean witnesses and amended statements (`Witnesses.lean`, `DualRieszAndExamples.lean`, `RieszConstructions.lean`, inside `Papers.arxiv_2410_09446`)**:
  * Scalar-independent vanishing-numerator witnesses on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$: `not_isMatrixRieszBasis_smul_thsa2_numerator_at_zero`, `not_isMatrixRieszBasis_smul_clarefii_omega34_numerator_at_one`, and `not_isMatrixRieszBasis_smul_clarefii_omega12_numerator_at_I` (along with `not_isMatrixRieszBasis_thsa2_at_zero`, `not_isMatrixRieszBasis_clarefii_omega3_at_one`, `not_isMatrixRieszBasis_clarefii_omega4_at_one`, `not_isMatrixRieszBasis_clarefii_omega1_at_I`, and `not_isMatrixRieszBasis_clarefii_omega2_at_I`).
  * Amended theorems: `isMatrixRieszBasis_inv_norm_smul_add_and_sub_I_smul_cfcSqrt` (with `hT0 : T ≠ 0`), `isMatrixRieszBasis_omega1` and `isMatrixRieszBasis_omega2` (with `hplus : T + T† ≠ 0`), `isMatrixRieszBasis_omega3` and `isMatrixRieszBasis_omega4` (with `hminus : T - T† ≠ 0`), and `isMatrixRieszBasis_omega_four`.

---

### 3. Infinite-Group Condition in the Dual Riesz-Basis Characterization of Positivity (Section 3, Theorem 3.19, `main.tex` lines 508–533)

* **Source statement (`arXiv:2410.09446v1`, `main.tex` lines 508–510 and 524)**:
  States that for a bounded, linear, bijective, matrix-adjointable operator $T$ on $L^2(G, \mathbb{C}^{s \times r})$ (where $G$ is a metrizable, $\sigma$-compact locally compact abelian group and $s, r \in \mathbb{N}_{> 0}$), $T$ is positive if and only if $T$ maps a matrix-valued Riesz basis of $L^2(G, \mathbb{C}^{s \times r})$ to its matrix-valued dual Riesz basis; the necessity proof (`main.tex` line 524) selects a matrix-valued orthonormal basis $\{E_k\}_{k \in \mathbb{N}}$ of $L^2(G, \mathbb{C}^{s \times r})$.
* **Mathematical clarification**:
  The sufficiency direction holds unconditionally over every measure space (`isPositive_of_maps_dual`). For the necessity direction, Definitions 2.7–2.8 index matrix-valued orthonormal and Riesz bases by $\mathbb{N}$; over a finite discrete abelian group such as $G = \mathbb{Z}/2\mathbb{Z}$ equipped with counting Haar measure, $G$ is nontrivial, metrizable, locally compact, and $\sigma$-compact, yet $\dim_{\mathbb{C}} L^2(\mathbb{Z}/2\mathbb{Z}, \mathbb{C}^{2 \times 2}) = 8 < \infty$, so $L^2(\mathbb{Z}/2\mathbb{Z}, \mathbb{C}^{2 \times 2})$ admits no $\mathbb{N}$-indexed matrix-valued orthonormal or Riesz basis (matching the existence criteria noted by the authors via `[JV9]`). Consequently, $T = I$ on $L^2(\mathbb{Z}/2\mathbb{Z}, \mathbb{C}^{2 \times 2})$ is positive, bijective, and matrix-adjointable without mapping any $\mathbb{N}$-indexed matrix-valued Riesz basis to its dual. Whenever $G$ is infinite (`[Infinite G]` with `[NeZero r]`), $L^2(G, \mathbb{C}^{s \times r})$ always admits an $\mathbb{N}$-indexed matrix-valued orthonormal basis (`exists_isMatrixOrthonormalBasis`), and the full equivalence holds.
* **Lean witness and amended statements (`Witnesses.lean`, `DualRieszAndExamples.lean`, inside `Papers.arxiv_2410_09446`)**:
  * Finite-LCA boundary witness on $G = \mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`): `finite_lca_counterexample_mainthmI_zmod_two`.
  * Unconditional sufficiency: `isPositive_of_maps_dual`.
  * Sharp equivalences: `isPositive_iff_maps_dual` (under `[Infinite G]` and `[NeZero r]`) and `isPositive_iff_maps_dual_of_exists_basis` (given any `ι`-indexed matrix-valued orthonormal basis `E₀`).

## Source & Attribution

- **Title**: *Operators for matrix-valued Riesz bases over LCA groups*
- **Author(s)**: Jyoti, Lalit Kumar Vashisht
- **Copyright**: Copyright © 2024 Jyoti, Lalit Kumar Vashisht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09446 (`arXiv:2410.09446v1`); DOI: https://doi.org/10.1007/s00025-025-02541-z; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the results of `arXiv:2410.09446v1` in **Lean 4 under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with all declarations contained inside `namespace Papers.arxiv_2410_09446`. Every definition, remark, example, lemma, proposition, theorem, and corollary in the compiled source (`main.tex`) is covered, and three boundary clarifications (the non-surjectivity of the position multiplier on $(0, 1)$ in Example 3.8, explicit nonvanishing hypotheses in the norm-rescaled unitary constructions of Theorems 3.16–3.17, and the infinite-group condition for $\mathbb{N}$-indexed Riesz bases in Theorem 3.19) are documented in `## Formalization Notes` with compiling witnesses and sharp amended theorems.

## Mathematical Overview

For a metrizable, $\sigma$-compact locally compact abelian group $G$ equipped with Haar measure $\mu$ and positive integers $s, r$, the space $L^2(G, \mathbb{C}^{s \times r})$ (`Papers.arxiv_2410_09446.MatrixL2 G μ s r`) carries both a scalar Hilbert-space inner product $\langle \mathbf{f}, \mathbf{g} \rangle_{L^2} = \mathrm{tr}\langle \mathbf{g}, \mathbf{f} \rangle$ (inducing the Frobenius $L^2$ norm) and an $M_s(\mathbb{C})$-valued inner product
$$\langle \mathbf{f}, \mathbf{g} \rangle = \int_G \mathbf{f}(x)\mathbf{g}(x)^*\,d\mu(x).$$
Unlike standard scalar Hilbert spaces, the image of a matrix-valued orthonormal basis $\{E_k\}$ under a bounded, linear, bijective operator $U$ on $L^2(G, \mathbb{C}^{s \times r})$ need not form a frame or basis unless $U$ is adjointable with respect to the matrix-valued inner product (`Papers.arxiv_2410_09446.IsMatrixAdjointable U`, shown equivalent to left $M_s(\mathbb{C})$-linearity). Building on operator square roots, Neumann series, polar decompositions, iterated dyadic roots, Loewner dominance, Jordan positive-negative splittings, and unitary/Cartesian decompositions, the formalization establishes operator classes generating matrix-valued Riesz bases from matrix-valued orthonormal bases and characterizes positive bijective matrix-adjointable operators as precisely those mapping a matrix-valued Riesz basis to its canonical dual Riesz basis.

## Module Structure

All project declarations live in `namespace Papers.arxiv_2410_09446`.

| Paper Section | Module | Summary |
|:--- |:--- |:--- |
| Section 2.1 (Preliminaries: Positive operators) | `Papers/arxiv_2410_09446/PositiveOperators.lean` | Unique positive square roots `CFC.sqrt T`, polynomial approximation, norm identity `‖CFC.sqrt T‖ = √‖T‖`, invertibility of `1 + S` and geometric sums, polar factorization, iterated dyadic square roots `iteratedSqrt`, Loewner dominance invertibility, orthogonal Jordan decomposition (`jordanPosPart`, `jordanNegPart`), and unitary/Cartesian decompositions on general complex Hilbert spaces. |
| Section 2.2 ($L^2(G, \mathbb{C}^{s \times r})$ & inner products) | `Papers/arxiv_2410_09446/MatrixL2.lean` | `MatrixL2 G μ s r`, entrywise linear isometry `matrixL2EntryEquiv`, separability over metrizable $\sigma$-compact LCA groups, left $M_s(\mathbb{C})$-module action, `matrixInner`, Frobenius Cauchy–Schwarz bounds, and `IsMatrixAdjointable` (closure under inverses, sums, products, adjoints, polynomials, and strong limits, plus left $M_s(\mathbb{C})$-linearity equivalence). |
| Section 2.2 (Orthonormal bases, Riesz bases & frames) | `Papers/arxiv_2410_09446/MatrixBases.lean` | Non-matrix-adjointable self-adjoint involution `firstRowSwapOp` on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$, `IsMatrixOrthonormalBasis`, Parseval's identity, existence over infinite metrizable $\sigma$-compact LCA groups (`exists_isMatrixOrthonormalBasis`) and nonexistence over finite groups, `IsMatrixRieszBasis`, bijective characterization `isMatrixRieszBasis_map_iff_bijective`, quantitative frame bounds `(‖U⁻¹‖⁻², ‖U‖²)`, and the non-frame image witness. |
| Section 3 (Operator classes for Riesz bases) | `Papers/arxiv_2410_09446/RieszConstructions.lean` | Positive perturbations (`1 + T`, `1 + T + S`, `1 + T * S`), finite geometric sums, Neumann series (`‖T‖ < 1`), matrix-adjointability of `CFC.sqrt T`, Riesz-basis equivalence for `CFC.sqrt T`, modulus Riesz bases `CFC.sqrt (U† * U)`, polar Riesz-basis pairs, iterated dyadic square roots and asymptotic Parseval frame bounds, trace-dominance transfer, Jordan-part Riesz bases, and rescaled unitary families (`Ω₁`–`Ω₄`). |
| Section 3 (Dual Riesz bases, Holub characterization & interval multipliers) | `Papers/arxiv_2410_09446/DualRieszAndExamples.lean` | `dualMatrixRieszBasis`, `IsDualMatrixRieszPair` and canonical uniqueness, matrix transpose separation witness `transposeOp` on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$, dual Riesz-basis characterization of positivity (`isPositive_iff_maps_dual_of_exists_basis`, `isPositive_iff_maps_dual`), and Fourier/position-operator analysis on $(0, 1)$ and $(1, 2)$. |
| Section 3 (Boundary witnesses & joint non-vacuity) | `Papers/arxiv_2410_09446/Witnesses.lean` | Unconditional sufficiency `isPositive_of_maps_dual`, scalar-independent vanishing-numerator witnesses for Theorems 3.16–3.17, finite-LCA boundary witness on $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`), and non-scalar joint non-vacuity witness `colScaleWitnessOp` on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ (`joint_nonvacuity_matrixL2_real_two`). |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2410_09446
```
