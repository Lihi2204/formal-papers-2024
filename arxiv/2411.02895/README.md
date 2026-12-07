# The shift-and-invert Arnoldi method for singular matrix pencils

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The shift-and-invert Arnoldi method for singular matrix pencils*
- **Author(s)**: Karl Meerbergen, Zhijun Wang
- **Copyright**: Copyright © 2026 Karl Meerbergen, Zhijun Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02895 (`arXiv:2411.02895v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers every mathematical definition, construction, lemma, theorem, worked example, and algorithm in the compiled text of `main.tex` (`arXiv:2411.02895`, 2026-05-18), proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axioms or megatheorems.

- **Formalized mathematical content**:
  - **Section 1 & Section 2**: linear matrix pencils $A - \lambda B$, characteristic determinant polynomial $\det(A - X B)$, regularity, normal rank, finite and infinite eigenvalues, algebraic multiplicity at infinity, augmented (`AGEP`) and projected (`PGEP`) regularizations, worked Examples 2.1 and 2.2, and Theorem 2.1 (parts 0–4 and the block formula for $S^{(A)}$).
  - **Section 3**: semi-inner-product weight $M_B = \mathrm{diag}(I_n, 0_{n-k})$, constructive weighted MGS Arnoldi iteration, Theorem 3.1 (equivalence of semi-inner-product Arnoldi on `AGEP` with Euclidean Arnoldi on `PGEP`, plus bridge to `Matrix.IsArnoldiDecomp`), and Theorem 3.2 (two-sided Arnoldi projection and Ritz triplet equivalence).
  - **Section 4**:
    - Section 4.1: right-looking bordered LU step equations, permutation structure (Lemma `\label{le:P}`), breakdown $L$-identities and $\widetilde{P}$ reduction (Lemma `\label{le:aux}`), rank detection Theorem 4.3, and constructive exact-zero-pivot Algorithm 1 with full inductive invariants.
    - Section 4.2: Theorem 4.4 extending $G_\perp^* (A - \sigma B) F_\perp = L U$ to a block LU factorization of `AGEP`.
    - Section 4.3: Schur-complement block LU regularization of `PGEP`, transformed and modified `AGEP` systems, and Sherman–Morrison–Woodbury rank-$(k - \tilde{k})$ update.
  - **Section 5**: regularization of tall/square rectangular pencils ($m \le n$) in both the full-rank ($k = m$) and rank-deficient ($k \le m$) cases.
  - **Sections 6.2 & 6.3**: algebraic Kronecker-product linearization for double eigenvalues (including the sharp rank bound $\mathrm{rank}(C \otimes B - B \otimes C) \le m^2 - m$) and the rational NEPv Kronecker linearization together with its symmetric $\ell(\ell + 1)/2$ compression.
  - **Errata refutations**: compiling Lean counterexamples on genuine carriers for the source statement discrepancies documented in [Formalization Notes](#formalization-notes).
- **Non-theorem empirical benchmarks and figures**: Section 6.1 presents empirical Octave/Matlab finite-element truss benchmarks, condition-number measurements, and mesh/sparsity figures (`example2.png`, `elements2.png`, `spy_LU`, `spy_LU_r`), and Sections 6.2–6.3 report empirical timing/residual tables (`tab:double`, `tab:rect`); these experimental benchmarks contain no mathematical theorems or proofs. Uncompiled `%`-comments, the `\if 0 ... \fi` block (lines 2240–2308), and post-`\end{document}` draft lines (2620+) are outside the compiled article.

## Section-to-Module Mapping

| Paper Section / Artifact | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 & Section 2 defs (`\eqref{eq:GEP}`, `\eqref{eq:AGEP}`, `\eqref{eq:PGEP}`) | [`PencilDefs.lean`](Papers/arxiv_2411_02895/PencilDefs.lean) | `evalPencil`, `pencilPolyMat`, `pencilDetPoly`, `IsRegularPencil`, `normalRank`, `IsFiniteRegularEigenvalue`, `IsInfiniteEigenvalue`, `infAlgMult`, `augmentedA`, `augmentedB`, `projectedA`, `projectedB`, `shiftAndInvert` |
| Section 2 Theorem 2.1 & $S^{(A)}$ block formula | [`RegularizationSpectral.lean`](Papers/arxiv_2411_02895/RegularizationSpectral.lean) | `pencilDetPoly_augmented_eq`, `isRegularPencil_augmented_iff_projected_rclike`, `isFiniteRegularEigenvalue_augmented_iff_projected_rclike`, `rightEigenvector_correspondence_rclike`, `leftEigenvector_correspondence_rclike`, `eigenvector_augmented_proj_of_orthonormal_rclike`, `isFiniteRegularEigenvalue_iff_zero_tail_of_transverse_rclike`, `two_mul_le_infAlgMult_augmented_rclike`, `shiftAndInvert_augmented_eq` |
| Section 3 weight & MGS Arnoldi (`\eqref{eq:innerproductAGEP}`) | [`WeightedArnoldi.lean`](Papers/arxiv_2411_02895/WeightedArnoldi.lean) | `augArnoldiWeight`, `weightedMgsRes`, `weightedMgsCoeff`, `mArnoldiVec`, `mArnoldiQ`, `mArnoldiH`, `mul_mArnoldiQ_eq_of_subdiag_ne_zero`, `isWeightedOrthonormalCols_mArnoldiQ` |
| Section 3 Theorem 3.1 | [`ArnoldiEquivalence.lean`](Papers/arxiv_2411_02895/ArnoldiEquivalence.lean) | `arnoldi_augmented_projected_equiv`, `arnoldi_augmented_projected_decomp_bridge`, `arnoldi_augmented_projected_equiv_of_steps`, `abstract_arnoldi_factorization_augmented_to_projected` |
| Section 3 Theorem 3.2 | [`TwoSidedArnoldi.lean`](Papers/arxiv_2411_02895/TwoSidedArnoldi.lean) | `conjTranspose_mul_evalPencil_augmented_mul`, `two_sided_arnoldi_proj_of_subspace_orth`, `ritz_triplet_augmented_to_projected`, `two_sided_arnoldi_augmented_eq_projected` |
| Section 4.1 bordered LU, Lemmas 4.1–4.2, Theorem 4.3 | [`BorderedLU.lean`](Papers/arxiv_2411_02895/BorderedLU.lean) | `borderedLU_addVW`, `borderedLU_pivot_step`, `borderedLU_choose_W`, `borderedLU_PnLU`, `BorderedPermInvariant`, `perm_block_orthog`, `borderedLU_L_breakdown_identities`, `borderedLU_tildeP`, `borderedLU_tilde_decomp`, `borderedLU_rank_eq` |
| Section 4.1 Algorithm 1 | [`BorderedLUAlgorithm.lean`](Papers/arxiv_2411_02895/BorderedLUAlgorithm.lean) | `BorderedLUIter`, `borderedLUStep`, `borderedLULoop`, `borderedLUFactor`, `borderedLUFactor_correct`, `borderedLUFactor_square`, `borderedLUFactor_exists` |
| Sections 4.2 & 4.3 (Theorem 4.4 & Rank Correction) | [`ProjectedAndRankCorrection.lean`](Papers/arxiv_2411_02895/ProjectedAndRankCorrection.lean) | `projectedLUComplementFactor`, `augmentedLU_from_projectedLU`, `augmentedLU_from_projectedLU_perm`, `rankCorrectedProj_blockLU`, `isUnit_rankCorrectedProj_iff`, `rankCorrectedAugOrig_eq_mul`, `rankCorrectedAugMod_solve`, `rankCorrectedAugMod_inv_woodbury` |
| Section 5 rectangular pencils (`m ≤ n`) | [`RectangularPencils.lean`](Papers/arxiv_2411_02895/RectangularPencils.lean) | `rectFullRankBorderG`, `rectFullRankComplement`, `rectFullRank_augmented_fac`, `rectFullRank_evalPencil_det`, `rectFullRank_regular_and_spectrum`, `rectFullRank_borderedLUFactor`, `rectDeficient_borderedLUFactor`, `rectDeficient_borderedLUFactor_isRegularPencil` |
| Sections 6.2 & 6.3 Kronecker linearizations | [`KroneckerLinearizations.lean`](Papers/arxiv_2411_02895/KroneckerLinearizations.lean) | `doubleEig_kronecker_elim`, `doubleEig_normalRank_le`, `doubleEig_not_isRegularPencil`, `nep_twoParam_iff`, `nep_kron_iff`, `symCompressMat`, `symVec`, `nep_symCompress_iff` |
| Examples 2.1, 2.2 & Errata 1–5 counterexamples | [`ExamplesAndErrata.lean`](Papers/arxiv_2411_02895/ExamplesAndErrata.lean) | `ex21_rank_evalPencil`, `ex21_normalRank_and_spectrum`, `ex21_nullspaces_and_constraints`, `ex22_hypotheses`, `ex22_det_polys`, `ex22_spectral_summary`, `erratum1_thm21_part2_counterexample`, `erratum2_thm21_part3_counterexample`, `erratum3_thm31_counterexample`, `erratum3_thm32_counterexample`, `erratum4_alg1_and_sec5_counterexamples`, `erratum5_sec6_counterexamples` |
| Top-level umbrella export | [`../arxiv-2411.02895.lean`](Papers/arxiv_2411_02895/) | Publicly exports all 11 submodules above |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2411_02895'
lake exe axioms --module 'Papers.arxiv_2411_02895'
```

## Formalization Notes

All entries below refer strictly to the compiled text of `main.tex` (`arXiv:2411.02895`, 2026-05-18, lines 1–2619). Each statement discrepancy has a compiling Lean 4 counterexample on genuine carriers satisfying all standing assumptions of the paper in [`ExamplesAndErrata.lean`](Papers/arxiv_2411_02895/ExamplesAndErrata.lean) and a repaired statement proved under standard Lean axioms in the main modules.

---

### Erratum 1 — Missing column-orthonormality hypothesis on `F_perp, G_perp` in Theorem 2.1(2)

- **Source location**: `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 2, Theorem 2.1(2) (lines 368–385; cf. line 301).
- **Discrepancy**: Theorem 2.1 assumes that `[F, F_perp]` and `[G, G_perp]` are invertible and satisfy `F^† F = G^† G = I`, `F_perp^* F = 0`, and `G_perp^* G = 0` (the orthogonality/orthonormality comment `% and let F_perp and G_perp be orthogonal` on line 301 is commented out). Without `F_perp^* F_perp = I` and `G_perp^* G_perp = I`, the left inverse of `[F, F_perp]` has bottom block `(F_perp^* F_perp)⁻¹ F_perp^*` rather than `F_perp^*`. Consequently, if `(z, -G^† (A - λ B) z)` is a right eigenvector of `AGEP` (`F^* z = 0`), the corresponding right eigenvector of `PGEP` is `(F_perp^* F_perp)⁻¹ F_perp^* z`, which need not equal `F_perp^* z` (and symmetrically `(G_perp^* G_perp)⁻¹ G_perp^* w` for left eigenvectors).
- **Lean counterexample**: [`erratum1_thm21_part2_counterexample`](Papers/arxiv_2411_02895/ExamplesAndErrata.lean#L604) constructs a `3 × 3` complex pencil `(A, B)` of normal rank `2` with `F = G = e₀`, `F^† = G^† = e₀^T`, and `F_perp = G_perp = [2 e₁, e₂]` (`F_perp^* F_perp = diag(4, 1) ≠ I₂`) satisfying every explicit hypothesis of Theorem 2.1 and having a right `AGEP` eigenvector `(z, 0)` at `λ = 0`, yet `¬ IsRightEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) 0 (F_perpᴴ *ᵥ z)`.
- **Repaired formalization**: `rightEigenvector_correspondence_rclike` and `leftEigenvector_correspondence_rclike` (and field-general `rightEigenvector_augmented_to_projected`, `leftEigenvector_augmented_to_projected`) in [`RegularizationSpectral.lean`](Papers/arxiv_2411_02895/RegularizationSpectral.lean#L1241) use `(F_perpᴴ * F_perp)⁻¹ F_perpᴴ *ᵥ z` and `(G_perpᴴ * G_perp)⁻¹ G_perpᴴ *ᵥ w`, while `eigenvector_augmented_proj_of_orthonormal_rclike` (`rightEigenvector_augmented_proj_of_orthonormal`, `leftEigenvector_augmented_proj_of_orthonormal`) recovers `F_perpᴴ *ᵥ z` and `G_perpᴴ *ᵥ w` under `F_perpᴴ * F_perp = 1` and `G_perpᴴ * G_perp = 1`.

---

### Erratum 2 — Converse of the zero-tail criterion in Theorem 2.1(3) requires transversality

- **Source location**: `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 2, Theorem 2.1(3) (line 387; cf. lines 456–457 and Example 2.2 lines 529–563).
- **Discrepancy**: Part 3 states that `λ` is a regular eigenvalue of `(A, B)` if and only if `G^† (A - λ B) z = F^† (A - λ B)^* w = 0`. The forward direction holds (provided `n = k + p` with `p > 0` and `normalRank A B = k`), because at any regular eigenvalue `rank(A - λ B) < k`, forcing nontrivial intersections `ker(A - λ B) ∩ ker(F^*)` and `ker((A - λ B)^*) ∩ ker(G^*)`. However, the converse does not hold in general: if `λ` is a spurious eigenvalue introduced by the border choice `(F, G)` at which `rank(A - λ B) = k = normalRank`, zero-tail eigenvectors `(z, 0)` and `(w, 0)` can still exist whenever `ker(A - λ B) ∩ ker(F^*) ≠ 0` and `ker((A - λ B)^*) ∩ ker(G^*) ≠ 0`. Indeed, Example 2.2 in the paper itself exhibits this at `λ = 0`.
- **Lean counterexample**: [`erratum2_thm21_part3_counterexample`](Papers/arxiv_2411_02895/ExamplesAndErrata.lean#L749) verifies on Example 2.2 over `ℂ` (`ex21A ℂ`, `ex21B ℂ`, `ex22F ℂ`, `ex22G ℂ`) at `λ = 0` that all hypotheses of Theorem 2.1 hold and zero-tail `AGEP` eigenvectors `(z, 0)` (`z = [0, 1, 0, 0]^T`) and `(w, 0)` (`w = [0, 0, 1, 0]^T`) satisfy `G^† (A - 0 B) z = 0` and `F^† (A - 0 B)^* w = 0`, even though `(evalPencil A B 0).rank = 3 = normalRank A B` and `0` is not a finite regular eigenvalue.
- **Repaired formalization**: `exists_zero_tail_eigenvectors_of_isFiniteRegularEigenvalue` and `isFiniteRegularEigenvalue_iff_zero_tail_of_transverse_rclike` (`isFiniteRegularEigenvalue_iff_zero_tail_of_transverse`) in [`RegularizationSpectral.lean`](Papers/arxiv_2411_02895/RegularizationSpectral.lean#L1134) prove the forward implication unconditionally and the biconditional under the transversality assumption `(fromRows (evalPencil A B lam) Fᴴ).rank = n ∨ (fromCols (evalPencil A B lam) G).rank = n` whenever `(evalPencil A B lam).rank = q`.

---

### Erratum 3 — Missing column-orthonormality hypothesis on `F_perp` (and `G_perp`) in Theorems 3.1 and 3.2

- **Source location**: `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 3, Theorem 3.1 (`\label{th:arnoldi-augmented-projected}`, lines 712–727; cf. lines 740–746) and Theorem 3.2 (lines 862–902).
- **Discrepancy**: Theorem 3.1 states `F_perp^* V_{m+1}^{(A,1)} = V_{m+1}^{(P)}` and `H_m^{(A)} = H_m^{(P)}` when starting from `(F_perp v₁, v₂)` without explicitly assuming `F_perp^* F_perp = I_k` (in the proof on lines 740–746, `M = diag(F_perp F_perp^*, I)` is used to project onto `range(F_perp)`, which is an orthogonal projector onto `range(F_perp)` only when `F_perp^* F_perp = I_k`). Without column orthonormality, `‖v₁^{(A)}‖_{M_B} = ‖F_perp v₁‖ ≠ ‖v₁‖` and `F_perp^* (F_perp q) ≠ q`, so the normalized Arnoldi basis vectors differ already at index `0`. Likewise, constructive two-sided Arnoldi equivalence in Theorem 3.2 requires both `F_perp^* F_perp = I_k` and `G_perp^* G_perp = I_k`.
- **Lean counterexamples**: [`erratum3_thm31_counterexample`](Papers/arxiv_2411_02895/ExamplesAndErrata.lean#L811) exhibits a `2 × 2` complex example with `F = G = e₀`, `F_perp = G_perp = 2 e₁` (`F_perp^* F_perp = 4 ≠ 1`), `v₁ = [1]`, `v₂ = 0`, and `σ = 0` satisfying all invertibility and mutual orthogonality assumptions, where `(F_perpᴴ * topBlock (mArnoldiQ ...)) 0 0 = 2 ≠ 1 = arnoldiQ S_P v₁ 2 0 0`. [`erratum3_thm32_counterexample`](Papers/arxiv_2411_02895/ExamplesAndErrata.lean#L949) exhibits a `2 × 2` complex example where `F_perp = e₁` (`F_perp^* F_perp = 1`, so Theorem 3.1 holds) and `G_perp = 2 e₁` (`G_perp^* G_perp ≠ 1`), yet at `m = k = 1` two-sided Arnoldi gives `W_Aᴴ * augmentedA A F G * V_A ≠ W_Pᴴ * projectedA A F_perp G_perp * V_P` and `W_Aᴴ * augmentedB B * V_A ≠ W_Pᴴ * projectedB B F_perp G_perp * V_P`.
- **Repaired formalization**: `arnoldi_augmented_projected_equiv`, `arnoldi_augmented_projected_decomp_bridge`, and `arnoldi_augmented_projected_equiv_of_steps` in [`ArnoldiEquivalence.lean`](Papers/arxiv_2411_02895/ArnoldiEquivalence.lean#L404) state and prove Theorem 3.1 with `F_perpᴴ * F_perp = 1`, and `two_sided_arnoldi_augmented_eq_projected` in [`TwoSidedArnoldi.lean`](Papers/arxiv_2411_02895/TwoSidedArnoldi.lean#L259) states and proves Theorem 3.2 with `F_perpᴴ * F_perp = 1` and `G_perpᴴ * G_perp = 1`.

---

### Erratum 4 — Column-index range of `W` in Algorithm 1 and block dimension of `G` in Section 5

- **Source location**: `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 4.1 Algorithm 1 (`\label{alg:LU-2}`, line 1578; cf. line 1574) and Section 5 (`\label{sec:rec}`, line 1925).
- **Discrepancy**:
  1. Algorithm 1 line 1578 defines `G = α P_{n+1:n_m, 1:n_m-n}^* ∈ ℝ^{n × (n_m - n)}`, truncating the column slice of `P_{n+1:n_m, :}` to `1 : n_m - n` instead of taking all original columns `1 : n` (`G = α P_{n+1:n_m, 1:n}^* = α P_{2,1}^*`, cf. line 1389 `\eqref{eq:PnLU}`). When `r = n_m - n ≠ n`, the truncated slice has height `n_m - n` rather than `n`, and zero-padding to `n × r` drops pivot rows above `r`, producing a singular augmented matrix. (In addition, line 1574 prints `U_{i+1:n_i, i+1:n} = U_{i+1:n_i, i+1:m} - U_{i+1:i_n, i} L_{i, i+1:m}`, mixing column dimension `n`/`m` and `L`/`U` row-vs-column multipliers.)
  2. Section 5 line 1925 for full-rank rectangular pencils `A - λ B ∈ ℝ^{n × m}` (`m < n`, `k = m`) prints `G = P_m^* [0; α I_k]`. Because `P_m` is `n × n` and `[A - λ B, G]` must be square `n × n`, the identity block must have order `n - m` rather than `k = m`, i.e., `G = P_m^* [0; α I_{n - m}]`.
- **Lean counterexample**: [`erratum4_alg1_and_sec5_counterexamples`](Papers/arxiv_2411_02895/ExamplesAndErrata.lean#L1109) verifies both points: (1) for `n = m = 2`, `A = diag(1, 0)`, Algorithm 1 stops with `s.r = 1 ≠ 2`, and zero-padding `P_{3:3, 1:1}^*` yields `(fromBlocks A W_lit Vᴴ 0).det = 0`, whereas `W_corr = α • P₂₁ᴴ` yields an invertible matrix; (2) for `n = 3, m = 1`, `k = 1`, `Fin 1 ⊕ Fin 1` has size `2 ≠ 3` and truncating to `1` nonzero column gives determinant `0`, whereas `rectFullRankBorderG hm P 1` yields a `3 × 2` border and an invertible `3 × 3` `[A, G]`.
- **Repaired formalization**: `borderedLU_choose_W` and `borderedLU_PnLU` in [`BorderedLU.lean`](Papers/arxiv_2411_02895/BorderedLU.lean#L276), `borderedLUFactor_square` in [`BorderedLUAlgorithm.lean`](Papers/arxiv_2411_02895/BorderedLUAlgorithm.lean#L1139), and `rectFullRankBorderG` and `rectFullRank_augmented_fac` in [`RectangularPencils.lean`](Papers/arxiv_2411_02895/RectangularPencils.lean#L120).

---

### Erratum 5 — Double-eigenvalue normal rank formula (Section 6.2) and sign / RHS blocks in rational NEPv Kronecker linearization (Section 6.3)

- **Source location**: `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 6.2 (lines 2198–2203) and Section 6.3 (`\label{eq:pde-right}`, lines 2406–2440).
- **Discrepancy**:
  1. Lines 2202–2203 state that the `n × n` pencil `(A ⊗ B - B ⊗ A) - λ (I ⊗ B - B ⊗ I)` with `n = m^2` has normal rank `k = n^2 - n`. Since an `m^2 × m^2` matrix has rank at most `m^2`, `n^2 - n = m^4 - m^2 > m^2` for all `m ≥ 2`; in fact `rank(C ⊗ B - B ⊗ C) ≤ m^2 - m = n - m` for any `m × m` matrices `C, B`, so `normalRank ≤ m^2 - m`.
  2. Lines 2406–2419 rewrite `A x - λ B x + C ((r^T x)/(s^T x)) x = 0` as the two-parameter system `([A; r^T] - λ [B; 0] + μ [C; s^T]) x = 0`, and lines 2431–2439 print `[B; r^T]` in the `λ` Kronecker block of `\eqref{eq:pde-right}`. Since the bottom row of the two-parameter system forces `r^T x + μ s^T x = 0` (`μ = -(r^T x)/(s^T x)`), compatibility with `+ C ((r^T x)/(s^T x)) x` requires `-s^T` in the third block `[C; -s^T]` (or `-r^T` in the first); moreover, eliminating `μ` requires `[B; 0]` rather than `[B; r^T]` in the `λ` Kronecker pencil because the `λ`-coefficient matrix has zero in row `ℓ + 1`.
- **Lean counterexample**: [`erratum5_sec6_counterexamples`](Papers/arxiv_2411_02895/ExamplesAndErrata.lean#L1295) constructs: (1) for `m = 2`, `A = diag(1, 2)` and `B = !![0, 1; 1, 0]`, showing `normalRank = 2 ≠ 12 = (2 * 2)^2 - 2 * 2`; (2) for `ℓ = 1`, `A = [[2]]`, `B = C = 1`, `r = s = x = [1]`, `λ = 3`, showing `(λ, x)` solves the rational NEPv and `nep_kron_iff` holds with `[C; -s^T]` and `[B; 0]`, whereas the `+s^T` two-parameter system has no solution `μ` and the Kronecker pencil with `[B; r^T]` (under either `[C; -s^T]` or `[C; +s^T]`) gives a nonzero action on `x ⊗ x`.
- **Repaired formalization**: `doubleEig_normalRank_le`, `doubleEig_not_isRegularPencil`, `nepMat2`, `nepKronB`, `nep_twoParam_iff`, `nep_kron_iff`, and `nep_symCompress_iff` in [`KroneckerLinearizations.lean`](Papers/arxiv_2411_02895/KroneckerLinearizations.lean).

---

### Formalization Notes (Minor Display Typos)

- **Section 4.1, Lemma `\label{le:aux}` (`main.tex` lines 1423–1424)**: items 2 and 3 both print `$L_{1,2} P_{1,2} = 0$`, whereas the proof on line 1440 gives the intended identity `$L_{2,1} P_{1,2} = 0$` (`L_{1,2} = 0` already). Formalized in [`borderedLU_L_breakdown_identities`](Papers/arxiv_2411_02895/BorderedLU.lean#L557).
- **Section 4.2, proof of Theorem 4.4 (`main.tex` line 1687)**: the right-hand block multiplier prints `$[F_\perp^*, \widetilde{F}^*; 0, I]$` where the un-conjugated `$[F_\perp, \widetilde{F}; 0, I]$` matches the dimensions of `A - σ B`. Formalized in [`projectedLUComplementFactor`](Papers/arxiv_2411_02895/ProjectedAndRankCorrection.lean#L111) and [`augmentedLU_from_projectedLU`](Papers/arxiv_2411_02895/ProjectedAndRankCorrection.lean#L139).
- **Section 3, proof of Theorem 3.1 (`main.tex` lines 743, 786)**: line 743 prints `$F_\perp F_\perp$` for `$F_\perp F_\perp^*$`, and line 786 prints `$(V_m^{(1)})$` for `$[(V_m^{(1)})^*,\, 0]$`. Formalized in [`ArnoldiEquivalence.lean`](Papers/arxiv_2411_02895/ArnoldiEquivalence.lean).
