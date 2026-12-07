# Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George Crowley and Iñaki Esnaola, *Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise*, `arXiv:2409.03541v1` (2024).

## Formalization Notes

This document records four minor statement-level transcription discrepancies in auxiliary propositions and cited matrix lemmas in George Crowley and Iñaki Esnaola, *Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise* (`arXiv:2409.03541v1`). None of these discrepancies affect the paper's main result (Theorem 1.1) or its proof in Section 3.

---

### 1. Section 2, Proposition 0.2 (`main.tex:121-127`, citing Nemhauser–Wolsey–Fisher 1978, Proposition 2.2)

- **Source location**: `arXiv:2409.03541v1`, Section 2, Proposition 0.2 (`main.tex:121-127`).
- **Printed statement**:
  > Each of the following statements is equivalent and defines a non-decreasing submodular set function.
  > - `(i')` Submodularity: $z(\mathcal{A}) + z(\mathcal{B}) \ge z(\mathcal{A} \cup \mathcal{B}) + z(\mathcal{A} \cap \mathcal{B}), \quad \forall \mathcal{A}, \mathcal{B} \subseteq \Omega$.
  > - Non-decreasing: $z(\mathcal{A}) \le z(\mathcal{B}), \quad \forall \mathcal{A} \subseteq \mathcal{B} \subseteq \Omega$.
- **Note**: In G. L. Nemhauser, L. A. Wolsey, and M. L. Fisher (*Mathematical Programming* 14 (1978), Proposition 2.2, p. 269), condition `(i')` is the conjunction of the submodularity and non-decreasing inequalities, and Proposition 2.2 states the equivalence between `(i')` and condition `(ii')`: $\rho_j(\mathcal{S}) \ge \rho_j(\mathcal{T}) \ge 0$ for all $\mathcal{S} \subseteq \mathcal{T} \subseteq \Omega$ and $j \in \Omega \setminus \mathcal{T}$. In `arXiv:2409.03541v1`, condition `(ii')` was omitted during transcription. If the two bullet lines of `(i')` are instead read literally as two separate statements claimed to be equivalent, neither implies the other: on $\Omega = \mathrm{Fin}\,2$, $z(\mathcal{S}) = -|\mathcal{S}|$ is submodular but not non-decreasing, while $z(\mathcal{S}) = |\mathcal{S}|^2$ is non-decreasing but not submodular.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_03541.exists_isSubmodular_not_monotone_fin_two` (`Papers/arxiv_2409_03541/Submodularity.lean`)
  - `Papers.arxiv_2409_03541.exists_monotone_not_isSubmodular_fin_two` (`Papers/arxiv_2409_03541/Submodularity.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2409_03541.isSubmodular_and_monotone_iff_incrementalValue_antitone_nonneg` (`Papers/arxiv_2409_03541/Submodularity.lean`)
  - `Papers.arxiv_2409_03541.isSubmodular_and_monotone_iff_insert_sub_ge_nonneg` (`Papers/arxiv_2409_03541/Submodularity.lean`)

---

### 2. Section 3, Lemma 3.2 (`main.tex:165-181`, citing Seber 2007, 14.10(a, iv))

- **Source location**: `arXiv:2409.03541v1`, Section 3, Lemma 3.2 (`main.tex:165-181`).
- **Printed statement**:
  > Define $M = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ as in Lemma 3.1. If the inverse of $M$ exists [Seber 2007, pp. 292–293, 14.10(a, iv)], and $C = B^\top$, then
  > $$M^{-1} = \begin{pmatrix} A^{-1} & 0 \\ 0 & 0 \end{pmatrix} + \begin{pmatrix} -A^{-1} B \\ I_\gamma \end{pmatrix} (D - B^\top A^{-1} B)^{-1} \begin{pmatrix} -B^\top A^{-1} & I_\gamma \end{pmatrix}.$$
- **Note**: The partitioned matrix inversion identity in G. A. F. Seber (*A Matrix Handbook for Statisticians*, 2007, 14.10(a, iv), pp. 292–293) requires that both the block matrix $M$ and its top-left pivot block $A$ (hence also the Schur complement $D - B^\top A^{-1} B$) be nonsingular. A symmetric block matrix $M$ can be invertible even when $A$ is singular: for $1 \times 1$ blocks $A = (0)$, $B = (1)$, and $D = (0)$, the matrix $M = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ is symmetric and satisfies $M^{-1} = M$, whereas $A = (0)$ is not invertible, and for *every* choice of $1 \times 1$ matrices $X, Y$ (independent of any totalization convention for $A^{-1}$ or the Schur inverse), $\begin{pmatrix} X & 0 \\ 0 & 0 \end{pmatrix} + \begin{pmatrix} -X B \\ I \end{pmatrix} Y \begin{pmatrix} -B^\top X & I \end{pmatrix} \ne M^{-1}$. In the paper's application of Lemma 3.2 (`main.tex:331-340`), $M = H_{\mathcal{S} \cup \Gamma} \Sigma H_{\mathcal{S} \cup \Gamma}^\top + \sigma^2 I_{s + \gamma}$ and $A = H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s$ are both symmetric positive definite, so $A$ is automatically invertible.
- **Lean counterexample**:
  - `Papers.arxiv_2409_03541.exists_isUnit_fromBlocks_symm_not_inv_eq_add_outer` (`Papers/arxiv_2409_03541/BlockMatrix.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2409_03541.inv_fromBlocks_symm_eq_add_outer` (assuming `IsUnit (fromBlocks A B Bᵀ D)` and `IsUnit A`, `Papers/arxiv_2409_03541/BlockMatrix.lean`)
  - `Papers.arxiv_2409_03541.posDef_inv_fromBlocks_symm_eq_add_outer` (under the positive-definite hypothesis `(fromBlocks A B Bᵀ D).PosDef` used in Section 3, `Papers/arxiv_2409_03541/BlockMatrix.lean`)

---

### 3. Section 3, Lemma 3.4(a) (`main.tex:190-197`, citing Seber 2007, 14.26(a))

- **Source location**: `arXiv:2409.03541v1`, Section 3, Lemma 3.4(a) (`main.tex:190-197`).
- **Printed statement**:
  > Define the matrix $M = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ as in Lemma 3.1. Further, assume that $M$ is symmetric ($C = B^\top$) [Seber 2007, 14.26(a)]. Then the following statement holds:
  > `(a)` $M \succ 0$ if and only if $A \succ 0$ and $D - B D^{-1} B^\top \succ 0$.
- **Note**: In Seber (2007, 14.26(a)), a symmetric block matrix $M = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}$ is positive definite if and only if either
  1. $A \succ 0$ and the $(1,1)$-pivot Schur complement $D - B^\top A^{-1} B \succ 0$ (which is how the paper applies Lemma 3.4 at `main.tex:373`), or
  2. $D \succ 0$ and the $(2,2)$-pivot Schur complement $A - B D^{-1} B^\top \succ 0$ (which is how the paper applies Lemma 3.4 at `main.tex:468-469`).

  The printed formula $D - B D^{-1} B^\top \succ 0$ in `main.tex:194` is a typographic blend of $D - B^\top A^{-1} B$ and $A - B D^{-1} B^\top$. When $A$ is $m \times m$ and $D$ is $n \times n$ with $m \ne n$, $D$ ($n \times n$) and $B D^{-1} B^\top$ ($m \times m$) have incompatible dimensions; even when $m = n = 1$, the symmetric positive-definite matrix $M = \begin{pmatrix} 10 & 2 \\ 2 & 1 \end{pmatrix} \succ 0$ has $A = (10) \succ 0$ and $D = (1) \succ 0$, but $D - B D^{-1} B^\top = (1 - 2 \cdot 1^{-1} \cdot 2) = (-3) \not\succ 0$. Conversely, $A' = (1) \succ 0$, $B' = (2)$, $D' = (3) \succ 0$ has $D' - B' (D')^{-1} (B')^\top = (5/3) \succ 0$ while $M' = \begin{pmatrix} 1 & 2 \\ 2 & 3 \end{pmatrix} \not\succ 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2409_03541.exists_posDef_fromBlocks_counterexample_lemma4_literal` (`Papers/arxiv_2409_03541/BlockMatrix.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2409_03541.posDef_fromBlocks_iff_schur₁₁` ($M \succ 0 \iff A \succ 0 \land D - B^\top A^{-1} B \succ 0$, `Papers/arxiv_2409_03541/BlockMatrix.lean`)
  - `Papers.arxiv_2409_03541.posDef_fromBlocks_iff_schur₂₂` ($M \succ 0 \iff D \succ 0 \land A - B D^{-1} B^\top \succ 0$, `Papers/arxiv_2409_03541/BlockMatrix.lean`)

---

### 4. Section 3, Lemma 3.5(c) (`main.tex:200-207`, citing Seber 2007, 10.59(c))

- **Source location**: `arXiv:2409.03541v1`, Section 3, Lemma 3.5(c) (`main.tex:200-207`).
- **Printed statement**:
  > Suppose $A \succeq 0$ and $B \succeq 0$ be $n \times n$ Hermitian matrices [Seber 2007, 10.59(c)]. Then the following inequality holds:
  > `(c)` $\det(A + B) \ge \det(A) + \det(B)$ with equality if and only if $A + B$ is singular or $A = 0$ or $B = 0$.
- **Note**: For all $n \ge 1$ and positive-semidefinite Hermitian matrices $A, B \succeq 0$ over $\mathbb{R}$ or $\mathbb{C}$ (`[RCLike 𝕜]`), the superadditivity inequality $\det(A + B) \ge \det(A) + \det(B)$ holds (which is the only direction used in the proof of Theorem 1.1 at `main.tex:423-429`). However, the equality characterization "with equality if and only if $A + B$ is singular or $A = 0$ or $B = 0$" requires matrix order $n \ge 2$ (`[Nontrivial n]`): for $1 \times 1$ matrices ($n = 1$), $\det(A + B) = a_{11} + b_{11} = \det(A) + \det(B)$ holds identically for every $A, B$, so taking $A = (1) \succ 0$ and $B = (1) \succ 0$ gives $\det(A + B) = 2 = \det(A) + \det(B)$ even though $A + B = (2)$ is nonsingular and $A \ne 0$, $B \ne 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2409_03541.exists_posDef_fin_one_det_add_eq_add_det` (`Papers/arxiv_2409_03541/BlockMatrix.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2409_03541.det_add_ge_add_det_of_posSemidef` (valid for all nonempty finite index types `[Nonempty n]` and `[RCLike 𝕜]`, `Papers/arxiv_2409_03541/BlockMatrix.lean`)
  - `Papers.arxiv_2409_03541.det_add_eq_add_det_iff_of_posSemidef` (valid for all `[Nontrivial n]` and `[RCLike 𝕜]`, `Papers/arxiv_2409_03541/BlockMatrix.lean`)

## Source & Attribution

- **Title**: *Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise*
- **Author(s)**: George Crowley, Inaki Esnaola
- **Copyright**: Copyright © 2024 George Crowley, Inaki Esnaola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03541 (`arXiv:2409.03541v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, lemma, and theorem in `arXiv:2409.03541v1` (Sections 1–3) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external `megatheorem` axioms or conditional conjecture hypotheses:

1. **Section 1 — Linear Observation Model and Probabilistic AWGN Channel (`Papers.arxiv_2409_03541.ObservationMatrices` and `Papers.arxiv_2409_03541.GaussianChannel`)**:
   - Standard basis vectors $e_i \in \{0, 1\}^V$ (`stdBasisVec`), row-selection linear observation matrices (`tupleObsMatrix`), the $k$-sensor observation matrix sets $\mathcal{H}_k(\mathcal{A})$ (`linearObsMatricesOn`, Equation (3)) and $\mathcal{H}_k$ (`linearObsMatrices`, Equation (2)), canonical subset observation matrices $H_{\mathcal{S}}$ (`subsetObsMatrix`, `finSubsetObsMatrix`), and the additive white Gaussian noise (AWGN) linear measurement map $Y^k = H X^n + Z^k$ (`awgnLinearObs`, Equations (1)–(4)). Note that `linearObsMatricesOn` literally mirrors Equation (3) (`main.tex:60-62`) without requiring row-index injectivity (so repeated rows are permitted in $\mathcal{H}_k(\mathcal{A})$), whereas Theorem 1.1 (`sensorMutualInfo`) and the greedy sensor-placement guarantee (`exists_greedy_linearObsMatrix_approx`) apply to distinct-sensor subsets (`finSubsetObsMatrix T` for `T.card ≤ k`).
   - The Gaussian mutual information objective $f(H) = \frac{1}{2} \log\left(\sigma^{-2k} \det(H \Sigma H^\top + \sigma^2 I_k)\right)$ (`matrixMutualInfo`, Equation (6)), the subset objective $z(\mathcal{S}) = f(H_{\mathcal{S}})$ (`sensorMutualInfo`, Equation (8)), ordering invariance across arbitrary bijections (`sensorMutualInfo_eq_matrixMutualInfo_of_equiv`), and the multivariate Gaussian differential-entropy derivation (`multivariateDiffEntropy_obs_sub_noise_eq_matrixMutualInfo`).
   - Probabilistic AWGN Gaussian channel identities: equivalence between $\mathcal{N}(0, \sigma^2 I_m)$ and i.i.d. scalar Gaussian coordinates (`multivariateGaussian_smul_one_eq_map_pi`), the Gaussian law of $Y = H X + Z$ (`hasLaw_awgnLinearObs_multivariateGaussian`), exact random-variable `InformationTheory.mutualInfoRV` identities (`mutualInfoRV_linear_add_multivariateGaussian`, `mutualInfoRV_awgnLinearObs_eq_ofReal_matrixMutualInfo`, `toReal_mutualInfoRV_awgnLinearObs_eq_matrixMutualInfo`, `mutualInfoRV_awgnLinearObs_fin_zero`, `toReal_mutualInfoRV_subsetObs_eq_sensorMutualInfo`), the joint Gaussian law of $(H_\Gamma X^n, H_{\mathcal{S}} X^n + Z^s)$ (`hasLaw_jointSignalObs_multivariateGaussian`, Equation (53)), and probabilistic network non-vacuity (`exists_awgnGaussianNetwork`).
2. **Section 1 & Section 3 — Theorem 1.1 and Greedy Sensor Placement (`Papers.arxiv_2409_03541.GaussianMutualInfo`)**:
   - **Theorem 1.1**: for any positive-definite state covariance matrix $\Sigma \succ 0$ and noise standard deviation $\sigma > 0$:
     1. $f(H) = 0$ for $H \in \mathcal{H}_0$ (`matrixMutualInfo_fin_zero`, `mutualInfoRV_awgnLinearObs_fin_zero`) and $z(\emptyset) = 0$ (`sensorMutualInfo_empty`);
     2. $z(\mathcal{S})$ is submodular (`isSubmodular_sensorMutualInfo`);
     3. $z(\mathcal{S})$ is non-decreasing (`monotone_sensorMutualInfo`, and strictly increasing in `strictMono_sensorMutualInfo`);
     combined in `theorem_one_sensorMutualInfo`, `isPolymatroidFn_sensorMutualInfo`, and the random-variable mutual information theorem `theorem_one_mutualInfoRV`.
   - **Greedy sensor placement guarantee (Equation (5), `main.tex:93`)**: the $k$-step greedy sensor subset (`greedySensorSet`) has exact cardinality $\min(k, |\mathcal{V}|)$ (`card_greedySensorSet_eq_min`, `card_greedySensorSet_eq`), yields a feasible matrix in $\mathcal{H}_k$ for $k \le |\mathcal{V}|$ (`exists_greedy_linearObsMatrix_approx`), achieves at least $1 - \left(\frac{k-1}{k}\right)^k$ and at least $\frac{e-1}{e}$ times optimal mutual information (`greedy_sensorMutualInfo_approx`, `greedy_mutualInfoRV_approx`), and has approximation factor converging to $\frac{e-1}{e}$ as $k \to \infty$ (`tendsto_greedyApproxRatio`).
   - Step-by-step formalization of the Section 3 proofs of Conditions (1), (2), and (3), plus a concrete non-diagonal positive-definite $3 \times 3$ Gaussian network benchmark (`exampleCovFin3`, `posDef_exampleCovFin3`, `sensorMutualInfo_exampleCovFin3_strict_chain`, `incrementalValue_exampleCovFin3_strict_submodular`).
3. **Section 2 — Submodularity (`Papers.arxiv_2409_03541.Submodularity`)**:
   - Submodular set functions (`isSubmodular_setFn_iff`) and incremental values $\rho_j(\mathcal{S}) = z(\mathcal{S} \cup \{j\}) - z(\mathcal{S})$ (`incrementalValue`, Definition 2).
   - Equivalence between submodularity and diminishing incremental returns $\rho_j(\mathcal{S}) \ge \rho_j(\mathcal{T})$ for $\mathcal{S} \subseteq \mathcal{T}$ and $j \notin \mathcal{T}$ (`isSubmodular_iff_incrementalValue_antitone`, `isSubmodular_iff_insert_sub_ge`, Proposition 0.1).
   - Equivalence between non-decreasing submodular set functions and non-negative diminishing incremental returns $\rho_j(\mathcal{S}) \ge \rho_j(\mathcal{T}) \ge 0$ (`isSubmodular_and_monotone_iff_incrementalValue_antitone_nonneg`, `isSubmodular_and_monotone_iff_insert_sub_ge_nonneg`, Proposition 0.2).
4. **Section 3 — Block Matrix Lemmas (`Papers.arxiv_2409_03541.BlockMatrix`)**:
   - **Lemma 3.1**: Schur-complement determinant factorizations (`det_fromBlocks_of_isUnit₁₁`, `det_fromBlocks_of_isUnit₂₂`, `det_fromBlocks_schur₁₁_eq_schur₂₂`).
   - **Lemma 3.2**: outer-product block matrix inversion for symmetric block matrices (`inv_fromBlocks_symm_eq_add_outer`, `posDef_inv_fromBlocks_symm_eq_add_outer`, `transpose_fromRows_neg_inv_mul`).
   - **Lemma 3.3**: positive semidefiniteness of $C M C^\top$ (`posSemidef_mul_mul_transpose_of_posDef`, `posSemidef_mul_mul_transpose_of_posSemidef`, `rank_le_card_rows`).
   - **Lemma 3.4**: Schur-complement characterizations of positive definiteness for symmetric block matrices (`posDef_fromBlocks_iff_schur₁₁`, `posDef_fromBlocks_iff_schur₂₂`).
   - **Lemma 3.5**: determinant superadditivity $\det(A + B) \ge \det(A) + \det(B)$ (`det_add_ge_add_det_of_posSemidef`) and equality characterization for $n \ge 2$ (`det_add_eq_add_det_iff_of_posSemidef`) for Hermitian positive-semidefinite matrices over `[RCLike 𝕜]` (covering both $\mathbb{R}$ and $\mathbb{C}$).
   - **Lemma 3.6**: block matrix inversion around the bottom-right pivot (`schurComplement₂₂`, `inv_fromBlocks_of_isUnit₂₂`).

## Section-to-Module Mapping

| Source Section / Item (`arXiv:2409.03541v1`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 1, Definition 1 & Equations (1)–(4) | `Papers/arxiv_2409_03541/ObservationMatrices.lean` | `stdBasisVec`, `tupleObsMatrix`, `linearObsMatricesOn`, `linearObsMatrices`, `subsetObsMatrix`, `finSubsetObsMatrix`, `awgnLinearObs` |
| Section 1, Equation (6) & Section 3, Equation (8) | `Papers/arxiv_2409_03541/ObservationMatrices.lean` | `obsCov`, `subsetObsCov`, `matrixMutualInfo`, `sensorMutualInfo`, `sensorMutualInfo_eq_matrixMutualInfo_of_equiv`, `multivariateDiffEntropy_obs_sub_noise_eq_matrixMutualInfo`, `matrixMutualInfo_fin_zero`, `sensorMutualInfo_empty` |
| Section 1, Equations (1), (4), (6) & Section 3, Equation (53) | `Papers/arxiv_2409_03541/GaussianChannel.lean` | `multivariateGaussian_smul_one_eq_map_pi`, `hasLaw_awgnLinearObs_multivariateGaussian`, `mutualInfoRV_linear_add_multivariateGaussian`, `mutualInfoRV_awgnLinearObs_eq_ofReal_matrixMutualInfo`, `toReal_mutualInfoRV_awgnLinearObs_eq_matrixMutualInfo`, `mutualInfoRV_awgnLinearObs_fin_zero`, `toReal_mutualInfoRV_subsetObs_eq_sensorMutualInfo`, `hasLaw_jointSignalObs_multivariateGaussian`, `exists_awgnGaussianNetwork` |
| Section 1, Theorem 1.1 & Equation (5) | `Papers/arxiv_2409_03541/GaussianMutualInfo.lean` | `isSubmodular_sensorMutualInfo`, `monotone_sensorMutualInfo`, `strictMono_sensorMutualInfo`, `theorem_one_sensorMutualInfo`, `isPolymatroidFn_sensorMutualInfo`, `theorem_one_mutualInfoRV`, `greedySensorSet`, `card_greedySensorSet_eq_min`, `greedy_sensorMutualInfo_approx`, `exists_greedy_linearObsMatrix_approx`, `greedy_mutualInfoRV_approx`, `tendsto_greedyApproxRatio` |
| Section 2, Definition 2, Proposition 0.1, Proposition 0.2 | `Papers/arxiv_2409_03541/Submodularity.lean` | `isSubmodular_setFn_iff`, `incrementalValue`, `isSubmodular_iff_incrementalValue_antitone`, `isSubmodular_iff_insert_sub_ge`, `isSubmodular_and_monotone_iff_incrementalValue_antitone_nonneg`, `isSubmodular_and_monotone_iff_insert_sub_ge_nonneg` |
| Section 3, Lemmas 3.1–3.6 | `Papers/arxiv_2409_03541/BlockMatrix.lean` | `det_fromBlocks_of_isUnit₁₁`, `det_fromBlocks_of_isUnit₂₂`, `inv_fromBlocks_symm_eq_add_outer`, `posDef_inv_fromBlocks_symm_eq_add_outer`, `posSemidef_mul_mul_transpose_of_posDef`, `posDef_fromBlocks_iff_schur₁₁`, `posDef_fromBlocks_iff_schur₂₂`, `det_add_ge_add_det_of_posSemidef`, `det_add_eq_add_det_iff_of_posSemidef`, `inv_fromBlocks_of_isUnit₂₂` |
| Section 3, Proof steps for Conditions (2) & (3) | `Papers/arxiv_2409_03541/GaussianMutualInfo.lean` | `det_subsetObsCov_insert_div_eq_schurScalar`, `posSemidef_inv_subsetObsCov_sub_pad`, `quadForm_inv_subsetObsCov_le_of_subset`, `det_subsetObsCov_insert_div_le_of_subset`, `incrementalValue_sensorMutualInfo_le_of_subset`, `posDef_jointSignalObsCov`, `posDef_condCovSchur`, `det_subsetObsCov_schur_ge_pow`, `div_pow_det_subsetObsCov_mono` |

## Notes on Formalization Notes

Four minor transcription discrepancies in auxiliary results quoted from Nemhauser–Wolsey–Fisher (1978) and Seber (2007) (Proposition 0.2, Lemma 3.2, Lemma 3.4(a), and Lemma 3.5(c)) are documented in `## Formalization Notes` along with formalized counterexamples to the literal printed wording and proofs of the intended statements. None of these affect the validity of Theorem 1.1.
