# Formalization of `arxiv-2401.15450`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> A. Aldroubi, R. Diaz Martin, L. Gong, J. Mashreghi, and I. Medri,
> *"Characterization of frames for source recovery from dynamical samples"*,
> `arXiv:2401.15450v1` (`main.tex`).

## Formalization Notes

Mathematical clarifications, scope refinements, and counterexamples relative to `main.tex` established during formalization.

---

### Note 1: Finite-dimensional failure of the Bessel-limit characterization of $\mathcal{B}^s(\ell^2, \ell^\infty)$

1. **Source location**: `main.tex`, Section 4, lines 455–493 (prose definition preceding Lemma 4.4 and Lemma 4.4 itself).
2. **Mathematical issue & counterexample**:
   Lines 455–459 define $D = [d_{ij}] \in \mathcal{B}^s(\ell^2, \ell^\infty)$ via existence of $\lim_{i \to \infty} \sum_{j=1}^\infty d_{ij} g_j$ in $\mathcal{H}$ for every Bessel sequence $\{g_j\}_{j \ge 1}$ in a separable Hilbert space $\mathcal{H}$, asserting that by unitary equivalence of separable Hilbert spaces this condition does not depend on $\mathcal{H}$ (without excluding $\dim \mathcal{H} < \infty$), and Lemma 4.4 asserts equivalence with $\ell^2$-row convergence $\lim_{i \to \infty} \|r_i - t\|_{\ell^2} = 0$ by picking an infinite orthonormal basis $\{g_j\}_{j \ge 1}$ of $\mathcal{H}$ at line 475.
   When $\mathcal{H}$ is **finite-dimensional** ($\dim_{\mathbb{C}} \mathcal{H} < \infty$, which is a separable Hilbert space), every Bessel sequence $\{g_j\}_{j \ge 1} \subset \mathcal{H}$ satisfies $\sum_{j=1}^\infty \|g_j\|_{\mathcal{H}}^2 < \infty$, hence $\|g_i\|_{\mathcal{H}} \to 0$. Consequently, for the canonical inclusion $D = I_{\ell^2 \hookrightarrow \ell^\infty}$ ($d_{ij} = \delta_{ij}$), $\sum_{j=1}^\infty d_{ij} g_j = g_i \to 0$ in $\mathcal{H}$ for *every* Bessel sequence $\{g_j\}$ in $\mathcal{H}$, yet the rows $r_i = e_i$ satisfy $\|e_i - e_{i'}\|_{\ell^2} = \sqrt{2}$ for $i \ne i'$ and fail to converge in $\ell^2$.
3. **Lean 4 counterexample and formalization**:
   In `Papers/arxiv_2401_15450/StrongRowSpace.lean`:
   - `Papers.arxiv_2401_15450.not_mem_strongRowSubspace_l2ToLinftyInclusionCLM`: proves `l2ToLinftyInclusionCLM ∉ strongRowSubspace`.
   - `Papers.arxiv_2401_15450.tendsto_rowSynthesis_l2ToLinftyInclusionCLM_zero`: proves that under `[FiniteDimensional ℂ H]`, for every Bessel sequence `g : ℕ → H`, the row syntheses of `l2ToLinftyInclusionCLM` converge to `0` in `H`.
4. **Sharp amended theorem**:
   In `Papers/arxiv_2401_15450/StrongRowSpace.lean`:
   - `Papers.arxiv_2401_15450.mem_strongRowSubspace_iff_forall_bessel_tendsto`: proves Lemma 4.4 under `¬ FiniteDimensional ℂ H` (without requiring `[SeparableSpace H]`).
   - `Papers.arxiv_2401_15450.forall_mem_strongRowSubspace_iff_iff_not_finiteDimensional`: proves the exact sharpness characterization that the equivalence holds for all $D \in \mathcal{B}(\ell^2, \ell^\infty)$ **if and only if** `¬ FiniteDimensional ℂ H`.

---

### Note 2: Accumulating diagonal eigenvalues $0 < \lambda_i < 1$ violate $1 \notin \sigma(A)$ and invertibility of $I - A^*$

1. **Source location**: `main.tex`, Section 6 (descriptive diagonal-operator example), lines 1059–1061 (used to witness sharpness of Theorem 3.3, lines 353–361).
2. **Mathematical issue & counterexample**:
   Lines 1059–1061 define $A = \mathrm{diag}(\lambda_1, \lambda_2, \dots)$ on $\ell^2(\mathbb{N}, \mathbb{C})$ assuming only $0 < \lambda_i < 1$ for $i \ge 1$ and $\lambda_i \ne \lambda_j$ for $i \ne j$, set $g = (I - A) w$, and immediately write $P_W (I - A^*)^{-1} g = w$ to conclude that $\{P_W (I - A^*)^{-1} g\}$ is a frame for $W$ witnessing failure of the converse of Theorem 3.3 (which assumes $1 \notin \sigma(A)$) and contrast with Theorem 3.5 (which assumes $\rho(A) < 1$).
   Because $\sigma(A) = \overline{\{\lambda_i : i \ge 1\}}$, the conditions $0 < \lambda_i < 1$ and $\lambda_i \ne \lambda_j$ ($i \ne j$) do **not** prevent $\sup_{i \ge 1} \lambda_i = 1$: for $\lambda_i = 1 - \frac{1}{i + 2}$, we have $0 < \lambda_i < 1$ and strict monotonicity (hence pairwise distinctness), yet $\lim_{i \to \infty} \lambda_i = 1$, so $1 \in \sigma(A)$, $\rho(A) = 1$, and neither $I - A$ nor $I - A^*$ is invertible as a bounded operator on $\ell^2(\mathbb{N}, \mathbb{C})$.
3. **Lean 4 counterexample and formalization**:
   In `Papers/arxiv_2401_15450/DiagonalSharpness.lean`:
   - `Papers.arxiv_2401_15450.accumulatingEigenSeq_mem_Ioo` and `Papers.arxiv_2401_15450.injective_accumulatingEigenSeq`: verify $\lambda_i = 1 - (i + 2)^{-1} \in (0, 1)$ is injective.
   - `Papers.arxiv_2401_15450.one_mem_spectrum_realDiagCLM_accumulating`, `Papers.arxiv_2401_15450.not_isUnit_one_sub_adjoint_realDiagCLM_accumulating`, and `Papers.arxiv_2401_15450.exists_unitInterval_injective_one_mem_spectrum`: prove $(1 : \mathbb{C}) \in \sigma(A)$ and `¬ IsUnit (1 - A.adjoint)`.
4. **Sharp amended theorem**:
   In `Papers/arxiv_2401_15450/DiagonalSharpness.lean`:
   - The Vandermonde zero-measurement theorem and impossibility of finite-time recovery (`Papers.arxiv_2401_15450.existsUnique_coeff_zero_measurements`, `Papers.arxiv_2401_15450.not_isStablyRecoverableFinite_diagonal`) are proved at full generality for **all** injective sequences $\lambda_i \in (0, 1)$ without extra bounds.
   - Under the sharp uniform bound $\lambda_i \le r < 1$, `Papers.arxiv_2401_15450.spectralRadius_realDiagCLM_lt_one`, `Papers.arxiv_2401_15450.one_notMem_spectrum_realDiagCLM`, and `Papers.arxiv_2401_15450.isHilbertFrame_projectedResolvent_diagSampleVec` prove $\rho(A) < 1$, $1 \notin \sigma(A)$, and the tight-frame property of $\{P_W (I - A^*)^{-1} g_j\}$ on $W = \mathbb{C} w$, instantiated concretely at $\lambda_i = (i + 2)^{-1} \le \frac{1}{2}$ in `Papers.arxiv_2401_15450.exists_counterexample_converse_thm2`.

---

### Note 3: Divergence off $\mathrm{ran}(\mathcal{D})$ of the scaled difference series in Section 7.1

1. **Source location**: `main.tex`, Section 7.1, lines 1167–1171.
2. **Mathematical issue & counterexample**:
   Lines 1167–1168 write "Consider $\mathcal{R} : \mathcal{B}(\ell^2, \mathbb{C}^2) \to \ell^2$ defined by $\mathcal{R}(D) = \sum_{j=1}^\infty j (d_{1j} - d_{0j}) e_j$, $D = [d_{nj}]_{n \in [2], j \ge 1} \in \mathcal{B}(\ell^2, \mathbb{C}^2)$." For a general operator $D \in \mathcal{B}(\ell^2, \mathbb{C}^2)$ outside the measurement range — specifically $d_{0j} = 0$ and $d_{1j} = j^{-1}$ (which lies in $\ell^2$ since $\sum_{j=1}^\infty j^{-2} < \infty$) — the scaled difference sequence is $j(d_{1j} - d_{0j}) = 1 \notin \ell^2(\mathbb{N}, \mathbb{C})$, so the series diverges in $\ell^2$.
3. **Lean 4 counterexample and formalization**:
   In `Papers/arxiv_2401_15450/FiniteTimeRecovery.lean`:
   - `Papers.arxiv_2401_15450.exists_not_memℓp_scaled_diff`: exhibits an explicit $D \in \mathcal{B}(\ell^2, \mathbb{C}^2)$ whose scaled difference sequence $(j + 1)(d_{1,j} - d_{0,j})$ fails `Memℓp _ 2`.
4. **Sharp amended theorem**:
   In `Papers/arxiv_2401_15450/FiniteTimeRecovery.lean`:
   - `Papers.arxiv_2401_15450.hasSum_unstableRecon_harmonicBasisSeq`: proves unconditional $\ell^2$-convergence of $\sum_{j=0}^\infty (j + 1)(d_{1,j} - d_{0,j}) e_j = w$ on the entire measurement range $D = \mathcal{D}_2(x_0, w)$.
   - `Papers.arxiv_2401_15450.exists_unbounded_linear_recovery_harmonicBasisSeq`: extends the algebraic left inverse from $\mathrm{ran}(\mathcal{D}_2)$ to a globally defined linear map $\mathcal{R} : \mathcal{B}(\ell^2, \mathbb{C}^2) \to_{\mathbb{C}} \ell^2$ that recovers every $w \in \ell^2$ (`∀ x₀ w, R (D(x₀, w)) = w`) and proves `¬ Continuous R` (unboundedness).

---

### Minor Remarks & Generalizations (Non-Blocking)

- **Zero Bessel bound in Theorem 3.1 (`main.tex` line 318)**: The paper writes $C_{\mathcal{G}} > 0$, excluding the identically zero Bessel sequence $g = 0$ ($C_{\mathcal{G}} = 0$). `Papers.arxiv_2401_15450.norm_strongRowReconCLM` proves $\|\mathcal{R}_{\mathcal{G}}\| = \sqrt{C_{\mathcal{G}}}$ unconditionally for all Bessel sequences, including $g = 0$.
- **Separability & linearity generalizations**: Theorems 3.1–3.5 and Lemma 4.4 are proved on arbitrary complete complex Hilbert spaces `[CompleteSpace H]` without assuming `[SeparableSpace H]`, and Theorem 3.4 (`isStablyRecoverableInfiniteGen_iff_isHilbertFrame`) holds without requiring the recursion maps $\mathcal{F}_n$ to be linear (alongside the linear specialization `isStablyRecoverableInfiniteLinear_iff_isHilbertFrame`).
- **Typographical matrix rows (`main.tex` lines 997, 1019, 1092, 1109, 1119)**: Line 997 writes $=$ for $\le C_{\widetilde{\mathcal{G}}} C_{\mathcal{G}} \|x_n - \mathcal{S}(w)\|^2$, line 1019 writes $=$ for $\le \|x_0 - (I - A)^{-1} w\| \|A^n\|$, and the displayed matrices at lines 1092/1109/1119 repeat the second row $\lambda_k g_k$ in place of $\lambda_k^2 g_k$; none affect the theorem statements.

## Source & Attribution

- **Title**: *Characterization of frames for source recovery from dynamical samples*
- **Author(s)**: Akram Aldroubi, Rocio Diaz Martin, Le Gong, Javad Mashreghi, Ivan Medri
- **Copyright**: Copyright © 2024 Akram Aldroubi, Rocio Diaz Martin, Le Gong, Javad Mashreghi, Ivan Medri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15450 (`arXiv:2401.15450v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2401_15450.lean` — Top-level umbrella re-exporting all four paper modules.
- `Papers/arxiv_2401_15450/StrongRowSpace.lean` — Operator-matrix representation of $\mathcal{B}(\ell^2, \ell^\infty)$, row-supremum norm identity (Lemma 4.1), closed Banach subspace $\mathcal{B}^s(\ell^2, \ell^\infty)$ (`strongRowSubspace`, Definition 2.3 & Corollary 4.5), optimal Bessel bounds, Bessel row-synthesis characterization and finite-dimensional counterexample (Lemma 4.4 & Note 1), and bounded reconstruction operator $\mathcal{R}_{\mathcal{G}}$ of norm $\sqrt{C_{\mathcal{G}}}$ (Theorem 3.1).
- `Papers/arxiv_2401_15450/FiniteTimeRecovery.lean` — Affine discrete-time orbits $x_{n+1} = A x_n + w$, finite-horizon measurement space $\mathcal{B}(\ell^2, \mathbb{C}^N)$ and data operator $\mathcal{D}_N$ (Lemma 5.1), closedness of $\mathrm{ran}(\mathcal{D}_N)$ for Hilbert frames (Proposition 5.2), explicit two-step dual-frame reconstruction, full-space frame characterization (Theorem 3.2), projected-resolvent frame necessity on closed subspaces $W \subseteq \mathcal{H}$ when $1 \notin \sigma(A)$ (Theorem 3.3), unstable unbounded linear recovery on $\ell^2$ (Section 7.1 & Note 3), time-dependent and continuous-time source recovery formulas (Section 7.2), and an infinite-dimensional witness.
- `Papers/arxiv_2401_15450/InfiniteTimeRecovery.lean` — History-dependent recursive dynamical systems $x_{n+1} = \mathcal{F}_n(x_0, \dots, x_n, w)$ (`genOrbit`), stationary-convergent quadruples $(\mathcal{H}, W, \mathcal{F}, \mathcal{S})$ and automatic stationarity linearity (Definition 2.4), $\mathcal{B}^s(\ell^2, \ell^\infty)$-membership of infinite-time measurement matrices (Lemma 6.1), $\{\mathcal{S}^* g_j\}$ frame characterization of infinite-time subspace recovery (Theorem 3.4), contractive affine characterization under $\rho(A) < 1$ via $\{P_W (I - A^*)^{-1} g_j\}$ (Theorem 3.5), and an infinite-dimensional proper-subspace non-vacuity witness.
- `Papers/arxiv_2401_15450/DiagonalSharpness.lean` — Infinite-dimensional diagonal operator example on $\ell^2(\mathbb{N}, \mathbb{C})$ built on `TauCeti.Analysis.Normed.Lp.Diagonal`, formalization-note counterexample for accumulating eigenvalues $0 < \lambda_i < 1$ with $1 \in \sigma(A)$ and sharp $\lambda_i \le r < 1$ repair (Note 2), scaled Vandermonde zero-measurement theorem on $W = \mathbb{C} w$, and concrete harmonic-eigenvalue witness refuting the converse of Theorem 3.3 while satisfying infinite-time recovery (Section 6).

## Source-to-Lean Correspondence Summary

| Source Item (`main.tex`) | Primary Lean Declarations (`Papers.arxiv_2401_15450`) |
|:--- |:--- |
| Affine system (1.1) and state expansions (Section 5 & Section 6) | `affineOrbit`, `affineOrbit_eq_pow_add_geom_sum`, `affineOrbit_inverse_one_sub`, `affineOrbit_sub_inverse_one_sub` |
| Definition 2.3 & Corollary 4.5 (strong row space) | `strongRowSubspace`, `isClosed_strongRowSubspace`, `instCompleteSpaceStrongRowSubspace`, `strongRowLimit` |
| Definition 2.4 & generalized recursion (Section 2.2) | `genOrbit`, `affineStep`, `nonautoLinearStep`, `isLinearMap_stationary_of_unique`, `IsStationaryConvergent` |
| Section 2.3(i)–(ii) (stable recovery) | `IsStablyRecoverableFinite`, `IsStablyRecoverableInfiniteGen`, `IsStablyRecoverableInfinite` |
| Theorem 3.1 (strong-row reconstruction) | `optimalBesselBound`, `strongRowReconCLM`, `tendsto_rowSynthesis_strongRowReconCLM`, `norm_strongRowReconCLM` |
| Theorem 3.2 (finite-time full-space recovery) | `twoStepReconCLM`, `twoStepReconCLM_finiteDataCLM`, `exists_isStablyRecoverableFinite_top_iff_isHilbertFrame` |
| Theorem 3.3 (finite-time subspace necessity) | `isHilbertFrame_projectedResolvent_of_isStablyRecoverableFinite` |
| Theorem 3.4 (generalized infinite-time recovery) | `subspaceInfiniteReconCLM`, `isStablyRecoverableInfiniteGen_iff_isHilbertFrame`, `isStablyRecoverableInfiniteLinear_iff_isHilbertFrame` |
| Theorem 3.5 (affine infinite-time recovery) | `infiniteDataCLM`, `isStablyRecoverableInfinite_iff_isHilbertFrame_projectedResolvent` |
| Lemma 4.1 (operator norm on $\ell^2 \to \ell^\infty$) | `l2LinftyMatrixEntry`, `l2LinftyRow`, `norm_l2_to_linfty_eq_iSup_row` |
| Lemma 4.4 (Bessel-synthesis characterization) + Note 1 | `mem_strongRowSubspace_iff_forall_bessel_tendsto`, `not_mem_strongRowSubspace_l2ToLinftyInclusionCLM`, `forall_mem_strongRowSubspace_iff_iff_not_finiteDimensional` |
| Lemma 5.1 & Proposition 5.2 (finite-time data operator) | `finiteDataCLM`, `existsUnique_finiteDataOp`, `sum_tsum_finiteDataCLM_sq_le`, `isClosed_range_finiteDataCLM` |
| Lemma 6.1 (infinite-time data in strong row space) | `existsUnique_genInfiniteDataOp`, `genInfiniteData` |
| Section 6 (diagonal sharpness example) + Note 2 | `realDiagCLM`, `one_mem_spectrum_realDiagCLM_accumulating`, `det_diagVandermondeMatrix_ne_zero`, `existsUnique_coeff_zero_measurements`, `not_isStablyRecoverableFinite_diagonal`, `isStablyRecoverableInfinite_harmonicEigenSeq`, `exists_counterexample_converse_thm2` |
| Section 7.1 (unstable recovery) + Note 3 | `harmonicBasisSeq`, `hasSum_unstableRecon_harmonicBasisSeq`, `exists_not_memℓp_scaled_diff`, `exists_unbounded_linear_recovery_harmonicBasisSeq` |
| Section 7.2.1 & 7.2.2 (time-dependent & continuous-time) | `timeDepOrbit`, `twoStepReconCLM_timeDepOrbit`, `continuousTime_source_recovery` |

See [Formalization Notes](#formalization-notes) for full mathematical details and Lean counterexamples.
