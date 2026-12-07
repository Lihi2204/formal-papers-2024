# New Bounds for the Optimal Density of Covering Single-Insertion Codes via the Turán Density

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Oleg Pikhurko, Oleg Verbitsky, and Maksim Zhukovskii**, *New bounds for the optimal density of covering single-insertion codes via the Turán density* (`arXiv:2409.06425v3`, source file `cover-arxiv-3.tex`; published in *IEEE Transactions on Information Theory*, DOI `10.1109/tit.2025.3557393`).

## Formalization Notes

All references below are to the compiled source `cover-arxiv-3.tex` of Oleg Pikhurko, Oleg Verbitsky, and Maksim Zhukovskii, *New bounds for the optimal density of covering single-insertion codes via the Turán density* (`arXiv:2409.06425v3`).

### 1. Domain of the Strict Lower Bound in Theorem 3 (Section 1, lines 208–214 of `arXiv:2409.06425v3`)

- **Source statement**: Theorem 3 states that
  $$\frac{1}{r} < s(r+1, r) \le \frac{4.911}{r+1}$$
  "where the former inequality is true for all $r$ and the latter inequality is true for all sufficiently large $r$."
- **Note**: For $r = 1$ and $r = 2$, equality holds rather than strict inequality: $S(n, 2, 1) = n$ gives $s(2, 1) = 1 = 1/1$, and Section 5 (lines 604–623) proves $s(3, 2) = t(3, 2) = 1/2$. The strict inequality $1/r < s(r+1, r)$ holds for all integers $r \ge 3$.
- **Lean counterexample & amended theorem**:
  - Counterexamples at $r = 1, 2$: `Papers.arxiv_2409_06425.not_inv_lt_coveringDensity_one_two` (`TuranEquality.lean`) and `Papers.arxiv_2409_06425.exists_not_inv_lt_coveringDensity_one_two` (`Stability.lean`), combining `coveringDensity_one` ($s(2, 1) = 1$) and `coveringDensity_three_two` ($s(3, 2) = 1/2$).
  - Amended statement for $r \ge 3$: `Papers.arxiv_2409_06425.inv_lt_coveringDensity_succ` (`1 / r < coveringDensity (r + 1) r` for `3 ≤ r`) and `Papers.arxiv_2409_06425.exists_pos_inv_add_le_minCoveringCard_div_pow` in `TuranEquality.lean`.

### 2. Non-Consecutive Star Intersections and Symmetrization Factor in Section 6 (Theorem 14 and Eq. (13), lines 706–723 and 841–847 of `arXiv:2409.06425v3`)

- **Source statement**: In the proof of Theorem 14 (lines 706–723), the star-tree refinement of the inverse Bonferroni inequality centered at $j \in \{1, \dots, r+1\}$ is combined with lower bounds $\lambda(C_j \cap C_i) \ge \lambda(C)^2$ for all $i \ne j$ to deduce $\lambda(R_j) \le (1 - \lambda(C))(r\lambda(C) - 1)$ (Eq. (13)). In addition, line 842 bounds $\lambda(\overline{R}) \le r!\,\lambda(R)$ for $R \subseteq X^{r+1}$.
- **Note**:
  1. As the authors note in the Appendix (lines 1043–1045), the Fubini–Cauchy–Schwarz bound $\lambda(C_i \cap C_{i+1}) \ge \lambda(C)^2$ holds for consecutive coordinate deletions (`delLift_consecutive_inter_measureReal_ge_sq`), but need not hold for non-consecutive pairs $(j, i)$ with $|j - i| \ge 2$. Consequently, $\lambda(R_j) \le (1 - \lambda(C))(r\lambda(C) - 1)$ can fail on concrete finite covering codes.
  2. Since $R \subseteq X^{r+1}$ lives in $(r+1)$-dimensional product space, its symmetric closure $\overline{R}$ is a union over $(r+1)!$ coordinate permutations rather than $r!$, giving $\lambda(\overline{R}) \le (r+1)!\,\lambda(R)$ and the factor $2 r!\sqrt{(r+1)\lambda(R)}$ in the symmetrization estimate.
  3. As established in the Appendix via random linear orderings (Theorem 18), $s(k, r) = t(k, r)$ holds unconditionally for all $0 < r < k$, so the conclusions of Theorem 14 and Corollaries 15, 16, and 17 remain valid for all $r \ge 3$.
- **Lean counterexamples & amended theorems**:
  - Non-consecutive star intersection and $\lambda(R_0)$ counterexample (`r = 2`, uniform probability space `Fin 3`, 7-element covering code $C \subseteq (\mathrm{Fin}\,3)^2$): `Papers.arxiv_2409_06425.exists_delLift_nonconsecutive_inter_lt_sq_and_sunflowerResidualDiff_gt` (`Stability.lean`), verifying $\lambda(C_0 \cap C_2) = 15/27 < 49/81 = \lambda(C)^2$ and $\lambda(R_0) = 4/27 > 10/81 = (1 - \lambda(C))(2\lambda(C) - 1)$.
  - Symmetrization factor counterexample (`r = 2`, uniform probability space `Fin 3`, 6-element covering code $C \subseteq (\mathrm{Fin}\,3)^2$): `Papers.arxiv_2409_06425.exists_measureReal_symmClosure_sunflowerResidual_gt_factorial_mul` (`Stability.lean`), verifying $2!\,\lambda(R) = 10/27 < 12/27 = \lambda(\overline{R})$.
  - Repaired symmetrization bound and unconditional Theorem 18 / Theorem 14 consequences: `Papers.arxiv_2409_06425.symmAnalyticCoveringDensity_le_add_sqrt_measureReal_sunflowerResidual` (`Stability.lean`), `Papers.arxiv_2409_06425.coveringDensity_eq_turanSystemDensity`, and `Papers.arxiv_2409_06425.turanSystemDensity_le_coveringDensity_add_sqrt` (`TuranEquality.lean`).

## Source & Attribution

- **Title**: *New Bounds for the Optimal Density of Covering Single-Insertion Codes via the Turán Density*
- **Author(s)**: Oleg Pikhurko, Oleg Verbitsky, and Maksim Zhukovskii
- **Copyright**: Copyright © 2025 Oleg Pikhurko, Oleg Verbitsky, and Maksim Zhukovskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06425 (`arXiv:2409.06425v3`); DOI: https://doi.org/10.1109/tit.2025.3557393; *IEEE Transactions on Information Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: Formalizes all compiled definitions, examples, equations, intermediate lemmas, claims, theorems, corollaries, and Appendix results proved in `cover-arxiv-3.tex` (`arXiv:2409.06425v3`, Sections 1–6 and the Appendix). Cited Section 5 overview remarks quoting Razborov's lower bound $0.438334 \le t(4, 3)$ and the Chung–Lu / Lu–Zhao expressions are secondary background references, while Pikhurko's $t(r+1, r) \le 4.911/(r+1)$ and $6.239/(r+1)$ bounds, $t(4,3) \ge 0.356$, and $t(r+1, r) > 1/r$ for all $r \ge 3$ are also proved from first principles.
- **Formalization notes**: Two minor statement discrepancies in the source text—the range $r \ge 3$ required for the strict inequality $1/r < s(r+1, r)$ in Theorem 3, and the consecutive-index restriction in Section 6 (Eq. (13)) together with the $(r+1)!$ symmetrization factor on $X^{r+1}$—are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

### Paper Modules (`Papers/arxiv_2409_06425/`)

- [`Papers/arxiv_2409_06425.lean`](Papers/arxiv_2409_06425/): Top-level export importing all paper modules.
- [`Defs.lean`](Papers/arxiv_2409_06425/Defs.lean): Subsequence covering (`Covers`, `SetCovers`, `IsCoveringCode`), coordinate symmetry and symmetric closure (`IsSymmetric`, `symmClosure`), deletion lifts (`delLift`), pullback lemmas (Lemmas 4 and 10), discrete optimal code size $S(n, k, r)$ (`minCoveringCard`) and asymptotic density $s(k, r)$ (`coveringDensity`, Lemma 5), analytic probability-space densities $s(X, k, r)$ (`analyticCoveringDensity`) and $s^\star(X, k, r)$ (`symmAnalyticCoveringDensity`), single-insertion ball size $(r+1)(n-1)+1$, volume lower bound $1/(r+1) \le s(r+1, r)$, 1-packings (`IsOnePacking`, `maxPackingCard`, Eq. (8)), exact $r = 1$ values ($S(n, k, 1) = n$, $s(k, 1) = 1$), and Grozea's optimal code $S(3, 4, 3) = 12$ with uniqueness up to symbol permutation.
- [`AnalyticLimit.lean`](Papers/arxiv_2409_06425/AnalyticLimit.lean): Uniform discrete probability measure on `Fin n` (`uniformFinMeasure`), identity $s([n], k, r) = S(n, k, r)/n^r$, coordinate-projection measure preservation (`measurePreserving_comp_inj`), and Theorem 6 ($s(k, r) = s([0, 1], k, r)$).
- [`LowerBound.lean`](Papers/arxiv_2409_06425/LowerBound.lean): Hunter–Worsley tree inverse Bonferroni specialization (Lemma 8), consecutive deletion-lift Fubini–Cauchy–Schwarz lower bound $\mu^{r+1}(C_i \cap C_{i+1}) \ge \mu^r(C)^2$, Theorem 7 / Lemma 9 ($s(r+1, r) \ge 1/r$), and the $1/(r(r+1))$ asymptotic packing–covering density separation.
- [`TuranBridge.lean`](Papers/arxiv_2409_06425/TuranBridge.lean): Conversion from Turán $(n, k, r)$-systems to symmetric covering codes (`turanCodeOfHypergraph`, Eq. (9)), Theorem 11 ($t(k, r) = s^\star([0, 1], k, r)$), Corollary 12 ($s(k, r) \le t(k, r)$), Corollary 13 ($s(r+1, r) \le 4.911/(r+1)$ and $6.239/(r+1)$), the $r = 2$ symmetric partition code `[0, 1/2]^2 ∪ (1/2, 1]^2`, and $s(4, 3) \le 4/9$.
- [`TuranEquality.lean`](Papers/arxiv_2409_06425/TuranEquality.lean): Order-based Turán hypergraph extraction (`orderTuranHypergraph`, Claim D), averaging over uniform random linear orders (Eq. (17)), Theorem 18 ($s(k, r) = t(k, r)$), equality $s([0, 1], k, r) = s^\star([0, 1], k, r)$, exact $s(3, 2) = 1 / 2$, Section 6 comparison inequalities (Theorem 14, Corollary 15), strengthened odd-$r$ and $r = 3$ lower bounds (Corollaries 16 and 17, $s(4, 3) \ge 0.356$), and Theorem 3 ($1/r < s(r+1, r) \le 4.911/(r+1)$ for all $r \ge 3$ and finite-alphabet additive margin).
- [`Stability.lean`](Papers/arxiv_2409_06425/Stability.lean): Sunflower kernel, petals, and residual decomposition ($K, P_i, R, R_i$), star-tree inverse Bonferroni refinement, symmetry of $K \setminus \overline{R}$ (Claim A), splinters and extension-deletion sets (Eq. (14), Claim B, Claim C), near-symmetry stability bound, and compiling counterexamples for the $r = 1, 2$ boundary cases and non-consecutive star intersections.

### Supporting Library Modules (`PaperLib/`)

- `PaperLib/MeasureTheory/Measure/HunterWorsley.lean`: General Hunter–Worsley tree and forest inverse Bonferroni inequality, star-tree refinement with off-center multi-coverage residual, and consecutive-pair path-graph specialization.
- `PaperLib/Combinatorics/Hypergraph/CoveringSystem.lean`, `CoveringSystemGraph.lean`, and `CoveringSystemBounds.lean` (reused from `PaperLib/`): Turán $(n, k, r)$-systems over `TauCeti.UniformHypergraph`, limit existence of $t(k, r)$, Mantel's theorem $t(3, 2) = 1/2$, de Caen's lower bound, and Turán's 3-graph bound $t(4, 3) \le 4/9$.
- `PaperLib/Combinatorics/Hypergraph/TuranSystem/LowerBound.lean`: Double counting, de Caen's specialization $t(r+1, r) \ge 1/r$, and odd-$r$ parity improvements ($t(r+1, r) \ge 1/r + 1/r^2 - 4/r^3$, $t(4, 3) \ge 0.356$).
- `PaperLib/Combinatorics/Hypergraph/TuranSystem/StrictLower.lean`: Strict lower bound $t(r+1, r) > 1/r$ for all $r \ge 3$ via Steiner-system rigidity and hypergraph Ramsey dichotomy.
- `PaperLib/Combinatorics/Hypergraph/TuranSystem/UpperBound.lean`: Pikhurko's recursive probabilistic construction and asymptotic upper bounds $t(r+1, r) \le 4.911/(r+1)$ and $6.239/(r+1)$.
