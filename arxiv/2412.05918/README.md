# Formalization of `arXiv:2412.05918v1` (Yuan–Yuan–Sun)

Lean 4 formalization of Zhijie Yuan, Ganzhao Yuan, and Lei Sun, *"Block Coordinate Descent
Methods for Structured Nonconvex Optimization with Nonseparable Constraints: Optimality Conditions
and Global Convergence"* (`arXiv:2412.05918v1`).

**Scope & Outcome**:
Under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), this formalization
establishes all well-posed definitions, problem instantiations, variational reformulations, and
sound theorems of `arXiv:2412.05918v1` (including Theorems 9.1, 9.2, and 9.3 on their intended
domains), and provides public, `0`-`sorry` formal disproofs (retaining all standing and local
hypotheses alongside standing-hypothesis non-vacuity witnesses) for every claim in Sections 5–6
and Appendices B–C that fails mathematically. Because several central convergence and optimality
claims in Sections 5–6 do not hold as stated (detailed below and in
[Formalization Notes](#formalization-notes)), the original paper's full theorem list cannot hold
unconditionally as written; instead, every sound result is proved and every false claim is
formally refuted.

---

## Source & Attribution

- **Title**: *Block Coordinate Descent Methods for Structured Nonconvex Optimization with Nonseparable Constraints: Optimality Conditions and Global Convergence*
- **Author(s)**: Zhijie Yuan, Ganzhao Yuan, Lei Sun
- **Copyright**: Copyright © 2024 Zhijie Yuan, Ganzhao Yuan, Lei Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05918 (`arXiv:2412.05918v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Map

All declarations reside strictly inside `namespace Papers.arxiv_2412_05918` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`,
`Matrix.toEuclideanCLM`, `Finset.powersetCard`, `TauCeti.subdifferential`,
`VariationalAnalysis.innerFrechetNormalCone`, `VariationalAnalysis.innerLimitingNormalCone`,
`VariationalAnalysis.clarkeSubdiff`, and `TauCeti.decSort`/`TauCeti.prefixSum`), with no
additional axioms (standard Lean axioms only):

- [`Papers/arxiv_2412_05918.lean`](Papers/arxiv_2412_05918/) — root export umbrella.
- [`Papers/arxiv_2412_05918/Defs.lean`](Papers/arxiv_2412_05918/Defs.lean) — Problem (1) (`IsStructuredProblem`),
  coordinate-wise `Q`-Lipschitz gradient (`HasBlockLipGrad`, `HasGlobalLipGrad`), working sets
  $\Pi_n^k$ (`workingSets`), block lifts/restrictions/matrices (`blockLiftVec`, `blockRestrVec`,
  `blockSubmatrix`, `blockProjMatrix`), surrogates $\mathcal{S}_B, \mathcal{M}_B, \mathcal{G}_B,
  \mathcal{N}_B$, `IsCriticalPoint`, `IsCWSPoint`, `IsLocallyRhoBounded`,
  `IsGloballyRhoEpsBounded`, top-$s$ norm `topSNorm`, and motivating models (SIT, NNSPCA, DCPB1,
  DCPB2).
- [`Papers/arxiv_2412_05918/Optimality.lean`](Papers/arxiv_2412_05918/Optimality.lean) — Section 5 / Appendix A: sound
  `isCWSPoint_of_isMinOn` (Theorem 5.6 (i)), standing-hypothesis witness
  `nonvacuity_isStructuredProblem`, and formal disproofs of Lemma 5.4 (Lemma A.1), Theorem 5.5,
  and Theorem 5.6 (ii).
- [`Papers/arxiv_2412_05918/Convergence.lean`](Papers/arxiv_2412_05918/Convergence.lean) — Section 6 / Appendix B part 1:
  sound `sufficient_decrease_bcdg`, `sufficient_decrease_bcdlk`, `theo_global_two`,
  `theo_global_three` (+ BCD-g / BCD-l-$k$ specializations for Theorem 6.1),
  `isGloballyRhoEpsBounded_of_lipschitzWith` (Lemma 6.3), and all seven parts of Lemma 6.5
  (`lemma_bound4_i`–`lemma_bound4_vii`).
- [`Papers/arxiv_2412_05918/RateBoundedTermDisproofs.lean`](Papers/arxiv_2412_05918/RateBoundedTermDisproofs.lean) —
  Section 6 / Appendix B part 2: formal disproofs of Lemma 6.4, Lemma B.1, Theorem 6.7 (i), and
  Theorem 6.8 (i).
- [`Papers/arxiv_2412_05918/RateLinearDisproofs.lean`](Papers/arxiv_2412_05918/RateLinearDisproofs.lean) — Section 6 /
  Appendix B part 3: verified Luo–Tseng setup `setup3_valid` + `luo_tseng_verified` +
  `literal_k1_residual_zero` (Lemma 6.6), and formal disproofs of Theorem 6.7 (ii)–(iii) and
  Theorem 6.8 (ii)–(iii).
- [`Papers/arxiv_2412_05918/GreedyAndExactIndex.lean`](Papers/arxiv_2412_05918/GreedyAndExactIndex.lean) — Sections 2, 8.2,
  9.1 / Appendix C: `IsStructuredProblem` instantiations for SIT/NNSPCA, unit-sphere normal cone
  rule (`innerLimitingNormalCone_sphere_subset`), sound `theo_greedy2` (Theorem 8.1) +
  `optimalityMeasureS2`, `card_supportIndices_le_iff_topSNorm_eq_l1`, and sound
  `theo_exact_index` (Theorem 9.1 (i)–(ii)).
- [`Papers/arxiv_2412_05918/BinaryGeometry.lean`](Papers/arxiv_2412_05918/BinaryGeometry.lean) — Sections 2.3, 9.2–9.3 /
  Appendix C: `IsStructuredProblem` instantiations for DCPB1/DCPB2, binary-cube reformulations
  (`mem_binaryCube_iff_box_norm_sq`, `mem_binaryCube_iff_box_norm`), binary feasibility and parity
  lemma (`IsBinaryFeasible`, `exists_ne_mem_Ioo_of_binaryFeasible`), sound Lemma C.2 (`lemma_xi`)
  and Lemma C.3 (`lemma_xu`), formal disproofs of Lemma C.1, sound Theorem 9.2
  (`theo_extreme_bin`, `theo_extreme_bin_literal`, `theo_extreme_bin_nonvacuity`, and boundary
  sharpness `theo_extreme_bin_boundary_sharpness`), and sound Theorem 9.3
  (`theo_exact_bin_of_gt_sqrt_n`, `theo_exact_bin_one`, `theo_exact_bin_two`, `theo_exact_bin`,
  `theo_exact_bin_nonvacuity`).

---

## Sound Results Formalized

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Source Claim (`arxiv.tex`) | Lean 4 Declaration(s) | Status |
|---|---|---|
| Sec. 1–4, Problem (1), Algorithms 1–3, SIT/NNSPCA/DCPB1/DCPB2 models | `Defs.lean`, `GreedyAndExactIndex.lean`, `BinaryGeometry.lean` | Proved |
| Sec. 2.1–2.3 variational equivalences (`L326`, `L333`, `L344`, `L351`) | `card_supportIndices_le_iff_topSNorm_eq_l1`, `mem_binaryCube_iff_box_norm_sq`, `mem_binaryCube_iff_box_norm` | Proved |
| Sec. 5, Theorem 5.6 (i) (`L579`, `L1629`) | `isCWSPoint_of_isMinOn` | Proved |
| Sec. 6, Theorem 6.1 (i)–(iii) (`L597-601`) | `sufficient_decrease_bcdg`, `sufficient_decrease_bcdlk`, `theo_global_two*`, `theo_global_three*` | Proved |
| Sec. 6, Lemma 6.3 (`L610-613`) | `isGloballyRhoEpsBounded_of_lipschitzWith` | Proved |
| Sec. 6, Lemma 6.5 (i)–(vii) (`L635-647`) | `lemma_bound4_i`–`lemma_bound4_vii` | Proved |
| Sec. 8.2, Theorem 8.1 & $S_2$ measure (`L955-975`) | `theo_greedy2*`, `optimalityMeasureS2*` | Proved |
| Sec. 9.1, Theorem 9.1 (i)–(ii) (`L1024-1035`) | `theo_exact_index_one`, `theo_exact_index_two`, `theo_exact_index`, `theo_exact_index_leastSquares` | Proved |
| Sec. 9.2, Theorem 9.2 (`L1050-1052`) | `theo_extreme_bin`, `theo_extreme_bin_literal`, `theo_extreme_bin_nonvacuity`, `theo_extreme_bin_boundary_sharpness` | Proved (strict off-diagonal `< 0`, binary-feasible domain) |
| Sec. 9.3, Theorem 9.3 (i)–(ii) (`L1063-1071`) | `theo_exact_bin_of_gt_sqrt_n`, `theo_exact_bin_one`, `theo_exact_bin_two`, `theo_exact_bin`, `theo_exact_bin_nonvacuity` | Proved (binary-feasible domain) |
| Appendix C, Lemma C.2, Lemma C.3 (`L2102-2113`) | `lemma_xi`, `lemma_xu` | Proved |

*Typographical & domain notes on sound results*:
1. In Lemma 6.5 (iv) (`arxiv.tex:641`), the main-text display contains an extra factor of $1/2$ in
   the subtracted $\theta$ term relative to Appendix B (`arxiv.tex:1758`); both
   `lemma_bound4_iv_sharp` (exact Appendix B bound for all $\theta \in \mathbb{R}$) and
   `lemma_bound4_iv_literal` (literal `L641` bound for $\theta \ge 0$) are formalized under
   `HasGlobalLipGrad f Q` (since block steps $\mathbf{x} + U_B \mathbf{d}_B$ need not remain in
   $\Omega$).
2. In Lemma 6.5 (v) (`arxiv.tex:643`), the main-text display omits the symbol $h$ before
   $(\mathbf{x})$, which appears in Appendix B (`arxiv.tex:1769`); both the `EReal` identity
   `lemma_bound4_v_ereal` and real-valued `lemma_bound4_v_real` are proved.
3. In Section 9.1 (Theorem 9.1), the proof is formalized directly via feasible coordinate
   perturbations without assuming positive definiteness of $\mathbf{Q}$ or dividing by
   $\alpha = \overline{Q}_{ii} + \overline{Q}_{jj} - 2\overline{Q}_{ij}$.
4. In Sections 9.2–9.3 (Theorems 9.2 and 9.3), both theorems are formalized on the intended
   binary-feasible domain from Section 2.3 (`arxiv.tex:344`), i.e. `IsBinaryFeasible n c`
   ($\{-1, +1\}^n \cap \{\mathbf{x}^\top \mathbf{1}_n = c\} \neq \emptyset$). For Theorem 9.2, the
   strict off-diagonal curvature condition
   $\overline{Q}_{ii} + \overline{Q}_{jj} - 2\overline{Q}_{ij} < 0$ ($i \neq j$, as used in
   Appendix C, `arxiv.tex:2096`) is necessary and sharp (see Note 9 below). For Theorem 9.3, both
   parts (i) and (ii) hold verbatim on every binary-feasible instance (indeed, exact binary
   recovery already holds under $\lambda > \phi \sqrt{n}$, `theo_exact_bin_of_gt_sqrt_n`).
5. Empirical experiment plots, experimental settings/tables in Section 10 and Appendix D, and
   unproved heuristic/conclusion remarks are outside the mathematical theorem scope.

---

## Refuted Key Results

Downstream results not formalized (depend on refuted claims): **None** — every false result
(Lemma 5.4 / Lemma A.1, Theorem 5.5, Theorem 5.6 (ii), Lemma 6.4, Lemma B.1, Theorem 6.7 (i)–(iii),
Theorem 6.8 (i)–(iii), and Lemma C.1) is independently false under all standing and local
hypotheses and is formally disproved in Lean 4 under standard Lean axioms; all sound upstream and
independent claims (including Theorems 9.1, 9.2, and 9.3) are proved. See
[Formalization Notes](#formalization-notes) for mathematical details and proof diagnostics.

1. **Lemma 5.4 / Lemma A.1 (`arxiv.tex:558-561`, `arxiv.tex:1568-1570`, `arXiv:2412.05918v1`)**:
   Refuted by `Papers.arxiv_2412_05918.not_lemma_rhobounded_pointwise`,
   `Papers.arxiv_2412_05918.not_lemma_rhobounded_sitFeasible`,
   `Papers.arxiv_2412_05918.not_lemma_rhobounded_global`, and
   `Papers.arxiv_2412_05918.not_lemma_rhobounded` (with witness
   `Papers.arxiv_2412_05918.nonvacuity_isStructuredProblem`). See [Formalization Notes](#formalization-notes).
2. **Theorem 5.5 (`arxiv.tex:567-570`, `arXiv:2412.05918v1`)**:
   Refuted by `Papers.arxiv_2412_05918.nonseparable_cws_witness`,
   `Papers.arxiv_2412_05918.not_theo_descent`, `Papers.arxiv_2412_05918.not_theo_descent_ereal`,
   and `Papers.arxiv_2412_05918.not_theo_descent_forall`. See [Formalization Notes](#formalization-notes).
3. **Theorem 5.6 (ii) (`arxiv.tex:577-580`, `arXiv:2412.05918v1`)**:
   Refuted by `Papers.arxiv_2412_05918.not_theo_optimality_two` and
   `Papers.arxiv_2412_05918.not_theo_optimality_two_forall`. See [Formalization Notes](#formalization-notes).
4. **Lemma 6.4 (`arxiv.tex:622-625`, `arXiv:2412.05918v1`)**:
   Refuted both pointwise and in expectation by
   `Papers.arxiv_2412_05918.not_lemma_iequality_pointwise`,
   `Papers.arxiv_2412_05918.not_lemma_iequality_pointwise_two`,
   `Papers.arxiv_2412_05918.not_lemma_iequality_pointwise_forall`,
   `Papers.arxiv_2412_05918.not_lemma_iequality_expectation_lower`, and
   `Papers.arxiv_2412_05918.not_lemma_iequality_expectation_lower_forall`. See [Formalization Notes](#formalization-notes).
5. **Lemma B.1 (`arxiv.tex:1792-1794`, `arXiv:2412.05918v1`)**:
   Refuted by `Papers.arxiv_2412_05918.not_lemma_boundedterm` and
   `Papers.arxiv_2412_05918.not_lemma_boundedterm_forall` (witnessed by
   `Papers.arxiv_2412_05918.setup4_valid`). See [Formalization Notes](#formalization-notes).
6. **Theorem 6.7 (i) (`arxiv.tex:666`, `arXiv:2412.05918v1`) & Theorem 6.8 (i) (`arxiv.tex:680`, `arXiv:2412.05918v1`)**:
   Refuted by `Papers.arxiv_2412_05918.not_theo_dec_x_f_one`,
   `Papers.arxiv_2412_05918.not_theo_dec_x_f_one_forall`,
   `Papers.arxiv_2412_05918.not_theo_dec_x_f2_one`, and
   `Papers.arxiv_2412_05918.not_theo_dec_x_f2_one_forall` (witnessed by
   `Papers.arxiv_2412_05918.setup4_valid`). See [Formalization Notes](#formalization-notes).
7. **Theorem 6.7 (ii)–(iii) (`arxiv.tex:669-672`, `arXiv:2412.05918v1`) & Theorem 6.8 (ii)–(iii) (`arxiv.tex:683-687`, `arXiv:2412.05918v1`)**:
   Refuted (with verified Luo–Tseng assumption `Papers.arxiv_2412_05918.luo_tseng_verified` and
   `Papers.arxiv_2412_05918.setup3_valid`; also note `Papers.arxiv_2412_05918.literal_k1_residual_zero`
   for Lemma 6.6 at `arxiv.tex:659`) by
   `Papers.arxiv_2412_05918.not_theo_dec_x_f_two`,
   `Papers.arxiv_2412_05918.not_theo_dec_x_f_two_forall`,
   `Papers.arxiv_2412_05918.not_theo_dec_x_f_three`,
   `Papers.arxiv_2412_05918.not_theo_dec_x_f_three_forall`,
   `Papers.arxiv_2412_05918.not_theo_dec_x_f2_two`,
   `Papers.arxiv_2412_05918.not_theo_dec_x_f2_two_forall`,
   `Papers.arxiv_2412_05918.not_theo_dec_x_f2_three`, and
   `Papers.arxiv_2412_05918.not_theo_dec_x_f2_three_forall`. See [Formalization Notes](#formalization-notes).
8. **Lemma C.1 (`arxiv.tex:2084-2086`, `arXiv:2412.05918v1`)**:
   Refuted by `Papers.arxiv_2412_05918.not_lemma_pmbounded_plus`,
   `Papers.arxiv_2412_05918.not_lemma_pmbounded_minus`, and
   `Papers.arxiv_2412_05918.not_lemma_pmbounded_max`. See [Formalization Notes](#formalization-notes).

## Formalization Notes

This section records mathematical claims in Zhijie Yuan, Ganzhao Yuan, and Lei Sun,
*"Block Coordinate Descent Methods for Structured Nonconvex Optimization with Nonseparable
Constraints: Optimality Conditions and Global Convergence"* (`arXiv:2412.05918v1`, `arxiv.tex`)
that do not hold under all standing and local hypotheses of the paper, together with the boundary
repair for Theorem 9.2. Every entry below is backed by a `0`-`sorry`, standard-Lean-axioms
(`propext`, `Classical.choice`, `Quot.sound`) proof or disproof in
`namespace Papers.arxiv_2412_05918` retaining all standing and local assumptions alongside
standing-hypothesis non-vacuity witnesses.

---

### 1. Section 5 — Locally $\rho$-Bounded Nonconvexity of Top-$s$ Norm (Lemma 5.4 / Lemma A.1)

- **Source reference**: `arxiv.tex:558-561` (restated as Lemma A.1 at `arxiv.tex:1568-1570`, proof `arxiv.tex:1572-1580`, `arXiv:2412.05918v1`).
- **Claim**: For any CWS-point $\ddot{\mathbf{x}}$, $g(\mathbf{x}) = -\|\mathbf{x}\|_{[s]}$ is locally $\rho$-bounded nonconvex with finite $\rho < +\infty$.
- **Mathematical discrepancy**: At the non-degenerate (`n = 3`, `k = 2`) Sparse Index Tracking global minimizer and CWS-point $\ddot{\mathbf{x}} = \mathbf{e}_0 = (1, 0, 0)$ (verified by `Papers.arxiv_2412_05918.nonvacuity_isStructuredProblem`), $- \|\mathbf{x}\|_{[2]}$ has a concave corner where the Clarke generalized gradient jumps. Along perturbations $\mathbf{y}$ approaching $\ddot{\mathbf{x}}$ inside `sitFeasible 3` (e.g. $\mathbf{y} = (1-\delta, \delta, 0)$), the linear gap against the Clarke gradient $\mathbf{g} = -\mathbf{e}_0 + \mathbf{e}_1$ is $2\delta$, which dominates $(\rho/2)\|\ddot{\mathbf{x}} - \mathbf{y}\|_2^2 = \rho\delta^2$ for small $\delta > 0$ regardless of $\rho \in \mathbb{R}$. Step 4 in Appendix A (`arxiv.tex:1579`) relies on assuming $\|\ddot{\mathbf{x}} - \mathbf{y}\|_2 \ge \epsilon > 0$, which fails as $\mathbf{y} \to \ddot{\mathbf{x}}$.
- **Formal disproofs** (`Papers/arxiv_2412_05918/Optimality.lean`):
  - `Papers.arxiv_2412_05918.not_lemma_rhobounded_pointwise`
  - `Papers.arxiv_2412_05918.not_lemma_rhobounded_sitFeasible`
  - `Papers.arxiv_2412_05918.not_lemma_rhobounded_global`
  - `Papers.arxiv_2412_05918.not_lemma_rhobounded`

---

### 2. Section 5 — Global Quadratic Growth from CWS-Points (Theorem 5.5)

- **Source reference**: `arxiv.tex:567-570` (proof `arxiv.tex:1581-1623`, `arXiv:2412.05918v1`).
- **Claim**: Under locally $\rho$-bounded nonconvexity of $g$, any CWS-point $\ddot{\mathbf{x}}$ and any joint feasible step $\ddot{\mathbf{x}} + \mathbf{d} \in \Omega$ satisfy $F(\ddot{\mathbf{x}}) \le F(\ddot{\mathbf{x}} + \mathbf{d}) + \frac{\overline{Q} + \theta + \rho}{2}\|\mathbf{d}\|_2^2$.
- **Mathematical discrepancy**: For $k < n$ with a nonseparable coupling constraint (e.g. $n = 3$, $k = 2$, $u(\mathbf{x}) = (x_0 - x_1)^2 + (x_1 - x_2)^2$, $f(\mathbf{x}) = \frac{1}{2}\|\mathbf{x}\|_2^2 + 10 x_0$, $g = 0$, $h = 0$, $Q = I_3$, $\theta = 1$, $\rho = 0$), $\ddot{\mathbf{x}} = \mathbf{0}$ is a CWS-point (`nonseparable_cws_witness`) because no nonzero $k$-block move keeps $u(\ddot{\mathbf{x}} + U_B \mathbf{d}_B) = 0$. Yet the joint feasible step $\mathbf{d} = (-1, -1, -1)$ yields $F(\mathbf{0}) = 0 > -11/2 = F(\mathbf{d}) + \frac{1 + 1 + 0}{2}\|\mathbf{d}\|_2^2$. Step 1 of Appendix A (`arxiv.tex:1594`) assumes every coordinate-block restriction $\ddot{\mathbf{x}} + U_B \mathbf{d}_B$ remains in $\Omega$, which does not hold for nonseparable $\Omega$.
- **Formal disproofs** (`Papers/arxiv_2412_05918/Optimality.lean`):
  - `Papers.arxiv_2412_05918.nonseparable_cws_witness`
  - `Papers.arxiv_2412_05918.not_theo_descent`
  - `Papers.arxiv_2412_05918.not_theo_descent_ereal`
  - `Papers.arxiv_2412_05918.not_theo_descent_forall`

---

### 3. Section 5 — CWS-Point $\subseteq$ Critical Point (Theorem 5.6 (ii))

- **Source reference**: `arxiv.tex:577-580` (proof `arxiv.tex:1655-1658`, `arXiv:2412.05918v1`).
- **Claim**: Every CWS-point $\ddot{\mathbf{x}} \in \Omega$ is a critical point.
- **Mathematical discrepancy**: On the same `n = 3`, `k = 2` nonseparable witness (`nonseparable_cws_witness`), $\Omega = \mathrm{span}\{\mathbf{1}_3\}$ has limiting normal cone $\mathrm{span}\{\mathbf{1}_3\}^\perp$. At the CWS-point $\ddot{\mathbf{x}} = \mathbf{0}$, $\nabla f(\mathbf{0}) = 10 \mathbf{e}_0$ has inner product $10 \neq 0$ with $\mathbf{1}_3$, so $-\nabla f(\mathbf{0}) \notin N_\Omega(\mathbf{0})$ and $\mathbf{0}$ is not a critical point. Appendix A (`arxiv.tex:1657`) decomposes $\partial \mathcal{I}_\Omega(\ddot{\mathbf{x}})$ across working sets $B \in \Pi_n^k$, which is valid for separable constraints (`block-wise` decoupled) but false for general nonseparable constraints.
- **Formal disproofs** (`Papers/arxiv_2412_05918/Optimality.lean`):
  - `Papers.arxiv_2412_05918.not_theo_optimality_two`
  - `Papers.arxiv_2412_05918.not_theo_optimality_two_forall`

---

### 4. Section 6 — Block-Matrix Metric Equivalence (Lemma 6.4)

- **Source reference**: `arxiv.tex:622-625` (`arXiv:2412.05918v1`).
- **Claim**: With $H_+ = U_B U_B^\top Q U_B U_B^\top + \theta I_n$, $c_1 = \frac{k}{n}\underline{H} + \theta$, and $c_2 = \frac{k}{n}\overline{H} + \theta$ where $\underline{H} = \min_B \|U_B^\top Q U_B\|_2$ and $\overline{H} = \max_B \|U_B^\top Q U_B\|_2$, the quadratic norm satisfies $c_1 \|\mathbf{x}\|_2^2 \le \|\mathbf{x}\|_{H_+}^2 \le c_2 \|\mathbf{x}\|_2^2$.
- **Mathematical discrepancy**:
  1. Pointwise in $B$: for $n = 3$, $k = 2$, $Q = \mathrm{diag}(1, 100, 100)$, and $\theta = 1$, one has $\underline{H} = \overline{H} = 100$ and $c_1 = c_2 = 203/3$, yet $H_+(\{0,1\})$ evaluates on $\mathbf{e}_1$ to $101 > 203/3$ while $H_+(\{1,2\})$ evaluates on $\mathbf{e}_0$ to $1 < 203/3$.
  2. In expectation over uniform $B \in \Pi_n^k$: at $\mathbf{x} = \mathbf{e}_0$, $\mathbb{E}_B[\|\mathbf{e}_0\|_{H_+(B)}^2] = 5/3 < 203/3$ because $\underline{H}$ uses the block spectral norm $\min_B \|U_B^\top Q U_B\|_2$ rather than the minimum diagonal/eigenvalue across $Q$.
- **Formal disproofs** (`Papers/arxiv_2412_05918/RateBoundedTermDisproofs.lean`):
  - `Papers.arxiv_2412_05918.not_lemma_iequality_pointwise`
  - `Papers.arxiv_2412_05918.not_lemma_iequality_pointwise_two`
  - `Papers.arxiv_2412_05918.not_lemma_iequality_pointwise_forall`
  - `Papers.arxiv_2412_05918.not_lemma_iequality_expectation_lower`
  - `Papers.arxiv_2412_05918.not_lemma_iequality_expectation_lower_forall`

---

### 5. Appendix B — Bounded-Term Inequality (Lemma B.1)

- **Source reference**: `arxiv.tex:1792-1794` (proof `arxiv.tex:1796-1814`, `arXiv:2412.05918v1`).
- **Claim**: For any $\mathbf{w} \in \mathbb{R}^n$ and any BCD-g / BCD-l-$k$ iterate transition $\mathbf{x}^t \to \mathbf{x}^{t+1}$,
  $\frac{k}{n}\langle \mathbf{w} - \mathbf{x}^{t+1}, \nabla f(\mathbf{x}^t) + \partial h(\mathbf{x}^{t+1}) \rangle \le \frac{k}{n} f(\mathbf{w}) + \mathbb{E}_{B^t}\!\left[\frac{1}{2}\|\mathbf{x}^{t+1} - \mathbf{x}^t\|_{H_+^t}^2 - f(\mathbf{x}^{t+1}) - h(\mathbf{x}^{t+1})\right] + \left(1 - \frac{k}{n}\right)(f(\mathbf{x}^t) + h(\mathbf{x}^t)) + \frac{k}{n} h(\mathbf{w})$.
- **Mathematical discrepancy**: The proof (`arxiv.tex:1797-1800`) applies Lemma 6.5 (iv)–(v) to $\mathbf{d} = \mathbf{x}^{t+1} - \mathbf{x}^t$ as though $\mathbf{x}^{t+1}$ were independent of the random working set $B^t$. On $n = 4$, $k = 2$, $Q = \mathrm{diag}(1, 1, 1000, 1000)$, $\theta = 1$, $h = 0$, $g = 0$, $u(\mathbf{x}) = \sum_i x_i$, $\mathbf{x}^0 = \mathbf{w} = (10, -10, 0, 0)$, and $B^0 = \{0, 1\}$ (`setup4_valid`), the left-hand side is $50$ while the right-hand side is $125/6 + 401600 / (6 \cdot 1003^2) \approx 20.90 < 50$.
- **Formal disproofs** (`Papers/arxiv_2412_05918/RateBoundedTermDisproofs.lean`):
  - `Papers.arxiv_2412_05918.setup4_valid`
  - `Papers.arxiv_2412_05918.not_lemma_boundedterm`
  - `Papers.arxiv_2412_05918.not_lemma_boundedterm_forall`

---

### 6. Section 6 — Single-Step Rate Recurrences (Theorems 6.7 (i) and 6.8 (i))

- **Source reference**: `arxiv.tex:666`, `arxiv.tex:680` (proofs `arxiv.tex:1817-1905`, `arxiv.tex:1953-2005`, `arXiv:2412.05918v1`).
- **Claims**: One-step expected contraction inequalities for $\beta_1 \mathbb{E}[\ddot{r}^{t+1}] + \gamma \mathbb{E}[\ddot{q}^{t+1}]$ (BCD-g) and $\mathbb{E}[\breve{r}^{t+1}] + \mathbb{E}[\breve{q}^{t+1}]$ (BCD-l-$k$).
- **Mathematical discrepancy**: Both derivations rely on Lemma 6.4 and Lemma B.1 (and `arxiv.tex:1900` uses $\frac{1}{2n}$ where $\frac{k}{2n}$ would appear). On the $n = 4$, $k = 2$ convex quadratic instance (`setup4_valid`) with $g = 0$, $\rho = 0$, $\varepsilon = 1$, $\beta_1 = \beta_2 = \gamma = 1$, $\ddot{\mathbf{x}} = \breve{\mathbf{x}} = \mathbf{0}$, and $\mathbf{x}^0 = (10, -10, 0, 0)$, the expected left-hand side equals $1275/6 - 133800/1003^2 \approx 212.37$ whereas the right-hand side with expected $r^0 = 150$ is $150 + 50 + 1 = 201$ for Theorem 6.7 (i) (equivalently $62.37 > 51$ after subtracting $r^0 = 150$) and $150 + 50 + 1/2 = 200.5$ for Theorem 6.8 (i); the analogous inequalities also fail using realized $r^0 = 100$ on $B = \{2, 3\}$ ($212.37 > 151$ and $174.93 > 151$).
- **Formal disproofs** (`Papers/arxiv_2412_05918/RateBoundedTermDisproofs.lean`):
  - `Papers.arxiv_2412_05918.not_theo_dec_x_f_one`
  - `Papers.arxiv_2412_05918.not_theo_dec_x_f_one_forall`
  - `Papers.arxiv_2412_05918.not_theo_dec_x_f2_one`
  - `Papers.arxiv_2412_05918.not_theo_dec_x_f2_one_forall`

---

### 7. Section 6 — Global Linear Convergence and Complexity (Theorems 6.7 (ii)–(iii) and 6.8 (ii)–(iii))

- **Source reference**: `arxiv.tex:669-672`, `arxiv.tex:683-687` (proofs `arxiv.tex:1906-1946`, `arxiv.tex:2006-2049`, `arXiv:2412.05918v1`).
- **Claims**: Under convex $\Omega$, globally $(\rho, \varepsilon)$-bounded nonconvexity of $g$, $\beta_1 > 0$, and the Luo–Tseng error bound (Lemma 6.6), BCD-g and BCD-l-$k$ satisfy $\mathbb{E}_{\xi^t}[q^{t+1}] \le \kappa^{t+1} q^0 + 2\varepsilon$ (resp. $+\varepsilon$) relative to *any* CWS-point $\ddot{\mathbf{x}}$ (resp. *any* critical point $\breve{\mathbf{x}}$), reaching $\mathbb{E}_{\xi^t}[q^{t+1}] \le \sigma$ once $t + 1 \ge \log_{\kappa'}(\sigma / (2 q^0))$.
- **Mathematical discrepancy**: In nonconvex optimization, the Luo–Tseng error bound bounds distance to the set of *all* stationary points, which can contain spurious stationary points with strictly higher objective value than $\ddot{\mathbf{x}}$ or $\breve{\mathbf{x}}$. On the `n = 3`, `k = 2` instance (`setup3_valid`: $f(\mathbf{x}) = \|\mathbf{x}\|_2^2 + x_0 - \frac{3}{2} x_2$, $g(\mathbf{x}) = -4|x_0|$, $u(\mathbf{x}) = \sum_i x_i$, $\theta = 200$, $C = 4$, $\varepsilon = 1/4$, $\rho = 128$, $\beta_1 = 55/151 > 0$), all hypotheses—including the Luo–Tseng error bound (`luo_tseng_verified`, $\delta = 1212$, $\varpi = 10^{-4}$ for every level $\varsigma \in \mathbb{R}$)—hold jointly, yet starting from the stationary feasible point $\mathbf{x}^0 = (3/4, -3/4, 0)$ gives $\mathbf{x}^t = \mathbf{x}^0$ identically with constant suboptimality $q^0 = 14/3$ relative to the global minimizer $\ddot{\mathbf{x}} = (-23/12, 7/12, 4/3)$, contradicting exponential decay to $2\varepsilon = 1/2$ (resp. $\varepsilon = 1/4$) and the stated $\sigma$-complexity bound ($\sigma = 1 < 14/3$). Additionally, the literal $k = 1$ residual formula in `arxiv.tex:659` makes every feasible block-1 step vanish under $u(\mathbf{x}) = \mathbf{x}^\top \mathbf{1}_n - c$ (`literal_k1_residual_zero`).
- **Formal disproofs** (`Papers/arxiv_2412_05918/RateLinearDisproofs.lean`):
  - `Papers.arxiv_2412_05918.setup3_valid`
  - `Papers.arxiv_2412_05918.luo_tseng_verified`
  - `Papers.arxiv_2412_05918.literal_k1_residual_zero`
  - `Papers.arxiv_2412_05918.not_theo_dec_x_f_two`, `Papers.arxiv_2412_05918.not_theo_dec_x_f_two_forall`
  - `Papers.arxiv_2412_05918.not_theo_dec_x_f_three`, `Papers.arxiv_2412_05918.not_theo_dec_x_f_three_forall`
  - `Papers.arxiv_2412_05918.not_theo_dec_x_f2_two`, `Papers.arxiv_2412_05918.not_theo_dec_x_f2_two_forall`
  - `Papers.arxiv_2412_05918.not_theo_dec_x_f2_three`, `Papers.arxiv_2412_05918.not_theo_dec_x_f2_three_forall`

---

### 8. Appendix C — Quadratic Bound (Lemma C.1)

- **Source reference**: `arxiv.tex:2084-2086` (proof `arxiv.tex:2087-2089`, `arXiv:2412.05918v1`).
- **Claim**: For all $\alpha, \beta, x \in \mathbb{R}$ with $\alpha < 0$, $\frac{\alpha}{2}(x \pm 1)^2 + \beta(x \pm 1) \le \frac{\alpha}{2} - \frac{\beta^2}{2\alpha}$.
- **Mathematical discrepancy**: Falsified directly by $\alpha = -1, \beta = 1, x = 0$ (gives $1/2 > 0$ for $+1$) and $\alpha = -1, \beta = 0, x = 1$ (gives $0 > -1/2$ for $-1$). In `arxiv.tex:2088`, the signs of $\pm \alpha x \pm \beta$ do not match across branches, and the completed square $\frac{1}{2\alpha}(|\alpha x + \beta| + \alpha)^2$ is only $\le 0$, not $\le \alpha / 2 < 0$.
- **Formal disproofs** (`Papers/arxiv_2412_05918/BinaryGeometry.lean`):
  - `Papers.arxiv_2412_05918.not_lemma_pmbounded_plus`
  - `Papers.arxiv_2412_05918.not_lemma_pmbounded_minus`
  - `Papers.arxiv_2412_05918.not_lemma_pmbounded_max`

---

### 9. Section 9.2 — Strict Off-Diagonal Curvature Boundary for DCPB1 (Theorem 9.2)

- **Source reference**: `arxiv.tex:1050-1052` (proof `arxiv.tex:2091-2097`, `arXiv:2412.05918v1`).
- **Discrepancy & repair**: The main-text statement writes the non-strict inequality $\overline{Q}_{ii} + \overline{Q}_{jj} - 2\overline{Q}_{ij} \le 0$ for all $i, j \in [n]$, whereas the Appendix C proof (`arxiv.tex:2096`) requires strict negativity $\alpha = \overline{Q}_{ii} + \overline{Q}_{jj} - 2\overline{Q}_{ij} < 0$ for $i \neq j$. On the binary-feasible instance $n = 3$, $k = 2$, $c = 1$ (witnessed by $\mathbf{b} = (1, 1, -1) \in \{-1, +1\}^3$), $\mathbf{p} = \mathbf{0}$, $\hat{\mathbf{Q}} = 2 \mathbf{I}_3 \succ 0$, $\theta = 2$, $\overline{\mathbf{Q}} = \mathbf{0}$, the non-strict inequality $\le 0$ holds everywhere yet $\ddot{\mathbf{x}} = \mathbf{e}_0 = (1, 0, 0)$ is a CWS-point under both splits with $|\ddot{x}_1| = 0 \neq 1$ (`Papers.arxiv_2412_05918.theo_extreme_bin_boundary_sharpness`). Under strict off-diagonal negative curvature $\overline{Q}_{ii} + \overline{Q}_{jj} - 2\overline{Q}_{ij} < 0$ ($i \neq j$) and Section 2.3 binary feasibility (`IsBinaryFeasible n c`), Theorem 9.2 holds unconditionally and is proved in full (`Papers.arxiv_2412_05918.theo_extreme_bin`, `Papers.arxiv_2412_05918.theo_extreme_bin_literal`, with non-vacuity witness `Papers.arxiv_2412_05918.theo_extreme_bin_nonvacuity`).
