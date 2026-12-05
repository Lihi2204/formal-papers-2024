# Multi-Group Proportional Representation in Retrieval (`arXiv:2407.08571`)

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions, propositions, lemmas, and convergence arguments in *Multi-Group Proportional Representation in Retrieval* (`arXiv:2407.08571`, NeurIPS 2024 camera-ready, updated `2024-10-31`).

## Formalization Notes

All references below refer to the compiled LaTeX source of Alex Oesterling, Claudio Mayrink Verdun, Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone, and Flavio P. Calmon, *Multi-Group Proportional Representation in Retrieval* (`arXiv:2407.08571`, NeurIPS 2024 camera-ready, `neurips_main.tex` and its `\input` files in `camera_ready/draft/`).

Every entry is accompanied by a compiling Lean 4 counterexample on genuine intended-domain carriers in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) and a sharp amended theorem under standard Lean axioms.

---

### 1. Proposition 1 (Equation (2), `4.statisticaltheory.tex:8-16`, `appendixA.tex:27-61`)

- **Compiled source statement (`arXiv:2407.08571`)**: Claims that for binary representation statistics `\mathcal{C} \subseteq \{c : \mathbb{R}^d \times \mathcal{G} \to \{-1, 1\}\}` with Rademacher complexity `\mathcal{R}_m(\mathcal{C})`, with probability at least `1 - \delta` over `m` i.i.d. curated samples from `Q`,
  $$|\mathrm{MPR}(\mathcal{C}, \mathcal{R}, \mathcal{D}_C) - \mathrm{MPR}(\mathcal{C}, \mathcal{R}, Q)| \le \mathcal{R}_m(\mathcal{C}) + \sqrt{\frac{\log(2/\delta)}{8m}}.$$
- **Note**: In `appendixA.tex:54-60` (Appendix C), the proof rescales `c` to `c/2 \in [-1/2, 1/2]` to apply the bounded-range Rademacher generalization bound, obtaining `\mathcal{R}_m(\mathcal{C}/2) + \sqrt{\log(2/\delta)/(2m)}` on the halved empirical discrepancy; however, the stated inequality keeps `2 \mathcal{R}_m(\mathcal{C}) + \sqrt{\log(2/\delta)/(2m)}` only on line 54 and then omits the factor `2` in front of `\mathcal{R}_m(\mathcal{C})` and places `8m` in the square-root denominator instead of `2m` (while also using the one-sided Rademacher complexity `\mathcal{R}_m(\mathcal{C})` without symmetry `-\mathcal{C} = \mathcal{C}`).
- **Lean counterexample**: `Papers.arxiv_2407_08571.counterexample_prop_generalization_MPR` in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) constructs `Q = radMeasure` on `EuclideanSpace ℝ (Fin 1) × Unit`, `C = {stepStat}` (measurable, `{-1, 1}`-valued, with `HasCountablePointwiseDense C`), `k = 1`, `m = 2`, and `\delta = 1/5`, showing the bound fails with probability `1/4 > \delta` for both one-sided `populationRademacherComplexity` and two-sided `absPopulationRademacherComplexity`.
- **Amended formalization**: `Papers.arxiv_2407_08571.prob_abs_empiricalMpr_sub_mpr_le` (and general bounded `prob_abs_empiricalMpr_sub_mpr_le_of_bdd`, plus symmetric-class `prob_abs_empiricalMpr_sub_mpr_le_of_neg_eq`) in [`Generalization.lean`](Papers/arxiv_2407_08571/Generalization.lean), proving the bound `2 * absPopulationRademacherComplexity (Fin m) Q C + √(2 * Real.log (1 / δ) / m)`.

---

### 2. Proposition 2 (Equation (3), `4.statisticaltheory.tex:20-28`, `appendixA.tex:65-106`)

- **Compiled source statement (`arXiv:2407.08571`)**: Claims that for `M` queries, binary class `\mathcal{C}` with VC dimension `d = \mathsf{VC}(\mathcal{C})`, and `\epsilon > 0`, if
  $$m \ge \frac{32 \mathsf{VC}(\mathcal{C})}{\epsilon^2} + \frac{2\log(2M/\delta)}{2\epsilon^2}$$
  (`4.statisticaltheory.tex:24`; `appendixA.tex:99` omits the factor `2` in the numerator of the second term), then `|\mathrm{MPR}(\mathcal{C}, \mathcal{R}(q), \mathcal{D}_C) - \mathrm{MPR}(\mathcal{C}, \mathcal{R}(q), Q)| \le \epsilon` simultaneously for all `M` queries with probability at least `1 - \delta`. Separately, `appendixA.tex:96` asserts that `m \ge 32 \mathsf{VC}(\mathcal{C}) / \epsilon^2` implies `\sqrt{2 \mathsf{VC}(\mathcal{C}) \log(em / \mathsf{VC}(\mathcal{C})) / m} \le \epsilon / 2`.
- **Note**: The paper's log-free asymptotic rate `O((\mathsf{VC}(\mathcal{C}) + \log(2M/\delta)) / \epsilon^2)` is mathematically sound via Haussler packing and dyadic chaining (cf. the chaining reference at `appendixA.tex:108`), but the printed numerical constants (`1` or `1/2` on `\log(2M/\delta)/\epsilon^2`, inherited from Proposition 1) fail for small sample sizes (e.g., `d = 0`, `M = 1`), and the auxiliary Sauer–Shelah deduction at `appendixA.tex:96` fails even for `d = 1`, `\epsilon = 1`, `m = 32` because `\log(32e) > 4`, making `\sqrt{2 \log(32e) / 32} > 1/2`.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_08571.counterexample_cor_query_budget` in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) exhibits `Q = radMeasure` on `EuclideanSpace ℝ (Fin 1) × Unit`, `C = {stepStat}` with `HasVCDimLe (posSetFamily C) 0`, `M = 1`, `m = 2`, `\epsilon = 9/10`, and `\delta = 19/40`, satisfying both the main-text and Appendix C printed constant inequalities (`\le 2`) while failing with probability `1/2 > \delta`.
  - `Papers.arxiv_2407_08571.counterexample_appendixA_vc_implication` in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) verifies the arithmetic counterexample `d = 1`, `\epsilon = 1`, `m = 32` to the Sauer–Shelah step at `appendixA.tex:96`.
- **Amended formalization**: `Papers.arxiv_2407_08571.prob_forall_query_abs_empiricalMpr_sub_mpr_le_vc` (log-free finite-sample Haussler-packing + dyadic-chaining bound `35 * √(d / m) + √(2 * log (2 * M / δ) / m)`, valid uniformly for all `d ≥ 0` via Hoeffding at `d = 0`) and `Papers.arxiv_2407_08571.prob_forall_query_abs_empiricalMpr_sub_mpr_le` (log-free multi-query sample budget `4900 * d / ε² + 8 * log (2 * M / δ) / ε² ≤ m`, preserving the paper's exact `O((d + log(2M/δ))/ε²)` rate with adjusted universal constants) in [`Generalization.lean`](Papers/arxiv_2407_08571/Generalization.lean).

---

### 3. Equation (5) (`4.statisticaltheory.tex:51-54`)

- **Compiled source statement (`arXiv:2407.08571`)**: States for binary `\mathcal{C}` with values in `\{-1, 1\}`:
  $$\inf_{c \in \mathcal{C}} \sum_{i=1}^{n+m} (c(\mathbf{x}_i) - \tilde{a}_i)^2 = n + m + \tilde{\mathbf{a}}^\intercal \tilde{\mathbf{a}} + 2 \sup_{c \in \mathcal{C}} \sum_{i=1}^{n+m} c(\mathbf{x}_i) \tilde{a}_i.$$
- **Note**: Expanding `(c(\mathbf{x}_i) - \tilde{a}_i)^2 = c(\mathbf{x}_i)^2 + \tilde{a}_i^2 - 2 c(\mathbf{x}_i)\tilde{a}_i` with `c(\mathbf{x}_i)^2 = 1` gives `-\,2 \sup_{c \in \mathcal{C}} \sum_{i=1}^{n+m} c(\mathbf{x}_i)\tilde{a}_i`, not `+\,2 \sup`.
- **Lean counterexample**: `Papers.arxiv_2407_08571.counterexample_eq_binary_c_mpr` in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) exhibits `n = k = m = 1`, `xR = ![!₂[1]]`, `xC = ![!₂[0]]`, and `C = {c₀}` where `c₀(x) = 1` for `x 0 > 0` and `-1` otherwise, yielding LHS `0` and paper RHS `8`.
- **Amended formalization**: `Papers.arxiv_2407_08571.sum_sq_sub_eq_of_mem_pm_one`, `Papers.arxiv_2407_08571.sInf_mse_eq_add_sub_two_mul_sSup_of_mem_pm_one`, and `Papers.arxiv_2407_08571.sSup_abs_dotProduct_eq_max` in [`Computation.lean`](Papers/arxiv_2407_08571/Computation.lean).

---

### 4. Proposition 3 (`4.statisticaltheory.tex:60-70`, `appendixA.tex:113-162`)

- **Compiled source statement (`arXiv:2407.08571`)**: Claims that for `\mathcal{C}` closed under scalar multiplication, `\mathcal{C}' = \{c \in \mathcal{C} \mid \sum_{i=1}^{n+m} c(\mathbf{x}_i)^2 = \frac{mk}{m+k}\}`, and any MSE minimizer `c^* \in \mathrm{arg\,inf}_{c \in \mathcal{C}} \sum_{i=1}^{n+m}(c(\mathbf{x}_i) - \tilde{a}_i)^2` (Equation (6)), the normalized function `\hat{c}(\mathbf{x}) = \frac{\sqrt{mk/(m+k)}}{\|c^*(\mathbf{X})\|_2} c^*(\mathbf{x})` maximizes `|\sum_{i=1}^{n+m} c(\mathbf{x}_i)\tilde{a}_i|` over `\mathcal{C}'` (Equation (7)).
- **Note**: The statement omits the nondegeneracy hypothesis `\|c^*(\mathbf{X})\|_2 \ne 0` (which holds whenever `\mathrm{MPR}(\mathcal{C}', \mathcal{R}, \mathcal{D}_C) > 0`, or equivalently some `c \in \mathcal{C}` has nonzero inner product with `\tilde{\mathbf{a}}`). When every `c \in \mathcal{C}` is orthogonal to `\tilde{\mathbf{a}}` on `\mathbf{X}` (while `\mathcal{C}'` is nonempty), `c^* = 0` minimizes MSE, giving `\hat{c} = 0` (under totalized division or undefined `0 / 0`), which violates the normalization constraint `\sum_{i=1}^{n+m} \hat{c}(\mathbf{x}_i)^2 = \frac{mk}{m+k} > 0` and therefore does not belong to `\mathcal{C}'`.
- **Lean counterexample**: `Papers.arxiv_2407_08571.counterexample_prop_equiv` in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) exhibits `n = k = m = 1`, `xR = xC = ![fun _ ↦ 1]`, and `C = linearClass 1`, where `C'` is nonempty and `cStar = 0` minimizes MSE over `C`, yet `cHat ∉ C'`.
- **Amended formalization**: `Papers.arxiv_2407_08571.mse_minimizer_sum_sq_pos_of_exists_inner_ne_zero` and `Papers.arxiv_2407_08571.mse_minimizer_normalize_mem_argsup` in [`Computation.lean`](Papers/arxiv_2407_08571/Computation.lean) (together with `empiricalMpr_normalizedClass_le_one` for Part 1).

---

### 5. Proposition 4 (Equation (8), `4.statisticaltheory.tex:75-82`, `appendixA.tex:167-233`)

- **Compiled source statement (`arXiv:2407.08571`)**: For `\mathbf{x}_i \in \mathbb{R}^l` with `l < m + n`, `\mathcal{C} = \{x \mapsto w^\intercal x \mid w \in \mathbb{R}^k\}` (`4.statisticaltheory.tex:76`), and SVD `\mathbf{X} = \mathbf{U}\mathbf{\Sigma}\mathbf{V}^\intercal` where `\mathbf{U}_l \in \mathbb{R}^{(m+n)\times l}` contains the first `l` columns of `\mathbf{U}`, claims `\mathrm{MPR}(\mathcal{C}', \mathcal{R}, \mathcal{D}_C) = \sqrt{\frac{mk}{m+k}} \|\mathbf{U}_l^\intercal \tilde{\mathbf{a}}\|_2`.
- **Note**:
  (a) The weight dimension in `4.statisticaltheory.tex:76` is written `w \in \mathbb{R}^k` instead of `w \in \mathbb{R}^l` (and `appendixA.tex:171,182` vary between `\mathbb{R}^d` and `\mathbb{R}^{n+m}`).
  (b) The proposition requires only `l < m + n` and omits the full-column-rank assumption `\mathrm{rank}(\mathbf{X}) = l` (used implicitly in `appendixA.tex:207,221-223` when inverting `\mathbf{\Sigma}\mathbf{V}^\intercal`). When `r = \mathrm{rank}(\mathbf{X}) < l`, columns `r + 1, \dots, l` of `\mathbf{U}_l` belong to the left nullspace `\ker(\mathbf{X}^\intercal)` and can make `\sqrt{\frac{mk}{m+k}} \|\mathbf{U}_l^\intercal \tilde{\mathbf{a}}\|_2` strictly larger than `\mathrm{MPR}(\mathcal{C}', \mathcal{R}, \mathcal{D}_C)`.
- **Lean counterexample**: `Papers.arxiv_2407_08571.counterexample_prop_closed_form_MPR` in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) exhibits `n = 2`, `m = 1`, `k = 1`, `l = 2 < m + n`, with all three items equal to `![1, 0]` (`rank(X) = 1`, `C'.Nonempty`) and an explicit full SVD `F` whose second left singular vector `(1/\sqrt{2}, 0, -1/\sqrt{2})` gives paper RHS `1 \ne 0 = empiricalMpr C' ...`.
- **Amended formalization**: `Papers.arxiv_2407_08571.empiricalMpr_normalizedLinearClass_eq_rank_svd` (general rank-`r` projection formula valid for any positive rank) and the full-column-rank specializations `empiricalMpr_normalizedLinearClass_eq_thinSVD` and `empiricalMpr_normalizedLinearClass_eq_fullSVD` (`X.rank = l`, `1 ≤ l`) in [`Computation.lean`](Papers/arxiv_2407_08571/Computation.lean).

---

### 6. Proposition 5 (Appendix D, `appendixB.tex:27-44`)

- **Compiled source statement (`arXiv:2407.08571`)**: Defines `G(\mathbf{a}) = \sup_{c \in \mathcal{C}} |\frac{1}{k}\sum_{i=1}^n a_i c(\mathbf{x}_i^r) - \frac{1}{m}\sum_{j=1}^m c(\mathbf{x}_j^c)|`, picks `c^* \in \mathrm{arg\,sup}_{c \in \mathcal{C}} |g(\mathbf{a}^*, c)|`, sets `\mathbf{c} = [c_*(x_1), \dots, c_*(x_m)]`, and claims `g^* := \mathrm{sign}(g(\mathbf{a}^*, c^*)) \cdot \mathbf{c} \in \partial G(\mathbf{a}^*)` (subgradient inequality at `appendixB.tex:32-34`).
- **Note**: Aside from indexing `\mathbf{c}` up to `m` instead of over the `n` retrieval items `\mathbf{x}_1^r, \dots, \mathbf{x}_n^r` (and dividing by `|\mathbf{c}^\intercal \mathbf{a} + b_c|` at `appendixB.tex:38-40` without handling `g(\mathbf{a}^*, c^*) = 0`), the formula omits the `1 / k` factor from the derivative of `g(\mathbf{a}, c) = \frac{1}{k}\sum_{i=1}^n a_i c(\mathbf{x}_i^r) - \frac{1}{m}\sum_{j=1}^m c(\mathbf{x}_j^c)`. Consequently `g^*` fails the subgradient inequality `G(\mathbf{a}^*) + (g^*)^\intercal (\mathbf{a} - \mathbf{a}^*) \le G(\mathbf{a})` whenever `k \ne 1`.
- **Lean counterexample**: `Papers.arxiv_2407_08571.counterexample_prop_cuttingplane` in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) exhibits `k = 2`, `n = 3`, `m = 1`, the infinite measurable `{-1, 1}`-valued threshold class `C = Set.range (fun t : ℝ ↦ fun x ↦ if t ≤ x 0 then 1 else -1)`, `xR = ![!₂[1], !₂[1], !₂[0]]`, `xC = ![!₂[0]]`, and feasible iterates `aStar = ![1, 0, 1]` and `a = ![1, 1, 0]` in `lpPolytope 3 2`, showing `G(aStar) = 1`, `G(a) = 2`, yet `G(aStar) + dotProduct gPaper (a - aStar) = 3 > 2` and `gPaper ∉ TauCeti.subdifferential ... aStar`.
- **Amended formalization**: `Papers.arxiv_2407_08571.mprSubgrad` (`(Real.sign (mprSignedGap k xR xC cStar aStar) / k) * cStar (xR i)`), `mprConstraintObj_add_dotProduct_mprSubgrad_le`, and `mprSubgrad_mem_subdifferential` in [`Algorithm.lean`](Papers/arxiv_2407_08571/Algorithm.lean).

---

### 7. Proposition 6 (Appendix D.2, `appendixB.tex:166-171`)

- **Compiled source statement (`arXiv:2407.08571`)**: Claims that if `\mathcal{C}` is a reproducing kernel Hilbert space with kernel `\mathcal{K}(\cdot, \cdot)`, then
  $$\mathrm{MPR}(\mathcal{C}, \mathcal{R}, Q) = \left[ \frac{1}{k^2} \sum_{i,j=1}^k \mathcal{K}(\mathbf{x}_i^r, \mathbf{x}_j^r) - \frac{2}{mk} \sum_{i,j=1}^{k,m} \mathcal{K}(\mathbf{x}_i^r, \mathbf{x}_j^c) + \frac{1}{n^2} \sum_{i,j=1}^m \mathcal{K}(\mathbf{x}_i^c, \mathbf{x}_j^c) \right]^{1/2}.$$
- **Note**: Three issues affect this formula as written:
  (i) It omits the unit-ball norm restriction `\|c\|_H \le 1` (over an unrestricted RKHS, scaling any witness with nonzero discrepancy makes `\sup_{c \in H} |\dots|` unbounded above).
  (ii) It writes `1 / n^2` (`n` being the retrieval database size) instead of `1 / m^2` in front of the `m \times m` curated double sum `\sum_{i,j=1}^m \mathcal{K}(\mathbf{x}_i^c, \mathbf{x}_j^c)`.
  (iii) The left-hand side writes population MPR `\mathrm{MPR}(\mathcal{C}, \mathcal{R}, Q)` rather than empirical MPR `\mathrm{MPR}(\mathcal{C}, \mathcal{R}, \mathcal{D}_C)` against the curated dataset `\mathcal{D}_C`.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_08571.counterexample_app_MPR_RKHS_unrestricted` in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) exhibits the full Kolmogorov RKHS of the linear kernel on `EuclideanSpace ℝ (Fin 2)` (`k = m = 1`), showing the unrestricted supremum is unbounded above and differs from the finite kernel expression.
  - `Papers.arxiv_2407_08571.counterexample_app_MPR_RKHS_denom` in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) shows that even on `rkhsUnitBall`, using `1 / n^2` with `n = 1`, `k = 1`, and `m = 2` yields `2` whereas `empiricalMpr = 1`.
- **Amended formalization**: `Papers.arxiv_2407_08571.empiricalMpr_rkhsUnitBall_eq_kernel` (on `rkhsUnitBall H` with `1 / m^2`), `mpr_rkhsUnitBall_kolmogorov_eq_kernel` (population RKHS formula), and `empiricalMpr_rkhsUnitBall_kolmogorov_eq_norm_sub` in [`RKHS.lean`](Papers/arxiv_2407_08571/RKHS.lean).

## Source & Attribution

- **Title**: *Multi-Group Proportional Representation in Retrieval*
- **Author(s)**: Alex Oesterling, Claudio Mayrink Verdun, Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone, Flavio P. Calmon
- **Copyright**: Copyright © 2024 Alex Oesterling, Claudio Mayrink Verdun, Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone, Flavio P. Calmon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08571 (`arXiv:2407.08571`, NeurIPS 2024 camera-ready, submitted `2024-07-11`, updated `2024-10-31`); arXiv cs.AI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations reside inside `namespace Papers.arxiv_2407_08571` and are proved with zero `sorry`s under standard Lean axioms alone.

- **Formalized mathematical content**: All definitions, lemmas, propositions, and convergence theorems across Sections 2–4 (`3.problem_setting.tex`, `4.statisticaltheory.tex`, `5.algorithm.tex`) and Appendices C–D (`appendixA.tex`, `appendixB.tex`). Where statements in `arXiv:2407.08571` contain mathematical discrepancies, the formalization proves the sharp amended statements and commits explicit compiling counterexamples on intended-domain carriers in [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) (see `## Formalization Notes`).
- **Out of scope**: Empirical retrieval benchmarks and dataset evaluations (Section 5 / `6.experiments.tex`), baseline method descriptions (Appendix E / `appendixD.tex`), social-choice commentary (Appendix F / `appendixF.tex`), additional experimental tables and plots (Appendix G / `appendixE.tex`), experiment notes (Appendix H / `appendixG.tex`), and the ethics/limitations sections (Appendices A–B), which contain no formal theorems or proofs.
- **Routine index convention**: Following Appendix D (`appendixB.tex:50`, `\sum_{i=1}^n a_i = k`), the definitions of `ipFeasibleSet` and `lpPolytope` sum over all retrieval candidates `i : Fin n` rather than the upper-limit typo `\sum_{i=1}^k a_i = k` in Equation (9) (`5.algorithm.tex:6`) and the base IP in Appendix D (`appendixB.tex:9`).

## Module Structure & Source Mapping

| Module | Paper Section / Source | Main Definitions & Theorems |
| --- | --- | --- |
| [`Metric.lean`](Papers/arxiv_2407_08571/Metric.lean) | Section 2 (`3.problem_setting.tex`) | `cosineSim`, `IsTopKRetrieval`, `exists_isTopKRetrieval`, `mpr` (Definition 1, Equation (1)), `IsMultiGroupProportionalRep`, `ipm`, `mpr_eq_ipm` (Remark 1), `empiricalMpr` (Definition 2), `empiricalMpr_eq_mpr_empiricalMeasure`, `empiricalMpr_eq_ipm`, `exists_intendedDomain_mpr_witness` |
| [`Generalization.lean`](Papers/arxiv_2407_08571/Generalization.lean) | Section 3.1 & Appendix C (`4.statisticaltheory.tex`, `appendixA.tex`) | `sSup_sub_sSup_le_sSup_sub`, `sup_integral_sub_sup_integral_le` (Lemma 1), `abs_empiricalMpr_sub_mpr_le_empiricalSupDiscrepancy`, repaired `prob_abs_empiricalMpr_sub_mpr_le` (Proposition 1, Equation (2)), `posSetFamily`, `empiricalSupDiscrepancy_eq_two_mul_indicatorClass`, repaired log-free `prob_forall_query_abs_empiricalMpr_sub_mpr_le_vc` and `prob_forall_query_abs_empiricalMpr_sub_mpr_le` (Proposition 2, Equation (3)) |
| [`Computation.lean`](Papers/arxiv_2407_08571/Computation.lean) | Sections 3.2–3.3 & Appendix C (`4.statisticaltheory.tex`, `appendixA.tex`) | `concatItems`, `tildeVec`, `subsetIndicator`, `empiricalMpr_eq_sup_abs_dotProduct` (Equation (4)), `sum_sq_tildeVec_eq`, repaired `sInf_mse_eq_add_sub_two_mul_sSup_of_mem_pm_one` (Equation (5)), `normalizedClass`, `empiricalMpr_normalizedClass_le_one`, repaired `mse_minimizer_normalize_mem_argsup` (Proposition 3, Equations (6)–(7)), `linearClass`, `empiricalMpr_normalizedLinearClass_eq_rank_svd`, `empiricalMpr_normalizedLinearClass_eq_thinSVD`, repaired `empiricalMpr_normalizedLinearClass_eq_fullSVD` (Proposition 4, Equation (8)) |
| [`Algorithm.lean`](Papers/arxiv_2407_08571/Algorithm.lean) | Section 4 & Appendix D–D.1 (`5.algorithm.tex`, `appendixB.tex`) | `mprSignedGap`, `mprConstraintObj`, `ipFeasibleSet` (Equation (9)), `lpPolytope`, `isCompact_lpPolytope`, `convex_lpPolytope`, `exactLpFeasibleSet`, `lp_relaxation_upper_bound`, `isMaxOn_ip_of_integral_lp_maximizer`, `exists_topK_maximizes_ip_base`, `mprConstraintObj_linearClass_eq_fullSVD_iff` (Appendix D.1 QP), `convexOn_mprConstraintObj`, `continuous_mprConstraintObj`, repaired `mprSubgrad`, `mprSubgrad_mem_subdifferential` (Proposition 5), `mprKelleyCut`, `exists_mopr_kelley_convergence_of_continuous_subgrad`, `exists_mopr_kelley_convergence_of_bounded_subgrad` (Algorithm 1), `exists_intendedDomain_mopr_witness` |
| [`RKHS.lean`](Papers/arxiv_2407_08571/RKHS.lean) | Appendix D.2 (`appendixB.tex`) | `rkhsNormBall`, `rkhsUnitBall`, `rkhsEmpiricalMean`, `empiricalMpr_rkhsUnitBall_eq_norm_quadratureErrorCLM`, repaired `empiricalMpr_rkhsUnitBall_eq_kernel` (Proposition 6), `mpr_rkhsUnitBall_kolmogorov_eq_kernel`, `empiricalMpr_rkhsUnitBall_kolmogorov_eq_norm_sub`, `exists_intendedDomain_rkhs_witness` |
| [`Errata.lean`](Papers/arxiv_2407_08571/Errata.lean) | Formalization notes counterexamples (`arXiv:2407.08571`) | Explicit intended-domain counterexamples for all seven statement discrepancies listed in `## Formalization Notes` |

## Verification

Build the umbrella module and inspect axioms from the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2407_08571'
```
