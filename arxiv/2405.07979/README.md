# Low-Order Outcomes and Clustered Designs (`arXiv:2405.07979v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthew Eichhorn, Samir Khan, Johan Ugander, and Christina Lee Yu, *"Low-order outcomes and clustered designs: combining design and analysis for causal inference under network interference"* (`arXiv:2405.07979v5`).

## Formalization Notes

Source: Matthew Eichhorn, Samir Khan, Johan Ugander, and Christina Lee Yu, *"Low-order outcomes and clustered designs: combining design and analysis for causal inference under network interference"*, `arXiv:2405.07979v5` (the source archive).

Each item below records a discrepancy between the stated formula or hypothesis in `arXiv:2405.07979v5` and the mathematically sound theorem under the paper's standing assumptions, together with a Lean-checked counterexample and amended statement in `Papers/arxiv_2405_07979/`.

1. **Nonlinear neighbor-count outcomes and self-edge indexing (`2_model.tex:66, 68-75`, Remark 1)**:
   - *Source text*: `2_model.tex:66` states that $Y_i(\mathbf{z}) = \alpha_i + \delta_i z_i + \Gamma(\text{\# of treated neighbors})$ with an arbitrary function $\Gamma : \{1, \dots, d_i\} \to \mathbb{R}$ is equivalent to a $\beta = 1$ low-order model. Separately, `2_model.tex:68-75` writes $c_{i, \{i\}} = \sum_{j \in \mathcal{N}_i} \gamma_{j,i}$ while also indexing the sum over $j \in \mathcal{N}_i$ (which includes $j = i$ whenever $i \in \mathcal{N}_i$ as in `2_model.tex:11`).
   - *Discrepancy*: For a general nonlinear function $\Gamma$, expanding $\Gamma(\sum_{j \in \mathcal{N}_i \setminus \{i\}} z_j)$ in monomials produces nonzero higher-order interaction coefficients whenever $|S| \geq 2$. In `2_model.tex:68-75`, the $j = i$ summand contributes $\delta_{i,i} z_i + \zeta_{i,i} z_i^2 = (\delta_{i,i} + \zeta_{i,i}) z_i$ to the degree-1 singleton $\{i\}$.
   - *Formalization & counterexample*: `Papers.arxiv_2405_07979.not_hasLowOrderInteractions_one_quadraticNeighborCount` (`LiteratureModels.lean`) exhibits $\Gamma(k) = k^2$ on the complete digraph on `Fin 3`, proving `HasNeighborhoodInterference` and `monomialCoeff G Y 0 {1, 2} = 2 ≠ 0` (hence `¬ HasLowOrderInteractions G Y 1`). The affine repair $\Gamma(k) = a + b k$ is proved in `hasLowOrderInteractions_one_affineNeighborCount`, and the exact $j = i$ contribution $c_{i, \{i\}} = (\sum_{j \in \mathcal{N}_i} \gamma_{j,i}) + \delta_{i,i} + \zeta_{i,i}$ is proved in `hasLowOrderInteractions_two_edgeInteractionModel`.

2. **Block-normalized Moore–Penrose inversion for general cluster-level designs (`3_estimator.tex:268-288`, `lem:gcr_pi_design`, `eq:inverse_design_GCR`)**:
   - *Source text*: Lemma 1 (`lem:gcr_pi_design`, `3_estimator.tex:268-273`) asserts without invertibility or equal-block-height assumptions that for any cluster-level design $\mathbf{w} \in \{0,1\}^m$,
     $$\big(\mathbb{E}[\tilde{\mathbf{z}}_i \tilde{\mathbf{z}}_i^\intercal]^\dagger\big)_{S, T} = \frac{1}{M_i^\beta(\mathcal{C}(S)) \cdot M_i^\beta(\mathcal{C}(T))} \big(\mathbb{E}[\tilde{\mathbf{w}}_i \tilde{\mathbf{w}}_i^\intercal]^\dagger\big)_{\mathcal{C}(S), \mathcal{C}(T)},$$
     inferring $(A B)^\dagger = B^\dagger A^\dagger$ for $D_i \mathbb{E}[\tilde{\mathbf{w}}_i \tilde{\mathbf{w}}_i^\intercal] D_i^\intercal$ in `eq:inverse_design_GCR`.
   - *Discrepancy*: The factorization $\mathbb{E}[\tilde{\mathbf{z}}_i \tilde{\mathbf{z}}_i^\intercal] = D_i \mathbb{E}[\tilde{\mathbf{w}}_i \tilde{\mathbf{w}}_i^\intercal] D_i^\intercal$ only satisfies $(D_i W_i D_i^\intercal)^\dagger = (D_i^\intercal)^\dagger W_i^\dagger D_i^\dagger$ when $W_i = \mathbb{E}[\tilde{\mathbf{w}}_i \tilde{\mathbf{w}}_i^\intercal]$ is invertible or commutes with $D_i^\intercal D_i$ (`pinv_designMatrix_map_clusterToUnit_eq_iff_commute` in `ClusterDesign.lean`). In particular, it fails under singular completely randomized cluster designs $\mathrm{CRD}(k)$ when block heights $M_i^\beta(\mathcal{U})$ are unequal.
   - *Formalization & counterexample*: `Papers.arxiv_2405_07979.not_pinv_designMatrix_crd_counterexample` (`ClusterDesign.lean`) proves this fails on `Fin 3` with $G = \top$, $\mathcal{C} = \{\{0, 1\}, \{2\}\}$, $\beta = 1$, and $\mathrm{CRD}(1)$, where block heights are $1, 2, 1$. The invertible case (`IsUnit W_i`) is proved unconditionally in `pinv_designMatrix_map_clusterToUnit_of_isUnit` and covers all Bernoulli $\mathrm{GCR}(\mathcal{C}, p)$ designs (`0 < p < 1`) as well as $\mathrm{CRD}(k)$ with $|\mathcal{C}(\mathcal{N}_i)| < m$.

3. **Bernoulli GCR bias bound parameter range and unit averaging (`1_intro.tex:17-19`, `thm:onesummary`; `4_bias.tex:47-53`, `cor:gcr_bias_bound`, `eq:gcr_bias_bound`)**:
   - *Source text*: Corollary 2 (`cor:gcr_bias_bound`, `4_bias.tex:47-53`) and Theorem 1 (`thm:onesummary`, `1_intro.tex:17-19`) state $|\mathbb{E}[\widehat{\mathrm{TTE}}_\beta] - \mathrm{TTE}| \leq \|\mathbf{x}_i^{>\beta}\|_1 \leq \|\mathbf{c}_i^{>\beta}\|_1$ without restricting $p \in (0, 1/2]$ and with an unbound unit index $i$ on the right-hand side instead of averaging over $i \in [n]$.
   - *Discrepancy*:
     1. When $p > 1/2$, the factor $\frac{1-p}{p}$ is less than $1$, so the binomial weights in `eq:mat_times_psi_1` can become negative or exceed $1$, and the bound fails even when all units are identical.
     2. Even for $0 < p \leq 1/2$, choosing a unit $i$ whose $\mathbf{c}_i^{>\beta} = 0$ while other units have nonzero higher-order coefficients violates $|\mathbb{E}[\widehat{\mathrm{TTE}}_\beta] - \mathrm{TTE}| \leq \|\mathbf{c}_i^{>\beta}\|_1$; the valid bound averages over all units $i$.
   - *Formalization & counterexamples*:
     - `Papers.arxiv_2405_07979.not_bias_tteHat_gcrMeasure_le_of_p_gt_half` (`BiasAndHT.lean`) gives a `Fin 3` example with $p = 9/10$, $\beta = 1$, $\beta^* = 3$, and $\|\mathbf{x}_i^{>\beta}\|_1 = \|\mathbf{c}_i^{>\beta}\|_1 = 1$ for all $i$, where $|\mathbb{E}[\widehat{\mathrm{TTE}}_1] - \mathrm{TTE}| = 143/100 > 1$.
     - `Papers.arxiv_2405_07979.not_bias_tteHat_gcrMeasure_le_single_unit_counterexample` (`BiasAndHT.lean`) gives a `Fin 2` example with $p = 1/3$ where unit $0$ has $\|\mathbf{c}_0^{>1}\|_1 = 0$ while $|\mathbb{E}[\widehat{\mathrm{TTE}}_1] - \mathrm{TTE}| > 0$.
     - The repaired unit-averaged inequality for $0 < p \leq 1/2$ is proved in `abs_bias_tteHat_gcrMeasure_le` (`BiasAndHT.lean`) and `gcr_summary_of_isSymmetric` (`Summary.lean`).

4. **Variance proxy $\gamma_i^2$ range $p \in (0, 1/2]$ (`5_variance.tex:79-85`, `lem:gamma_bound`, `eq:gamma_bound_gcr`, `a1_proof_details.tex:166`)**:
   - *Source text*: Lemma 3 (`lem:gamma_bound`, `5_variance.tex:79-85`) states $\gamma_i^2 \leq 2 \min(p^{-|\mathcal{C}(\mathcal{N}_i)|}, |\mathcal{C}(\mathcal{N}_i)|^\beta p^{-\beta})$ for $\mathbf{z} \sim \mathrm{GCR}(\mathcal{C}, p)$ without requiring $p \leq 1/2$ (or replacing $p$ by $\min(p, 1 - p)$). Additionally, `a1_proof_details.tex:166` writes $\gamma_i \leq \dots$ on the left-hand side of the bound for $\gamma_i^2$.
   - *Discrepancy*: For $p > 1/2$, $\gamma_i^2$ is symmetric under $p \leftrightarrow 1 - p$ and grows with $(1 - p)^{-1}$, exceeding $2 \min(p^{-|\mathcal{C}(\mathcal{N}_i)|}, |\mathcal{C}(\mathcal{N}_i)|^\beta p^{-\beta})$.
   - *Formalization & counterexample*: `Papers.arxiv_2405_07979.not_gammaParam_sq_gcrMeasure_le_of_p_gt_half` (`Variance.lean`) evaluates `Fin 1`, $G = \top$, $\mathcal{C} = \perp$, $\beta = 1$, $p = 9/10$, obtaining $\gamma_0^2 = 100/9 > 20/9$. Both the $0 < p \leq 1/2$ bound (`gammaParam_sq_gcrMeasure_le`) and the $0 < p < 1$ symmetric bound with $\min(p, 1 - p)$ (`gammaParam_sq_gcrMeasure_le_min_prob`) are proved in `Variance.lean`.

5. **Out-degree vs. in-degree on directed interference graphs (`1_intro.tex:20-25`, `thm:onesummary`; `5_variance.tex:92-102`, `thm:pi_gcr`, `var_bd_GCR_simplified`)**:
   - *Source text*: Theorem 1 (`1_intro.tex:20-25`) and Corollary 3 (`thm:pi_gcr`, `5_variance.tex:97-101`) bound the variance by $\frac{2 B^2 C N d_{\max}}{n} \min(p^{-C}, C^\beta p^{-\beta})$, where $d_{\max} = \max_i |\mathcal{N}_i|$ is the maximum in-neighborhood size (`2_model.tex:17`), without assuming undirectedness / symmetry of $G$.
   - *Discrepancy*: The proof (`5_variance.tex:106`) counts ordered pairs $(i, j)$ with $\mathcal{C}(\mathcal{N}_i) \cap \mathcal{C}(\mathcal{N}_j) \neq \varnothing$ by fixing $i$, picking a cluster $K \in \mathcal{C}(\mathcal{N}_i)$, picking $u \in K$, and scanning units $j$ with $u \in \mathcal{N}_j$. The number of such $j$ is the out-degree $|\{j : u \in \mathcal{N}_j\}|$ of $u$, bounded by $\max_u d_{\mathrm{out}}(u)$ (`maxOutDegree G`), not by the in-degree bound $d_{\max}$ (`maxInDegree G`). On a directed star where one hub $0$ influences $64$ leaves (`inDegree = 2` for every vertex, `outDegree 0 = 65`), all $65^2$ pairs share $\{0\} \in \mathcal{C}(\mathcal{N}_i) \cap \mathcal{C}(\mathcal{N}_j)$.
   - *Formalization & counterexample*: `Papers.arxiv_2405_07979.not_variance_tteHat_gcrMeasure_le_maxInDegree_directed_star` (`Variance.lean`) constructs the reflexive directed star on `Fin 65` with singleton clusters, $p = 1/2$, $\beta = 1$, $B = 1$, $C = 2$, $N = 1$, $d_{\max} = \mathrm{maxInDegree}(G) = 2$, and $Y_i(\mathbf{z}) = z_0$, proving $\mathrm{Var}(\widehat{\mathrm{TTE}}_1) \geq 1/2 > 32/65 = \frac{2 B^2 C N d_{\max}}{n} \min(p^{-C}, C^\beta p^{-\beta})$. The valid general digraph bound using `maxOutDegree G` (`variance_tteHat_gcrMeasure_simplified_le_maxOutDegree`) and the symmetric-graph recovery using `maxInDegree G` (`variance_tteHat_gcrMeasure_simplified_le_of_isSymmetric`) are proved in `Variance.lean` and `Summary.lean`.

6. **Normalization by $1/n$ in Example 2 (`5_variance.tex:127-129`)**:
   - *Source text*: Example 2 (`5_variance.tex:127-129`) states on $n = 3$, $\beta^* = 2$, $p = 1/2$, singleton clusters, $c_{i, S} = 1$ ($|S| = 1$), $c_{i, S} = -1$ ($|S| = 2$) that $\Pr(\widehat{\mathrm{TTE}}_2 = 0) = 1/4$, $\Pr(\widehat{\mathrm{TTE}}_2 = \pm 6) = 3/8$, and $\mathrm{Var}(\widehat{\mathrm{TTE}}_2) = 27$.
   - *Discrepancy*: Those numbers omit the $1/n = 1/3$ factor in the definition of $\widehat{\mathrm{TTE}}_2$ (`eq:tte_hat`): the normalized estimator $\widehat{\mathrm{TTE}}_2$ takes $0$ with probability $1/4$ and $\pm 2$ each with probability $3/8$, giving variance $3$, while the unnormalized sum $3 \widehat{\mathrm{TTE}}_2$ takes $0$ and $\pm 6$ with variance $27$.
   - *Formalization*: `Papers.arxiv_2405_07979.example2_horvitzThompson_and_tteHat` (`HorvitzThompsonGeneral.lean`) proves both the exact probabilities/variance `3` for `tteHat` and the unnormalized values `±6` / variance `27` for `3 * tteHat`.

7. **Population size $n$ written for cluster count $m$ in CRD formulas (`a2_CRD.tex:52-61, 139, 221`)**:
   - *Source text*: `a2_CRD.tex:52-61` (the $3 \times 3$ cluster design matrix) writes $n$ in the denominators instead of $m = |\mathcal{C}|$, `a2_CRD.tex:139` (`lem:pi_crd_form`) writes $(n - |\mathcal{C}(\mathcal{N}_i)|)$ in the invertible-regime denominator instead of $(m - |\mathcal{C}(\mathcal{N}_i)|)$ (also missing a closing absolute-value bar in `a2_CRD.tex:167`), and `a2_CRD.tex:221, 232` write $n=2$ / $d_i=n$ instead of $m=2$ / $|\mathcal{C}(\mathcal{N}_i)| = m$.
   - *Discrepancy*: The factor $m - |\mathcal{C}(\mathcal{N}_i)|$ is required whenever $m \neq n$ (any non-trivial clustering); using $n - |\mathcal{C}(\mathcal{N}_i)|$ biases the estimator even when $|\mathcal{C}(\mathcal{N}_i)| < m$ for every unit.
   - *Formalization & counterexample*: `Papers.arxiv_2405_07979.crd_n_vs_m_counterexample` (`CRDBias.lean`) constructs a `Fin 3` ($n = 3$) instance with $m = 2$ clusters $\{\{0, 1\}, \{2\}\}$, $k = 1$, and $|\mathcal{C}(\mathcal{N}_i)| = 1 < m$ for all $i$, proving $\mathbb{E}[\widehat{\mathrm{TTE}}_1] = 1 = \mathrm{TTE}$ while the $n - |\mathcal{C}(\mathcal{N}_i)|$ variant has expectation $1/2 \neq 1$.

8. **Order-$C^2$ vs. $C^3$ scaling in CRD variance proxy and bound (`a2_CRD.tex:301-312, 355-361`, `lem:unit_crd_gamma`, `cor:crd_var_bound`)**:
   - *Source text*: Before Lemma 10 (`lem:unit_crd_gamma`, `a2_CRD.tex:301-312`), the appendix defines $\gamma_i = \sqrt{|\mathcal{C}_i^1| \cdot \psi_i^\intercal \mathbb{E}[\tilde{\mathbf{w}}_i \tilde{\mathbf{w}}_i^\intercal]^\dagger \psi_i}$, introducing an extra factor $|\mathcal{C}_i^1| = |\mathcal{C}(\mathcal{N}_i)| + 1$ relative to the general definition $\gamma_i^2 = \theta_i^\intercal \mathbb{E}[\tilde{\mathbf{z}}_i \tilde{\mathbf{z}}_i^\intercal]^\dagger \theta_i$ in Section 5.1 (`5_variance.tex:13`), which propagates into the $C^3$ bound in Corollary 4 (`cor:crd_var_bound`, `a2_CRD.tex:359`). (Additionally, `a2_CRD.tex:93` writes $\mathbf{A}_{d_i}$ for $\mathbf{A}_{|\mathcal{C}(\mathcal{N}_i)|}$ and Case 2 of the deferred proof of `lem:crd_var_neg_corr` in `a3_CRD_proofs.tex` contains minor typographic slips.)
   - *Formalization*: `CRDVariance.lean` proves both the exact formula with the `(|\mathcal{C}(\mathcal{N}_i)| + 1)` factor (`card_mul_clusterGammaParam_sq_crd_eq`), the tight `clusterGammaParam` formula without that factor (`clusterGammaParam_sq_crd_of_lt`, `clusterGammaParam_sq_crd_of_eq`), and both the tighter $C^2$ and appendix $C^3$ variance bounds (with `maxOutDegree G` on general digraphs and `maxInDegree G` when `G.IsSymmetric` as in item 5).

## Source & Attribution

- **Title**: *Low-order outcomes and clustered designs: combining design and analysis for causal inference under network interference*
- **Author(s)**: Matthew Eichhorn, Samir Khan, Johan Ugander, Christina Lee Yu
- **Copyright**: Copyright © 2026 Matthew Eichhorn, Samir Khan, Johan Ugander, Christina Lee Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07979 (`arXiv:2405.07979v5`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, examples, and remarks from the source archive (`arXiv:2405.07979v5`) are formalized without `sorry` and proved purely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem`s or conjecture hypotheses.

Sections 6–8 (`6_practitioner.tex`, `7_experiments.tex`, `8_conclusion.tex`) and the final simulation subsection (`a2_CRD.tex:375-386`) describe practical clustering heuristics, empirical simulation plots on synthetic and real-world networks, and concluding discussion, and contain no additional mathematical theorems; the mathematical content of Sections 1–5 and Appendices A.1–A.3 is formalized completely across the 14 modules below. Minor source discrepancies discovered during formalization (missing `p ≤ 1/2` and unit-averaging hypotheses, `maxOutDegree` vs. `maxInDegree` on general directed graphs, singular `CRD` block-inversion counterexamples, and `n` vs. `m` typos) are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Canonical Carriers & Dependencies

- Interference digraph: `Digraph V` (`Mathlib.Combinatorics.Digraph.Basic`, `PaperLib.Combinatorics.Digraph.Basic`)
- Low-order subset families: `Finset.powersetCardLe` (`PaperLib.Combinatorics.SetFamily.Trace`)
- Clusterings: `Finpartition (Finset.univ : Finset V)` (`Mathlib.Order.Partition.Finpartition`, `TauCeti.Order.Partition.Finpartition`)
- Moore–Penrose pseudoinverse: `Matrix.pinv` (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`)
- Experimental design distributions, covariance, and correlation bounds: `Measure (V → Bool)`, `ProbabilityTheory.bernoulliMeasure`, `Measure.uniformOfFinset`, `ProbabilityTheory.variance`, `ProbabilityTheory.covariance`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.abs_covariance_le_sqrt_variance_mul` (`PaperLib.Statistics.Dependence.Correlation`)
- `ℓ¹` and `ℓ²` norms: `WithLp.toLp 1`, `WithLp.toLp 2` (`Mathlib.Analysis.Normed.Lp.PiLp`, `Mathlib.Analysis.InnerProductSpace.PiL2`)

## Module Map

- `Papers/arxiv_2405_07979.lean` — Root module re-exporting all 14 formalization modules.
- `Papers/arxiv_2405_07979/Defs.lean` — Interference neighborhoods/degrees, Assumptions 1–3, Möbius exposure/monomial expansions, low-order feature vectors, and total treatment effect (`2_model.tex`).
- `Papers/arxiv_2405_07979/LiteratureModels.lean` — Section 2.1 Remark 1 outcome models (linear neighbor-count, affine neighbor-count, incoming-edge pairwise interaction, motif models, and quadratic counterexample).
- `Papers/arxiv_2405_07979/EstimatorDefs.lean` — General design matrix, normal equation solutions, `cHat`, `unitEst`, `tteHat`, `gammaParam`, and `tteHorvitzThompson` (`3_estimator.tex`).
- `Papers/arxiv_2405_07979/ClusterDefs.lean` — Cluster neighborhoods, block heights, cluster reduction matrix `clusterTransformMatrix`, cluster design/estimator definitions, `gcrMeasure`, `crdClusterMeasure`, and `crdGcrMeasure`.
- `Papers/arxiv_2405_07979/ClusterDesign.lean` — Block-height binomial identity, Example 1, Lemma 1 (`lem:gcr_pi_design`) for invertible/commuting designs, and the singular `CRD(1)` counterexample.
- `Papers/arxiv_2405_07979/BernoulliGCR.lean` — Explicit Bernoulli GCR pseudoinverse formula (`eq:pseudo_entry`), cross-order product expansions (`eq:mat_prod_term`, `eq:mat_times_psi_1`), and Lemma 2 (`lem:pi_gcr_est_form`).
- `Papers/arxiv_2405_07979/HorvitzThompsonGeneral.lean` — Unbiasedness of `tteHorvitzThompson`, full-order (`β ≥ d_max`) equivalence, Lemma 5 (`lem:ht_gcr_est_form`), and Example 2 (`5_variance.tex`).
- `Papers/arxiv_2405_07979/GeneralBounds.lean` — Theorem 2 (`thm:bias_bound_general`), column-space unbiasedness, Remark 2 (`integral_sq_sub_sq_le_variance_unitEst`, `mul_gammaParam_sq_le_integral_unitEst_sq`), Theorem 3 (`thm:tte_var_bound`), and cluster-reduced variance bounds.
- `Papers/arxiv_2405_07979/BiasAndHT.lean` — Bernoulli GCR Corollary 1 (`cor:gcr_unbiased`), Corollary 2 (`cor:gcr_bias_bound`) with counterexamples, GCR full-order HT equivalence, and Remark 3 (`rem:gcr_pi_better`).
- `Papers/arxiv_2405_07979/Variance.lean` — GCR neighborhood independence iff disjoint cluster neighborhoods, Lemma 3 (`lem:gamma_bound`), Lemma 4 (`lem:quadratic_form_sum`), Corollary 3 (`thm:pi_gcr`), and the directed-star `maxInDegree` counterexample.
- `Papers/arxiv_2405_07979/Summary.lean` — Theorem 1 (`thm:onesummary`) for general directed and symmetric graphs plus a joint `Fin 6` intended-domain witness.
- `Papers/arxiv_2405_07979/CRDDesign.lean` — Completely randomized GCR (`CRD(k)`) moments, determinant Lemma 6 (`lem:crd_det`), and explicit pseudoinverse estimator Lemma 7 (`lem:pi_crd_form`, `a2_CRD.tex`).
- `Papers/arxiv_2405_07979/CRDBias.lean` — Column-space obstruction Example 3, Lemma 8 (`lem:crd_bias`), and the `n` vs. `m` counterexample.
- `Papers/arxiv_2405_07979/CRDVariance.lean` — Lemma 9 (`lem:crd_var_neg_corr`), Lemma 10 (`lem:unit_crd_gamma`), Corollary 4 (`cor:crd_var_bound`) in both `C^2` and `C^3` forms, and a joint `Fin 6` intended-domain witness.
