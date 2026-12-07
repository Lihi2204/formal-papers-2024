# Large Cuts in Hypergraphs via Energy (`arXiv:2410.01682`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eero Räty and István Tomon, *Large Cuts in Hypergraphs via Energy*,
covering every formalizable theorem, proposition, lemma, corollary, claim, conjecture, and
construction in the compiled source `main.tex` (lines 1–727,
stopping at `\end{document}`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Large cuts in hypergraphs via energy*
- **Author(s)**: EERO RÄTY, ISTVÁN TOMON
- **Copyright**: Copyright © 2025 EERO RÄTY, ISTVÁN TOMON (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01682 (`arXiv:2410.01682v2`); DOI: https://doi.org/10.1017/s0305004125000362; Mathematical Proceedings of the Cambridge Philosophical Society (Rank #84)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open conjectures**: The three Section 6 conjectures are formalized as `Prop` predicates —
  `Papers.arxiv_2410_01682.RatyTomonDegreeSurplusConjecture`,
  `TauCeti.UniformHypergraph.CFKSCutSurplusConjecture`, and
  `TauCeti.UniformHypergraph.LinearCutSurplusConjecture` — and are assumed only as explicit
  hypotheses in the conditional reduction theorems in `ConcludingRemarks.lean`.
- **Source version metadata**: `NOTICE` records
  `Publication Date: 2025-05-13` and unversioned `arXiv ID: 2410.01682` without a `vN` revision
  tag (`arxiv_metadata.json` and `SOURCE_LICENSE.txt` are not present in the staged source folder).
- **Statement discrepancies**:
  - Section 2.1 (`\label{lemma:underlying}`, lines 259–272) has a factor-`2` inversion in its
    second inequality, refuted by `not_lemma_underlying_second_ineq_unrepaired` on $K_3^{(3)}$;
  - Section 3 (line 315) and Section 5 (line 526) equate unordered-edge graph surplus
    $\mathrm{sp}(G)$ (line 307) with ordered-pair matrix surplus $\mathrm{sp}(A)$ (line 313), where
    in fact $\mathrm{sp}(A) = 2\,\mathrm{sp}(G)$ (`surplus_two_eq_half_cutSurplus`), refuted by
    `not_surplus_eq_cutSurplus_completeGraphThree` on $K_3$ and absorbed cleanly into
    `surplus_two_ge_energy_div_log` and `gStar_induce_surplus_ge`.
  See [Formalization Notes](#formalization-notes) for full details and repaired statements.
- **Shared mathematical carriers**: Definitions and theorems are formulated directly on canonical
  hypergraph, matrix-energy, and concentration types (`TauCeti.UniformHypergraph`,
  `MultiHypergraph`, `Matrix.cutSurplus`, `Matrix.sdpSurplus`, `Matrix.IsHermitian.energy`,
  `Matrix.oliveira_matrix_bernstein_norm`, `MultiplicativeChernoff`, and
  `TauCeti.Analysis.Matrix.Eigenvalues`).

## Section-to-Module Mapping

| Source section / label (`main.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| §1 `\label{thm:main_cut}` & §5 (L124–127, L561–591, Claims 1–2) | `DegreeCodegreeCuts.lean` | `surplus_three_ge_rpow_three_fifths_div_log_sq_explicit`, `exists_const_surplus_three_ge_rpow_three_fifths_div_log_sq`, `exists_kCutCard_three_ge`, `uniformHypergraph_surplus_three_ge`, `uniformHypergraph_kCutCard_three_ge` |
| §1 `\label{thm:main_cut_linear}` (L131–134) | `DegreeCodegreeCuts.lean` | `exists_const_surplus_three_ge_rpow_three_fourths_div_log_sq_of_linear`, `exists_kCutCard_three_ge_of_linear`, `uniformHypergraph_surplus_three_linear`, `uniformHypergraph_kCutCard_three_linear`, `exists_linear_three_witness` |
| §1 `\label{thm:main}` & §5 `\label{lemma:main_cut}` (L140–143, L481–538, Fig. 1) | `InducedMaxCutSetup.lean`, `InducedMaxCut.lean` | `surplus_three_pos_of_edges_pos`, `surplus_three_ge_div_sqrt_deg_codeg_of_induce_explicit`, `exists_const_surplus_three_ge_div_sqrt_deg_codeg_of_induce`, `exists_kCutCard_three_ge_of_induce`, `exists_inducedMaxCut_witness` |
| §5 `\label{thm:cut_codegree}` (L542–556) | `DegreeCodegreeCuts.lean` | `surplus_three_ge_rpow_three_fourths_div_codeg_explicit`, `exists_const_surplus_three_ge_rpow_three_fourths_div_codeg`, `exists_degreeCodegree_witness` |
| §1 & §5 `\label{thm:rk}` (L152–157, L595–599) | `UniformRGraphCuts.lean` | `exists_const_surplus_rk_ge_rpow_three_fifths`, `uniformHypergraph_surplus_rk_ge`, `uniformHypergraph_kCutCard_rk_ge`, `exists_const_surplus_rk_ge_rpow_three_fourths_of_linear`, `uniformHypergraph_surplus_rk_linear`, `uniformHypergraph_kCutCard_rk_linear`, `exists_uniformFour_witness`, `exists_linear_four_witness` |
| §2 `\label{Weyl}` & Cauchy interlacing (L184–198) | `SurplusAndEnergy.lean` | `weyl_eigenvalues_add_le`, `le_weyl_eigenvalues_add`, `eigenvalue_abs_sub_le_l2_opNorm`, `cauchy_interlacing_submatrix`, `l2_opNorm_submatrix_le` |
| §2.1 `\label{lemma:m/n}`, `\label{lemma:surplus>n}` (L225–247) | `TwoCutExcess.lean`, `CFKSBasicBounds.lean` | `twoCutExcess_ge_edges_div_verts`, `twoCutExcess_ge_nonIsolatedVerts`, `exists_const_surplus_ge_card_edges_div_card_verts`, `surplus_ge_card_verts_of_no_isolated_explicit`, `exists_const_surplus_ge_card_verts_of_no_isolated` |
| §2.1 `\label{lemma:surplus_sum}`, `\label{lemma:underlying}` (L252–272) | `CutsAndUnderlying.lean` | `surplus_sum_induce_le`, `surplus_r_sub_one_le_two_mul_r_mul_surplus_r`, `surplus_underlying_pred_eq_two_mul_surplus`, `surplus_underlying_le_two_mul_surplus`, `surplus_underlying_le_four_mul_r_mul_surplus`, `not_lemma_underlying_second_ineq_unrepaired` |
| §2.2 `\label{sect:prob}`, `\label{lemma:construction}` (L274–299) | `ProbabilisticConstruction.lean` | `exists_uniformHypergraph_linear_regime`, `exists_uniformHypergraph_linear_regime_maxDegree`, `exists_uniformHypergraph_almost_linear_tightness`, `exists_linear_regime_parameter_witness`, `not_lemma_construction_at_one` |
| §3 `\label{sect:energy}` (`equ:quadratic2`, `equ:semidefinite`, `lemma:groth`, `equ:matrix`, `cor:surplus_energy`, `lemma:energy_additive`, L301–381) | `SurplusAndEnergy.lean` | `surplus_two_eq_half_cutSurplus`, `completeGraphThree_surplus_values`, `not_surplus_eq_cutSurplus_completeGraphThree`, `cutSurplus_eq_sSup_Icc`, `sdpSurplus_eq_gram`, `symmQuadSDPSup_eq_gram`, `symmQuad_grothendieck_le_mul_log`, `sdpSurplus_le_mul_log`, `energy_div_four_le_sdpSurplus`, `energy_div_log_le_cutSurplus`, `surplus_two_ge_energy_div_log`, `energy_add_le` |
| §4 `\label{sect:colored}` (`lemma:matrix_concentration`, `lemma:colored_sampling`, `lemma:large_energy`, `lemma:ultimate`, L383–474) | `ColoredSampling.lean` | `Matrix.oliveira_matrix_bernstein_norm`, `colored_sampling_opNorm_tail_of_pos`, `colored_sampling_opNorm_tail`, `expected_energy_sub_sampled_ge_explicit`, `expected_energy_sub_sampled_ge`, `expected_cutSurplus_add_sampled_ge_explicit`, `expected_cutSurplus_add_sampled_ge`, `exists_colored_sampling_regime_witness` |
| §6 Concluding remarks (L601–619) | `ConcludingRemarks.lean` | `RatyTomonDegreeSurplusConjecture`, `ratyTomonDegreeSurplusConjecture_iff_forall_type`, `cfksCutSurplusConjecture_iff_toMultiHypergraph`, `linearCutSurplusConjecture_iff_maxPairCodegree_le_one`, `cfks_linear_bound_of_linearCutSurplusConjecture`, `cfks_rk_of_ratyTomonDegreeSurplusConjecture` |

## Formalization Notes

Formalized source: `main.tex` (lines 1–727, up to `\end{document}`),
from Eero Räty and István Tomon, *Large cuts in hypergraphs via energy*, `arXiv:2410.01682`
(published 2025-05-13, *Mathematical Proceedings of the Cambridge Philosophical Society*,
DOI: `10.1017/s0305004125000362`, CC BY 4.0). The staged source folder contains
`main.tex` and `NOTICE`
(`arxiv_metadata.json` and `SOURCE_LICENSE.txt` are absent), where `NOTICE` records
`Publication Date: 2025-05-13` and unversioned `arXiv:2410.01682` without an explicit `vN`
revision tag.

### 1. Factor-`2` inversion in `\label{lemma:underlying}` (Section 2.1, lines 259–272)

- **Compiled source location**: `main.tex`, lines 259–272.
- **Source statement**: For an $r$-multigraph $H$ and its underlying $(r - 1)$-multigraph $H'$,
  line 261 states:
  $$2r\,\mathrm{sp}_r(H) \geq \mathrm{sp}_{r-1}(H) \geq 2\,\mathrm{sp}_{r-1}(H').$$
- **Discrepancy**:
  - The first inequality $2r\,\mathrm{sp}_r(H) \geq \mathrm{sp}_{r-1}(H)$ holds as stated.
  - In the second inequality (lines 269–271), each $(r-1)$-cut hyperedge $e$ of $H$ contains exactly
    two $(r-1)$-element subsets that are $(r-1)$-cut edges in $H' = H.\mathrm{underlying}\,(r-1)$
    (and non-cut hyperedges of $H$ contribute zero cut edges to $H'$). Hence the cut counts obey
    $$e_{H'}(V_1,\dots,V_{r-1}) = 2\,e_H(V_1,\dots,V_{r-1})$$
    rather than $e_H(V_1,\dots,V_{r-1}) = 2\,e_{H'}(V_1,\dots,V_{r-1})$.
    (Line 270 also omits the factor of $2$ in front of the expectation term
    $\frac{(r-1)!}{(r-1)^{r-1}} e(H')$ and prints $(r-1)!$ in place of $(r-1)^{r-1}$ in the
    denominator of the resulting $e(H)$ term.)
  - Consequently, $\mathrm{mc}_{r-1}(H') = 2\,\mathrm{mc}_{r-1}(H)$ and
    $$\mathrm{sp}_{r-1}(H') = 2\,\mathrm{sp}_{r-1}(H),$$
    inverting the stated factor of $2$ between $\mathrm{sp}_{r-1}(H)$ and $\mathrm{sp}_{r-1}(H')$.
    Combining $\mathrm{sp}_{r-1}(H') = 2\,\mathrm{sp}_{r-1}(H)$ with
    $\mathrm{sp}_{r-1}(H) \leq 2r\,\mathrm{sp}_r(H)$ yields
    $\mathrm{sp}_{r-1}(H') \leq 4r\,\mathrm{sp}_r(H)$ instead of
    $\mathrm{sp}_{r-1}(H') \leq r\,\mathrm{sp}_r(H)$; every downstream $\Omega_r(\cdot)$ result in
    Theorem `\label{thm:rk}` remains unaffected up to the $r$-dependent constant.
- **Compiling Lean counterexample** (`Papers/arxiv_2410_01682/CutsAndUnderlying.lean`):
  - `completeTripleFin3_surplus_values` and `not_lemma_underlying_second_ineq_unrepaired` evaluate
    on `H := MultiHypergraph.completeTripleFin3` ($K_3^{(3)}$, a $3$-uniform hypergraph on $3$
    vertices with $1$ hyperedge), where `H.surplus 3 2 = 1 / 4` and
    `(H.underlying 2).surplus 2 2 = 1 / 2`, refuting
    `2 * (H.underlying 2).surplus 2 2 ≤ H.surplus 3 2`.
- **Repaired Lean statements** (`Papers/arxiv_2410_01682/CutsAndUnderlying.lean`):
  - `kCutCard_underlying_pred_eq_two_mul`: `(H.underlying (r - 1)).kCutCard (r - 1) c = 2 * H.kCutCard (r - 1) c`
  - `maxKCut_underlying_pred_eq_two_mul`: `(H.underlying (r - 1)).maxKCut (r - 1) = 2 * H.maxKCut (r - 1)`
  - `surplus_underlying_pred_eq_two_mul_surplus`: `(H.underlying (r - 1)).surplus (r - 1) (r - 1) = 2 * H.surplus r (r - 1)`
  - `surplus_underlying_le_two_mul_surplus`: `(H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤ 2 * H.surplus r (r - 1)`
  - `surplus_r_sub_one_le_two_mul_r_mul_surplus_r`: `H.surplus r (r - 1) ≤ 2 * (r : ℝ) * H.surplus r r`
  - `underlying_surplus_chain` and `surplus_underlying_le_four_mul_r_mul_surplus`:
    `(H.underlying (r - 1)).surplus (r - 1) (r - 1) ≤ 4 * (r : ℝ) * H.surplus r r`

### 2. Factor-`2` mismatch between graph surplus and ordered-pair matrix surplus (Section 3, line 315; Section 5, line 526)

- **Compiled source location**: `main.tex`, Section 3
  (`\label{sect:energy}`, lines 307–315) and Section 5 (proof of `\label{lemma:main_cut}`,
  line 526).
- **Source statement**: Line 315 states $\mathrm{sp}(G) = \mathrm{sp}(A)$ when $A$ is the adjacency
  matrix of a multi-graph $G$, and line 526 states $\mathrm{sp}(\mathbf{G}^*[V]) = \mathrm{sp}(M + \mathbf{B})$
  where $M + \mathbf{B}$ is the adjacency matrix of $\mathbf{G}^*[V]$.
- **Discrepancy**:
  - Line 307 expresses the multi-graph surplus via a sum over unordered edges:
    $$\mathrm{sp}(G) = \max_{x \in \{-1, 1\}^V} -\frac{1}{2} \sum_{uv \in E(G)} x(u)x(v),$$
    whereas line 313 defines the matrix cut surplus via a sum over
    ordered pairs $(i, j) \in [n]^2$:
    $$\mathrm{sp}(A) = \max_{x \in \{-1, 1\}^n} -\frac{1}{2} \sum_{i, j \in [n]} A(i, j)x(i)x(j).$$
  - Because each undirected edge $\{u, v\}$ contributes twice to the ordered-pair sum
    ($A(u, v) + A(v, u) = 2$), the two quantities obey
    $$\mathrm{sp}(A) = 2\,\mathrm{sp}(G) \qquad \text{and} \qquad \mathrm{sp}(M + \mathbf{B}) = 2\,\mathrm{sp}(\mathbf{G}^*[V]).$$
    Consequently, both equalities on lines 315 and 526 fail whenever $\mathrm{sp}(G) > 0$
    (respectively $\mathrm{sp}(\mathbf{G}^*[V]) > 0$). Downstream $\Omega(\cdot)$ inequalities in
    Corollary `\label{cor:surplus_energy}` (abstract, line 110) and Theorem `\label{lemma:main_cut}`
    / `\label{thm:main}` remain valid up to the constant factor $1/2$.
- **Compiling Lean counterexample** (`Papers/arxiv_2410_01682/SurplusAndEnergy.lean`):
  - `completeGraphThree_surplus_values` and `not_surplus_eq_cutSurplus_completeGraphThree` evaluate
    on `G := MultiHypergraph.completeGraphThree` ($K_3$, a $2$-uniform hypergraph on $3$ vertices
    with $3$ edges), verifying `G.IsUniform 2`, `0 < G.surplus 2 2`, `G.surplus 2 2 = 1 / 2`, and
    `G.adjMatrix.cutSurplus = 1`, refuting `G.surplus 2 2 = G.adjMatrix.cutSurplus`.
- **Repaired Lean statements**:
  - `surplus_two_eq_half_cutSurplus`: `G.surplus 2 2 = G.adjMatrix.cutSurplus / 2`
    (`Papers/arxiv_2410_01682/SurplusAndEnergy.lean`)
  - `surplus_two_ge_energy_div_log`:
    `(1 / 480 : ℝ) * (G.isHermitian_adjMatrix.energy / Real.log (#G.verts : ℝ)) ≤ G.surplus 2 2`,
    absorbing the exact `1 / 2` factor (`1 / 480 = (1 / 2) * (1 / 240)`)
    (`Papers/arxiv_2410_01682/SurplusAndEnergy.lean`)
  - `gStar_induce_surplus_ge`:
    `(1 / 2 : ℝ) * (M + sampledAdjMatrix ...).cutSurplus ≤ (gStar H v₀ (X_in ∪ X_out)).surplus 2 2`
    (`Papers/arxiv_2410_01682/InducedMaxCutSetup.lean`)
