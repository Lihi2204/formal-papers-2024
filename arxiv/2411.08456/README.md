# The Sylvester Question in $\mathbb{R}^d$: Convex Sets with a Flat Floor (`arXiv:2411.08456v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean-François Marckert and Ludovic Morin,
*The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor*,
`arXiv:2411.08456v2` (2024).

## Formalization Notes

This file records localized mathematical discrepancies identified in the compiled LaTeX source
`arkiv_version.tex` of Jean-François Marckert and Ludovic Morin,
*The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor* (`arXiv:2411.08456v2`).
All main theorems (`theo:Prism`, `theo:CCSF`, `theo:tri`, `pro:q`, `theo:para`, `theo:dfreghrtu`,
`theo:upp`, `theo:dqgrh`, and `Y_n ≤ ℓ_n`) hold as stated and are proved under standard Lean
axioms; each discrepancy below admits an adjusted formulation under which all downstream results follow.

---

### 1. Non-Convex Remark after Theorem `theo:Prism` (`arkiv_version.tex:408-410`, `arXiv:2411.08456v2`)

**Compiled claim**: The remark states that $Q_K(2) \le Q_{\mathrm{UnitPrism}}(2)$ remains valid
even when $K$ is not convex, specifically for $K = \bigcup_{z \in F} \{z\} \times [0, G(z)]$
under the sole hypothesis that $G$ is measurable and $\int_F G(z)\,dz = 1$.

**Discrepancy**: The Efron-type formula $Q_K(2) = 1 - 2\mathbb{E}[\mathrm{Vol}_d(\mathrm{CH}(\{U\} \cup F))]$
used in Section 2.1.1 relies on the inclusion $\mathrm{CH}(\{U\} \cup F) \subseteq K$, which
requires convexity of $K$. When $K$ is non-convex,
$\mathbb{P}(U_2 \in \mathrm{CH}(\{U_1\} \cup F) \mid U_1) = \mathrm{Vol}_d(K \cap \mathrm{CH}(\{U_1\} \cup F))$
can be strictly smaller than $\mathrm{Vol}_d(\mathrm{CH}(\{U_1\} \cup F))$, allowing $Q_K(2)$
to exceed $Q_{\mathrm{UnitPrism}}(2) = 1 - 1/d$.

**Formal counterexample & repair** (strictly under standard Lean axioms):
- Counterexample: `Papers.arxiv_2411_08456.counterexample_nonconvex_remark`
  (`MultidimQ2SubPrism.lean`) constructs a measurable two-spike function $G \ge 0$ on $[0, 1]$
  with $\int_0^1 G = 1$ whose non-convex hypograph $K$ satisfies $Q_K(2) > 1/2 = Q_{\mathrm{UnitPrism}}(2)$.
- Adjusted formulation: `Papers.arxiv_2411_08456.integral_sq_bound_measurable`
  (`MultidimQ2SubPrism.lean`) proves that for any integrable $G : F \to \mathbb{R}$ with
  $G^2$ integrable and $\int_F G = 1$, the integral inequality
  $1 - \frac{1}{d}\int_F G(z)^2\,dz \le 1 - \frac{1}{d}$ holds without convexity (though the
  left-hand side equals $Q_K(2)$ only when $K$ is convex).

---

### 2. Boundary Case $n = 0$ of Theorem `theo:peigne` (`arkiv_version.tex:682-686`, `arXiv:2411.08456v2`)

**Compiled claim**: Theorem `theo:peigne` states that for any $G \in \mathcal{C}$ and any
$n \ge 0$,
$$Q^G_n = \sum_{m=0}^{n-1} \binom{n-1}{m} \int_0^1 G(t)\, Q^{NL(t)}_m Q^{NR(t)}_{n-1-m} |L(t)|^m |R(t)|^{n-1-m}\,dt.$$
Additionally, the display for $R(t)$ at `arkiv_version.tex:665` prints $G(1) - G(t)$ instead of
$0 - G(t)$ for the segment $S_2 = [(t, G(t)), (1, 0)]$ defined at `arkiv_version.tex:662`
(as confirmed by $|L(t)| + |R(t)| = 1 - G(t)/2$ at `arkiv_version.tex:668`).

**Discrepancy**: At $n = 0$, the sum $\sum_{m=0}^{-1}$ is empty and evaluates to $0$, whereas
$Q^G_0 = 1$ (as used in the paper itself at `arkiv_version.tex:726, 749, 770`, where $p_0 = 1$
is stated separately and the recursion is applied for $n \ge 1$).

**Formal counterexample & repair** (strictly under standard Lean axioms):
- Counterexample: `Papers.arxiv_2411_08456.counterexample_theo_peigne_zero`
  (`TwoDimDecomp.lean`) proves $Q^G_0 = 1 \neq 0$ for every $G \in \mathcal{C}$.
- Adjusted formulation: `Papers.arxiv_2411_08456.theo_peigne` (`TwoDimDecomp.lean`) proves the
  decomposition identity for all $G \in \mathcal{C}$ and all $n \ge 1$ (with `Q2D_zero` giving
  $Q^G_0 = 1$ and $R(t)$ defined above $S_2 = [(t, G(t)), (1, 0)]$). All downstream 2D results
  (`theo_tri`, `pro_q`, `theo_para`) follow without modification.

---

### 3. Omitted Decreasing Concave-Chain Hypothesis in Lemmas `lem:boundsg` and `lem:relationqes` (`arkiv_version.tex:896-898, 914-922`, `arXiv:2411.08456v2`)

**Compiled claim**: The statement of Lemma `lem:boundsg` (`arkiv_version.tex:896-898`) assumes
only that $(1,0), (a(z_1), \pi_3(z_1)), \dots, (a(z_n), \pi_3(z_n))$ are in 2D convex position
in $[0, 1] \times [0, 3]$, and lines `914-915` similarly define $\beta_1(n)$ and $\beta_2(n)$
using unconstrained 2D convex position with $(1, 0)$, followed by Lemma `lem:relationqes`
($Q_P(n) \ge \beta_1(n)$, $Q_M(n) \ge \beta_2(n)$).

**Discrepancy**: In 2D, any three non-collinear points are in convex position. Consequently,
without the monotonicity and concave-chain condition that the authors explicitly assume in the
proof of Lemma `lem:boundsg` (`arkiv_version.tex:902`: "$a_i$ non increasing, non negative, and
the $(a_i, h_i)$ form a convex chain") and use in Figure `calc1` and the recursion of Theorem
`theo:dfreghrtu` (`arkiv_version.tex:939-948`), both literal statements fail at $n = 2$:
a lower point $z_1$ with small $F$-radius $a(z_1)$ and a higher point $z_2$ with larger
$F$-radius $a(z_2)$ can place $z_1$ strictly inside $\mathrm{CH}(F \times \{0\} \cup \{z_2\})$,
and the unconstrained 2D convex-position probability under $g_2$ at $n = 2$ equals $1 > 1/2 = Q_M(2)$.

**Formal counterexamples & repairs** (strictly under standard Lean axioms):
- Counterexample to literal Lemma `lem:boundsg`:
  `Papers.arxiv_2411_08456.counterexample_lem_boundsg_literal` (`ThreeDimMountainGauge.lean`)
  gives an explicit 2-point configuration inside the unit mountain over $F = [-1/2, 1/2]^2$
  satisfying all literal hypotheses of Lemma `lem:boundsg` whose lifts fail 3D convex position
  with $F$.
- Counterexample to literal Lemma `lem:relationqes`:
  `Papers.arxiv_2411_08456.counterexample_lem_relationqes_literal`
  (`ThreeDimMountainMeasures.lean`) proves that at $n = 2$ the unconstrained 2D convex-position
  probability under $g_2$ is $1$, strictly exceeding $Q_M(2)$.
- Adjusted formulations & downstream theorem:
  `Papers.arxiv_2411_08456.lem_boundsg_repaired` (`ThreeDimMountainGauge.lean`) and
  `Papers.arxiv_2411_08456.lem_relationqes` (`ThreeDimMountainMeasures.lean`) formalize the
  decreasing concave-chain event `IsValid2DChain` matching `arkiv_version.tex:902` and
  Figure `calc1`, establishing `beta2_eq_ySeq` ($\beta_2(n) = Y_n$) and Theorem `theo:dfreghrtu`
  (`Papers.arxiv_2411_08456.theo_3d_mountain_lower_bound`, $Q_M(n) \ge Y_n$) verbatim.

## Source & Attribution

- **Title**: *The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor*
- **Author(s)**: Jean-François Marckert, Ludovic Morin
- **Copyright**: Copyright © 2024 Jean-François Marckert, Ludovic Morin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08456 (`arXiv:2411.08456v2`, submitted 2024-11-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, and theorem in `arkiv_version.tex` (`arXiv:2411.08456v2`) is formalized inside `namespace Papers.arxiv_2411_08456` on canonical `EuclideanSpace ℝ (Fin d)`, `convexHull ℝ`, and `MeasureTheory.volume` carriers, reusing Brunn–Minkowski from `TauCeti` (`TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic`) and Raney's Cycle Lemma from `PaperLib` (`PaperLib.Combinatorics.LatticePath.CycleLemma`).

- **Open conjecture**: The paper's 2D conjecture for $n \ge 3$ (`arkiv_version.tex:454-457`) is formalized as a `Prop` definition `Papers.arxiv_2411_08456.TwoDFloorConjecture` (not assumed by any theorem).
- **Repaired minor source discrepancies**: Three localized discrepancies in `arXiv:2411.08456v2` (the non-convex remark at `arkiv_version.tex:408-410`, the `n = 0` boundary case of Theorem `theo:peigne` at `arkiv_version.tex:682-686`, and the missing non-increasing concave-chain hypothesis in the literal statements of Lemmas `lem:boundsg` and `lem:relationqes` at `arkiv_version.tex:896-898, 914-922`) are documented in [Formalization Notes](#formalization-notes), with formal counterexamples to the literal claims and proofs of the sharp amended statements and all downstream theorems.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2411_08456.lean` | Root umbrella re-exporting all modules |
| `Papers/arxiv_2411_08456/Defs.lean` | Core definitions (`IsValidFloor`, `IsFloor`, `SubPrism`, `CCSF`, `UnitPrism`, `Mountain`, `IsUnitMountain`, `InConvexPositionWithFloor`, `Q`, `QFloor`, `Layer`, `layerVol`, `belowVol`, `maxHeight`, `Conca`, `hypograph`, `Q2D`, `tSeq`, `qSeq`, `pSeq`, `TwoDFloorConjecture`, `ySeq`, `uSeq`, `lSeq`, `stdTetra`), supporting hyperplanes, closedness, and affine invariance (`Q_image_affineEquiv`) |
| `Papers/arxiv_2411_08456/MultidimQ2Aux.lean` | Layer Fubini identities, mountain slices and volumes, unit prism membership |
| `Papers/arxiv_2411_08456/MultidimQ2Efron.lean` | Efron-type identity, Lemma `eq:QL`, exact values of `Q_UnitMountain(2)` and `Q_UnitPrism(2)` |
| `Papers/arxiv_2411_08456/MultidimQ2SubPrism.lean` | Top function `topFun`, SubPrism upper bound, 2D `Q2D_two_eq`, Remark `L408-410` counterexample and sharp integral bound |
| `Papers/arxiv_2411_08456/MultidimQ2.lean` | Lemma `lem:zgthehgzfed` (via Brunn–Minkowski), Lemma `lem:concl`, Theorem `theo:Prism`, Theorem `theo:CCSF` |
| `Papers/arxiv_2411_08456/TwoDimDecompBase.lean` | 2D hypograph volume, `leftDom`/`rightDom`, `leftArea`/`rightArea`, `normLeft`/`normRight` |
| `Papers/arxiv_2411_08456/TwoDimDecompGeom.lean` | Affine reduction on `leftDom`/`rightDom` and geometric convex-position equivalence |
| `Papers/arxiv_2411_08456/TwoDimDecompParam.lean` | Vertical parameterization and max-$V_i$ integral identity for `Q2D` |
| `Papers/arxiv_2411_08456/TwoDimDecomp.lean` | Theorem `theo:peigne` (`n ≥ 1`) and `n = 0` boundary counterexample |
| `Papers/arxiv_2411_08456/TwoDimShapesComb.lean` | Beta integral, Vandermonde square identity, `{+2, -1}` Cycle Lemma and first-passage convolution, parabola recurrence |
| `Papers/arxiv_2411_08456/TwoDimShapes.lean` | Theorem `theo:tri` (`t_n`), Proposition `pro:q` (`q_n`), Theorem `theo:para` (`p_n`) |
| `Papers/arxiv_2411_08456/TwoDimSecondProof.lean` | Section 3.3 mountain mixture representation (`mountain_mixture_representation`) and second proof of `Q_K(2) ≥ 1/3` |
| `Papers/arxiv_2411_08456/ThreeDimMountainGauge.lean` | Floor Minkowski gauge `fRadius`, `IsValid2DChain`, repaired `lem:boundsg` and literal counterexample |
| `Papers/arxiv_2411_08456/ThreeDimMountainMeasures.lean` | Densities `g_1, g_2`, radial pushforwards, repaired `lem:relationqes` and literal counterexample |
| `Papers/arxiv_2411_08456/ThreeDimMountain.lean` | Colored-zone self-similarity, `beta2_eq_ySeq`, Theorem `theo:dfreghrtu` |
| `Papers/arxiv_2411_08456/TetraBasics.lean` | Standard tetrahedron characterization, volume, Beta and Dirichlet simplex integrals, parameterization |
| `Papers/arxiv_2411_08456/TetraReduction.lean` | Max-$V_i$ reduction `Q_stdTetra_eq_cond` (`Q_T(n) = Q'_T(1, n - 1)`) and product-measure splitting |
| `Papers/arxiv_2411_08456/TetraUpper.lean` | Sub-tetrahedra `T_1(q), T_2(q)` and Theorem `theo:upp` (`Q_T(n) ≤ u_n`) |
| `Papers/arxiv_2411_08456/ThreeDimTetrahedron.lean` | Inscribed sub-tetrahedra `T'_1(q), T'_2(q)`, supporting-plane non-interference, Theorem `theo:dqgrh` (`Q_T(n) ≥ ℓ_n`), and `ySeq_le_lSeq` (`Y_n ≤ ℓ_n`) |

## Paper-to-Lean Result Index

| Paper Item (`arkiv_version.tex`) | Lean Declaration (`Papers.arxiv_2411_08456.*`) |
| --- | --- |
| Definitions 1–4 (`L327, L333, L343, L387`) | `IsFloor`, `IsSubPrism`, `SubPrism`, `CCSF`, `Mountain`, `IsUnitMountain` |
| Theorem `theo:Prism` (`L396-406`) | `theo_prism` |
| Remark (`L408-410`) | `counterexample_nonconvex_remark`, `integral_sq_bound_measurable` (see `## Formalization Notes`) |
| Theorem `theo:CCSF` (`L411-415`) | `theo_ccsf` |
| Conjecture (`L454-457`) | `TwoDFloorConjecture` |
| Lemma `eq:QL` (`L515-518`) | `lemma_eq_QL`, `Q_two_eq_one_sub_two_expect_height` |
| Lemma `lem:concl` (`L576-580`) | `lemma_concl` |
| Lemma `lem:zgthehgzfed` (`L581-591`) | `lemma_zgthehgzfed`, `concaveOn_layerVol_rpow` |
| Theorem `theo:peigne` (`L682-686`) | `theo_peigne` (`n ≥ 1`), `counterexample_theo_peigne_zero` (see `## Formalization Notes`) |
| Theorem `theo:tri` (`L722-724`) | `theo_tri`, `theo_tri_all` |
| Proposition `pro:q` (`L745-747`) | `pro_q` |
| Theorem `theo:para` (`L764-766`) | `theo_para` |
| Cycle Lemma (`L794-797`) | `card_hittingPaths`, `pathCountQ_convolution` |
| Section 3.3 second proof (`L831-862`) | `mountain_mixture_representation`, `integral_sq_le_four_thirds_of_mem_conca`, `Q2D_two_ge_one_third_second_proof` |
| Theorem `theo:dfreghrtu` (`L870-875`) | `theo_3d_mountain_lower_bound` |
| Lemma `lem:boundsg` (`L896-898`) | `lem_boundsg_repaired`, `counterexample_lem_boundsg_literal` (see `## Formalization Notes`) |
| Lemma `lem:relationqes` (`L917-922`) | `lem_relationqes`, `counterexample_lem_relationqes_literal` (see `## Formalization Notes`) |
| Theorem `theo:upp` (`L966-974`) | `theo_tetra_upper_bound` |
| Theorem `theo:dqgrh` & `Y_n ≤ ℓ_n` (`L1048-1057`) | `theo_tetra_lower_bound`, `ySeq_le_lSeq` |
