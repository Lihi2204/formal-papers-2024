# Orbits of the Hyperoctahedral Group as Euclidean Designs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Orbits of the hyperoctahedral group as Euclidean designs*
- **Author(s)**: Béla Bajnok
- **Copyright**: Copyright © 2024 Béla Bajnok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04023 (`arXiv:2406.04023v1`); *J. Algebraic Combinatorics*, v. 2 (2007), pp. 375–397
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes all definitions, propositions, lemmas, theorems, corollaries, classification tables, and concrete examples of `arXiv:2406.04023v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction & Main Statements)**:
  Euclidean $t$-designs (Definition 1), Hausdorff sphere surface area and spherical averages, maximum strength, antipodality, the hyperoctahedral group $H = W(B_n)$, generalized regular hyperoctahedra $\mathcal{I}_k^n$ and their partition of $\{-1, 0, 1\}^n$, scaled unions $\mathcal{X}(J)$, property $G$, the $H$-invariant design characterization (**Theorem 6**), the strength and weight-existence classification for $|R| \le 3$ and $|J| \le 3$ (**Theorem 3**), the maximum strength table $\tau(p, j)$ (**Corollary 4**), the Delsarte–Seidel Fisher-type bound (**Theorem 7**), tight Euclidean designs (**Definition 8**), introductory tight designs for $t = 1$ and $t = 3$, and the three new families of antipodal tight Euclidean designs (**Corollary 9**).
- **Section 2 (Harmonic Polynomials over $\mathbb{R}^n$)**:
  The Neumaier–Seidel harmonic criterion (**Proposition 10**), Rodrigues-normalized Gegenbauer (ultraspherical) polynomials and the explicit basis $\Phi_s^n$ of $\mathrm{Harm}_s(\mathbb{R}^n)$ (**Proposition 11**), the reflection decomposition into fully even and partially odd harmonics (**Proposition 13**), the dimension formula $\dim \mathrm{FEvenHarm}_s(\mathbb{R}^n) = \binom{n + s/2 - 2}{n - 2}$ (Equation (5)), the full-symmetry design reduction (**Proposition 14**), explicit bases $F_2, F_4, F_6, F_8$ of $\mathrm{FEvenHarm}_s(\mathbb{R}^n)$ for $s \in \{2, 4, 6, 8\}$, and Vandermonde's convolution identity (Equation (6)).
- **Section 3 (Designs Supported by Generalized Hyperoctahedra)**:
  Exact orbit sums over $\mathcal{I}_k^n$, strength bounds $3 \le \tau \le 7$ (**Proposition 15**), the Euclidean $5$-design classification (**Proposition 16**), the algebraic identities and root-separation inequalities (**Lemma 18**), and the Euclidean $7$-design classification (**Proposition 17**).
- **Section 4 (Tight Euclidean Designs and Other Examples)**:
  Explicit $5$- and $7$-design constructions (**Proposition 19**), the proof of **Corollary 4**, the complete $n = 3$ and $n = 4$ strength/cardinality classifications (including spherical `S` and tight `T` designs, as well as counterexamples and repairs for the printed $n = 4$ table entries at $J = \{2, 3, 4\}$ and $J = \{1, 2, 3, 4\}, p = 1$), the bridge to `Quadrature.IsSphericalDesign` instantiated on the minimal-norm $D_4$ and $D_4^*$ spherical $5$-designs, and **Corollary 9** (including $\rho = r$ non-tightness and special parameter specializations).

Minor typographical and arithmetic discrepancies in `arXiv:2406.04023v1` (with compiling counterexamples and repaired theorems) are documented under [Formalization Notes](#formalization-notes) below.

## Module Map

| Module | Source Reference (`arXiv:2406.04023v1`) | Main Declarations |
|---|---|---|
| `Papers.arxiv_2406_04023` | Umbrella export | Re-exports all 15 modules below |
| `Papers.arxiv_2406_04023.Defs` | Sec. 1 & 2 (Def. 1, Def. 5, `G(k₁, k₂)`) | `sphereSurfaceArea`, `sphereAverage`, `IsEuclideanDesign`, `HasMaxStrength`, `IsAntipodal`, `hyperoctahedralGroup`, `genHyperoctahedron`, `hyperoctUnion`, `polyG`, `HasPropertyG`, `StrictMonoEmb`, `embedMonotone`, `evalVec_embedMonotone`, `polyF42`–`polyF84` |
| `Papers.arxiv_2406_04023.GegenbauerBasis` | Sec. 2 (Prop. 11) | `ultrasphericalPoly_eval_eq_rodrigues`, `ultrasphericalPoly_degree_roots_parity`, `harm2Re`, `harm2Im`, `polyFactorG`, `gegenbauerBasis`, `prop_AABB` |
| `Papers.arxiv_2406_04023.HarmonicCriteria` | Sec. 2 (Prop. 10, Prop. 13, Eq. (5), Prop. 14) | `prop_FH`, `IsFullyEvenPoly`, `FEvenHarm`, `prop_HA`, `finrank_fEvenHarm`, `prop_ABBB` |
| `Papers.arxiv_2406_04023.ExplicitBasesLow` | Sec. 2 ($s \in \{2, 4\}$) | `embedMonotone_mem_harmonicSubmodule`, `embedMonotone_isFullyEvenPoly`, `card_strictMonoEmb`, `basisFEvenHarm2`, `coe_basisFEvenHarm2_apply`, `basisFEvenHarm4`, `coe_basisFEvenHarm4_apply` |
| `Papers.arxiv_2406_04023.ExplicitBasesHigh` | Sec. 2 ($s \in \{6, 8\}$) | `basisFEvenHarm6`, `coe_basisFEvenHarm6_inl_apply`, `coe_basisFEvenHarm6_inr_apply`, `basisFEvenHarm8`, `coe_basisFEvenHarm8_inl_inl_apply`–`coe_basisFEvenHarm8_inr_inr_apply` |
| `Papers.arxiv_2406_04023.TheoremFJ` | Sec. 1 & 2 (**Theorem 6**, Eq. (6)) | `isEuclideanDesign_iff_of_fullySymmetric`, `theorem_FJ`, `vandermonde_eq_CB` |
| `Papers.arxiv_2406_04023.OrbitSums` | Sec. 3 (orbit sums of $f_{4,2}, f_{6,3}, f_{8,2}$) | `sum_genHyperoctahedron_polyF42`, `sum_genHyperoctahedron_polyF63`, `sum_genHyperoctahedron_polyF82` |
| `Papers.arxiv_2406_04023.OrbitReduction` | Sec. 3 (**Proposition 15**) | `prop_BBBB_three_design`, `prop_BBBB_not_nine_design` |
| `Papers.arxiv_2406_04023.SymmetricHarmonics` | Sec. 3 (harmonic orbit reductions) | `sum_genHyperoctahedron_harmonic_four`, `sum_genHyperoctahedron_harmonic_six` |
| `Papers.arxiv_2406_04023.HyperoctahedralOrbits` | Sec. 1 & 3 (**Proposition 16**, **Lemma 18**, **Proposition 17**, **Theorem 3**) | `isEuclideanDesign_hyperoctUnion_five_iff`, `prop_L_card_one`, `prop_L_card_ge_two`, `prop_L_pair_one_n`, `lemma_LEM_det`, `lemma_LEM_cyclic`, `lemma_LEM_ineq`, `isEuclideanDesign_hyperoctUnion_seven_iff`, `prop_HHA_card_one`, `prop_HHA_card_two`, `prop_HHA_card_three_R1`, `prop_HHA_card_three_R2`, `prop_HHA_card_three_R3`, `theorem_GGA` |
| `Papers.arxiv_2406_04023.FisherBound` | Sec. 1 & 4 (**Theorem 7**, **Definition 8**) | `homSpaceDim`, `delsarteBoundN`, `theorem_FB`, `IsTightEuclideanDesign`, `delsarteBoundN_3_2_5`, `delsarteBoundN_3_3_7`, `delsarteBoundN_4_2_7` |
| `Papers.arxiv_2406_04023.OrbitExamples` | Sec. 1 & 4 (**Proposition 19**, **Corollary 4**) | `normSpectrum_hyperoctUnion`, `prop_KL`, `cor_GGB` |
| `Papers.arxiv_2406_04023.TightDesigns` | Sec. 1 & 4 (**Corollary 9**, spherical bridge, $t = 1, 3$ & $n = 4$ examples) | `isEuclideanDesign_unitSphere_iff_isSphericalDesign`, `d4_minimal_isSphericalDesign`, `d4_dual_minimal_isSphericalDesign`, `antipodalPair_tight_one_design`, `scaledAxes_tight_three_design`, `octahedron_tight_three_design`, `n4_full_J_seven_iff_R2`, `n4_full_J_seven_iff_R3`, `cor_FG_1`, `cor_FG_2`, `cor_FG_3`, `cor_FG`, `cor_FG_eq_radii` |
| `Papers.arxiv_2406_04023.LatticeShells` | Sec. 1 & 4 ($D_4$ / $D_4^*$ minimal-norm lattice shells) | `d4EuclideanLattice`, `minNorm_d4EuclideanLattice`, `shell_d4EuclideanLattice_eq_genHyperoctahedron`, `d4_lattice_minShell_isSphericalDesign`, `minNorm_dual_d4EuclideanLattice`, `shell_dual_d4EuclideanLattice_eq_hyperoctUnion`, `d4_dual_lattice_minShell_isSphericalDesign`, `cor_FG_3_d4_lattice_decomposition` |
| `Papers.arxiv_2406_04023.LowDimTables` | Sec. 4 ($n = 3, 4$ tables, spherical designs & table repairs) | `HasSubsetDesignStrength`, `IsMaxSubsetDesignStrength`, `n3_card_table`, `n3_maxStrength_table`, `n3_singleton_spherical_three_design`, `n4_card_table`, `n4_maxStrength_table`, `n4_spherical_designs`, `n4_234_table_counterexamples`, `n4_234_maxStrength`, `n4_full_J_p1_seven_counterexample`, `n4_full_J_seven_iff_R1`, `n4_full_J_p1_maxStrength` |

## Formalization Notes

All source citations below refer to `main.tex` (`arXiv:2406.04023v1`). Each minor typographical or arithmetic discrepancy below has a compiling counterexample and a repaired theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Gegenbauer Parameter Bound $\alpha > -1$ vs. $\alpha > -1 / 2$ (`main.tex` lines 475–476)**:
   - *Source statement*: Section 2 (`main.tex:475-476`) defines $P_s^\alpha$ for $\alpha > -1$ via the Rodrigues formula and states that $P_s^\alpha$ has degree $s$ and $s$ distinct roots in $(-1, 1)$.
   - *Note*: In Jacobi notation $P_s^\alpha = P_s^{(\alpha - 1/2, \alpha - 1/2)}$, the non-degeneracy threshold for $s \ge 1$ is $\alpha > -1/2$. At $\alpha = -1/2 > -1$ and $s = 1$, $P_1^{-1/2}$ vanishes identically. All instances in Proposition 11 satisfy $\alpha = m_{k+1} + (n - k - 2)/2 \ge 0 > -1/2$.
   - *Lean declarations*: Counterexample `Papers.arxiv_2406_04023.ultrasphericalPoly_neg_half_counterexample`; repaired theorems `Papers.arxiv_2406_04023.ultrasphericalPoly_eval_eq_rodrigues` and `Papers.arxiv_2406_04023.ultrasphericalPoly_degree_roots_parity` in `Papers/arxiv-2406.04023/GegenbauerBasis.lean`.

2. **Binomial Coefficient Expansion of $\sum_{x \in \mathcal{I}_k^n} f_{8,2}(x)$ (`main.tex` line 646)**:
   - *Source statement*: In the proof of Proposition 15 (2) (`main.tex:646`), the orbit sum of $f_{8,2}$ is written as $2^k [2\binom{n-1}{k-1} - 28 \cdot 2\binom{n-2}{k-2} + 70 \cdot 2\binom{n-2}{k-2}]$.
   - *Note*: Counting all four sign pairs $(x_{i_1}, x_{i_2}) \in \{\pm 1\}^2$ gives $2^k (2\binom{n-1}{k-1} + 14\binom{n-2}{k-2})$ for $2 \le k \le n$ (and $2^k \cdot 2\binom{n-1}{k-1}$ for $k = 1$). Both are strictly positive for $1 \le k \le n$, so Proposition 15 (2) holds unchanged.
   - *Lean declarations*: Counterexample `Papers.arxiv_2406_04023.sum_genHyperoctahedron_polyF82_tex_counterexample` ($n = 3, k = 2$: sum $72$ vs. $352$); repaired theorems `Papers.arxiv_2406_04023.sum_genHyperoctahedron_polyF82` and `Papers.arxiv_2406_04023.sum_genHyperoctahedron_polyF82_pos` in `Papers/arxiv-2406.04023/OrbitSums.lean`.

3. **Reciprocal Ratio in Proposition 16 (2) (`main.tex` line 659)**:
   - *Source statement*: Proposition 16 (2) (`main.tex:659`) states that $(\mathcal{X}(\{1, n\}), w)$ is a Euclidean $5$-design if and only if $(w_1 / w_n)(r_1^4 / r_n^4) = n^2 / 2^n$.
   - *Note*: Substituting $k = 1$ and $k = n$ into Equation (7) (`main.tex:669`) yields $4 w_1 r_1^4 - 4 w_n r_n^4 (2^n / n^2) = 0$, so the exact condition is the reciprocal ratio $(w_1 / w_n)(r_1^4 / r_n^4) = 2^n / n^2$ (for $n = 4$, both equal $1$, so the $D_4^*$ example at `main.tex:1021` is unaffected).
   - *Lean declarations*: Counterexample `Papers.arxiv_2406_04023.prop_L_pair_one_n_counterexample` ($n = 3, r_1 = r_3 = 1, w_1 = 9, w_3 = 8$); repaired theorem `Papers.arxiv_2406_04023.prop_L_pair_one_n` in `Papers/arxiv-2406.04023/HyperoctahedralOrbits.lean`.

4. **Subscript Typo in Lemma 18 (3)(b) (`main.tex` line 733)**:
   - *Source statement*: For $1 \le k_1 < k_2 < k_3 < k_4 \le n$ with $G(k_2, k_3) \le 0$, Lemma 18 (3)(b) (`main.tex:733`) prints "$p_2 > 0$ and $p_3 < 0$".
   - *Note*: From part (3)(a) ($k_2 < \frac{n+2}{3} < k_3$), the signs apply to $p_{k_2} > 0$ and $p_{k_3} < 0$ rather than $p_2$ and $p_3$.
   - *Lean declarations*: Counterexample `Papers.arxiv_2406_04023.lemma_LEM_ineq_index_counterexample` ($n = 21, (k_1, k_2, k_3, k_4) = (1, 4, 20, 21)$) in `Papers/arxiv-2406.04023/TightDesigns.lean`; repaired theorem `Papers.arxiv_2406_04023.lemma_LEM_ineq` in `Papers/arxiv-2406.04023/HyperoctahedralOrbits.lean`.

5. **Additional $r_2 \in \{r_3, r_4\}$ Solutions in the $n = 4, J = \{1, 2, 3, 4\}, p = 3$ Remark (`main.tex` line 999)**:
   - *Source statement*: In the discussion of the $n = 4$ table (`main.tex:999`), the text states that for $J = \{1, 2, 3, 4\}$ and $p = 3$ concentric spheres, Euclidean $7$-designs exist "if and only if, $r_3 < r_1 = r_2 < r_4$ or $r_4 < r_1 = r_2 < r_3$".
   - *Note*: Since $p_2 = 0$ for $n = 4$, whenever $r_3 < r_1 < r_4$ or $r_4 < r_1 < r_3$, the three radii $\{r_1, r_3, r_4\}$ are already pairwise distinct, so $p = |R| = 3$ holds for any $r_2 \in \{r_1, r_3, r_4\}$ with $w_2 = u_2 / u_{0,2} > 0$.
   - *Lean declarations*: Counterexample `Papers.arxiv_2406_04023.n4_full_J_seven_R3_counterexample`; repaired theorem `Papers.arxiv_2406_04023.n4_full_J_seven_iff_R3` in `Papers/arxiv-2406.04023/TightDesigns.lean`.

6. **Reciprocal Parameter $\rho = \sqrt{8 / 3}$ vs. $\rho = \sqrt{3 / 8}$ in the Closing Remarks (`main.tex` line 1056)**:
   - *Source statement*: In the closing remarks (`main.tex:1056-1057`), the text states that setting $r = 1$ and $\rho = \sqrt{8 / 3}$ in Corollary 9 (2) gives $\mathcal{X} = \mathcal{I}_1^3 \cup \mathcal{I}_2^3 \cup \frac{1}{2} \mathcal{I}_3^3$ with weights $w_2 = \frac{1}{10} w$ and $w_3 = \frac{8}{5} w$.
   - *Note*: From $\rho = \sqrt{(5 r_3^2 - 3 r_1^2) / 2}$ (`main.tex:1043`) with $r_1 = 1$ and $r_3 = \sqrt{3} / 2$, the corresponding parameter is $\rho = \sqrt{3 / 8}$ (whereas $\rho = \sqrt{8 / 3}$ yields $r_3 / \sqrt{3} = \sqrt{5} / 3$, $w_2 = \frac{512}{3375} w$, and $w_3 = \frac{2187}{10000} w$).
   - *Lean declarations*: Counterexample `Papers.arxiv_2406_04023.cor_FG_2_remark_rho_counterexample`; repaired theorem `Papers.arxiv_2406_04023.cor_FG_2_remark_sqrt_three_eighths` in `Papers/arxiv-2406.04023/TightDesigns.lean`.

7. **Maximum Achievable Strength for $n = 4, J = \{2, 3, 4\}$ (`main.tex` lines 1015–1017)**:
   - *Source statement*: In the $n = 4$ table (`main.tex:1015-1017`), column $J = \{2, 3, 4\}$ prints maximum achievable strength $\tau = 5$ for $p = 1$, $p = 2$, and $p = 3$ concentric spheres.
   - *Note*: Since $(n + 2) / 3 = 2$ for $n = 4$ and $\min \{2, 3, 4\} = 2$, there is no $k_1 \in \{2, 3, 4\}$ with $k_1 < 2$ ($p_2 = 0, p_3 = -3, p_4 = -8$). By Proposition 16 (2) (or directly Equation (7)), $(\mathcal{X}(\{2, 3, 4\}), w)$ is never a Euclidean $5$-design for any $p \in \{1, 2, 3\}$, any positive radii $r_k > 0$, or any positive weights $w_k > 0$; its true maximum strength is $\tau = 3$ for all $p \in \{1, 2, 3\}$.
   - *Lean declarations*: Counterexamples `Papers.arxiv_2406_04023.n4_234_table_counterexamples` ($p = 1, 2, 3$); repaired theorems `Papers.arxiv_2406_04023.n4_universal_three_design_families` and `Papers.arxiv_2406_04023.n4_234_maxStrength` in `Papers/arxiv-2406.04023/LowDimTables.lean`.

8. **Maximum Achievable Strength for $n = 4, J = \{1, 2, 3, 4\}, p = 1$ (`main.tex` line 1015)**:
   - *Source statement*: In the $n = 4$ table (`main.tex:1015`), column $J = \{1, 2, 3, 4\}$, row $p = 1$ prints maximum achievable strength $\tau = 5$.
   - *Note*: On a single sphere $r_1 = r_2 = r_3 = r_4 > 0$, the three Euclidean $7$-design equations (Equation (11)) reduce to $3 w_1 = 4 w_3 + 3 w_4$ and $27 w_2 = 16 w_3 + 27 w_4$, which admit positive solutions for any $w_3, w_4 > 0$ (for example, $r \equiv 1$ with $(w_1, w_2, w_3, w_4) = (11/4, 7/3, 9/16, 2)$). Hence the true maximum achievable strength at $p = 1$ is $\tau = 7$. (Additionally, in the same row `main.tex:1015`, column $J = \{1, 2, 4\}$ prints `7` without the `S` superscript, although equal radii and constant weights $w_1 = w_2 = w_4 > 0$ achieve strength $7$ and form a $48$-point spherical $7$-design.)
   - *Lean declarations*: Counterexample `Papers.arxiv_2406_04023.n4_full_J_p1_seven_counterexample`; repaired theorems `Papers.arxiv_2406_04023.n4_full_J_seven_iff_R1`, `Papers.arxiv_2406_04023.n4_full_J_exists_seven_R1`, and `Papers.arxiv_2406_04023.n4_full_J_p1_maxStrength` (and `Papers.arxiv_2406_04023.n4_triple_124_constWeight_hasMaxStrength_seven`) in `Papers/arxiv-2406.04023/LowDimTables.lean`.
