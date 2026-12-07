# OliVier: an Oil and Vinegar based cryptosystem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, cryptosystem specification, algebraic rank
properties, inclusion-exclusion fall-degree formulas, and parameter/efficiency analyses of
*OliVier: an Oil and Vinegar based cryptosystem* by Antonio Corbo Esposito, Rosa Fera, and
Francesco Romeo (`arXiv:2405.08375v1`, `arXiv:2405.08375v1`). All declarations in this directory
compile in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *OliVier: an Oil and Vinegar based cryptosystem*
- **Author(s)**: Antonio Corbo Esposito, Rosa Fera, Francesco Romeo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.08375 (`arXiv:2405.08375v1`); arXiv math.AC (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

OliVier is a multivariate quadratic public-key encryption scheme over $\mathbb{F}_2$ whose public
key $\mathcal{P} = (p_1, \dots, p_{n+u})$ masks $n$ hidden Oil-and-Vinegar (OV) equations
$g_i(x) = f_i(S x)$ ($1 \le i \le n$, with $v \ll n$ vinegar variables and $o = n - v$ oil
variables) by adding random $\mathbb{F}_2$-linear combinations $\sum_{j=1}^u \lambda_{ij} q_j(x)$ of
$u$ auxiliary fully quadratic polynomials $q_1, \dots, q_u$, and appends $p_{n+j} = q_j$ as the
remaining $u$ components.

This formalization covers all mathematical sections of the preprint (`Sections 2–8`):

1. **Graded field-equation rings, syzygies, OV polynomials, polar forms, and Macaulay matrices**
   ([`Defs.lean`](Papers/arxiv_2405_08375/Defs.lean)): constructs $S_q = F[x_1, \dots, x_n]/(x_1^q, \dots, x_n^q)$ and its
   degree-$d$ graded components, proves $\dim_F (S_2)_d = \binom{n}{d}$ via the squarefree monomial
   basis, defines homogeneous syzygy quotients $\mathrm{Syz}(\mathcal{F})_d / T(\mathcal{F})_d$ and
   `firstFallDegree`, characterizes Oil-and-Vinegar polynomials (`eq:OV`), constructs the normalized
   symmetric $\mathbb{F}_2$-bilinear polar form (`eq:polar`), and defines Macaulay matrices $M_d$.
2. **MinRank and Support Minors** ([`SupportMinors.lean`](Papers/arxiv_2405_08375/SupportMinors.lean)): proves the rank-$r$
   matrix factorization equivalence, vanishing and bilinear Laplace expansion of $(r + 1)$-minors
   of stacked row matrices $C_j$, sign-free specialization over $\mathbb{F}_2$, and minimal
   punctured width $n' = 2r + 2$ (`eq:minrank`, `eq:MRcompl`).
3. **Hilbert-Poincaré series, regular sequences, and cryptographic semiregularity**
   ([`HilbertSeries.lean`](Papers/arxiv_2405_08375/HilbertSeries.lean)): formalizes Hilbert functions, Hilbert-Poincaré
   series, and degrees of regularity; proves both the disproof of the literal untruncated rational
   series $(1 + t)^n / (1 + t^2)^m$ (`prop:regSeq`) and its sharp formulations in
   $\mathbb{F}_2[x_1, \dots, x_n]$ (Krull dimension $n - m$ and Hilbert series
   $(1 - t^2)^m / (1 - t)^n$) and in $S_2$ (`IsCryptographicSemiregular` with positive truncation
   $[(1 + t)^n / (1 + t^2)^m]_+$).
4. **Oil-variable monomial partition and general properties of `firstFallDegree`**
   ([`FirstFallDegree.lean`](Papers/arxiv_2405_08375/FirstFallDegree.lean)): partitions degree-$d$ squarefree monomials by
   oil count ($\mathcal{M}^i_d$ and $\mathcal{N}^i_d$, with exact cardinality $\eta^k_h$), proves
   OV multiplication containment, establishes $T(\mathcal{F})_d = 0$ for $d < 4$ and
   $\dim_{\mathbb{F}_2} T(\mathcal{F})_4 \le \binom{m + 1}{2}$, and proves unconditional finiteness
   $2 \le d_{\mathrm{fall}}(\mathcal{F}) \le n + 2$, monotonicity
   $d_{\mathrm{fall}}(\mathcal{F} + \mathcal{Q}) \le d_{\mathrm{fall}}(\mathcal{F})$, and an
   explicit strict-drop witness $d_{\mathrm{fall}}(\mathcal{F} + \mathcal{Q}) <
   d_{\mathrm{fall}}(\mathcal{F})$.
5. **Inclusion-exclusion defect formulas and Table 1–3 verification**
   ([`MixedFallDegree.lean`](Papers/arxiv_2405_08375/MixedFallDegree.lean)): formalizes $\sigma^d_i$ and
   $\widetilde{\sigma}^d_i$, proves unconditional syzygy-quotient dimension lower bounds in degrees
   $3$ and $4$ together with the mixed degree-$4$ bound under linear independence of pure oil-oil
   parts, and verifies every value in Example 3.1 (Table 1), Example 3.2 (Table 2), and Section 7
   (Table 3: `SL1`, `SL3`, `SL5` giving $d_{\mathrm{fall}} = 12, 14, 17$).
6. **OliVier specification, decryption soundness, and Section 8 efficiency**
   ([`Cryptosystem.lean`](Papers/arxiv_2405_08375/Cryptosystem.lean)): formalizes `OlivierSecretKey`, `publicKey`, the
   $\Lambda$-rank criterion preventing linear elimination of $Q$, Algorithm 4.1 (`alg`) unmixing,
   vinegar-shift specialization, residual soundness, preimage uniqueness, and exhaustive search
   termination, together with Section 8 Method of the Four Russians decomposition, OR-filtered
   column screening, uniform residual acceptance count $2^{(n - 1) v}$, and operation counts.
7. **Polar rank analysis, Schur complement, probabilistic Oil-space attack, and attacks $(E_1)$–$(E_3)$**
   ([`PolarAnalysis.lean`](Papers/arxiv_2405_08375/PolarAnalysis.lean)): proves Remark 5.1 (`rmk:Ni'`), Lemma 5.2
   (`lem:rkNi`, $\mathrm{rank}(N') \le 2v$), Lemma 5.3 ($M' = S^T N' S$), Lemma 5.4 (`lem:kerNi`,
   $\ker(N') \subset \mathcal{O}'$ and $\dim \ker(M') = n - 2v$), sharpness witness
   $\mathrm{rank}(N') = 2v$, Subsection 5.2 Schur-complement elimination, Subsection 5.3 polar
   decoupling and evaluation-matrix rank identity $\mathrm{rank}(B) = \mathrm{rank}(Q_{\mathrm{eval}}) \le u$,
   and Section 6–7 MinRank reduction $(E_1)$, cumulative XL series $(E_2)$, F4/F5 complexity
   $(E_3)$, and NIST parameter regimes.

Minor statement/formula discrepancies in the preprint (constant term in polar bilinearity,
untruncated series in Proposition 2.2, binomial lower index in $\sigma^d_i$, vinegar constant shift
in Algorithm 4.1, and block-invertibility prose in Subsection 5.2) are documented with compiling
counterexamples and repaired theorems in [Formalization Notes](#formalization-notes). Experimental MAGMA runtime prose
and heuristic attacker probability estimates are represented via their exact underlying algebraic,
combinatorial, and rank identities.

---

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Field-equation ring $S_q$, $(S_2)_d$ basis (`lines 321-335`) | `Defs.lean` | `GradedFieldQuotient`, `gradedComponent`, `sqfreeEquiv`, `finrank_gradedComponent_two`, `sq_eq_zero_of_mem_gradedComponent_zmod2` |
| Definition 2.1: syzygies, $T(\mathcal{F})_d$, $d_{\mathrm{fall}}$ (`lines 325-338`) | `Defs.lean` | `syzygySubmodule`, `koszulSyzygy`, `fieldSyzygy`, `trivialSyzygyModule`, `trivialSyzygySubmodule`, `syzygyQuotient`, `firstFallDegree` |
| Oil-and-Vinegar polynomial (`eq:OV`, `lines 348-352`) | `Defs.lean` | `IsFullyQuadratic`, `oilDegree`, `IsOilVinegar`, `mkOilVinegarPoly`, `isOilVinegar_iff_exists_sum` |
| Polar form over $\mathbb{F}_2$ (`eq:polar`, `lines 356-365`) | `Defs.lean` | `rawPolarForm`, `polarForm`, `polarBilinForm`, `isBilinear_rawPolarForm_iff` |
| Macaulay matrix $M_d$ (`lines 374-378`) | `Defs.lean` | `MonomialsUpTo`, `macaulayMatrix`, `macaulayMatrix_vecMul_eq_coeff` |
| Hilbert function, series, $d_{\mathrm{reg}}$ (`lines 380-396`) | `HilbertSeries.lean` | `polyHilbertFunction`, `polyHilbertSeries`, `gradedHilbertFunction`, `gradedHilbertSeries`, `degreeOfRegularity`, `polyHilbertFunction_add_finrank_ideal` |
| Proposition 2.2 (`prop:regSeq`, `lines 409-419`) | `HilbertSeries.lean` | `no_nonneg_powerSeries_mul_one_add_X_sq_pow`, `prop_regSeq_literal_disproof`, `prop_regSeq_standing_nonvacuous`, `isRegular_iff_polyHilbertSeries_quad`, `krullDim_quotient_of_isRegular_homog_pos`, `prop_regSeq_repaired` |
| Definition 2.3: cryptographic semiregularity (`lines 421-426`) | `HilbertSeries.lean` | `booleanSemiregularCoeff`, `booleanSemiregularSeries`, `semiregularRegDegree`, `truncatedSemiregularSeries`, `IsCryptographicSemiregular`, `degreeOfRegularity_eq_of_isCryptographicSemiregular` |
| Subsection 2.2: MinRank & Support Minors (`eq:minrank`, `eq:MRcompl`, `lines 428-456`) | `SupportMinors.lean` | `IsMinRankSolution`, `rank_le_iff_exists_factorization`, `stackedRowMatrix`, `supportMinors_det_eq_zero`, `supportMinors_bilinear_expansion`, `supportMinors_bilinear_eq_zero_zmod2`, `minRankLinearizable`, `puncturedWidth_minimal`, `supportMinorsComplexity` |
| Section 3: $\mathcal{M}^i_d$, $\mathcal{N}^i_d$, $\eta^k_h$, OV containment (`lines 473-487`) | `FirstFallDegree.lean` | `monomialSetExactOil`, `monomialSetUpToOil`, `card_monomialSetExactOil`, `etaCount`, `card_monomialSetUpToOil`, `oilExactSubmodule`, `oilUpToSubmodule`, `finrank_oilUpToSubmodule`, `mk_mem_oilUpToSubmodule_two_one`, `mul_mem_oilExact_sup_succ`, `mul_mem_oilUpTo_add` |
| Section 3: $d_{\mathrm{fall}}(\mathcal{P}) \le d_{\mathrm{fall}}(\mathcal{F})$ & strict drop (`lines 523-531`) | `FirstFallDegree.lean` | `trivialSyzygySubmodule_eq_bot_of_lt_four`, `finrank_trivialSyzygySubmodule_four_le`, `firstFallDegree_nonempty_and_bounds`, `firstFallDegree_append_le`, `exists_mixed_firstFallDegree_lt_ov` |
| Section 3: $\sigma^d_i$, $\widetilde{\sigma}^d_i$, Examples 3.1 & 3.2 (`lines 485-577`, Tables 1–2) | `MixedFallDegree.lean` | `sigmaOVLiteral`, `sigmaOV`, `mixedTermA`, `mixedTermB`, `sigmaMixed`, `finrank_syzygyQuotient_three_ge_neg_sigmaOV`, `finrank_syzygyQuotient_four_one_ge_neg_sigmaOV`, `finrank_syzygyQuotient_mixed_four_one_ge`, `exists_linearIndependent_oilOilProj`, `sigmaOVLiteral_discrepancy_example_3_1`, `example_3_1_verification`, `example_3_2_verification` |
| Section 4: OliVier keys & $\Lambda$ rank (`lines 579-603`) | `Cryptosystem.lean` | `OlivierSecretKey`, `OlivierSecretKey.hiddenOVMap`, `OlivierSecretKey.publicKey`, `olivierSecretKey_nonempty`, `publicKey_linearComb_eliminates_quad`, `no_quad_elimination_iff_mixingMatrix_rank_eq` |
| Algorithm 4.1 (`alg`): encryption & decryption (`lines 605-690`) | `Cryptosystem.lean` | `unmixCiphertext`, `unmixCiphertext_publicKey`, `oilCoeffMatrix`, `vinegarShiftVec`, `eval_joinVinegarOil_eq_mulVec_add`, `alg_unshifted_linear_system_counterexample`, `alg_residual_eq_zero_of_true_guess`, `alg_preimage_soundness`, `alg_exhaustive_termination` |
| Subsection 5.1: Remark 5.1 & Lemmas 5.2–5.4 (`rmk:Ni'`, `lem:rkNi`, `lem:kerNi`, `lines 696-771`) | `PolarAnalysis.lean` | `canonicalOilSubspace`, `hiddenOilSubspace`, `polarForm_quadMatrixEval`, `polyPolarMatrix`, `remark_5_1_polarMatrix_oil_block_zero`, `remark_5_1_polyPolarMatrix_oil_block_zero`, `lemma_5_2_rank_polarMatrix_le`, `lemma_5_3_polarMatrix_conj`, `polyPolarMatrix_compLinear`, `lemma_5_4_ker_polarMatrix`, `exists_ov_polarMatrix_rank_eq_two_mul` |
| Subsection 5.2: role of $\Lambda$ & Schur complement (`sec:lambda`, `lines 773-814`) | `PolarAnalysis.lean` | `compactMixingBlock`, `det_compactMixingBlock`, `block_invertible_subblock_not_invertible_counterexample`, `block_transform_schur_decomposition` |
| Subsection 5.3: probabilistic Oil-space attack (`sec:probatt`, `lines 816-902`) | `PolarAnalysis.lean` | `publicKey_polar_eq_zero_iff`, `hiddenOVMap_eq_zero_on_hiddenOilSubspace`, `oilAttackMatrix`, `quadAttackMatrix`, `oilAttackMatrix_rank_eq_quad_rank` |
| Sections 6–7: attacks $(E_1)$–$(E_3)$ & Table 3 (`lines 908-966`) | `PolarAnalysis.lean`, `MixedFallDegree.lean` | `olivierPolarMinRankTuple`, `attack_E1_isMinRankSolution`, `attack_E1_complexity`, `xlCumulativeSeries_mul_one_sub_X`, `xlComplexity`, `f4Complexity`, `OlivierSecurityLevel`, `olivierProposed_regime`, `predictedMixedFallDegree_olivierProposed` |
| Section 8: M4RI & OR-filtered verification (`sec:eff`, `lines 967-1015`) | `Cryptosystem.lean` | `fourRussiansChunk`, `fourRussians_sum_eq`, `fourRussiansStorage`, `orFilterCol`, `orFilter_sound`, `card_zero_residual_vec`, `perGuessVerifyOps`, `maxTotalVerifyOps` |

---

## Formalization Notes

This document records minor statement and formula discrepancies encountered while formalizing
Antonio Corbo Esposito, Rosa Fera, and Francesco Romeo, *OliVier: an Oil and Vinegar based
cryptosystem* (`arXiv:2405.08375v1`, `main.tex`). All five items below
are localized notational or omitted-condition adjustments that admit direct algebraic repairs and
do not affect the soundness of the OliVier cryptosystem or its security analysis. Every disproof,
non-vacuity witness, and repaired theorem listed below compiles in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Constant Term in Polar Bilinearity over $\mathbb{F}_2$ (`main.tex:358-363`)

- **Compiled TeX statement**: Equation `(2)` (`main.tex:358`) defines the polar map of a quadratic
  polynomial $q \in \mathbb{F}_2[x_1, \dots, x_n]$ by
  $q'(x, y) = q(x + y) + q(x) + q(y)$ and states (`main.tex:362-363`) that $q'$ is bilinear.
- **Observation**: When $q$ has non-zero constant term $\gamma = q(0) = 1 \in \mathbb{F}_2$
  (allowed by Equation `(1)` at `main.tex:349`), $q'(0, 0) = 3 q(0) = q(0) = 1 \neq 0$, so the
  unshifted expression $q(x + y) + q(x) + q(y)$ is affine rather than $\mathbb{F}_2$-bilinear.
- **Formalization**:
  - Equivalence / characterization: `Papers.arxiv_2405_08375.isBilinear_rawPolarForm_iff` proves
    that for every quadratic polynomial $p \in \mathbb{F}_2[x_1, \dots, x_n]$,
    `rawPolarForm (fun x => eval x p)` is $\mathbb{F}_2$-bilinear if and only if `eval 0 p = 0`.
  - Normalized repair: `Papers.arxiv_2405_08375.polarForm` defines
    $q(x + y) + q(x) + q(y) + q(0)$, which agrees with `rawPolarForm` whenever $q(0) = 0$
    (`Papers.arxiv_2405_08375.rawPolarForm_eq_polarForm_of_map_zero`) and yields a symmetric
    $\mathbb{F}_2$-bilinear form (`Papers.arxiv_2405_08375.polarBilinForm`) for all quadratic
    polynomials regardless of constant term.

---

### 2. Truncation and Ambient Ring in Proposition 2.2 and Definition 2.3 (`main.tex:409-426`)

- **Compiled TeX statement**: Proposition 2.2 (`main.tex:409-419`) states that for homogeneous
  quadratic polynomials $f_1, \dots, f_m$ over $\mathbb{F}_2$ generating $I$, $(f_1, \dots, f_m)$
  is a regular sequence if and only if $\dim(R/I) = m - n$ and
  $$\mathrm{HS}_{R/I}(t) = \frac{(1 + t)^n}{(1 + t^2)^m},$$
  and Definition 2.3 (`main.tex:421-426`) repeats the untruncated expression
  $(1 + t)^n / (1 + t^2)^m$ for cryptographic semiregular sequences before Examples 3.1 and 3.2
  (`main.tex:514, 552`) apply positive truncation $[(1 + t)^n / (1 + t^2)^m]_+$.
- **Observation**:
  1. As an untruncated formal power series in $\mathbb{Z}[\![t]\!]$, $(1 + t)^n / (1 + t^2)^m$ has
     strictly negative coefficients whenever $m \ge 1$ (since evaluating $(1 + t^2)^m H(t) =
     (1 + t)^n$ at $t = i = \sqrt{-1}$ gives $0 = (1 + i)^n \neq 0$ for any finite polynomial with
     non-negative coefficients, and forces sign changes in general), so no graded algebra can have
     untruncated Hilbert series $(1 + t)^n / (1 + t^2)^m$.
  2. In the polynomial ring $R = \mathbb{F}_2[x_1, \dots, x_n]$ without field equations, a regular
     sequence of $m$ homogeneous quadratic polynomials has Krull dimension $n - m$ (with $m \le n$)
     and Hilbert series $(1 - t^2)^m / (1 - t)^n$. In the Boolean quotient
     $S_2 = \mathbb{F}_2[x_1, \dots, x_n]/(x_1^2, \dots, x_n^2)$, cryptographic semiregularity uses
     the truncated series $[(1 + t)^n / (1 + t^2)^m]_+$.
- **Formalization**:
  - Power-series obstruction and literal disproof:
    `Papers.arxiv_2405_08375.no_nonneg_powerSeries_mul_one_add_X_sq_pow` and
    `Papers.arxiv_2405_08375.prop_regSeq_literal_disproof`.
  - Standing-hypothesis non-vacuity witness ($x_0^2, \dots, x_{m-1}^2$ for any $1 \le m \le n$):
    `Papers.arxiv_2405_08375.prop_regSeq_standing_nonvacuous`.
  - Sharp polynomial-ring theorem and $S_2$ cryptographic semiregularity:
    `Papers.arxiv_2405_08375.prop_regSeq_repaired`,
    `Papers.arxiv_2405_08375.isRegular_iff_polyHilbertSeries_quad`,
    `Papers.arxiv_2405_08375.IsCryptographicSemiregular`, and
    `Papers.arxiv_2405_08375.degreeOfRegularity_eq_of_isCryptographicSemiregular`.

---

### 3. Binomial Index in $\sigma^d_i$ and Cross-Term Index Range in $B_j$ (`main.tex:485, 489, 575`)

- **Compiled TeX statement**: Equations at `main.tex:485, 489` print
  $$\sigma^d_i = \eta^{i+1}_d - \sum_{j=0}^i (-1)^j \eta^{i-j}_{d - 2j - 2} \binom{e + j}{j},$$
  and `main.tex:575` writes the mixed cross-term sum over $k + h = j$ with $i + 1 - 2h - k \ge 0$.
- **Observation**:
  1. At $j = 0$, $\binom{e + 0}{0} = 1$ rather than $e = \binom{e}{1}$: in Example 3.1
     ($n = 20, v = 9, e = 25, d = 4, i = 1$), the printed factor $\binom{e + j}{j}$ evaluates to
     $2921$ instead of Table 1's entry $-20$. The inclusion-exclusion count of degree-$(j + 1)$
     Koszul/Frobenius syzygies among $e$ quadratic equations over $\mathbb{F}_2$ (consistent with
     [CFR, Section 2.5]) has binomial factor $\binom{e + j}{j + 1}$, which reproduces every entry
     of Table 1 (`255, 475, 640; 150, -20, 90, 420`), Table 2 (`146, 632, 1448; 15, 18, 1242, 4302`),
     and Table 3 (`d_fall = 12, 14, 17`).
  2. In `main.tex:575-577`, $B_j$ counts relations involving products of *both* OV and fully
     quadratic equations, i.e., $h \ge 1$ and $k \ge 1$ with $h + k = j$ (since $h = j, k = 0$ is
     already counted in $A_j$ and $h = 0, k = j$ is already counted in $\sigma^d_i$), matching
     Example 3.2's value $\widetilde{\sigma}^4_1 = 18 - 150 = -132$ (`main.tex:548`).
- **Formalization**:
  - Literal vs. repaired evaluation on Example 3.1:
    `Papers.arxiv_2405_08375.sigmaOVLiteral_discrepancy_example_3_1`.
  - Repaired formulas, syzygy-quotient dimension bounds, and exact verification of Tables 1–3:
    `Papers.arxiv_2405_08375.sigmaOV`, `Papers.arxiv_2405_08375.mixedTermB`,
    `Papers.arxiv_2405_08375.sigmaMixed`,
    `Papers.arxiv_2405_08375.finrank_syzygyQuotient_three_ge_neg_sigmaOV`,
    `Papers.arxiv_2405_08375.finrank_syzygyQuotient_four_one_ge_neg_sigmaOV`,
    `Papers.arxiv_2405_08375.finrank_syzygyQuotient_mixed_four_one_ge`,
    `Papers.arxiv_2405_08375.exists_linearIndependent_oilOilProj`,
    `Papers.arxiv_2405_08375.example_3_1_verification`,
    `Papers.arxiv_2405_08375.example_3_2_verification`, and
    `Papers.arxiv_2405_08375.predictedMixedFallDegree_olivierProposed`.

---

### 4. Vinegar-Specialization Constant Shift in Algorithm 4.1 (`main.tex:642, 660-674`)

- **Compiled TeX statement**: In Step 2 of Algorithm 4.1 (`main.tex:636-674`), substituting a
  vinegar assignment $\bar{y} \in \mathbb{F}_2^v$ into $F(\bar{y}, y_{v+1}, \dots, y_n)$ is written
  as a homogeneous linear system $M_{\bar{y}} y_{\mathrm{oil}} = w_k$ with compatibility check
  $w_i + \sum_{j=1}^{n-v} d_{ij} w_j = 0$.
- **Observation**: Even when every $f_j$ is homogeneous of degree $2$, pure vinegar-vinegar terms
  $\alpha_{ab} y_a y_b$ ($a, b \le v$) specialize to a generally non-zero constant shift
  $F(\bar{y}, 0) \in \mathbb{F}_2^n$. Consequently, $F(\bar{y}, y_{\mathrm{oil}}) =
  M_{\bar{y}} y_{\mathrm{oil}} + F(\bar{y}, 0)$, so solving $F(\bar{y}, y_{\mathrm{oil}}) = w_k$
  requires shifting the right-hand side to $w'_k = w_k + F(\bar{y}, 0)$ before checking row
  dependencies and inverting the top $(n - v) \times (n - v)$ block of $M_{\bar{y}}$.
- **Formalization**:
  - Homogeneous degree-2 OV counterexample to the unshifted check:
    `Papers.arxiv_2405_08375.alg_unshifted_linear_system_counterexample`.
  - Exact specialization identity and repaired Step 2–5 soundness theorems:
    `Papers.arxiv_2405_08375.eval_joinVinegarOil_eq_mulVec_add`,
    `Papers.arxiv_2405_08375.alg_residual_eq_zero_of_true_guess`, and
    `Papers.arxiv_2405_08375.alg_preimage_soundness`.

---

### 5. Subblock Invertibility Remark and $Q'$ Typo in Subsection 5.2 (`main.tex:793-812`)

- **Compiled TeX statement**: Subsection 5.2 (`main.tex:793-797`) remarks that invertibility of a
  block matrix $T = \begin{pmatrix} T_1 & T_2 \\ T_3 & T_4 \end{pmatrix}$ requires all four blocks
  $T_1, T_2, T_3, T_4$ to be invertible, and `main.tex:812` writes the eliminated top block as
  $F' = (T_1 - T_2 T_4^{-1} T_3) F + T_2 T_4^{-1} Q$.
- **Observation**:
  1. Block invertibility of $T$ does not require all four subblocks to be invertible (indeed
     $\Lambda' = \begin{pmatrix} I & \Lambda \\ 0 & I \end{pmatrix}$ at `main.tex:780` has
     $T_3 = 0$, and $\begin{pmatrix} 0 & I \\ I & 0 \end{pmatrix}$ has $T_1 = T_4 = 0$). Only
     invertibility of $T_4$ is used to form $T_4^{-1}$ and the Schur complement
     $T_1 - T_2 T_4^{-1} T_3$.
  2. Substituting $Q = T_4^{-1}(Q' - T_3 F)$ (`main.tex:808`) into $F' = T_1 F + T_2 Q$ yields
     $F' = (T_1 - T_2 T_4^{-1} T_3) F + T_2 T_4^{-1} Q'$ (with $Q'$ rather than $Q$ as the final
     factor).
- **Formalization**:
  - Counterexample to subblock invertibility ($n \ge 1$):
    `Papers.arxiv_2405_08375.block_invertible_subblock_not_invertible_counterexample`.
  - Sharp Schur-complement elimination under `IsUnit T₄.det`:
    `Papers.arxiv_2405_08375.block_transform_schur_decomposition`.
