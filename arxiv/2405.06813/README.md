# A Note on Distance Variance for Categorical Variables (`arXiv:2405.06813v1`)

Lean 4 formalization of Qingyang Zhang, *"A note on distance variance for categorical variables"*
(`arXiv:2405.06813v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

While formalizing Qingyang Zhang, *"A note on distance variance for categorical variables"*
(`arXiv:2405.06813v1`), six minor typographical, constant-normalization, or regularity discrepancies
were identified in `manuscript.tex`. None of these affect the paper's main structural
characterizations (Equations 1–5) or its central negative conclusion that categorical distance
variance violates strict Schur-concavity for $K \ge 3$. Each item below cites the exact compiled
location in `arXiv:2405.06813v1`, links its compiling Lean counterexample, and records the amended
statement proved under standard Lean axioms.

---

### 1. Fourth-order U-statistic estimator coefficients (`manuscript.tex:88-89`, Section 1)

- **Compiled source statement**: In Section 1 (`manuscript.tex:88-89`), the unbiased estimator of
  $\mathcal{V}^2(X)$ from $n$ i.i.d. multinomial observations with empirical frequencies
  $\widehat{\pi}_k = N_k / n$ is displayed as
  $$\widehat{\mathcal{V}^2(X)} =
    \frac{n^3}{(n-1)(n-2)(n-3)}\left(1 - \sum_{k=1}^K \widehat{\pi}_k^2\right)^2
    - \frac{2n^2}{(n-2)(n-3)}\sum_{k=1}^K \widehat{\pi}_k^3
    - \frac{n(n-6)}{(n-2)(n-3)}\sum_{k=1}^K \widehat{\pi}_k^2
    - \frac{n(n+2)}{(n-2)(n-3)}.$$
- **Note**: For the Euclidean one-hot distance ($d(x_1, x_2) = \sqrt{2}$ when $x_1 \neq x_2$
  and $0$ when $x_1 = x_2$), $\mathcal{V}^2(X)$ carries an overall factor of $2$ relative to the
  indicator distance ($c_2 = 1$), and expanding the fourth-order multinomial factorial moments gives
  $+\frac{n(3n+2)}{(n-2)(n-3)}$ on $\sum_k \widehat{\pi}_k^2$ rather than
  $-\frac{n(n-6)}{(n-2)(n-3)}$. In particular, for $K = 1$, $\pi = (1)$, and $n = 4$ (where every
  sample satisfies $\widehat{\pi}_1 = 1$ deterministically and $\mathcal{V}^2(X) = 0$), the printed
  display (`paperPrintedEstimator 4 π`) evaluates to $-24 \neq 0$.
- **Compiling counterexample**:
  `Papers.arxiv_2405_06813.erratum1_printed_estimator_counterexample`
  (`Papers/arxiv_2405_06813/CounterexamplesAndMetrics.lean`).
- **Formalized statement**: `Papers.arxiv_2405_06813.unbiasedDistanceVarianceSqEstimator` defines
  $$2\left[
    \frac{n^3}{(n-1)(n-2)(n-3)}\left(1 - \sum_{k=1}^K \widehat{\pi}_k^2\right)^2
    - \frac{2n^2}{(n-2)(n-3)}\sum_{k=1}^K \widehat{\pi}_k^3
    + \frac{n(3n+2)}{(n-2)(n-3)}\sum_{k=1}^K \widehat{\pi}_k^2
    - \frac{n(n+2)}{(n-2)(n-3)}\right],$$
  and `Papers.arxiv_2405_06813.unbiasedDistanceVarianceSqEstimator_isUnbiased`
  (`Papers/arxiv_2405_06813/Characterizations.lean`) proves exact unbiasedness
  $\mathbb{E}[\widehat{\mathcal{V}^2(X)}] = \mathcal{V}^2(X)$ for all $n \ge 4$ and all probability
  distributions $\pi \in \mathcal{S}^K$.

---

### 2. $L_1$ norm factor of $2$ and constant offset in $\Delta_g$ (`manuscript.tex:133-141`, Section 2.1)

- **Compiled source statement**: In Section 2.1 (`manuscript.tex:131-141`), for
  $\Delta_g(X, w, l, p) = \sum_{k=1}^K w(\pi_k)|\mathbf{Z}(k) - \mathbb{E}(\mathbf{Z})|_p^l$:
  1. Squared distance variance is described as the special case $p = 2$, $l = 2$,
     $w(\pi_k) = \pi_k^2$ (up to the factor of $2$ in Equation 2);
  2. The Gini index $G(X) = 1 - \sum_{k=1}^K \pi_k^2$ is stated to arise at $p = 1$, $l = 1$ with
     $w(\pi_k) = \pi_k$ or $w(\pi_k) = 1 + \pi_k$;
  3. Tsallis entropy $H_m(X) = \frac{1}{m-1}(1 - \sum_{k=1}^K \pi_k^m)$ ($m > 1$) is stated to
     coincide with $\Delta_g$ at $p = 1$, $l = 1$ with
     $w(\pi_k) = \frac{1}{m-1}\sum_{q=0}^{m-1} \pi_k^q$;
  4. Extropy $J(X) = -\sum_{k=1}^K (1 - \pi_k)\log(1 - \pi_k)$ is stated to coincide with
     $\Delta_g$ at $p = 1$, $l = 1$ with $w(\pi_k) = -\log(1 - \pi_k)$.
- **Note**: For any $\pi \in \mathcal{S}^K$, the $L_1$ distance from $\mathbf{Z}(k)$ to
  $\mathbb{E}(\mathbf{Z})$ is
  $$|\mathbf{Z}(k) - \mathbb{E}(\mathbf{Z})|_1
    = (1 - \pi_k) + \sum_{k' \neq k} \pi_{k'} = 2(1 - \pi_k)$$
  rather than $1 - \pi_k$. Moreover, retaining the $q = 0$ term in $\sum_{q=0}^{m-1} \pi_k^q$ (or
  the constant $1$ in $1 + \pi_k$) adds $\sum_{k=1}^K (1 - \pi_k) = K - 1$. At $K = 2$ and
  $\pi = (1/2, 1/2)$, $G(\pi) = H_2(\pi) = 1/2$, whereas $\Delta_g(\pi, t \mapsto t, 1, 1) = 1$,
  $\Delta_g(\pi, t \mapsto 1 + t, 1, 1) = 3$, and
  $\Delta_g(\pi, t \mapsto -\log(1 - t), 1, 1) = 2 J(\pi)$.
- **Compiling counterexample**:
  `Papers.arxiv_2405_06813.erratum2_geomSpread_special_cases_counterexample`
  (`Papers/arxiv_2405_06813/CounterexamplesAndMetrics.lean`).
- **Amended statements**: `Papers.arxiv_2405_06813.geomSpread_p1_l1_eq`,
  `geomSpread_sq_eq_half_distanceVarianceSq`, `geomSpread_gini_eq`, `geomSpread_tsallis_eq`, and
  `geomSpread_extropy_eq` (`Papers/arxiv_2405_06813/Characterizations.lean`) establish both the
  exact evaluations for the weights written in `manuscript.tex` and the exact $1/2$-rescaled /
  $q \ge 1$ weights (`t / 2`, `1/(2(m-1)) ∑_{q=1}^{m-1} t^q`, `-(1/2) log(1 - t)`) that recover
  $G(X)$, $H_m(X)$, and $J(X)$ without multiplicative or additive offsets.

---

### 3. Simplex normalization typo in Example 1 (`manuscript.tex:194`, Section 3)

- **Compiled source statement**: Example 1 (`manuscript.tex:194`) writes
  $(1/3, 1/3, 1/3) \prec (1/2, 1/2, 1/4)$, justified by "$1/3 < 1/2$ and
  $1/3 + 1/3 < 1/2 + 1/4$".
- **Note**: The vector $(1/2, 1/2, 1/4)$ has coordinate sum $5/4 \neq 1$, so it neither lies
  in the simplex $\mathcal{S}^3$ nor majorizes $(1/3, 1/3, 1/3)$. The justification in the text
  ("$1/3 < 1/2$ and $1/3 + 1/3 < 1/2 + 1/4$" for the top one and top two sorted coordinates)
  corresponds to $(1/2, 1/4, 1/4) \in \mathcal{S}^3$.
- **Compiling counterexample**:
  `Papers.arxiv_2405_06813.erratum3_example1_rhs_not_probDist`
  (`Papers/arxiv_2405_06813/CounterexamplesAndMetrics.lean`).
- **Formalized statement**: `Papers.arxiv_2405_06813.example1_majorization_repaired`
  (`Papers/arxiv_2405_06813/AxiomsAndSchur.lean`) proves
  $(1/3, 1/3, 1/3) \prec_s (1/2, 1/4, 1/4)$.

---

### 4. Sufficiency vs. necessity in Remark 1 (`manuscript.tex:208-209`, Section 3)

- **Compiled source statement**: Remark 1 (`manuscript.tex:208-209`), citing Marshall & Olkin
  (1979, Theorem A.4.b, p. 85), states that for $\Delta$ to be strictly Schur-concave, conditions
  (1) twice differentiability and symmetry, (2) $\Delta_{(k)}(\pi) > \Delta_{(k')}(\pi)$ for
  $\pi_k < \pi_{k'}$ (or $\ge$ with equality handled by (3)), and (3)
  $\Delta_{(k)}(\pi) = \Delta_{(k')}(\pi) \implies \Delta_{(k,k)}(\pi) + \Delta_{(k',k')}(\pi) -
  \Delta_{(k,k')}(\pi) - \Delta_{(k',k)}(\pi) < 0$ are "necessary and sufficient".
- **Note**: In Marshall & Olkin (1979, Theorem 3.A.4.b, p. 85), these partial-derivative
  conditions are stated as **sufficient** conditions for strict Schur-concavity, not necessary
  conditions: a smooth symmetric strictly Schur-concave spread measure can have higher-order
  inflection points where both first- and second-order directional derivatives along $e_k - e_{k'}$
  vanish simultaneously while the third/fourth order keeps it strictly monotone. Specifically, on
  $K = 2$, $\Delta(\pi_0, \pi_1) = (3/4)^3 - ((\pi_0 - \pi_1)^2 - 1/4)^3$ is $C^\infty$, symmetric,
  and satisfies all three spread axioms (A1)–(A3), yet at $\pi = (1/4, 3/4) \in
  \mathrm{int}(\mathcal{S}^2)$ ($\pi_0 < \pi_1$) both $\Delta_{(0)}(\pi) = \Delta_{(1)}(\pi) = 0$
  and $\Delta_{(0,0)}(\pi) + \Delta_{(1,1)}(\pi) - 2\Delta_{(0,1)}(\pi) = 0$.
- **Compiling counterexample**:
  `Papers.arxiv_2405_06813.erratum_remark1_secondOrder_not_necessary`
  (`Papers/arxiv_2405_06813/AxiomsAndSchur.lean`).
- **Amended statements**: `Papers.arxiv_2405_06813.strictSchurConcaveOn_of_schurOstrowski` and
  `strictSchurConcaveOn_of_marshallOlkin_secondOrder`
  (`Papers/arxiv_2405_06813/AxiomsAndSchur.lean`) prove both the first-order and second-order
  Marshall–Olkin sufficient conditions alongside necessity of the weak first-order Schur–Ostrowski
  inequality (`marshallOlkin_firstOrder_le_of_strictSchurConcaveOn`).

---

### 5. Vertex offset of $\sum_{k=1}^K \exp(\pi_k)(1 - \pi_k)$ under Axiom (A1) (`manuscript.tex:247`, Section 3)

- **Compiled source statement**: Section 3 (`manuscript.tex:245-248`) states that
  $\sum_{k=1}^K \exp(\pi_k)(1 - \pi_k)$ satisfies all three axioms (A1)–(A3).
- **Note**: Because $\exp(0) = 1 \neq 0$, at any degenerate vertex distribution $\pi$ with
  $\pi_{k_0} = 1$ and $\pi_k = 0$ for $k \neq k_0$,
  $$\sum_{k=1}^K \exp(\pi_k)(1 - \pi_k) = \sum_{k \neq k_0} 1 = K - 1,$$
  which is nonzero whenever $K \ge 2$, violating the equality characterization in Axiom (A1) (by the
  same constant offset $K - 1$ noted in Item 2, whereas $\sin(0) = 0$ makes
  $\sum_{k=1}^K \sin(\pi_k)(1 - \pi_k)$ satisfy (A1)–(A3) directly).
- **Compiling counterexample**:
  `Papers.arxiv_2405_06813.erratum4_expSpread_vertex_nonzero`
  (`Papers/arxiv_2405_06813/CounterexamplesAndMetrics.lean`).
- **Amended statements**: `Papers.arxiv_2405_06813.expSpread_satisfiesAxiomA2_and_A3` proves
  that the unshifted functional satisfies (A2) and (A3), and
  `Papers.arxiv_2405_06813.shiftedExpSpread_isValidSpreadMeasure` proves that subtracting the
  baseline weight $\exp(0) = 1$ (`shiftedExpSpread π = ∑_k (exp(π_k) - 1)(1 - π_k)`) satisfies all
  three axioms (A1)–(A3) for every $K$.

---

### 6. Boundary-continuity hypothesis for permutation invariance in Remark 3 (Section 3)

- **Compiled source statement**: Remark 3 (Section 3) states that Axiom (A3) alone inherently
  implies symmetry (permutation invariance) of $\Delta$: for any permutation $\pi_{\mathrm{perm}}$
  of $\pi$, since $\pi \prec \pi_{\mathrm{perm}}$ and $\pi_{\mathrm{perm}} \prec \pi$,
  Schur-concavity gives $\Delta(\pi) \ge \Delta(\pi_{\mathrm{perm}})$ and
  $\Delta(\pi_{\mathrm{perm}}) \ge \Delta(\pi)$, hence
  $\Delta(\pi_{\mathrm{perm}}) = \Delta(\pi)$.
- **Note**: Axiom (A3) is formulated in terms of *strict* majorization
  ($\pi \prec_s \pi' \implies \Delta(\pi) > \Delta(\pi')$), which never compares two permutations of
  the same distribution. Consequently, (A3) alone—even together with interior $C^1$
  differentiability (A2)—does not imply permutation invariance on the boundary of the simplex
  $\mathcal{S}^K$, where a functional can assign different values to distinct permutations without
  violating strict majorization. Assuming continuity of $\Delta$ on the closed simplex
  $\mathcal{S}^K$ closes this gap and recovers full permutation invariance.
- **Compiling counterexample**:
  `Papers.arxiv_2405_06813.exists_axiomA3_not_permInvariant`
  (`Papers/arxiv_2405_06813/AxiomsAndSchur.lean`).
- **Amended statement**: `Papers.arxiv_2405_06813.permInvariant_of_continuousOn_of_axiomA3`
  (`Papers/arxiv_2405_06813/AxiomsAndSchur.lean`) proves that any functional satisfying Axiom (A3)
  that is continuous on the closed simplex $\mathcal{S}^K$ is permutation-invariant.

## Source & Attribution

- **Title**: *A note on distance variance for categorical variables*
- **Author(s)**: Qingyang Zhang
- **Copyright**: Copyright © 2024 Qingyang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06813 (`arXiv:2405.06813v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2405_06813` depend solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or open-conjecture
hypotheses. Probability distributions, Euclidean one-hot embeddings, covariance matrices,
majorization, Schur-concavity, Shannon entropy, and Tsallis entropy are represented on canonical
carriers from `Mathlib` and `PaperLib` (`EuclideanSpace ℝ (Fin K)`, `Matrix (Fin K) (Fin K) ℝ`,
`PMF (Fin K)`, `ProbabilityTheory.IsProbDist`, `TauCeti.MajorizedBy`,
`InformationTheory.finiteShannonEntropy`, and `InformationTheory.tsallisEntropy`).

Six minor statement discrepancies in `arXiv:2405.06813v1` (the printed coefficients of the
fourth-order U-statistic estimator in Section 1, the factor-of-$2$ and $K - 1$ constants in the
$p = l = 1$ specializations of $\Delta_g$ in Section 2.1, the simplex sum typo in Example 1, the
"necessary" phrasing of Marshall & Olkin's second-order sufficient criterion in Remark 1, the
$K - 1$ vertex offset of the unshifted exponential spread candidate in Section 3, and the
boundary-continuity hypothesis needed for permutation invariance in Remark 3) are documented with
compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2405_06813.lean`:
  Public umbrella module re-exporting all definitions and theorems of the formalization.
- `Papers/arxiv_2405_06813/Defs.lean`:
  Core definitions: general and two-valued categorical distance variance
  (`generalDistanceVarianceSq`, `generalDistanceVariance`, `twoValuedDistance`,
  `twoValuedDistanceVariance`, `distanceVarianceSq`, `distanceVariance`, `pmfDistanceVariance`),
  $\alpha$-distance and Gaussian-kernel variants (`alphaDistanceVariance`,
  `gaussianKernelDistanceVariance`), the unbiased fourth-order U-statistic estimator
  (`unbiasedDistanceVarianceSqEstimator`, alongside `paperPrintedEstimator`), geometric one-hot
  vectors and center (`oneHotVec`, `probCenter`), generalized geometric spread $\Delta_g$ and
  classical entropies (`geomSpread`, `giniIndex`, `tsallisEntropyInt`, `shannonEntropy`,
  `finiteExtropy`), algebraic covariance matrix and $L_p$/$L_\infty$ extensions (`oneHotCovMatrix`,
  `matrixEntryLpNorm`, `matrixEntrySupNorm`, `algSpread`), strict majorization and spread axioms
  (A1)–(A3) (`StrictMajorizedBy`, `SatisfiesAxiomA1`, `SatisfiesAxiomA2`, `SatisfiesAxiomA3`,
  `IsValidSpreadMeasure`, `IsDDispersion`), $p = 1$ spread candidates (`expSpread`,
  `shiftedExpSpread`, `sinSpread`), and Lin's (1998) categorical dissimilarity (`linSimilarity`).
- `Papers/arxiv_2405_06813/Characterizations.lean`:
  Section 1 and Appendix derivation of $\mathcal{V}(X, c_1, c_2)$ for arbitrary two-valued
  dissimilarities (`generalDistanceVarianceSq_twoValued`, `twoValuedDistanceVariance_eq`),
  Euclidean, $\alpha$-distance, and Gaussian-kernel closed forms (`distanceVariance_eq_closed_form`,
  `pmfDistanceVariance_eq_closed_form`, `alphaDistanceVariance_eq`,
  `gaussianKernelDistanceVariance_eq`), exact unbiasedness of the fourth-order U-statistic
  estimator under multinomial sampling of size $n \ge 4$
  (`unbiasedDistanceVarianceSqEstimator_isUnbiased`), Section 2.1 geometric characterization
  (`distanceVarianceSq_eq_geom`, Figure 1) and $\Delta_g$ specializations (`geomSpread_gini_eq`,
  `geomSpread_tsallis_eq`, `tendsto_tsallisEntropy_shannon`, `geomSpread_extropy_eq`), and
  Section 2.2 algebraic characterization (`oneHotCovMatrix_eq_cov`,
  `distanceVariance_eq_sqrt_two_frobenius`, `algSpread_eq_closed_form`, `algSpread_one_eq_two_gini`,
  `matrixEntrySupNorm_oneHotCovMatrix`, `algSpread_rpow_eq_geomSpread`).
- `Papers/arxiv_2405_06813/AxiomsAndSchur.lean`:
  Section 3 strict majorization characterizations (`strictMajorizedBy_iff_not_perm`,
  `strictMajorizedBy_iff_exists_prefixSum_lt`), partial uniform majorization chain
  (`uniformPrefixDist_strictMajorizedBy_of_lt`), Examples 1 and 2 (`example1_majorization_repaired`,
  `example2_majorization`), Remark 1 first- and second-order Schur–Ostrowski sufficient criteria
  and necessity analysis (`strictSchurConcaveOn_of_schurOstrowski`,
  `strictSchurConcaveOn_of_marshallOlkin_secondOrder`), Remark 2 mutual independence of Axioms
  (A1)–(A3) (`axiomA1_axiomA2_not_axiomA3`, `axiomA1_axiomA3_not_axiomA2`,
  `axiomA2_axiomA3_not_axiomA1`), Remark 3 permutation invariance under continuity plus a
  discontinuous counterexample (`permInvariant_of_continuousOn_of_axiomA3`,
  `exists_axiomA3_not_permInvariant`), Remark 4 uniform monotonicity, Shannon recursivity, Gini
  non-recursivity, and strict Schur-concavity of strictly concave D-dispersions
  (`uniform_strictMono_of_axiomA3`, `shannon_recursivity_eq`, `gini_not_recursive`,
  `satisfiesAxiomA3_of_isDDispersion_of_strictConcaveOn`), and full validity proofs for Tsallis
  entropy ($m > 1$), Gini index ($m = 2$), Shannon entropy ($K \ge 1$), and discrete extropy
  ($K \ge 2$).
- `Papers/arxiv_2405_06813/CounterexamplesAndMetrics.lean`:
  Section 3 binary distance variance identity and validity (`distanceVariance_fin2_eq`,
  `distanceVariance_fin2_isValidSpreadMeasure`), uniform distribution formulas, Figure 2 values,
  strict decrease for $K \ge 2$, and limit to $0$ (`distanceVariance_uniform`,
  `distanceVariance_uniform_values_fig2`, `distanceVariance_uniform_strictAnti_of_two_le`,
  `tendsto_distanceVariance_uniform_zero`), universal violation of Axiom (A3) for $K \ge 3$
  (`distanceVariance_not_satisfiesAxiomA3_of_three_le`), Figure 3 ($K = 6$) counterexample
  (`figure3_counterexample_fin6`), valid $p = 1$ spread measures (`sinSpread_isValidSpreadMeasure`,
  `expSpread_satisfiesAxiomA2_and_A3`, `shiftedExpSpread_isValidSpreadMeasure`), Section 4
  properties of Lin's (1998) dissimilarity (`linSimilarity_symm`, `linSimilarity_pos`,
  `linSimilarity_le_one`, `linSimilarity_uniform_eq`, `linSimilarity_uniform_bounds`), and
  compiling counterexamples for `## Formalization Notes`.
