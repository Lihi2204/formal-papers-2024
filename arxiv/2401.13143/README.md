# Formalization of `arXiv:2401.13143` — Are Most Boolean Functions Determined by Low Frequencies?

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roman Vershynin, *"Are most Boolean functions determined by low frequencies?"*, `arXiv:2401.13143` (`nonuniqueness-final.tex`, 2024-01-23).

## Formalization Notes

Source: Roman Vershynin, *"Are most Boolean functions determined by low frequencies?"*, `arXiv:2401.13143` (`nonuniqueness-final.tex`, dated 2024-01-23; no separate `vN` revision tag is supplied in the local source license metadata).

All items below refer strictly to compiled text in `nonuniqueness-final.tex` prior to `\end{document}`. Each mathematical discrepancy is accompanied by a compiling Lean 4 counterexample on genuine mathematical carriers satisfying all standing assumptions of the paper.

### 1. Exceptional Subset Count Bound in Section 1.1 Prose

- **Source location**: `nonuniqueness-final.tex`, Section 1.1, line 145 (*"As we will see from the proof, 'most' means all but at most $2^{c 2^p}$ subsets where $c \in (0, 1)$ is an absolute constant..."*).
- **Note**: For $d = \lfloor 0.49 p \rfloor$, the exceptional set of subsets failing non-uniqueness (and Boolean functions failing `IsNonUniqueBoolFun d`) cannot be bounded by $2^{c 2^p}$ for any constant $c < 1$, both in the proof's tail bound (Lemma 3.3 gives a $p^{-10}$ failure fraction, corresponding to $(1 - o(1)) \cdot 2^{2^p}$ good subsets rather than $2^{2^p} - 2^{c 2^p}$) and mathematically: any nonempty subset $S \subseteq \{0, 1\}^p$ disjoint from the codimension-$d$ subcube
  $$C' = \{\theta \in \{0, 1\}^p \mid \theta_1 = \dots = \theta_d = 1\}$$
  has zero $d$-marginal on $C'$, forcing any distribution $\nu$ with matching $d$-marginals to vanish identically on $C'$ (matching $\mu = \mathrm{Unif}(S)$ everywhere on $C'$ and violating Footnote 2), and similarly forbidding any $f' : \{0, 1\}^p \to (-1, 1)$ from matching $f = 2 \cdot \mathbf{1}_S - 1$ on $C'$. There are $2^{2^p - 2^{p-d}} - 1$ such nonempty subsets, which strictly exceeds $2^{c 2^p}$ for every $c < 1$ once $p$ is sufficiently large.
- **Lean counterexample**: `BooleanCube.erratum_exception_count_gt_two_pow` in [`Witnesses.lean`](Papers/arxiv_2401_13143/Witnesses.lean).
- **Formalized theorems**: `BooleanCube.theorem_frequencies_of_lt_half`, `BooleanCube.theorem_frequencies`, `BooleanCube.theorem_non_uniqueness_of_lt_half`, and `BooleanCube.theorem_non_uniqueness` in [`MainTheorems.lean`](Papers/arxiv_2401_13143/MainTheorems.lean) prove the actual `1 - 2 p^{-10}` and `1 - 3 p^{-10}` lower bounds on the good fraction (hence `1 - ε` for every `ε > 0` as `p → ∞`).

### 2. Boundary Case `k = 1` in Theorem 2.5

- **Source location**: `nonuniqueness-final.tex`, Section 2.2, lines 307–320 (`Theorem \ref{thm: sampling with selectors}`).
- **Note**: Because $\log 1 = 0$, the stated hypothesis $K \ge N \ge C k \log k$ reduces at $k = 1$ to $N \ge 0$ for every absolute constant $C \in \mathbb{R}$. Taking $k = 1$, $K = 2$, $N = 1$, $x_1 = x_2 = (1) \in \mathbb{R}^1$, and independent fair Bernoulli selectors $\delta_1, \delta_2 \sim \mathrm{Ber}(1/2)$ satisfies $\frac{1}{2}(x_1^2 + x_2^2) = 1$, $\|x_i\|_2 = 1 \le 10\sqrt{1}$, and $\mathbb{E}[\delta_i] = 1/2 = N/K$, yet $\frac{1}{1}(\delta_1 + \delta_2) \in [0.99, 1.01]$ occurs with probability $1/2 < 3/4 = 1 - \frac{1}{4} \cdot 1^{-10}$.
- **Lean counterexample**: `BooleanCube.erratum_selectors_false_at_k_one` in [`Witnesses.lean`](Papers/arxiv_2401_13143/Witnesses.lean).
- **Formalized statement**: `BooleanCube.sampling_with_selectors` in [`Sampling.lean`](Papers/arxiv_2401_13143/Sampling.lean) adds the hypothesis `2 ≤ k` (whereas Theorem 2.6, holds unconditionally at $k = 0$ and $k = 1$ because $1 - 1^{-10} = 0$).

### 3. Nonzero Witness `b ≠ 0` in Lemma 3.2 and Section 3.5

- **Source location**: `nonuniqueness-final.tex`, Section 3.3, lines 535–542 (`Lemma \ref{lem: resilience necessary}`) and Section 3.5, lines 608 and 626.
- **Note**: Lemma 3.2 concludes only that there exist $\theta_0 \in \Theta$ and $b \in \mathbb{R}^{\binom{p}{\le d}}$ with $\langle w(\theta), b \rangle = 0$ for all $\theta \in \Theta \setminus \{\theta_0\}$, omitting $b \ne 0$. Without $b \ne 0$, the vector $b = 0$ satisfies the conclusion trivially for any $\Theta \ni \theta_0$, and Section 3.5's strict inequality $\sum_{\theta \in \Theta \setminus \{\theta_0\}} \langle w(\theta), b \rangle^2 > 0$ (line 626) fails at $b = 0$. The proof of Lemma 3.2 (lines 514–516) actually establishes $\langle w(\theta_0), b \rangle = 1$ by evaluating at $\theta_0$, which yields $b \ne 0$.
- **Lean counterexample**: `BooleanCube.erratum_resilience_zero_b_trivial` in [`Witnesses.lean`](Papers/arxiv_2401_13143/Witnesses.lean).
- **Strengthened theorem**: `BooleanCube.resilience_necessary` in [`SignPatterns.lean`](Papers/arxiv_2401_13143/SignPatterns.lean) includes both `⟪wVec p d θ₀, b⟫_ℝ = 1` and `b ≠ 0`, enabling `BooleanCube.isResilient_compl_of_hasLowerQuadBound` in [`MainTheorems.lean`](Papers/arxiv_2401_13143/MainTheorems.lean).

### 4. Non-Heredity of Resilience Under Subsets in Section 3.5

- **Source location**: `nonuniqueness-final.tex`, Section 3.5, lines 601–602 (*"Since a subset of a resilient subset is resilient, most of the subsets of $\{-1, 1\}^p$ of cardinality bounded by $0.9 \cdot 2^p$ are resilient."*).
- **Note**: Resilience of a subset $I$ (`∀ i ∉ I, x_i ∉ span {x_j | j ∈ I}`) is not downward-closed under taking subsets: shrinking $I$ adds indices $i$ to $I^c$ and can cause $x_i$ to fall inside the span of a remaining subset. This fails both for general vector collections (e.g., $\{e_0, e_1, e_0 + e_1\}$ in $\mathbb{R}^2$, where $\{0, 1, 2\}$ is resilient and $\{0, 1\}$ is not) and directly for the paper's projected evaluation family $\{P_{\mathcal{H}} e_\theta\}$ at $p = 2, d = 0$ (`d < p`), where $\sum_\theta P_{\mathcal{H}} e_\theta = 0$ so the full cube `Finset.univ` is resilient while any $3$-element co-singleton `Finset.univ.erase θ₀` (of cardinality $3 \le 0.9 \cdot 2^2$) fails resilience.
- **Lean counterexamples**: `HyperplaneArrangement.not_isResilient_subset_fin_two` in [`Zuev.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/HyperplaneArrangement/Zuev.lean), and `BooleanCube.erratum_not_resilient_hereditary` (with `BooleanCube.sum_projEval_eq_zero` and `BooleanCube.not_isResilient_univ_erase_projEval`) in [`Witnesses.lean`](Papers/arxiv_2401_13143/Witnesses.lean).
- **Amended proof**: [`MainTheorems.lean`](Papers/arxiv_2401_13143/MainTheorems.lean) proves `BooleanCube.card_non_resilient_le` by applying levelwise double counting (`BooleanCube.card_filter_not_monotone_powersetCard_le`) directly to the superset-monotone condition `BooleanCube.HasLowerQuadBound` (`BooleanCube.HasLowerQuadBound.mono`), then transferring to resilience of complements via `BooleanCube.isResilient_compl_of_hasLowerQuadBound`.

### Minor Formalization and Display Notes

- **Non-integral sample size and dimension rounding**: In Lemma 3.3 (`nonuniqueness-final.tex`, line 551), $|\Theta| = 0.1 \cdot 2^p$ is never an integer; `BooleanCube.lemma_lower` takes $N = \lceil 0.1 \cdot 2^p \rceil$, satisfying $0.1 \cdot 2^p \le N \le 2^p$. Similarly, the dimension threshold $0.49 p$ in Theorems 1.2 and 1.3 is formalized as $\lfloor 0.49 p \rfloor$ (and $\lfloor \alpha p \rfloor$ for $\alpha \in [0, 1/2)$).
- **Standing hypotheses made explicit**: Lemma 3.1 (`\label{lem: H}`, lines 445–457) relies on $h(\theta) \ne 0$ for all $\theta$ (formalized directly in `BooleanCube.isNonUniqueBoolFun_of_signPattern` and `BooleanCube.isNonUniqueBoolFun_signPattern_of_ne_zero`); Section 3.2 carries the standing $d < p$ assumption ensuring $P_{\mathcal{H}} e_\theta \ne 0$; Theorem 2.6 implicitly requires $N \le K$.
- **Minor typographical misprints in proof text**: Line 206 prints $\bigl(\frac{1+\tau_d r_{i_1}}{d}\bigr)$ for $\bigl(\frac{1+\tau_d r_{i_d}}{2}\bigr)$; lines 346 and 354–355 print upper limit $N$ instead of $K$ in the selector sum; line 437 prints "same frequencies as $f'$" instead of "same frequencies as $f$".

## Source & Attribution

- **Title**: *Are most Boolean functions determined by low frequencies?*
- **Author / Creator**: Roman Vershynin (Department of Mathematics, University of California, Irvine)
- **Copyright**: Copyright © 2024 Roman Vershynin (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2401.13143](https://arxiv.org/abs/2401.13143) (`arXiv:2401.13143v2`, dated 2024-01-23; compiled source file `nonuniqueness-final.tex`; no separate `vN` revision tag is supplied in the local source license metadata)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is and without warranties of any kind (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2401_13143/` (and `Papers/arxiv_2401_13143.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, theorems, and proofs into Lean 4 (including explicit statement repairs and counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with Roman Vershynin or the copyright holder is implied.

## Scope

- **Coverage**: All formalizable definitions, examples, lemmas, and theorems in the compiled source `nonuniqueness-final.tex` are formalized. The open research question `\label{q: Boolean}` (`Question 1.4` on replacing `(-1, 1)` by `{-1, 1}` in `Theorem 1.3`) is an open problem rather than a theorem.
- **Statement Repairs**: Four statement and proof discrepancies in `nonuniqueness-final.tex` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes` (`2^{c 2^p}` exception count bound in Section 1.1 prose, `k = 1` in Theorem 2.5, `b ≠ 0` in Lemma 3.2 / Section 3.5, and subset-heredity of resilience in Section 3.5).

## Section-to-Module Mapping

| Source Section / Result (`nonuniqueness-final.tex`) | Module | Key Lean Declarations (`BooleanCube` / `HyperplaneArrangement` / `Matrix`) |
|:--- |:--- |:--- |
| Section 1.1: Boolean marginals & non-uniqueness | [`Defs.lean`](Papers/arxiv_2401_13143/Defs.lean) | `uniformFinsetPMF`, `marginalPMF`, `SameMarginalsUpTo`, `IsNonUniqueDist`, `IsNonUniqueSubset`, `SameLawMarginalsUpTo`, `IsNonUniqueRV`, `isNonUniqueRV_iff_isNonUniqueDist` |
| Example 1.1 | [`Defs.lean`](Papers/arxiv_2401_13143/Defs.lean) | `measure_map_eq_of_sameLawMarginalsUpTo_two`, `not_isNonUniqueRV_of_ae_coord_eq`, `not_isNonUniqueDist_of_coord_eq` |
| Section 1.2: Rademacher/Walsh frequencies & marginal equivalence | [`Defs.lean`](Papers/arxiv_2401_13143/Defs.lean) | `rademacher`, `SameFunMarginalsUpTo`, `SameFreqUpTo`, `IsNonUniqueBoolFun`, `sameFunMarginalsUpTo_iff_sameFreqUpTo`, `subsetEquivBoolValuedFun`, `isNonUniqueDist_of_isNonUniqueBoolFun`, `isNonUniqueSubset_of_isNonUniqueBoolFun` |
| Section 2.1: Hyperplane arrangement regions, Zuev's lemma, resilience | [`Zuev.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/HyperplaneArrangement/Zuev.lean) | `HyperplaneArrangement.card_affineFlat_le_faceOfDim`, `HyperplaneArrangement.faceOfDimEquivConnectedComponents`, `HyperplaneArrangement.card_affineFlat_le_connectedComponents`, `HyperplaneArrangement.IsResilient`, `HyperplaneArrangement.centralInnerArrangement`, `HyperplaneArrangement.card_resilient_le_affineFlat`, `HyperplaneArrangement.card_resilient_le_faceOfDim` |
| Section 2.2: Classic Tropp Matrix Bernstein & uniform subset sampling | [`Classic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/MatrixBernstein/Classic.lean), [`Sampling.lean`](Papers/arxiv_2401_13143/Sampling.lean) | `Matrix.matrix_bernstein_lambdaMax`, `Matrix.matrix_bernstein_norm`, `Matrix.matrix_bernstein_norm_eq`, `Matrix.matrix_bernstein_withoutReplacement_norm`, `Matrix.matrix_bernstein_uniformSubset_norm`, `BooleanCube.matrix_bernstein_fin` |
| Section 2.2: Rudelson sampling with selectors (`\label{thm: sampling with selectors}`, repaired `2 ≤ k`) & without replacement | [`Sampling.lean`](Papers/arxiv_2401_13143/Sampling.lean) | `outerProd`, `isSymm_norm_sub_one_le_iff_loewner`, `sampling_with_selectors`, `sampling_without_replacement`, `sampling_without_replacement_powersetCard`, `sampling_without_replacement_quadratic` |
| Section 3.1: Low-frequency orthogonal subspace `\label{eq: H}` & sign patterns | [`SignPatterns.lean`](Papers/arxiv_2401_13143/SignPatterns.lean) | `walshVec`, `lowFreqSubspace`, `lowFreqOrthSubspace`, `mem_lowFreqOrthSubspace_iff`, `signPattern`, `isNonUniqueBoolFun_of_signPattern`, `isNonUniqueBoolFun_signPattern_of_ne_zero` |
| Section 3.2: Projected evaluation arrangement & chamber-to-Boolean injection | [`SignPatterns.lean`](Papers/arxiv_2401_13143/SignPatterns.lean) | `evalVec`, `projEval`, `projEval_ne_zero`, `projArrangement`, `faceOfDimToNonUniqueBoolFunEmb`, `connectedComponentsToNonUniqueBoolFunEmb`, `card_resilient_le_nonUniqueBoolFun` |
| Section 3.3: Truncated Walsh vector `\label{eq: Rpd}` & non-resilience condition (`\label{lem: resilience necessary}`, strengthened) | [`SignPatterns.lean`](Papers/arxiv_2401_13143/SignPatterns.lean) | `wVec`, `card_sub_card_le_eq_sum_choose`, `norm_wVec_sq`, `resilience_necessary` |
| Section 3.4: Uniform quadratic lower bound | [`MainTheorems.lean`](Papers/arxiv_2401_13143/MainTheorems.lean) | `HasLowerQuadBound`, `HasLowerQuadBound.mono`, `lemma_lower`, `card_bad_lower_powersetCard_le` |
| Section 3.5: Binomial Chernoff bounds, double counting, and resilience count | [`MainTheorems.lean`](Papers/arxiv_2401_13143/MainTheorems.lean) | `sum_choose_le_two_pow_mul_exp`, `card_subsets_lt_le_exp`, `isResilient_compl_of_hasLowerQuadBound`, `card_filter_not_monotone_powersetCard_le`, `card_non_resilient_le` |
| Theorems 1.3 & 1.2 | [`MainTheorems.lean`](Papers/arxiv_2401_13143/MainTheorems.lean) | `theorem_frequencies_of_lt_half`, `theorem_frequencies`, `theorem_non_uniqueness_of_lt_half`, `theorem_non_uniqueness` |
| Non-vacuity witnesses & formalization notes counterexamples | [`Witnesses.lean`](Papers/arxiv_2401_13143/Witnesses.lean) | `nonUniqueSubset_witness_fin_three`, `nonUniqueSubset_witness_p3_d1_of_signPatterns`, `sampling_joint_witness_fin_two`, `erratum_exception_count_gt_two_pow`, `erratum_selectors_false_at_k_one`, `erratum_resilience_zero_b_trivial`, `erratum_not_resilient_hereditary` |
