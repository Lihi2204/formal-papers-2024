# Formalization of `arXiv:2404.18690`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yali Zheng and Yingqing Xiao, *"On the spectrality of a class of Moran
Measures"* (`arXiv:2404.18690`).

## Formalization Notes

This file records factual mathematical discrepancies found in the compiled source
`main.tex` of Yali Zheng and Yingqing Xiao, *"On the spectrality
of a class of Moran Measures"* (`arXiv:2404.18690`), together with verified counterexamples and
amended statements formalized under standard Lean axioms. All four discrepancies are minor and
locally repairable; every downstream theorem in the paper holds as stated.

### 1. Reversed Inequality in Lemma 2.1(i) (`main.tex:205`)

- **Source location**: Lemma 2.1(i) (`\label{lem 3.2}`, `main.tex:205`,
  `arXiv:2404.18690`).
- **Literal statement**: "$\Lambda$ is an orthonormal set of $\mu$ if and only if
  $Q_\Lambda(\xi) \ge 1$ for $\xi \in \mathbb{R}^n$."
- **Note**: The inequality sign is reversed. By Bessel's inequality, an orthonormal set
  satisfies $Q_\Lambda(\xi) \le 1$ (and conversely $Q_\Lambda(\xi) \le 1$ for all $\xi$ implies
  orthonormality via $Q_\Lambda(-\lambda) \ge |\hat{\mu}(0)|^2 = 1$). Both implications of the
  literal statement fail on $\mu = \delta_0$: $\Lambda = \emptyset$ is orthonormal with
  $Q_\emptyset(0) = 0 < 1$, whereas $\Lambda = \{0, 1/2\}$ satisfies $Q_\Lambda(\xi) = 2 \ge 1$
  for all $\xi$ while failing to be orthonormal.
- **Formalized counterexample**: `Papers.arxiv_2404_18690.not_orthonormal_iff_spectralSum_ge_one`
  (`Papers/arxiv_2404_18690/Preliminaries.lean`).
- **Amended theorems**: `Papers.arxiv_2404_18690.orthonormal_iff_ennreal_spectralSum_le_one` and
  `Papers.arxiv_2404_18690.orthonormal_iff_summable_and_spectralSum_le_one`.

### 2. Missing Equivalence Phrasing in Lemma 2.3 (`main.tex:238-245`)

- **Source location**: Lemma 2.3 (`\label{pro 1.3}`, `main.tex:238-245`,
  `arXiv:2404.18690`).
- **Literal statement**: "Let $\mathcal{P}$ be an $n \times n$ expanding matrix and
  $\mathcal{D}, L \subseteq \mathbb{Z}^n$ be two finite subsets of $\mathbb{Z}^n$ with the same
  cardinality. Then the following statements hold: (i) $(\mathcal{P}^{-1}\mathcal{D}, L)$ forms a
  compatible pair; (ii) $\delta_{\mathcal{P}^{-1}\mathcal{D}}$ is a spectral measure with spectrum
  $L$; (iii) $\hat{\delta}_{\mathcal{P}^{-1}\mathcal{D}}(l - l') = 0$ for distinct $l, l' \in L$."
- **Note**: The text states "the following statements hold" rather than "the following
  statements are equivalent." Without assuming compatibility, all three properties fail for
  $\mathcal{P} = (2)$, $\mathcal{D} = \{0, 1\}$, $L = \{0, 2\}$ (equal cardinality $2$, yet
  $\hat{\delta}_{2^{-1}\mathcal{D}}(2) = 1 \ne 0$).
- **Formalized counterexample**: `Papers.arxiv_2404_18690.not_unconditional_dhl_lemma`
  (`Papers/arxiv_2404_18690/Preliminaries.lean`).
- **Formalized statement**: `Papers.arxiv_2404_18690.dhl_compatiblePair_tfae`.

### 3. Omitted Scaling Factor in Lemma 2.5(i) (`main.tex:289`)

- **Source location**: Lemma 2.5(i) (`\label{lem2.44}`, `main.tex:289`,
  `arXiv:2404.18690`).
- **Literal statement**: "If $\Phi(n) = N_n$, $|\hat{\delta}_{P_n^{-1}\mathcal{D}_n}(x)| \ge 1 -
  x^2 / 6$."
- **Note**: The scaling factor $(N_n \pi / P_n)^2$ was dropped from the statement, even
  though the paper's own proof derives the correct inequality
  $|\hat{\delta}_{P_n^{-1}\mathcal{D}_n}(x)| \ge 1 - \frac{1}{6}(N_n \pi x / P_n)^2$ in equation
  `(2.3)` (`main.tex:308`). The literal statement fails for example at $N = 4$, $P = 8$, $x = 1/2$,
  where $|\hat{\delta}_{8^{-1}\{0,1,2,3\}}(1/2)| = \frac{1}{4}\csc(\pi/16) \sin(\pi/4) < 1 - (1/2)^2/6$
  (or at $N = 4$, $P = 8$, $x = 2$, where the mask vanishes while $1 - 4/6 = 1/3 > 0$).
- **Formalized counterexample**: `Papers.arxiv_2404_18690.counterexample_lem2_5_literal`
  (`Papers/arxiv_2404_18690/Estimates.lean`).
- **Formalized statement**: `Papers.arxiv_2404_18690.norm_maskPoly_consecutive_ge`.

### 4. Missing Translation Normalization in Example 4.5 (`main.tex:863-865`)

- **Source location**: Example 4.5 (`main.tex:863-865`,
  `arXiv:2404.18690`).
- **Literal statement**: "...the support of $\mu_{\mathcal{P},\mathcal{D}}$ tiles $\mathbb{R}$ with
  unique tiling set $\mathbb{Z}$."
- **Note**: The support $[0, 1]$ is tiled by every translate $c + \mathbb{Z}$ ($c \in
  \mathbb{R}$), so $\mathbb{Z}$ is unique only under the standard translation normalization
  $0 \in T$.
- **Formalized counterexample**:
  `Papers.arxiv_2404_18690.counterexample_example4_5_unique_tiling_unnormalized` and
  `Papers.arxiv_2404_18690.tilesSpaceBy_unitCube_vadd` (`Papers/arxiv_2404_18690/Examples.lean`).
- **Amended theorems**: `Papers.arxiv_2404_18690.tilesSpaceBy_unitCube_eq_zLattice_of_zero_mem`
  (`Papers/arxiv_2404_18690/Examples.lean`) and `Papers.arxiv_2404_18690.example4_5`
  (`Papers/arxiv_2404_18690/MainResults.lean`).

## Source & Attribution

- **Title**: *On the spectrality of a class of Moran measures*
- **Author(s)**: Yali Zheng, Yingqing Xiao
- **Copyright**: Copyright © 2024 Yali Zheng, Yingqing Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18690 (`arXiv:2404.18690v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every compiled definition, lemma, proposition, theorem, and example in
`main.tex` is formalized in `namespace Papers.arxiv_2404_18690`
and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or external megatheorems. In particular:

- The cited two-digit Cantor–Moran spectrality theorem of He–He (2017, Theorems 1.1 and 1.3) used
  in Case 2 (`Proposition 3.7`) is proved completely from first principles in
  `SpectralityCase2.lean`.
- The absolute-continuity density-uniformity obstruction of Dutkay–Lai (2014) used in `Example 4.1`
  is proved directly via Parseval's identity in `Examples.lean`.
- Four minor locally repairable discrepancies in the source preprint (reversed inequality in
  Lemma 2.1(i), missing equivalence wording in Lemma 2.3, omitted scaling factor in Lemma 2.5(i),
  and omitted $0 \in T$ normalization in Example 4.5) are documented in `## Formalization Notes`, each paired
  with a verified counterexample and adjusted formulation.
- For `Theorem 4.4`, the literal condition **(T2)** ($\sup_n b_n / p_n < 2/3$)
  combined with $\Phi(n) = p_n$ forces $\Phi(n) = 2$ everywhere (which is non-vacuous and proved
  in `theorem4_4`), while `Example 4.5` uses $(\{0,1,2\}, 3)$ at the boundary $b_n / p_n = 2/3$;
  we therefore also prove the sharper relaxed version `theorem4_4_relaxed` under
  `SatisfiesT23Relaxed` ($b_n / p_n \le 2/3$), from which both `theorem4_4` and `example4_5`
  follow.

## Module Map

- `Papers/arxiv_2404_18690.lean`: umbrella module re-exporting all seven submodules.
- `Papers/arxiv_2404_18690/Defs.lean`: 1D bridge to canonical `EuclideanSpace ℝ (Fin 1)` spectral
  measure, Hadamard triple, and infinite convolution carriers; `moranFactor`, `moranPartial`,
  `moranTail`, `moranMeasure`; weak-convergence existence and compact support; conditions
  `SatisfiesT1`, `SatisfiesT2Step`, `SatisfiesT3`, `SatisfiesT123`, `SatisfiesT23`,
  `SatisfiesT23Relaxed`; `centeredDigits`, `paperDual`, `towerSpectrumFinset`, `towerSpectrum`,
  `paperLambdaFinset`, `paperLambda`.
- `Papers/arxiv_2404_18690/Preliminaries.lean`: Lemmas 2.1–2.4 (including counterexamples and
  repairs for Lemmas 2.1(i) and 2.3, entire extension in arbitrary dimension $\mathbb{R}^d$ and
  identity-theorem criterion for Lemma 2.1(iii), sign/shift invariance, mask-polynomial zero
  sets), and general Hadamard-tower Lemmas 3.1–3.2.
- `Papers/arxiv_2404_18690/Estimates.lean`: Lemma 2.5 (counterexample to literal `(i)` and repaired
  bounds `(i)–(iii)` + eq. `(2.2)`), Lemma 2.6 (literal and sharp bounds on
  $1 + 8\cos x \cos y \cos(x - y)$), and Proposition 2.7 (`hBound` and dual-tower estimates).
- `Papers/arxiv_2404_18690/SpectralityCase1.lean`: Proposition 3.3, Lemmas 3.4–3.5, and
  Proposition 3.6 (Case 1: $\#\{n : \Phi(n) \ge 3\} = \infty$).
- `Papers/arxiv_2404_18690/SpectralityCase2.lean`: shifted-tail Fourier identity, periodic
  convolution integer-spectrum gluing, complete-digit Lebesgue identification on `unitCube 1`,
  self-contained He–He (2017) theorem for pure **(T3)** measures, and Proposition 3.7 (Case 2:
  $\#\{n : \Phi(n) \ge 3\} < \infty$).
- `Papers/arxiv_2404_18690/Examples.lean`: Parseval density-uniformity obstruction and
  Example 4.1, Example 4.3, and unit-cube $[0, 1]$ translational tiling uniqueness (and
  unnormalized counterexample) for Example 4.5.
- `Papers/arxiv_2404_18690/MainResults.lean`: Theorem 1.1, Example 4.2,
  Moran attractor support identification, Theorem 4.4 (`\label{thm 1.5}`, relaxed and literal),
  Example 4.5, and joint non-vacuity witnesses.

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2404_18690.*`) |
|---|---|
| Definition 1.1 (Moran measure) | `moranMeasure`, `moranPartial`, `moranTail`, `infiniteConvExists_moranFactor` |
| Conditions **(T1)–(T3)** (`main.tex:122-128`) | `SatisfiesT1`, `SatisfiesT2Step`, `SatisfiesT3`, `SatisfiesT123` |
| Definition 1.2 (Hadamard triple) | `MeasureTheory.IsHadamardTriple` (reused from `PaperLib`) |
| Theorem 1.1 (`\label{thm 1.4}`, `main.tex:164-166`) | `theorem1_1`, `theorem1_1_isSpectralMeasure`, `theorem1_1_paperLambda_spectrum` |
| Lemma 2.1 | `not_orthonormal_iff_spectralSum_ge_one`, `orthonormal_iff_ennreal_spectralSum_le_one`, `jorgensenPedersen_spectrum_iff`, `exists_entire_spectralSum_of_compact_support` |
| Lemma 2.2 (`main.tex:216-218`) | `isSpectralMeasure_moranMeasure_sign_shift_iff` |
| Lemma 2.3 | `not_unconditional_dhl_lemma`, `dhl_compatiblePair_tfae` |
| Lemma 2.4 | `exists_hadamardTriples_of_satisfiesT123`, `isHadamardTriple_paperDual` |
| Lemma 2.5 | `counterexample_lem2_5_literal`, `norm_maskPoly_consecutive_ge`, `norm_maskPoly_pair_ge`, `norm_maskPoly_triple_ge`, `norm_maskPoly_triple_sq` |
| Lemma 2.6 | `sInf_one_add_eight_trigTriple_pos`, `sInf_one_add_eight_trigTriple_pos_sharp` |
| Proposition 2.7 | `prop2_7_t1`, `prop2_7_t3`, `prop2_7_t2` |
| Lemma 3.1 | `isSpectralPair_moranPartial_paperLambdaFinset`, `orthonormal_paperLambda` |
| Lemma 3.2 | `isSpectralPair_paperLambda_of_tail_lower_bound`, `isSpectralPair_towerSpectrum_of_tail_lower_bound` |
| Proposition 3.3 | `exists_pos_le_norm_fourierMeasure_moranTail_succ` |
| Lemma 3.4 | `exists_pos_le_norm_fourierMeasure_moranFactor_t2`, `exists_pos_le_norm_fourierMeasure_moranFactor_t2_of_limsup` |
| Lemma 3.5 | `exists_pos_le_norm_fourierMeasure_moranFactor_t1`, `norm_fourierMeasure_moranFactor_t1_ge` |
| Proposition 3.6 | `isSpectralPair_paperLambda_of_infinite_card_ge_three` |
| Proposition 3.7 | `isSpectralMeasure_of_finite_card_ge_three`, `exists_int_spectrum_of_finite_card_ge_three` |
| Example 4.1 | `moranMeasure_ex41_eq_withDensity`, `example4_1_not_isSpectralMeasure` |
| Example 4.2 | `ex42_not_satisfiesT3_one`, `example4_2_isSpectralMeasure` |
| Example 4.3 | `example4_3_isSpectralMeasure` |
| Theorem 4.4 (`\label{thm 1.5}`, `main.tex:849-860`) | `theorem4_4`, `theorem4_4_relaxed`, `moranAttractor_eq_unitCube_of_complete_digits` |
| Example 4.5 (`main.tex:863-880`) | `example4_5`, `counterexample_example4_5_unique_tiling_unnormalized`, `tilesSpaceBy_unitCube_eq_zLattice_of_zero_mem` |
| Joint non-vacuity witnesses | `nonvacuity_theorem1_1_case1`, `nonvacuity_theorem1_1_case2`, `nonvacuity_theorem4_4` |
