# Formalization of `arXiv:2406.14260v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **On exact systems $\{t^{\alpha}\cdot e^{2\pi i nt}\}_{n\in\mathbb{Z}\setminus A}$ in $L^2 (0,1)$ which are not Schauder Bases and their generalizations** by Elias Zikkos (`arXiv:2406.14260v1`).

## Formalization Notes

All main theorem statements, examples, and characterizations in `arXiv:2406.14260v1` hold as stated. One minor intermediate calculation discrepancy in Section 3.5 is recorded below.

### 1. Norm of $t^\alpha e^{2\pi i n t}$ in $L^2(0, 1)$ (Section 3.5, `main.tex`, line 548, `arXiv:2406.14260v1`)

- **Source passage**: In Section 3.5 (`main.tex`, lines 546–550), when specializing to the standard exponential basis $r_n(t) = e^{2\pi i n t}$ for $n \in \mathbb{Z}$ and $\alpha \in [M - 1/2, M + 1/2)$ ($M \ge 1$), the proof writes:
  > *"In this case, we have $|| t_{\alpha} r_n|| = 1$, thus $(3.9)$ becomes $|a_{n, j}| \to 0$ as $n \to \infty$."*
- **Note**: While $|e^{2\pi i n t}| = 1$ pointwise and $\|r_n\|_{L^2(0, 1)} = 1$, multiplying by $t_\alpha(t) = t^\alpha$ gives
  $$\|t^\alpha e^{2\pi i n t}\|_{L^2(0, 1)}^2 = \int_0^1 t^{2\alpha}\,dt = \frac{1}{2\alpha + 1}.$$
  For every $\alpha > 0$ (and in particular every $\alpha \in [M - 1/2, M + 1/2)$ with $M \ge 1$), $(2\alpha + 1)^{-1} < 1$, so $\|t_\alpha r_n\|_{L^2(0, 1)} = (2\alpha + 1)^{-1/2} \neq 1$.
- **Lean counterexample & sharp amended identity**:
  - Disproof of $\|t_\alpha r_n\|_{L^2(0, 1)} = 1$ for all $\alpha > 0$ and $n \in \mathbb{Z}$ on the canonical space `Papers.arxiv_2406_14260.Fourier.L2Unit`: `Papers.arxiv_2406_14260.Fourier.norm_weightMulCLM_trigExpUnitLp_ne_one` (`Papers/arxiv_2406_14260/WeightedExactSystem.lean`).
  - Exact squared norm and uniform positivity independent of $n$: `Papers.arxiv_2406_14260.Fourier.norm_weightMulCLM_trigExpUnitLp_sq` and `Papers.arxiv_2406_14260.Fourier.norm_weightMulCLM_trigExpUnitLp_pos` (`Papers/arxiv_2406_14260/UnitInterval.lean`).
- **Impact on Theorem 1.1**: None. Because $\|t_\alpha r_n\|_{L^2(0, 1)} = (2\alpha + 1)^{-1/2} > 0$ is strictly positive and constant in $n$, dividing $|a_{n, j}| \cdot \|t_\alpha r_n\|_{L^2(0, 1)} \to 0$ by $(2\alpha + 1)^{-1/2}$ still yields $|a_{n, j}| \to 0$ as $n \to \infty$, so Section 3.5 and Theorem 1.1 (`Papers.arxiv_2406_14260.Fourier.weightedTrigSystem_exact_and_not_schauderBasis`) hold verbatim.

## Source & Attribution

- **Title**: On exact systems $\{t^{\alpha}\cdot e^{2\pi i nt}\}_{n\in\mathbb{Z}\setminus A}$ in $L^2 (0,1)$ which are not Schauder Bases and their generalizations
- **Author**: Elias Zikkos (Khalifa University of Science and Technology, Abu Dhabi, United Arab Emirates)
- **Copyright**: Copyright © 2024 Elias Zikkos (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2406.14260v1 (`arXiv:2406.14260v1`, 2024-06-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2406_14260.lean` and `Papers/arxiv_2406_14260/*.lean`, together with `README.md`, are an AI-generated formalization adapted from `arXiv:2406.14260v1` by translating the mathematical definitions, statements, examples, and proofs into Lean 4. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

All definitions, Hilbert-space preliminaries, intermediate lemmas, examples, and main theorems across Sections 1–3 of `arXiv:2406.14260v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No megatheorems, open conjectures, or omitted sections are used.

Let $L^2(0, 1) := L^2((0, 1), \mathbb{C})$ (`Papers.arxiv_2406_14260.Fourier.L2Unit`), let $\{e^{i\xi_n t}\}_{n \in \mathbb{Z}}$ (`fun n ↦ Papers.arxiv_2406_14260.Fourier.expUnitLp (ξ n)`) be an exponential Schauder basis of $L^2(0, 1)$ with dual Schauder basis $\{r_n\}_{n \in \mathbb{Z}}$, and let $A \subset \mathbb{Z}$ be a finite subset of cardinality $|A| = M > 0$. For $\alpha \ge 0$, write `Papers.arxiv_2406_14260.Fourier.weightedSystem r A α hα` for the excised power-weighted family $\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ and `Papers.arxiv_2406_14260.Fourier.weightedTrigSystem A α hα` for the weighted trigonometric family $\{t^\alpha \cdot e^{2\pi i n t}\}_{n \in \mathbb{Z} \setminus A}$:

1. **Completeness, minimality, and exactness thresholds (Sections 3.1–3.3)**:
   - $\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ is complete in $L^2(0, 1)$ if and only if $\alpha \ge M - 1/2$ (`Papers.arxiv_2406_14260.Fourier.isCompleteFamily_weightedSystem_iff`).
   - $\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ is minimal in $L^2(0, 1)$ if and only if $\alpha < M + 1/2$ (`Papers.arxiv_2406_14260.Fourier.isMinimalFamily_weightedSystem_iff`), via an explicit Lagrange–Vandermonde biorthogonal dual family $t^{-\alpha} f_n(t)$ (`Papers.arxiv_2406_14260.Fourier.weightedBiorthogonalDual`, `Papers.arxiv_2406_14260.Fourier.isBiorthogonal_weightedSystem`).
   - Consequently, $\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ is exact (complete and minimal) in $L^2(0, 1)$ if and only if $\alpha \in [M - 1/2, M + 1/2)$ (`Papers.arxiv_2406_14260.Fourier.isExactFamily_weightedSystem_iff`).
2. **Failure of Riesz-basis, frame, and Schauder-basis properties (Sections 3.4–3.5 & Theorem 1.1)**:
   - Whenever $\alpha \in [M - 1/2, M + 1/2)$, $\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ is neither a Riesz basis nor a Hilbert frame for $L^2(0, 1)$ (`Papers.arxiv_2406_14260.Fourier.weightedSystem_exact_and_not_rieszBasis_and_not_frame`), using automatic cofinite divergence $|\xi_n| \to \infty$ (`Papers.arxiv_2406_14260.Fourier.tendsto_abs_cofinite_atTop_of_isBiorthogonal_expUnitLp`) and nonvanishing of the last-column cofactors of $\mathrm{adj}(\Lambda)$ (`Papers.arxiv_2406_14260.Fourier.adjugate_transpose_vandermonde_last_ne_zero`, `Papers.arxiv_2406_14260.Fourier.exists_pos_vandermondeInterpCoeff_lower_bound`).
   - Specializing to $r_n(t) = e^{2\pi i n t}$, $\{t^\alpha \cdot e^{2\pi i n t}\}_{n \in \mathbb{Z} \setminus A}$ is exact in $L^2(0, 1)$ if and only if $\alpha \in [M - 1/2, M + 1/2)$, and for such $\alpha$ it is not a Schauder basis for $L^2(0, 1)$ — neither along two-sided conditional partial sums on $\mathbb{Z} \setminus A$ nor under any enumeration $\sigma : \mathbb{N} \simeq \mathbb{Z} \setminus A$ (`Papers.arxiv_2406_14260.Fourier.weightedTrigSystem_exact_and_not_schauderBasis`).
3. **Concrete specializations & nonharmonic witness**:
   - Example 1.1 ($|A| \in \{1, 2, 3\}$): `Papers.arxiv_2406_14260.Fourier.weightedTrigSystem_card_eq_one`, `Papers.arxiv_2406_14260.Fourier.weightedTrigSystem_card_eq_two`, `Papers.arxiv_2406_14260.Fourier.weightedTrigSystem_card_eq_three`.
   - Heil–Yoon integer-exponent specialization ($J \in \mathbb{N}$): `Papers.arxiv_2406_14260.Fourier.isExactFamily_weightedTrigSystem_natCast_iff`.
   - Genuinely nonharmonic witness via Kadec's $1/4$-theorem ($\xi_0 = \pi/4 \neq 0$, $\xi_n = 2\pi n$ for $n \neq 0$, $A = \{0, 1\}$, $\alpha = 7/4$): `Papers.arxiv_2406_14260.Fourier.weightedSystem_kadecDualBasis_exact_and_not_rieszBasis_and_not_frame`.

## Section-to-Module Mapping

| Source Section (`arXiv:2406.14260v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Introduction, Eq. (1.1)–(1.3), Example 1.1, Theorem 1.1 | `Papers/arxiv_2406_14260/WeightedExactSystem.lean` | `Papers.arxiv_2406_14260.Fourier.weightedSystem`, `Papers.arxiv_2406_14260.Fourier.weightedTrigSystem`, `Papers.arxiv_2406_14260.Fourier.weightedSystem_exact_and_not_rieszBasis_and_not_frame`, `Papers.arxiv_2406_14260.Fourier.weightedTrigSystem_exact_and_not_schauderBasis`, `Papers.arxiv_2406_14260.Fourier.weightedTrigSystem_card_eq_one`, `Papers.arxiv_2406_14260.Fourier.weightedTrigSystem_card_eq_two`, `Papers.arxiv_2406_14260.Fourier.weightedTrigSystem_card_eq_three`, `Papers.arxiv_2406_14260.Fourier.isExactFamily_weightedTrigSystem_natCast_iff` |
| Section 2: Preliminaries on exact systems, biorthogonal duals, Markushevich bases, Schauder bases, and Riesz bases | `PaperLib/Analysis/InnerProductSpace/ExactSystem.lean`, `PaperLib/Analysis/InnerProductSpace/MinimalFrame.lean` | `InnerProductSpace.IsCompleteFamily`, `InnerProductSpace.IsExactFamily`, `InnerProductSpace.IsBiorthogonal`, `InnerProductSpace.isMinimalFamily_iff_exists_isBiorthogonal`, `InnerProductSpace.IsExactFamily.existsUnique_isBiorthogonal`, `InnerProductSpace.IsMarkushevichBasis`, `InnerProductSpace.IsHilbertSchauderBasis`, `InnerProductSpace.IsDualHilbertSchauderBasis`, `InnerProductSpace.IsHilbertSchauderBasis.isDualHilbertSchauderBasis_int`, `InnerProductSpace.exists_isRieszBasis_iff_exists_hilbertBasis_bijective` |
| Ambient $L^2(0, 1)$ exponentials, power-weight operator $t_\alpha(t) = t^\alpha$, and nonharmonic Kadec basis | `Papers/arxiv_2406_14260/UnitInterval.lean` | `Papers.arxiv_2406_14260.Fourier.L2Unit`, `Papers.arxiv_2406_14260.Fourier.expUnitLp`, `Papers.arxiv_2406_14260.Fourier.trigExpUnitLp`, `Papers.arxiv_2406_14260.Fourier.trigHilbertBasis`, `Papers.arxiv_2406_14260.Fourier.weightMulCLM`, `Papers.arxiv_2406_14260.Fourier.norm_weightMulCLM_trigExpUnitLp_sq`, `Papers.arxiv_2406_14260.Fourier.kadecUnitFreqSeq`, `Papers.arxiv_2406_14260.Fourier.isRieszBasis_expUnitLp_kadecUnitFreqSeq` |
| Sections 3.1–3.4: Vandermonde zero-multiplicity bounds, Lagrange–Vandermonde interpolation, adjugate cofactor asymptotics, and singular-power $L^2(0, 1)$ estimates (Eq. (3.1)–(3.6), Eq. (3.10)) | `Papers/arxiv_2406_14260/TrigPoly.lean` | `Papers.arxiv_2406_14260.Fourier.trigPoly`, `Papers.arxiv_2406_14260.Fourier.trigPolyComplex`, `Papers.arxiv_2406_14260.Fourier.not_ae_eq_trigPoly_of_memLp_two`, `Papers.arxiv_2406_14260.Fourier.vandermondeInterpCoeff`, `Papers.arxiv_2406_14260.Fourier.interpTrigPoly`, `Papers.arxiv_2406_14260.Fourier.memLp_rpow_neg_mul_interpTrigPoly`, `Papers.arxiv_2406_14260.Fourier.exists_real_coeff_trigPoly_vanish_pred`, `Papers.arxiv_2406_14260.Fourier.adjugate_transpose_vandermonde_last`, `Papers.arxiv_2406_14260.Fourier.exists_pos_vandermondeInterpCoeff_lower_bound` |
| Sections 3.1–3.5: Full proof of Theorem 1.1 (Eq. (3.7)–(3.9)) | `Papers/arxiv_2406_14260/WeightedExactSystem.lean` | `Papers.arxiv_2406_14260.Fourier.isCompleteFamily_weightedSystem_of_le`, `Papers.arxiv_2406_14260.Fourier.weightedBiorthogonalDual`, `Papers.arxiv_2406_14260.Fourier.isBiorthogonal_weightedSystem`, `Papers.arxiv_2406_14260.Fourier.isCompleteFamily_weightedSystem_iff`, `Papers.arxiv_2406_14260.Fourier.isMinimalFamily_weightedSystem_iff`, `Papers.arxiv_2406_14260.Fourier.isExactFamily_weightedSystem_iff`, `Papers.arxiv_2406_14260.Fourier.not_isRieszBasis_weightedSystem`, `Papers.arxiv_2406_14260.Fourier.not_isHilbertFrame_weightedSystem`, `Papers.arxiv_2406_14260.Fourier.not_isHilbertSchauderBasis_weightedTrigSystem`, `Papers.arxiv_2406_14260.Fourier.weightedSystem_kadecDualBasis_exact_and_not_rieszBasis_and_not_frame` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2406_14260
```
