# Can we spot a fake? (`arXiv:2410.18880v1`)

Lean 4 formalization of the definitions, theorems, lemmas, remarks, and worked examples of
Shahar Mendelson, Grigoris Paouris, and Roman Vershynin, *Can we spot a fake?*
(`arXiv:2410.18880v1`).

## Formalization Notes

The notes below record minor typographical discrepancies and explicit domain hypotheses identified
during formalization of Shahar Mendelson, Grigoris Paouris, and Roman Vershynin,
*Can we spot a fake?* (`arXiv:2410.18880v1`, `mpv-can-we-spot-a-fake-final.tex`).

### 1. Minimum vs. Maximum Error Rate in Section 3.1

- **Source location**: `mpv-can-we-spot-a-fake-final.tex`, Section 3.1 (Undetectability).
- **Statement in source**: From the error-sum lower bound
  $$\mathbb{P}\{X \in A^c\} + \mathbb{P}\{X \in A - rT\} \ge 1 - e^{-u^2/8},$$
  the display equation concludes:
  $$\min\Bigl(\mathbb{P}\{X \in A^c\},\, \mathbb{P}\{X \in A - rT\}\Bigr) \ge \frac{1}{2} - \frac{1}{2}e^{-u^2/8}.$$
- **Discrepancy and counterexample**: A lower bound $a + b \ge c$ on the sum of two probabilities implies that the *larger* of the two terms satisfies $\max(a, b) \ge c / 2$, not the *smaller* term $\min(a, b) \ge c / 2$ (matching the immediately following prose in the paper). For example, choosing the trivial acceptance set $A = \mathbb{R}^n$ gives $\mathbb{P}\{X \in A^c\} = 0$, so
  $$\min\Bigl(\mathbb{P}\{X \in (\mathbb{R}^n)^c\},\, \mathbb{P}\{X \in \mathbb{R}^n - rT\}\Bigr) = 0 < \frac{1}{2} - \frac{1}{2}e^{-u^2/8}$$
  for every $u > 0$.
- **Formalization**:
  - `Papers.arxiv_2410_18880.not_undetectability_min_error_ge` (in `Papers/arxiv_2410_18880/UndetectableLower.lean`) proves the counterexample for $A = \mathrm{Set.univ}$.
  - `Papers.arxiv_2410_18880.undetectability_error_sum_ge` and `Papers.arxiv_2410_18880.undetectability_max_error_ge` (in `Papers/arxiv_2410_18880/UndetectableLower.lean`) formalize the valid sum bound and corrected $\max$ lower bound $\max(\gamma_n(A^c), \gamma_n(A - rT)) \ge \frac{1}{2} - \frac{1}{2}e^{-u^2/8}$.

### 2. Scaled Width Notation, Radius Nonnegativity, and Integrability in Section 4 and Theorem 5.3

- **Theorem 4.2 (`Papers.arxiv_2410_18880.undetectable_lower_nonGaussian` in `Papers/arxiv_2410_18880/NonGaussianAndFocused.lean`)**:
  - The paper writes the radius hypothesis as $r \le 2\bar{w}(T) - u / \rho(T)$ using the Gaussian scaled width $\bar{w}(T)$ instead of the $X$-scaled width $\bar{w}_X(T)$. Since $X$ is an arbitrary random vector with independent symmetric $[-1, 1]$-valued coordinates (for example, $X = 0$ almost surely, where $\bar{w}_X(T) = 0$ while $\bar{w}(T) > 0$), the proof via concentration of $\max_{I \in S} \|X_I\|_2 / \nu(I)$ around its expectation requires $\bar{w}_X(T)$. Accordingly, `undetectable_lower_nonGaussian` uses `scaledWidth ... P T` ($\bar{w}_X(T)$) in place of $\bar{w}(T)$.
  - As in Theorem 3.2 (Eq. (3.1)), the formalization also makes the hypothesis `0 ≤ r` explicit alongside `IsClosed T` and `0 < inradius T`.
- **Theorems 4.1 and 5.3 (`Papers.arxiv_2410_18880.detectable_upper_nonGaussian` and `Papers.arxiv_2410_18880.detectable_upper_focused` in `Papers/arxiv_2410_18880/NonGaussianAndFocused.lean`)**:
  - Both theorems include the explicit domain hypothesis `Integrable X P` (alongside `Measurable X`, `0 < inradius T`, and `MeasurableSet A`) so that the Bochner integrals defining `scaledWidth X P T` and `focusedWidth X P T` are well-defined and finite.
  - In Theorem 4.1, the second conclusion probability printed as $\mathbb{P}\{g \in A - rT\} < 1/u$ is formalized as $\mathbb{P}\{X \in A - rT\} < 1/u$ for the general random vector $X$.

### 3. Origin-Symmetry and Positive Inradius in Lemma 5.2

- **Source location**: `mpv-can-we-spot-a-fake-final.tex`, Section 5.2, Eqs. (5.3)–(5.4) and Lemma 5.2.
- **Discrepancy**: Definition 5.1 restricts the focused-width infimum to origin-symmetric sets $S$, which corresponds under the polar inversion $h = s / \|s\|_2^2$ in Eqs. (5.3)–(5.4) to origin-symmetric sets $H$ (avoiding $0$). Lemma 5.2 applies Eq. (5.4) with $H = T$ without stating origin-symmetry or positive inradius on $T$, but the unrestricted inequality $\widetilde{w}_X(T) \le \bar{w}_X(T)$ fails for non-symmetric sets: for instance, when $X$ is standard Gaussian and $T = \{-e_1\}$ is a singleton, $\bar{w}(T) = \mathbb{E}\langle X, -e_1 \rangle = 0$, whereas every origin-symmetric set $S$ containing some $s$ with $\langle -e_1, s \rangle \ge 1$ satisfies $\|s\|_2 \ge 1$ and hence $w(S) \ge \sqrt{2/\pi} > 0$, giving $\widetilde{w}(T) \ge \sqrt{2/\pi} > \bar{w}(T)$.
- **Formalization**: `Papers.arxiv_2410_18880.focusedWidth_le_scaledWidth` (in `Papers/arxiv_2410_18880/NonGaussianAndFocused.lean`) adds the required hypotheses `isOriginSymmetric T` and `0 < inradius T`.

## Source & Attribution

- **Title**: *Can we spot a fake?*
- **Author(s)**: Shahar Mendelson, Grigoris Paouris, Roman Vershynin
- **Copyright**: Copyright © 2026 Shahar Mendelson, Grigoris Paouris, Roman Vershynin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18880 (`arXiv:2410.18880v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- All theorems, lemmas, and examples across Sections 1–5 of `mpv-can-we-spot-a-fake-final.tex` are proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Probability.LogSobolev.Gaussian`, `PaperLib.Probability.LogSobolev.Herbst`, `PaperLib.Probability.Concentration.TalagrandCorollaries`, and `PaperLib.Probability.GenericChaining.FerniqueTalagrand`).
- The two open problems posed in Section 5.5 are defined as explicit `Prop` predicates (`FocusedWidthLowerBoundConjecture` and `DetectabilityMonotonicityConjecture`) rather than assumed as axioms.
- Domain assumptions left tacit in prose are made explicit where required for well-definedness: `0 < inradius T` so `1 / inradius T` is defined, `IsClosed T` in `undetectable_lower` and `undetectable_lower_nonGaussian` so coordinate-support infimal norms $\nu(I)$ are attained in $T$, and `Integrable X P` in Theorems 4.1 and 5.3.
- Theorem 4.2 (`undetectable_lower_nonGaussian`) proves the exact tail bound $2 \exp(-u^2 / 16)$ via the dimension-free Maurey–Samson infimal-convolution MGF and lower-tail concentration inequality (`convex_lipschitz_unitCube_lower_tail` in `MaureySamson.lean`).
- Minor typographical and domain-hypothesis adjustments (Section 3.1, Theorems 4.1, 4.2, and 5.3, and Lemma 5.2) are recorded in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2410_18880.lean`: Root module re-exporting all paper submodules.
- `Papers/arxiv_2410_18880/Defs.lean`: Core definitions (`isOriginSymmetric`, `IsHighlySymmetric`, `inradius`, `width`, `gaussianWidth`, `scaledWidth`, `scaledGaussianWidth`, `IsDetectable`, `detectabilityRadius`, `proximityAcceptSet`, `polarHalfSpaceSet`, `IsFocusedCover`, `focusedWidth`, `focusedGaussianWidth`, `IsScaledFocusedCover`), open conjectures, and basic API.
- `Papers/arxiv_2410_18880/DetectableUpper.lean`: Disjointness lemma, Gaussian detectability upper bound (Theorem 2.1), proximity test analysis (Section 2.1), upper bound on `detectabilityRadius` (Theorem 1.2 Part 1), and origin-symmetric width lower bounds (Remark 2.2).
- `Papers/arxiv_2410_18880/UndetectableLower.lean`: Support decomposition of closed highly symmetric sets, sign-flipping distributional invariance (Lemma 3.3), Gaussian undetectability lower bound (Theorem 3.2), error trade-offs (Section 3.1), and lower bound on `detectabilityRadius` (Theorem 1.2 Part 2).
- `Papers/arxiv_2410_18880/MaureySamson.lean`: Dimension-free Maurey–Samson infimal-convolution MGF and lower-tail concentration inequality (`convex_lipschitz_unitCube_lower_tail`) on `[0, 1]ⁿ`.
- `Papers/arxiv_2410_18880/NonGaussianAndFocused.lean`: Non-Gaussian detectability upper bound (Theorem 4.1), non-Gaussian Talagrand undetectability lower bound (Theorem 4.2), polar-scaling duality for focused width (Definition 5.1 and Eqs. (5.3)–(5.4)), width monotonicity (Lemma 5.2), and focused detectability upper bound (Theorem 5.3).
- `Papers/arxiv_2410_18880/Examples.lean`: Worked examples from Sections 1.4 (`ballComplementSet`) and 5.1 & 5.4 (`fixedFirstCoordUnitSphere`), plus concrete joint-satisfiability witnesses in dimension `n = 2`.
- `Papers/arxiv_2410_18880/SparseExample.lean`: Sparse perturbation set `T_{n,s}` (`sparseBallComplementSet`, Section 1.5) with matching two-sided width and detectability radius bounds `≍ √(s ln(e n / s))`.

## Statement-by-Statement Correspondence

| Paper Reference (`mpv-can-we-spot-a-fake-final.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Question 1.1 & Section 1.1, Eq. (1.2) | `IsDetectable`, `detectabilityRadius` |
| Theorem 1.2 (Part 1, Eq. (1.6)) | `detectabilityRadius_le` |
| Theorem 1.2 (Part 2, Eq. (1.7)) | `detectabilityRadius_ge` |
| Section 1.4, Eq. (1.8) ($T_n = \{t \in \mathbb{R}^n : \|t\|_2 \ge 1\}$) | `ballComplementSet`, `inradius_ballComplementSet`, `scaledGaussianWidth_ballComplementSet_le_sqrt`, `scaledGaussianWidth_ballComplementSet_ge_sqrt_sub`, `detectabilityRadius_ballComplementSet_le`, `detectabilityRadius_ballComplementSet_ge` |
| Section 1.5, Eq. (1.9) ($T_{n,s} = \{t \in \mathbb{R}^n : \|t\|_2 \ge 1, \|t\|_0 \le s\}$) | `sparseBallComplementSet`, `isHighlySymmetric_sparseBallComplementSet`, `inradius_sparseBallComplementSet`, `scaledSup_sparseBallComplementSet`, `scaledGaussianWidth_sparseBallComplementSet_le`, `scaledGaussianWidth_sparseBallComplementSet_ge`, `detectabilityRadius_sparseBallComplementSet_le`, `detectabilityRadius_sparseBallComplementSet_ge` |
| Theorem 2.1 & Eq. (2.3) | `smul_half_polarHalfSpaceSet_disjoint`, `detectable_upper` |
| Remark 2.2 (origin-symmetric width lower bounds) | `originSymmetric_gaussianWidth_ge`, `inv_inradius_le_scaledGaussianWidth` |
| Section 2.1 (proximity test) | `proximityAcceptSet`, `proximityAcceptSet_eq_smul_polarHalfSpaceSet`, `proximity_test_error_bounds`, `proximity_test_isDetectable` |
| Definition 3.1 (highly symmetric set) | `IsHighlySymmetric` |
| Theorem 3.2 | `undetectable_lower` |
| Lemma 3.3 (sign flipping) | `sign_flipping_same_law` |
| Section 3.1 (undetectability) | `undetectability_error_sum_ge`, `undetectability_max_error_ge`, `not_undetectability_min_error_ge` |
| Theorem 4.1 | `detectable_upper_nonGaussian` |
| Theorem 4.2 | `convex_lipschitz_unitCube_lower_tail`, `undetectable_lower_nonGaussian` |
| Definition 5.1 & Eq. (5.2) | `IsFocusedCover`, `focusedWidth`, `focusedGaussianWidth` |
| Section 5.2, Eqs. (5.3)–(5.4) | `IsScaledFocusedCover`, `focusedWidth_eq_sInf_scaledWidth` |
| Lemma 5.2 (focusing reduces width) | `focusedWidth_le_scaledWidth` |
| Theorem 5.3 | `detectable_upper_focused` |
| Sections 5.1 & 5.4, Eq. (5.1) | `fixedFirstCoordUnitSphere`, `scaledGaussianWidth_fixedFirstCoordUnitSphere_ge`, `scaledGaussianWidth_fixedFirstCoordUnitSphere_ge_sqrt_sub`, `detectabilityRadius_fixedFirstCoordUnitSphere_le_hundred`, `focusedGaussianWidth_fixedFirstCoordUnitSphere_le` |
| Section 5.5 (Open conjectures) | `FocusedWidthLowerBoundConjecture`, `DetectabilityMonotonicityConjecture` |
