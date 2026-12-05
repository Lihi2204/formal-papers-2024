# Formalization of *Upcoming Terminology in the World of Function Spaces* (`arXiv:2410.04437v1`)

## Formalization Notes

Source: Hans G. Feichtinger, *Upcoming Terminology in the World of Function Spaces*,
`arXiv:2410.04437v1` (`FeiLEPFunc24BB.tex`).

### 1. Transposed Solidity Inequality in Section 7, Definition 3(ii) (`\label{debqbf}`, lines 606–608)

- **Source statement (`arXiv:2410.04437v1`, Section 7, lines 606–608)**:
  For any $g \in \boldsymbol{X}$ and $f \in \mathscr{M}(\mathbb{R}^d)$ satisfying
  $|f(x)| \le |g(x)|$ almost everywhere, the printed text states that one has
  $g \in \boldsymbol{X}$ and $\|g\|_{\boldsymbol{X}} \le \|f\|_{\boldsymbol{X}}$.
- **Note**:
  The variables $f$ and $g$ are transposed in the conclusion relative to the solidity inequality
  (cf. Definition 2, lines 554–558: $|f(x)| \le |g(x)|$ a.e. with $g \in
  \boldsymbol{B}$ implies $f \in \boldsymbol{B}$ and $\|f\|_{\boldsymbol{B}} \le
  \|g\|_{\boldsymbol{B}}$). Under the printed inequality, testing $f = 0$ against
  $g = \mathbf{1}_{B(0, 1)}$ forces $\|g\|_{\boldsymbol{X}} \le \|0\|_{\boldsymbol{X}} = 0$ and
  hence $g = 0$ a.e., contradicting clause (iv) ($\mathbf{1}_{B(0, 1)} \in \boldsymbol{X}$).
- **Lean counterexamples & repaired formalization**:
  - `Papers.arxiv_2410_04437.SatisfiesLiteralDebqbfSolidity` formalizes the literal printed
    inequality.
  - `Papers.arxiv_2410_04437.no_space_satisfies_literal_debqbf` proves that no normed space over
    $\mathbb{R}^d$ containing $\mathbf{1}_{B(0, 1)}$ satisfies
    `SatisfiesLiteralDebqbfSolidity`.
  - `Papers.arxiv_2410_04437.not_literal_debqbf_solidity_lp` instantiates this refutation on
    $L^p(\mathbb{R}^d)$ ($1 \le p \le \infty$).
  - `MeasureTheory.IsBallBanachFunctionSpace` (in
    `PaperLib/MeasureTheory/BanachFunctionSpace/FatouKoethe.lean`) uses the intended solidity
    direction $\|f'\|_E \le \|g\|_E$ for $|f'| \le |\iota(g)|$ a.e.

### 2. Omitted Nonnegativity and Norm-Boundedness Hypotheses in Section 7, Definition 3(iii) (`\label{debqbf}`, lines 611–616)

- **Source statement (`arXiv:2410.04437v1`, Section 7, lines 611–616)**:
  For any sequence $\{f_n\}_{n \in \mathbb{N}}$ in $\boldsymbol{X}$ with $f_n(x) \uparrow f(x)$
  a.e. for some $f \in \mathscr{M}(\mathbb{R}^d)$, the printed text states that one has
  $f \in \boldsymbol{X}$ and $\|f_n\|_{\boldsymbol{X}} \uparrow \|f\|_{\boldsymbol{X}}$.
- **Note**:
  Because $\boldsymbol{X}$ is a normed linear space whose norm $\|\cdot\|_{\boldsymbol{X}}$ is
  finite-valued on $\boldsymbol{X}$ (lines 595–598), two standard hypotheses of the sequential
  Fatou property are omitted in clause (iii):
  1. *Uniform norm-boundedness* ($\sup_{n \in \mathbb{N}} \|f_n\|_{\boldsymbol{X}} < \infty$):
     on $L^p(\mathbb{R}^d)$ ($d \ge 1$, $1 \le p < \infty$), the nonnegative sequence
     $f_n = \mathbf{1}_{B(0, n + 1)} \in L^p(\mathbb{R}^d)$ increases pointwise everywhere to the
     finite-valued measurable function $1$, yet $1 \notin L^p(\mathbb{R}^d)$.
  2. *Nonnegativity* ($0 \le f_n(x)$ a.e.): on $L^p(\mathbb{R}^d)$ ($1 \le p \le \infty$), the
     norm-bounded sequence $g_n = -(n + 1)^{-1} \mathbf{1}_{B(0, 1)}$ increases pointwise
     everywhere to $0 \in L^p(\mathbb{R}^d)$, yet $\|g_n\|_{L^p}$ strictly decreases to $0$
     rather than increasing.
- **Lean counterexamples & repaired formalization**:
  - `Papers.arxiv_2410_04437.not_unguarded_fatou_lp_of_ne_top` constructs
    $f_n = \mathbf{1}_{B(0, n + 1)}$ in $L^p(\mathbb{R}^d)$ ($d \ge 1$, $1 \le p < \infty$).
  - `Papers.arxiv_2410_04437.not_signed_monotone_norm_fatou_lp` constructs
    $g_n = -(n + 1)^{-1} \mathbf{1}_{B(0, 1)}$ in $L^p(\mathbb{R}^d)$ ($1 \le p \le \infty$).
  - `MeasureTheory.HasSequentialFatouProperty` (in
    `PaperLib/MeasureTheory/BanachFunctionSpace/FatouKoethe.lean`) includes both nonnegativity
    and uniform norm-boundedness.

## Source & Attribution

- **Title**: *Upcoming Terminology in the World of Function Spaces*
- **Author(s)**: Hans G. Feichtinger
- **Copyright**: Copyright © 2024 Hans G. Feichtinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04437 (`arXiv:2410.04437v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, structural propositions, separation
counterexamples, and functional-analytic theorems of Hans G. Feichtinger,
*"Upcoming Terminology in the World of Function Spaces"*, `arXiv:2410.04437v1`
(`FeiLEPFunc24BB.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Banach spaces of tempered distributions & Triebel's norm classification (Section 2)**:
   continuous linear embeddings `B ↪ 𝓢'(ℝᵈ)`, sequential characterization of continuity
   (`continuous_toTemperedDistribution_iff_seq`), instantiations on `Lᵖ(ℝᵈ)`, Bessel-potential,
   Sobolev, and inhomogeneous Besov spaces, De Wilde closed-graph automatic continuity for
   `𝓢(ℝᵈ) ↪ B` with dual embedding `B' ↪ 𝓢'(ℝᵈ)` under Schwartz density, and Triebel's regional,
   admissible, and domestic norms.
2. **BK-spaces and sequence space solidity (Section 3)**: indexed BK-spaces over arbitrary
   discrete domains, solid BK-spaces and weighted `ℓ^p` spaces, Closed-Graph automatic continuity
   for inclusions `B¹ ⊆ B²` between BK-spaces, and Fourier coefficient spaces `ℱL^p(𝕋)`
   (`1 ≤ p ≤ ∞`), proving that `ℱL^p(𝕋)` is a BK-space for all `1 ≤ p ≤ ∞` and is solid if and
   only if `p = 2`.
3. **Homogeneous Banach spaces, Segal algebras & Double Modules (Sections 4 and 8)**:
   submultiplicative and Beurling weights, contractive embeddings `L¹_w ↪ L¹`, Katznelson
   homogeneous Banach spaces with Bochner vector-valued convolution action
   `‖g * f‖_E ≤ ‖g‖_{L¹} ‖f‖_E`, Reiter Segal algebras, unitary character modulation
   `χ_s(x) = exp(2π i ⟪s, x⟫)`, contractive pointwise Banach module actions of `L^∞(ℝᵈ)` and
   `C₀(ℝᵈ)` on solid BF-spaces, and Beurling-weighted translation- and modulation-invariant spaces.
4. **Banach function spaces, harmonic-analysis BF-spaces & Köthe duality (Sections 5 and 6)**:
   point evaluations on `C₀(ℝᵈ)` versus `Lᵖ(ℝᵈ)`, Luxemburg–Zaanen Banach function spaces versus
   solid BF-spaces, separation via `L¹_{1 + ‖x‖²}(ℝᵈ)`, Köthe `α`-duals with Closed-Graph
   automatic continuity and unconditional Fatou saturation, the Lorentz–Luxemburg biduality
   theorem, non-Fatou witnesses `c₀(ℕ)` and `L^∞_0(ℝᵈ)`, discrete-group BF/BK equivalence, and
   translation-invariant solid BF-spaces on locally compact abelian groups.
5. **Ball Banach function spaces & Definition 3 witnesses (Section 7)**: ball Banach function
   spaces on proper metric measure spaces, the `0 < p < 1` Schwartz-pairing singularity on `Lᵖ(ℝ)`,
   and counterexample witnesses for the printed inequalities in Definition 3 (`\label{debqbf}`;
   see `## Formalization Notes`).

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv_2410_04437.lean` | Exports all paper formalization modules under `Papers.arxiv_2410_04437` |
| Section 2 (Triebel norms) | `Papers/arxiv_2410_04437/TemperedNorms.lean` | `IsTemperedDistributionSpace`, `schwartzInclusionCLM`, `isTemperedDistributionSpace_strongDual_of_schwartz_dense`, `IsRegionalNorm`, `IsAdmissibleTemperedNorm`, `AreDomesticNorms` |
| Section 3 (BK-spaces) | `Papers/arxiv_2410_04437/BKSpaces.lean` | `IsIndexedBKSpace`, `IsSolidIndexedBKSpace`, `WeightedEllP`, `bkInclusionCLM`, `FourierCoeffLp`, `isSolidIndexedBKSpace_fourierCoeffLp_iff` |
| Sections 4 & 8 (Harmonic analysis & Double modules) | `Papers/arxiv_2410_04437/HarmonicDoubleModules.lean` | `IsBeurlingWeight`, `weightedLpOneToLpOneCLM`, `IsHomogeneousBFSpace`, `convAction`, `norm_convAction_le`, `IsSegalAlgebra`, `modulateSolidCLM`, `c0PointwiseActCLM`, `IsTranslationModulationInvariantSpace` |
| Sections 5 & 6 (BFS, BF-spaces & Köthe duals) | `Papers/arxiv_2410_04437/FunctionSpaceComparison.lean` | `norm_evalCLM_c0_euclideanSpace`, `not_exists_continuous_pointEval_lp`, `not_isLuxemburgZaanenBFSpace_weightedLpOne_quadWeight`, `hasSequentialFatouProperty_iff_exists_koetheDual_equiv`, `not_hasSequentialFatouProperty_c0_count`, `VanishingEssSup`, `isBFSpace_count_iff_isIndexedBKSpace`, `IsTranslationInvariantSolidBFSpace` |
| Section 7 (Ball BFS & Definition 3) | `Papers/arxiv_2410_04437/BallBanachSpaces.lean` | `exists_memLp_lt_one_not_integrable_schwartz_bump`, `SatisfiesLiteralDebqbfSolidity`, `no_space_satisfies_literal_debqbf`, `not_unguarded_fatou_lp_of_ne_top`, `not_signed_monotone_norm_fatou_lp` |
| Reusable library (`MeasureTheory`) | `PaperLib/MeasureTheory/BanachFunctionSpace/Basic.lean` | `MeasureTheory.IsBFSpace`, `MeasureTheory.IsSolidBFSpace`, `MeasureTheory.linftyActCLM`, `MeasureTheory.IsLuxemburgZaanenBFSpace`, `MeasureTheory.WeightedLpOne` |
| Reusable library (`MeasureTheory`) | `PaperLib/MeasureTheory/BanachFunctionSpace/FatouKoethe.lean` | `MeasureTheory.HasSequentialFatouProperty`, `MeasureTheory.KoetheDual`, `MeasureTheory.koetheMulCLM`, `MeasureTheory.koetheBidualEquiv`, `MeasureTheory.IsBallBanachFunctionSpace` |
