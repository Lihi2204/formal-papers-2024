# Application of Meyer's Theorem on Quasicrystals to Exponential Polynomials and Dirichlet Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergii Yu. Favorov, *Application of Meyer's theorem on quasicrystals to exponential polynomials and Dirichlet series* (`arXiv:2411.07190`, DOI `10.1007/s00013-025-02140-y`, *Archiv der Mathematik*).

## Formalization Notes

Source: Sergii Yu. Favorov, *Application of Meyer's theorem on quasicrystals to exponential polynomials and Dirichlet series* (`arXiv:2411.07190`, DOI `10.1007/s00013-025-02140-y`, `main.tex`).

None.

## Source & Attribution

- **Title**: *Application of Meyer's theorem on quasicrystals to exponential polynomials and Dirichlet series*
- **Author(s)**: Sergii Favorov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.07190 (`arXiv:2411.07190v1`); DOI: https://doi.org/10.1007/s00013-025-02140-y; *Archiv der Mathematik*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, intermediate analytic and harmonic-analysis arguments, Meyer's quasicrystal theorem, Rosenthal's arithmetic-progression decomposition, and the main characterization theorem in `main.tex` (`arXiv:2411.07190`). Every theorem is proved completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or external postulates.

All declarations reside in `namespace Papers.arxiv_2411_07190` and are exported via `Papers/arxiv_2411_07190.lean`.

## Main Results

Let $Q(z) = \sum_{\omega \in \Omega} q_\omega e^{2\pi i \omega z}$ be an absolutely convergent Dirichlet series (`DirichletSeries`) with bounded real frequency set $\Omega \subset \mathbb{R}$ and only real zeros (`HasOnlyRealZeros`).

1. **Existence and uniqueness of half-plane logarithmic-derivative expansions** (`DirichletSeries.exists_logDerivHalfPlaneExpansion_of_hasOnlyRealZeros`, `DirichletSeries.eqOn_of_hasLogDerivHalfPlaneExpansion`): $Q'(z)/Q(z)$ admits unique half-plane Dirichlet series expansions in $\mathrm{Im}\, z > 0$ (frequencies $\gamma > 0$) and $\mathrm{Im}\, z < 0$ (frequencies $\gamma < 0$).
2. **Main characterization theorem for Dirichlet series** (`DirichletSeries.isFiniteProductOfSines_iff_hasLinearCoeffGrowth`, `DirichletSeries.isFiniteProductOfSines_iff_exists_logDeriv_linearGrowth`): given any half-plane expansion `HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg`, $Q$ is a finite product of sines (`IsFiniteProductOfSines`, $C e^{i a z} \prod_{j=1}^J \sin(\alpha_j z + \beta_j)$ with $C \in \mathbb{C}$ and $a, \alpha_j, \beta_j \in \mathbb{R}$) if and only if the coefficients $h_\gamma$ satisfy the linear growth bound $\sum_{0 < |\gamma| < r} |h_\gamma| = O(r)$ as $r \to \infty$ (`HasLinearCoeffGrowth h`).
3. **Specialization to finite exponential polynomials** (`ExpPoly.exists_logDerivHalfPlaneExpansion_of_hasOnlyRealZeros`, `ExpPoly.isFiniteProductOfSines_iff_hasLinearCoeffGrowth`, `ExpPoly.isFiniteProductOfSines_iff_exists_logDeriv_linearGrowth`): the exact same characterization holds for every finite exponential polynomial `P : ExpPoly` with only real zeros.
4. **Meyer's theorem and Rosenthal's decomposition** (`meyer_quasicrystal_mem_addCosetRing`, `meyer_quasicrystal_arithProg_decomp`): every nonzero level set of a locally finite finitely-valued complex measure whose Fourier transform is a locally finite measure of linear growth lies in the coset ring `AddSubgroup.cosetRing ℝ` and agrees up to a finite symmetric difference with a finite union of two-sided arithmetic progressions intersecting pairwise in at most one point.
5. **Concrete non-periodic witness** (`twoSineProductSeries_main_theorem`): joint verification of the hypotheses and main equivalence on the non-periodic two-sine product $Q(z) = \sin(\pi z)\sin(\sqrt{2}\,\pi z)$.

## Module Map

| Module | Contents | Source Location (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_07190.lean` | Root umbrella exporting all modules | Full paper |
| `Defs.lean` | `ExpPoly`, `DirichletSeries`, `HasOnlyRealZeros`, `IsFiniteProductOfSines`, `HasLogDerivHalfPlaneExpansion`, `HasLinearCoeffGrowth`, `IsAlmostPeriodicOnStrip` | `\label{s}`, L145–152 |
| `Necessity.lean` | Real-rootedness and Dirichlet series of sine products, single-sine geometric expansions, `necessity_of_isFiniteProductOfSines`, `twoSineProductSeries` | L105–108, L130–140 |
| `StripAlmostPeriodic.lean` | Bohr almost periodicity of `DirichletSeries` on $\mathbb{C}$ and uniform strip lower bounds away from zeros | L155–156, L172 |
| `AlmostPeriodicAlgebra.lean` | Strip almost-periodicity algebra, general holomorphic strip-AP Levin Ch. 6 Lemmas 1–2 (via Montel and Hurwitz), `Q'/Q` strip AP, real-line Bohr AP algebra and compact-support vanishing | L154–173, L277–303 |
| `ZeroDensity.lean` | Uniform unit-interval zero-count bound via Jensen's formula and vertical-line lower bounds | L164–170, L205–210 |
| `WienerSlice.lean` | Bohr mean-value extraction, Gelfand–Bohr Wiener $1/f$ invertibility in `AddLpOneAlgebra ℝ`, horizontal-slice expansions of `Q'/Q` | L174–175 |
| `ExtremalFreq.lean` | Frequency reflection and attainment of extremal frequencies $\omega^- = \inf \Gamma$ and $\omega^+ = \sup \Gamma$ | L175–176 |
| `HalfPlaneLogDeriv.lean` | Existence, vertical half-plane limits, and uniqueness of `HasLogDerivHalfPlaneExpansion` | Remark (L127), L173–177 |
| `ContourResidue.lean` | Fourier–Laplace extension, rapid horizontal decay, horizontal Fourier inversion, rectangular contour residue identity, local finiteness of zeros | L179–245 |
| `ZeroMeasureGrowth.lean` | Distributional contour-residue formula, linear-growth Fourier measure representation, bounded zero multiplicities | L211–251 |
| `MeyerQuasicrystal.lean` | Meyer's theorem on quasicrystals and Rosenthal's arithmetic-progression decomposition | L255–270 |
| `EntireOrderExp.lean` | Zero-free entire logarithms, exponential-type factorization via Borel–Carathéodory, sine-product reconstruction | L307–316 |
| `Sufficiency.lean` | Dyadic convergence, translation identity, vanishing remainder `ν = 0`, `sufficiency_of_linearCoeffGrowth`, main characterization theorems for `DirichletSeries` and `ExpPoly`, `twoSineProductSeries_main_theorem` | L113–128, L263–316 |

## Building

```bash
lake build
```
