# One-dimensional coefficient inverse problems by transformation operators (`arXiv:2407.12205v1`)

Lean 4 (`v4.36.0`) formalization of **Oleg Imanuvilov** and **Masahiro Yamamoto**,
*One-dimensional coefficient inverse problems by transformation operators*,
[`arXiv:2407.12205v1`](https://arxiv.org/abs/2407.12205), published in *Inverse Problems*
(DOI [`10.1088/1361-6420/adcf13`](https://doi.org/10.1088/1361-6420/adcf13)).
All sound theorems and supporting machinery from `arXiv:2407.12205v1` are formalized under
standard Lean axioms; however, the literal hypothesis packages of `Theorem 4` (labeled `Moon1`
in `main.tex`) and `Corollary 5` (labeled `Moon3` in `main.tex`) are jointly unsatisfiable and
are formally refuted (see [`## Refuted Key Results`](#refuted-key-results) and
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *One-dimensional coefficient inverse problems by transformation operators*
- **Author(s)**: Oleg Imanuvilov, Masahiro Yamamoto
- **Copyright**: Copyright © 2025 Oleg Imanuvilov, Masahiro Yamamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.12205 (`arXiv:2407.12205v1`); DOI: https://doi.org/10.1088/1361-6420/adcf13; Inverse Problems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations in `Papers/arxiv_2407_12205/` are verified strictly under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on canonical `Mathlib`, `TauCeti`
(`TauCeti.Wkp`, `TauCeti.W1p`), and `PaperLib` (`PaperLib.Analysis.Sobolev.OneDimensionalHigher`,
`PaperLib.Analysis.Convolution.Titchmarsh.*`) carriers.

- **Sound uniqueness theorems, supporting PDE/Volterra/Goursat machinery, and counterexamples**:
  All sound results from `arXiv:2407.12205v1`—namely `Theorem 1` (TeX label `Moon`),
  `Corollary 2` (TeX label `AX`), `Corollary 3` (TeX label `AXX`), `Theorem 6` (which shares
  the duplicate TeX label `AX` with `Corollary 2` in `main.tex`), `Lemma 1` (TeX label `Asol`),
  `Lemma 2` (TeX label `main`), `Lemma 3` (using equation `(2.9)`), 1D unique continuation
  from `x = 0`, the `Remark on zero initial values` counterexample, and the Section 3
  inhomogeneous Volterra–Titchmarsh half-interval uniqueness and Liouville gauge reduction—are
  formalized with joint non-vacuity witnesses.
- **Generalizations relative to the paper statements**: `unique_continuation_1d`,
  `scalar_unique_continuation_1d`, `inhomog_cauchy_rhs_eq_zero`, `lemma2_main`, `lemma3_extension`,
  `lemma3_2_9`, `theorem1_moon`, `theorem6_ax`, and the Section 3 `section3_*_half_interval_uniqueness`
  theorems hold for arbitrary `σ : ℂ` (generalizing `σ ≠ 0` in the paper; `moon1_*` and
  `moon3_*` retain `σ ≠ 0` faithfully). `lemma3_extension` also extends `Lemma 3` (`lemma3_2_9`) to
  `x₀ ∈ [0, ℓ)` with arbitrary matching Neumann data. While `moon3_hypotheses_unsatisfiable` takes
  `r, r̃ ∈ C¹([0, ℓ])` matching `Corollary 5` (`main.tex:623`), the sound Section 3 advection core
  (`section3_advection_inhomog_half_interval_uniqueness` and
  `section3_advection_goursat_inhomog_half_interval_uniqueness`) takes `r, r̃ ∈ C²([0, ℓ])` so
  that the Liouville effective potentials `Peff, Qeff` lie in `C¹([0, ℓ])`.
- **Refuted literal statements (`Theorem 4` and `Corollary 5`)**: The literal hypothesis packages
  of `Theorem 4` (`Moon1`) and `Corollary 5` (`Moon3`) are jointly unsatisfiable
  under the paper's standing regularity assumptions (`u, ∂_t^m u ∈ C^{1,2}([0, T] × [0, ℓ])` with
  zero initial data and `σ ≠ 0` forces `∂_t^m ∂_x u(0, 0) = 0`, contradicting `(1.14)`). Both
  statements are formally refuted under standard Lean axioms (see [`## Refuted Key Results`](#refuted-key-results)
  and [Formalization Notes](#formalization-notes)), and positive uniqueness wrappers depending on those unsatisfiable
  hypotheses are omitted.
- **Section 5 (`main.tex:1471–1523`)**: Prose concluding remarks only (discusses reducing
  `σ ∂_t u = ∂_x(p(x) ∂_x u)` via the Liouville transform with details omitted; the Liouville
  reduction itself is formalized in `ZeroInitialUniqueness.lean`).

## Refuted Key Results

- **`Theorem 4` (TeX label `Moon1`, `main.tex:532–562`, `arXiv:2407.12205v1`)**:
  Refuted unconditionally under standard Lean axioms by
  `Papers.arxiv_2407_12205.moon1_deriv_zero_of_hypotheses` and
  `Papers.arxiv_2407_12205.moon1_hypotheses_unsatisfiable` (with standing-hypothesis
  non-vacuity `Papers.arxiv_2407_12205.moon1_standing_hypotheses_nonvacuous` and nontrivial
  consistency excluding `(1.14)` in `Papers.arxiv_2407_12205.moon1_without_nonvanishing_consistent`).
  See [Formalization Notes](#formalization-notes).
  - Downstream results not formalized (depend on refuted `Theorem 4` (`Moon1`)): `Corollary 5`
    (`Moon3`, `main.tex:621–661`), whose literal hypotheses inherit the same unsatisfiable
    nonvanishing condition `(1.18)` and whose paper proof reduces to `Theorem 4` via the Liouville
    gauge.
- **`Corollary 5` (TeX label `Moon3`, `main.tex:621–661`, `arXiv:2407.12205v1`)**:
  Directly refuted unconditionally under standard Lean axioms by
  `Papers.arxiv_2407_12205.moon3_deriv_zero_of_hypotheses` and
  `Papers.arxiv_2407_12205.moon3_hypotheses_unsatisfiable` (with standing-hypothesis
  non-vacuity `Papers.arxiv_2407_12205.moon3_standing_hypotheses_nonvacuous` and nontrivial
  consistency excluding `∂_t^m ∂_x u(0, 0) ≠ 0` in
  `Papers.arxiv_2407_12205.moon3_without_nonvanishing_consistent`). See [Formalization Notes](#formalization-notes).

Meanwhile, the underlying Section 3 mathematical argument—inhomogeneous half-interval uniqueness for
`L_Q w = -R(t) K(x, 0)` with `R(0) ≠ 0` and Liouville gauge reduction `W = exp(-(1/2) ∫_0^x r) u`—is
sound and formalized in `Papers.arxiv_2407_12205.section3_inhomog_half_interval_uniqueness`,
`Papers.arxiv_2407_12205.liouville_gauge_transform`,
`Papers.arxiv_2407_12205.section3_advection_inhomog_half_interval_uniqueness`, and
`Papers.arxiv_2407_12205.section3_advection_goursat_inhomog_half_interval_uniqueness`.

## Module & Theorem Map

| Source reference (`main.tex`) | Module | Primary declarations |
| :--- | :--- | :--- |
| `(1.1)`, `C^{1,2}`, `L_P`, `H³(0, ℓ)` (lines 176–285, 356–359) | [`Defs.lean`](Papers/arxiv_2407_12205/Defs.lean) | `IsC12On`, `evolutionOp`, `scalarEvolutionOp`, `iteratedTimeDeriv`, `AdmissibleSetReal`, `AdmissibleSetComplex` |
| Vandermonde time-derivative regularity & PDE differentiation | [`VandermondeTimeDerivAux.lean`](Papers/arxiv_2407_12205/VandermondeTimeDerivAux.lean), [`VandermondeTimeDeriv.lean`](Papers/arxiv_2407_12205/VandermondeTimeDeriv.lean) | `vandermonde_timeDeriv_properties`, `iteratedTimeDeriv_zero_of_scalarEvolutionOp`, `iteratedTimeDeriv_zero_of_advection`, `scalarEvolutionOp_inhomog_iteratedTimeDeriv` |
| 1D unique continuation from `x = 0` Cauchy data (lines 393–396) | [`CarlemanMollifier1D.lean`](Papers/arxiv_2407_12205/CarlemanMollifier1D.lean), [`CarlemanEstimate1D.lean`](Papers/arxiv_2407_12205/CarlemanEstimate1D.lean), [`UniqueContinuation1D.lean`](Papers/arxiv_2407_12205/UniqueContinuation1D.lean) | `unique_continuation_1d`, `scalar_unique_continuation_1d`, `unique_continuation_1d_jointly_nonvacuous` |
| Goursat kernel construction, `C²` regularity, `(2.1)`, `(2.11)`, `(2.19)` | [`GoursatVolterra.lean`](Papers/arxiv_2407_12205/GoursatVolterra.lean), [`Goursat.lean`](Papers/arxiv_2407_12205/Goursat.lean), [`GoursatCharC1.lean`](Papers/arxiv_2407_12205/GoursatCharC1.lean), [`GoursatRegularity.lean`](Papers/arxiv_2407_12205/GoursatRegularity.lean) | `goursatKernel`, `goursatKernel_isC2`, `goursatKernel_pde_entrywise`, `goursatKernel_eq_zero_of_eqOn`, `goursatKernel_bound_2_19` |
| `Lemma 1` (TeX label `Asol`, lines 728–744) | [`GoursatSol.lean`](Papers/arxiv_2407_12205/GoursatSol.lean) | `IsGoursatSol`, `lemma1_asol` |
| Hyperbolic Cauchy uniqueness & Section 4 even extension | [`HyperbolicUniqueness.lean`](Papers/arxiv_2407_12205/HyperbolicUniqueness.lean) | `hyperbolic_cauchy_triangle_uniqueness`, `hyperbolic_half_triangle_uniqueness`, `evenExtendMatrix_isC2`, `even_extension_hyperbolic_uniqueness` |
| Volterra second-kind resolvent & Titchmarsh annihilation (lines 1174–1307) | [`VolterraResolvent1D.lean`](Papers/arxiv_2407_12205/VolterraResolvent1D.lean) | `volterraResolvent`, `complex_titchmarsh_cancel_of_contDiffOn`, `inhomog_cauchy_rhs_eq_zero` |
| `Lemma 2` (TeX label `main`, `(2.4)`, `(2.10)`, lines 749–885) | [`Transformation.lean`](Papers/arxiv_2407_12205/Transformation.lean) | `transformOp`, `isC12On_transformOp_of_goursatKernel`, `dxx_integral_transformOp`, `lemma2_main` |
| `Lemma 3` (using equation `(2.9)`, lines 891–1117) | [`TransformationExtension.lean`](Papers/arxiv_2407_12205/TransformationExtension.lean) | `lemma3_extension`, `lemma3_2_9`, `lemma3_extension_nonvacuous` |
| `Theorem 1` (`Moon`), `Corollary 2` (`AX`), `Corollary 3` (`AXX`) | [`SystemUniqueness.lean`](Papers/arxiv_2407_12205/SystemUniqueness.lean) | `theorem1_moon`, `corollary2_ax`, `corollary3_axx`, `corollary3_axx_of_real`, joint non-vacuity witnesses |
| `Theorem 6` (duplicate TeX label `AX`, lines 668–714, 1354–1469) | [`KnownNearZero.lean`](Papers/arxiv_2407_12205/KnownNearZero.lean) | `theorem6_ax`, `theorem6_ax_nonvacuous` |
| Refuted `Theorem 4` (`Moon1`), `Corollary 5` (`Moon3`), Section 3 core | [`ZeroInitialUniqueness.lean`](Papers/arxiv_2407_12205/ZeroInitialUniqueness.lean) | `moon1_hypotheses_unsatisfiable`, `moon3_hypotheses_unsatisfiable`, `liouville_gauge_transform`, `section3_inhomog_half_interval_uniqueness`, `section3_advection_inhomog_half_interval_uniqueness` |
| `Remark on zero initial values` (lines 590–615) | [`RemarkCounterexample.lean`](Papers/arxiv_2407_12205/RemarkCounterexample.lean) | `zero_initial_counterexample_remark`, `moon1_without_nonvanishing_consistent`, `moon3_without_nonvanishing_consistent` |

## Build

```bash
lake build
```

## Formalization Notes

Discrepancies observed while formalizing `main.tex`
(`arXiv:2407.12205v1`, Oleg Imanuvilov and Masahiro Yamamoto, *One-dimensional coefficient inverse
problems by transformation operators*). All counterexample and unsatisfiability theorems below are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Literal Hypothesis Unsatisfiability in `Theorem 4` (`Moon1`)

- **Location**: `main.tex`, Section 1, lines 532–562 (labeled `Moon1`,
  equations `(1.13)` and `(1.14)`, `arXiv:2407.12205v1`).
- **Observed discrepancy**: The literal statement assumes simultaneously that:
  1. `σ ∈ ℂ \ {0}` and `P, Q ∈ C¹([0, ℓ])` are real-valued;
  2. `u, ũ ∈ C^{1,2}([0, T] × [0, ℓ])` satisfy `σ ∂_t u = ∂_x^2 u - P(x) u` and
     `σ ∂_t ũ = ∂_x^2 ũ - Q(x) ũ` on `(0, T) × (0, ℓ)` with `u(0, x) = ũ(0, x) = 0` on `(0, ℓ)`;
  3. for some `m ∈ ℕ`, `∂_t^m u, ∂_t^m ũ ∈ C^{1,2}([0, T] × [0, ℓ])` (and `t ↦ u(t, x)` is `m`-times
     continuously differentiable on `[0, T]`); and
  4. `(1.14)`: `∂_t^m ∂_x u(0, 0) ≠ 0` (with `∂_t^j ∂_x u(0, 0) = 0` for all `j < m`).

  Under hypotheses (1)–(3), differentiating the homogeneous evolution equation `σ ∂_t u = ∂_x^2 u - P(x) u`
  inductively in `t` at `t = 0` (formalized via Vandermonde Taylor decomposition in
  `VandermondeTimeDeriv.lean`) implies `∂_t^j u(0, x) = 0` for all `0 ≤ j ≤ m` and `x ∈ [0, ℓ]`,
  and hence `∂_t^m ∂_x u(0, 0) = ∂_x (∂_t^m u)(0, 0) = 0`, contradicting `(1.14)`. Physically, a
  nonzero solution to the heat/Schrödinger equation with zero initial data and nontrivial boundary
  excitation on `(0, T)` either vanishes to infinite order at `t = 0` (so `∂_t^m ∂_x u(0, 0) = 0`
  for all `m`, as exhibited by the reflected heat kernel in `RemarkCounterexample.lean`) or lacks
  time derivatives continuous up to `t = 0` (e.g., `∂_t^m u ∉ C^{1,2}([0, T] × [0, ℓ])`).
- **Lean verification**:
  - `Papers.arxiv_2407_12205.moon1_deriv_zero_of_hypotheses` and
    `Papers.arxiv_2407_12205.moon1_hypotheses_unsatisfiable` (`ZeroInitialUniqueness.lean`) prove
    unconditionally under standard Lean axioms that the full literal hypothesis package of `Moon1`
    is unsatisfiable.
  - `Papers.arxiv_2407_12205.moon1_standing_hypotheses_nonvacuous` (`ZeroInitialUniqueness.lean`)
    and `Papers.arxiv_2407_12205.moon1_without_nonvanishing_consistent`
    (`RemarkCounterexample.lean`, using a nontrivial nonzero solution `0 < (u t ℓ).re` on `(0, T)`)
    show that the standing hypotheses excluding `(1.14)` are jointly consistent and non-vacuous.
  - `Papers.arxiv_2407_12205.section3_inhomog_half_interval_uniqueness`
    (`ZeroInitialUniqueness.lean`) formalizes the sound Section 3 mathematical core: for an
    inhomogeneous evolution equation `σ ∂_t w - ∂_x^2 w + Q(x) w = -R(t) K(x, 0)` with
    `R ∈ C¹([0, T])`, `R(0) ≠ 0`, zero initial data `w(0, ·) = 0`, and zero Cauchy data
    `w(·, 0) = ∂_x w(·, 0) = 0`, uniqueness `P = Q` holds on `[0, ℓ / 2]`.
- **Downstream results not formalized (depend on refuted `Theorem 4` (`Moon1`))**:
  `Corollary 5` (`Moon3`, `main.tex:621–661`), whose statement directly contains the same
  unsatisfiable condition `(1.18)` and whose paper proof reduces to `Theorem 4` via the Liouville
  gauge. Positive uniqueness wrappers conditioned on these unsatisfiable hypotheses are omitted.

### 2. Literal Hypothesis Unsatisfiability in `Corollary 5` (`Moon3`)

- **Location**: `main.tex`, Section 1, lines 621–661 (labeled `Moon3`,
  equation `(1.18)` at lines 641–648, `arXiv:2407.12205v1`).
- **Observed discrepancy**: `Corollary 5` extends `Theorem 4` to advection-diffusion equations
  `σ ∂_t u - ∂_x^2 u + r(x) ∂_x u + P(x) u = 0` under the same `C^{1,2}([0, T] × [0, ℓ])`
  regularity for `u, ∂_t^m u`, zero initial condition `u(0, ·) = 0`, and `∂_t^m ∂_x u(0, 0) ≠ 0`.
  By the same inductive time-differentiation argument (now including `r(x) ∂_x (∂_t^j u)(0, x)`),
  the standing PDE, regularity, and zero-initial-value assumptions force `∂_t^j u(0, x) = 0` for
  all `j ≤ m` and hence `∂_t^m ∂_x u(0, 0) = 0`.
- **Lean verification**:
  - `Papers.arxiv_2407_12205.moon3_deriv_zero_of_hypotheses` and
    `Papers.arxiv_2407_12205.moon3_hypotheses_unsatisfiable` (`ZeroInitialUniqueness.lean`) prove
    unconditionally under standard Lean axioms that the literal hypotheses of `Moon3` are jointly
    unsatisfiable (retaining the paper's `r, r̃ ∈ C¹([0, ℓ])` assumption).
  - `Papers.arxiv_2407_12205.moon3_standing_hypotheses_nonvacuous` (`ZeroInitialUniqueness.lean`)
    and `Papers.arxiv_2407_12205.moon3_without_nonvanishing_consistent`
    (`RemarkCounterexample.lean`) verify consistency of all standing hypotheses excluding
    `∂_t^m ∂_x u(0, 0) ≠ 0`.
  - `Papers.arxiv_2407_12205.liouville_gauge_transform` (for `r ∈ C¹([0, ℓ])`),
    `Papers.arxiv_2407_12205.section3_advection_inhomog_half_interval_uniqueness`, and
    `Papers.arxiv_2407_12205.section3_advection_goursat_inhomog_half_interval_uniqueness`
    (assuming `r, r̃ ∈ C²([0, ℓ])` so `Peff, Qeff ∈ C¹([0, ℓ])`, `ZeroInitialUniqueness.lean`)
    formalize the valid Liouville gauge reduction and inhomogeneous half-interval uniqueness for
    `P + (1/4) r^2 - (1/2) r'`.

### 3. Minor Typographical Notes

- **`Lemma 2`, equation `(2.4)` (`main.tex:777`)**: The second boundary equation in `(2.4)` prints
  `\partial_x \widetilde{v}(t, 0) = \partial_x \widetilde{u}(t, 0)`, where `\widetilde{u}` does
  not appear among the hypotheses of Lemma 2. Line 802 and the applications of Lemma 2 at lines 946
  and 1130 confirm the intended identity `\partial_x \widetilde{v}(t, 0) = \partial_x u(t, 0)`, which
  is proved in `Papers.arxiv_2407_12205.lemma2_main` (`Transformation.lean`).
- **`Theorem 1` proof (`main.tex:912`)**: The proof deduces `P(0) = Q(0)` from evaluating the PDE
  at `(0, 0)` and writing `\widetilde{u}^k(0, 0) > 0` for `ℂ^N`-valued solutions. The statement
  of `Theorem 1` (`Moon`) holds as stated; `Papers.arxiv_2407_12205.theorem1_moon`
  (`SystemUniqueness.lean`) invokes `lemma3_extension` directly at `x₀ = 0` using only
  invertibility of `(u¹(t₀, x) ··· u^N(t₀, x))` on `[0, ℓ]`.
- **Duplicate LaTeX label `AX` (`main.tex:360, 668`)**: Both `Corollary 2` (`main.tex:360`)
  and `Theorem 6` (`main.tex:668`) carry the TeX label `AX` in `main.tex`; in Lean they are
  formalized separately as `Papers.arxiv_2407_12205.corollary2_ax` (`SystemUniqueness.lean`) and
  `Papers.arxiv_2407_12205.theorem6_ax` (`KnownNearZero.lean`).
