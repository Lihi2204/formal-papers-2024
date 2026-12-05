# An Approximate Taylor Theorem for Analytic Lipschitz Functions

Formalization in Lean 4 of Stephen Deterding, *An Approximate Taylor Theorem for Analytic Lipschitz Functions*, constructed in namespace `Papers.arxiv_2408_02522`.

## Formalization Notes

The notes below record verified statement and proof discrepancies identified while formalizing Stephen Deterding, *An Approximate Taylor Theorem for Analytic Lipschitz Functions* (`arXiv:2408.02522`, DOI `10.1007/s00365-026-09752-9`, Constructive Approximation), together with the formal repairs proved in the Lean 4 development and compiling counterexamples in `Papers/arxiv_2408_02522/ErrataCounterexamples.lean`.

### 1. Support of the de Leeuw representing measure (`main.tex:178`)

- **Compiled statement (`main.tex:178`)**: Taking $X = \partial U$, the text states that every continuous linear functional $L \in \mathrm{lip}_\alpha(U)^*$ admits a Borel-regular representing measure $\mu$ on $X \times X = \partial U \times \partial U$ with no mass on the diagonal:
  $$L(f) = \int_{\partial U \times \partial U} \frac{f(z) - f(w)}{|z - w|^\alpha}\, d\mu(z, w).$$
- **Note**: Even restricting to $\mathbb{C}$-linear functionals annihilating constants ($L(1) = 0$), a functional depending on interior values in $U$ cannot in general be represented on $\partial U \times \partial U$: on $U = B(0, 1) \subset \mathbb{C}$ with $\alpha = 1/2$, the functional $L(f) = f(0) - f(3/4)$ annihilates constants and is nonzero on the Lipschitz bump $\varphi(z) = \max(1/2 - |z|, 0)$, whose continuous extension to $\overline{U}$ vanishes identically on $\partial U$.
- **Counterexample**: `Papers.arxiv_2408_02522.erratum_deLeeuw_boundary_support` in `ErrataCounterexamples.lean`.
- **Formalization repair**: Extending $f \in A_\alpha(U)$ isometrically to $\overline{U}$ (`AnalyticLittleHolder.evalClosure`) and applying `HolderSpace.exists_deLeeuw_kernel_representation` on the compact metric space $\overline{U}$ produces a complex Borel measure $\mu$ supported on $\overline{U} \times \overline{U}$ with zero variation on the diagonal and on $\{x\} \times \mathbb{C}$ (`exists_deLeeuw_pointDerivCLM` in `PointDerivationRep.lean`).

### 2. Boundary difference quotients in $A_\alpha(U)$ (`main.tex:207`)

- **Compiled proof (`main.tex:190–225`, line `207`)**: In the proof of Theorem 1, the text asserts that for every $f \in A_\alpha(U)$ and $y \in \mathbb{C}$, the difference quotient $\frac{f(z) - f(y)}{z - y}$ belongs to $A_\alpha(U)$.
- **Note**: While this holds for interior points $y \in U$, it can fail when $y \in \partial U$: on $U = B(0, 1)$ with $\alpha = 1/2$ and $y = 1 \in \partial U$, the lacunary analytic function $f(z) = \sum_{n=0}^\infty 5^{-n} z^{16^n}$ belongs to $A_{1/2}(U)$, whereas $(f(z) - f(1))/(z - 1)$ is unbounded near $z = 1$ along $(0, 1)$ and hence does not lie in $A_{1/2}(U)$.
- **Counterexample**: `Papers.arxiv_2408_02522.erratum_diffQuot_boundary_pole` in `ErrataCounterexamples.lean`.
- **Formalization repair**: `integral_rep_of_boundedPointDerivation_of_mem_open` proves the representation directly for $y \in U$, and `integral_rep_of_boundedPointDerivation` (`PointDerivationRep.lean`) proves it for general $y \in \mathbb{C} \setminus \{x\}$ satisfying the Set 1 and Set 3 integrability hypotheses using Vitushkin localization around $y$ and dominated convergence (with `evalWeight_eq_zero_of_notMem_closure` showing $c(y) = 0$ outside $\overline{U}$).

### 3. Finiteness and null-mass conditions for singular-kernel sublevel sets (`main.tex:233, 291, 344, 349`)

- **Compiled statements (`main.tex:233, 291, 344`)**: Lemma 2, Lemma 4, and Theorem 5 are stated for an arbitrary measure $\mu$ on $\mathbb{C} \times \mathbb{C}$, without requiring $\mu$ to be finite or to vanish on $\{(x, x)\}$ (or on $\{x\} \times \mathbb{C}$ when $b = 0$).
- **Discrepancies**:
  1. For the infinite Lebesgue product measure $\mu = m \times m$ on $\mathbb{C} \times \mathbb{C}$, the singular-kernel integral is $+\infty$ at every $y \neq x$, so the sublevel set $\{y : \int < \delta\}$ is contained in $\{x\}$ and has area density $0$ at $x$.
  2. Even for a probability measure $\mu = \delta_{(x, x)}$ when $b + c = a$ (the exponent balance in Sets 2–4), the integrand evaluates to $1$ for every $y \neq x$, so for $0 < \delta \le 1$ the sublevel set is contained in $\{x\}$ and lacks full area density at $x$.
  3. For Set 1 ($b = 0, a = c = 1$), $\mu(\{(x, x)\}) = 0$ is still insufficient: for $\mu = \delta_{(x, w)}$ with $w \neq x$, one has $\mu(\{(x, x)\}) = 0$ while $\mu(\{x\} \times \mathbb{C}) = 1 \neq 0$, and the Set-1 sublevel set for $0 < \delta \le 1$ is again contained in $\{x\}$.
- **Counterexamples**: `erratum_infinite_measure_sublevel`, `erratum_dirac_diagonal_sublevel`, and `erratum_dirac_axis_sublevel₁` in `ErrataCounterexamples.lean`.
- **Formalization repair**: All averaged-integral and full-area-density lemmas in `AreaDensity.lean` take `[IsFiniteMeasure μ]` (applied to the total variation measure $\lvert \mu \rvert$); the boundary case $b + c = a$ assumes $\mu(\{(x, x)\}) = 0$ (`hasFullAreaDensityAt_sublevel_lintegral`), and the $b = 0$ case assumes $\mu(\{x\} \times \mathbb{C}) = 0$ (`hasFullAreaDensityAt_sublevel_lintegral_one`). By `exists_deLeeuw_pointDerivCLM`, the representing measure $\mu$ has finite total variation satisfying $\lvert \mu \rvert(\{x\} \times \mathbb{C}) = 0$ (hence also $\lvert \mu \rvert(\{(x, x)\}) = 0$). (When $b + c < a$, as in Sets 5 and 6 for $t \ge 1$, finiteness of $\mu$ suffices without null-mass assumptions.)

### 4. Union versus intersection of the six exceptional sublevel sets (`main.tex:344–367, 444, 467, 510, 526`)

- **Compiled statements and proofs**: Theorem 5 (`main.tex:346`) defines $E$ as the *union* of the six sublevel sets, and the proofs of Theorem 7 (`main.tex:444`) and Theorem 8 (`main.tex:467–526`) take $E$ to be that union while applying all six bounds simultaneously (Sets 5–6 to bound $c(y)$, and Sets 1–4 to bound the two remainder integrals in equation (3)).
- **Note**: Membership in the union only provides at least one of the six inequalities rather than all six: for the finite measure $\mu = \delta_{(1, 0)}$ on $\mathbb{C} \times \mathbb{C}$ (whose support is disjoint from both the diagonal and $\{0\} \times \mathbb{C}$), the point $y = 1/4$ lies in Set 5 (and hence in the union) for $t = 1, \alpha = 1/2, \delta = 1/4$, yet fails Set 1 ($1/3 \not< 1/4$) and lies outside the intersection.
- **Counterexample**: `Papers.arxiv_2408_02522.erratum_union_ne_inter` in `ErrataCounterexamples.lean`.
- **Formalization repair**: `AreaDensity.lean` proves full area density at $x$ for both the union (`exceptionalSetUnion_hasFullAreaDensityAt`) and the intersection (`exceptionalSetInter_hasFullAreaDensityAt`), using measurability of the six sublevel sets (`HasFullAreaDensityAt.inter`); Theorem 7 (`exists_fullAreaDensityAt_evalWeight`) uses `exceptionalSublevel₅ ∩ exceptionalSublevel₆`, and `approximate_taylor` uses `exceptionalSetInter`.

### 5. Taylor remainder norm inequality versus equality (`main.tex:466`)

- **Compiled proof (`main.tex:466`)**: In the proof of Theorem 8, the norm bound for the Taylor remainder $g = R_x^t f$ is written as an equality $\|g\|_{\mathrm{Lip}_\alpha(U)} = C \|f\|_{\mathrm{Lip}_\alpha(U)}$.
- **Note**: In general, $f \mapsto R_x^t f$ is a bounded linear operator rather than a scalar multiple of an isometry, so only $\|R_x^t f\|_{\mathrm{Lip}_\alpha(U)} \le C \|f\|_{\mathrm{Lip}_\alpha(U)}$ holds: on $U = B(0, 1) \setminus \{0\}$ with $\alpha = 1/2$, $x = 0$, $t = 1$, one has $R_0^1(1) = 0$ (with $1 \neq 0$) while $R_0^1(z^2) = z^2 \neq 0$, so no constant $C \in \mathbb{R}$ gives equality for all $f$.
- **Counterexample**: `Papers.arxiv_2408_02522.erratum_taylorRemainder_eq_vs_le` in `ErrataCounterexamples.lean`.
- **Formalization repair**: `exists_norm_taylorRemainder_le` (`PointDerivation.lean`) establishes the sharp inequality `‖taylorRemainder ... f‖ ≤ C * ‖f‖` with `0 < C`, which suffices for the proof of `approximate_taylor`.

## Source & Attribution

- **Title**: *Approximate Taylor theorem for analytic Lipschitz functions*
- **Author(s)**: Stephen Deterding
- **Copyright**: Copyright © 2024 Stephen Deterding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02522 (`arXiv:2408.02522`); DOI: `10.1007/s00365-026-09752-9`; Constructive Approximation (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All theorems, definitions, and counterexamples in `Papers.arxiv_2408_02522` (together with their supporting prerequisites in `PaperLib`) are formally verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no external axiomatic pillars.

Every compiled theorem, lemma, and proof construction in `main.tex` is formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.HolderSpace`, `TauCeti.HolderSpace.littleHolder`, `MeasureTheory.ComplexMeasure`, `TauCeti.HasDensityAt`). Verified statement discrepancies in the source preprint (together with formal repairs and compiling counterexamples) are recorded in `## Formalization Notes`.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2408_02522.lean](Papers/arxiv_2408_02522/) | Top-level entry | Re-exports all paper modules |
| [AreaDensity.lean](Papers/arxiv_2408_02522/AreaDensity.lean) | Sections 1 & 3 (Lemmas 2–4, Theorem 5) | `HasFullAreaDensityAt`, `HasApproxDerivAt`, `ennAreaAvgKernel`, `tendsto_double_lintegral_areaAvgKernel`, `hasFullAreaDensityAt_sublevel_lintegral`, `exceptionalSublevel₁`–`₆`, `exceptionalSetUnion_hasFullAreaDensityAt`, `exceptionalSetInter_hasFullAreaDensityAt` |
| [AnalyticLittleHolder.lean](Papers/arxiv_2408_02522/AnalyticLittleHolder.lean) | Section 2 (Equation (1)–line 189) | `AnalyticLittleHolder`, `norm_eq_seminorm_add_iSup`, `completeSpace_of_isOpen`, `evalClosure`, `exists_littleHolder_global_extension`, `AdmitsBoundedPointDerivationAt`, `.of_le`, `admitsBoundedPointDerivationAt_puncturedBall`, `puncturedBallInvSubTwo` |
| [PointDerivation.lean](Papers/arxiv_2408_02522/PointDerivation.lean) | Sections 2 & 4 (lines 173–189, 465–498) | `AnalyticLittleHolder.ofLittleHolder`, `exists_holomorphic_nhds_approx`, `pointDerivCLM`, `pointDerivCLM_subPow`, `pointDerivCLM_subPow_mul_eq_zero_of_vanish`, `AnalyticLittleHolder.taylorRemainder`, `exists_norm_taylorRemainder_le` |
| [PointDerivationRep.lean](Papers/arxiv_2408_02522/PointDerivationRep.lean) | Section 2 (Theorem 1, lines 178–225) | `exists_deLeeuw_pointDerivCLM`, `evalWeightKernel`, `evalWeight`, `evalRepKernel`, `evalWeight_eq_zero_of_notMem_closure`, `integral_rep_of_boundedPointDerivation_of_mem_open`, `integral_rep_of_boundedPointDerivation` |
| [ApproximateTaylor.lean](Papers/arxiv_2408_02522/ApproximateTaylor.lean) | Section 4 (Lemma 6, Theorems 7–8) | `inv_sub_eq_sum_add_rem`, `sub_pow_mul_inv_sub_eq_sum`, `evalWeight_sub_factorial_lt`, `exists_fullAreaDensityAt_evalWeight`, `approximate_taylor`, `approximate_taylor_of_mem_open`, `approximate_taylor_puncturedBall_witness` |
| [ErrataCounterexamples.lean](Papers/arxiv_2408_02522/ErrataCounterexamples.lean) | Formalization notes checks | `erratum_deLeeuw_boundary_support`, `erratum_diffQuot_boundary_pole`, `erratum_infinite_measure_sublevel`, `erratum_dirac_diagonal_sublevel`, `erratum_dirac_axis_sublevel₁`, `erratum_union_ne_inter`, `erratum_taylorRemainder_eq_vs_le` |

## Upstream Reusable Library Modules

The general theory of compact-metric little Hölder duals, dense/McShane extensions, Vitushkin $\bar\partial$-localization, and complex Riesz–Markov representation was extracted into paper-independent modules under `PaperLib/`:

- `PaperLib.MeasureTheory.Measure.ComplexRieszMarkov`: complex Riesz–Markov representation (`exists_complexMeasure_integralContinuousMap_eq`) and off-diagonal / axis antisymmetrization for complex product measures.
- `PaperLib.Analysis.Holder.Extension`: isometric dense-set extension (`HolderSpace.denseExtend`, `HolderSpace.denseExtendEquiv`) and concave-modulus McShane extension (`HolderSpace.exists_littleHolder_extend_real`, `HolderSpace.exists_littleHolder_extend_complex`).
- `PaperLib.Analysis.Holder.DeLeeuw`: de Leeuw's difference-quotient kernel (`HolderSpace.diffQuotKernel`) and kernel-only integral representation (`HolderSpace.exists_deLeeuw_representation`, `HolderSpace.exists_deLeeuw_kernel_representation`).
- `PaperLib.Analysis.Complex.VitushkinApprox`: Vitushkin $\bar\partial$-localization on `littleHolder α ℂ ℂ` (`vitushkinLocalizeBump`, `exists_littleHolder_differentiableOn_nhds_union_singleton`).

## Build & Verify

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_02522'
lake exe axioms --module 'Papers.arxiv_2408_02522'
```
