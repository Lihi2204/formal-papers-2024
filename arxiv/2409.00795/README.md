# Analysis of a Mathematical Model for Malaria Using Data-Driven Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies between the compiled LaTeX source (`new1.tex`, `arXiv:2409.00795v2`) and the exact algebraic identities were identified and resolved during formalization:

### 1. Leading Coefficient Sign Condition in Lemma 2.3 (`new1.tex:321-324`)

- **Source location**: `new1.tex`, lines 321–324 (`arXiv:2409.00795v2`, Lemma 2.3).
- **Description**: Lemma 2.3 states that for a cubic polynomial $f(x) = a x^3 + b x^2 + c x + d$ to have all roots with negative real part, the conditions $a > 0$, $b > 0$, $c > 0$, $d > 0$, and $b c - a d > 0$ are necessary (and Theorem 2.2 immediately applies the converse sufficiency direction for $a = 1 > 0$). Without normalizing the overall sign of $f$, the condition $a > 0$ is not necessary: multiplying a Hurwitz-stable monic cubic by $-1$ preserves its roots while reversing the signs of all coefficients.
- **Counterexample**: The cubic $f(z) = -z^3 - 3 z^2 - 3 z - 1 = -(z + 1)^3$ has all roots equal to $z = -1$ (with $\operatorname{Re}(z) = -1 < 0$), yet $a = -1 \ngtr 0$. Formalized in `Papers.arxiv_2409_00795.cubic_routhHurwitz_neg_leading_counterexample` (`Papers/arxiv-2409.00795/Endemic.lean`).
- **Sharp statement**: Under the positive-leading-coefficient normalization $a > 0$, all complex roots of $a z^3 + b z^2 + c z + d$ satisfy $\operatorname{Re}(z) < 0$ if and only if $b > 0$, $c > 0$, $d > 0$, and $a d < b c$. Formalized in `Papers.arxiv_2409_00795.cubic_routhHurwitz_iff`, `cubic_routhHurwitz_necessary_of_pos`, and `cubic_routhHurwitz_sufficient_of_pos` (`Papers/arxiv-2409.00795/Endemic.lean`).

### 2. Typographical Parameter Substitutions in Equation `(2.2)` and the Displayed Endemic Jacobian

- **Source locations**: `new1.tex`, line 218 (`(2.2)`), lines 276–280 (`b, c, d`), and lines 312–313 (endemic Jacobian display) in `arXiv:2409.00795v2`.
- **Description**:
  1. Line 218 prints $-(\gamma_h - \mu_h) I_h$ in the $dI_h/dt$ equation of `(2.2)`, whereas `(2.1)` (line 137), the linearized system (line 226), and the disease-free Jacobian (line 236) all use the recovery-plus-mortality rate $-(\gamma_h + \mu_h) I_h$.
  2. Lines 312–313 print $\beta_h$ in place of $\beta_m$ in the mosquito-infection entries of the displayed endemic Jacobian, and lines 276–280 print $\beta_h$ in place of $\beta_m$ and $N_h^*$ in place of $N_h^2$ in the displayed expressions for $b, c, d$, whereas the characteristic polynomial on line 318 uses the exact partial derivatives of `(2.1)` with $\beta_m$ and $N_h^2$.
- **Resolution**: `normSirSiField`, `sirSiJacobian`, `endemicCubicB`, `endemicCubicC`, and `endemicCubicD` use the exact derivatives of `(2.1)` matching the characteristic polynomial on line 318.

### 3. Complex Conjugate Roots in Theorem 2.1 (`new1.tex:248-252`)

- **Source location**: `new1.tex`, lines 248–252 (`arXiv:2409.00795v2`, proof of Theorem 2.1).
- **Description**: The proof text writes the remaining two quadratic eigenvalues using real square roots, whereas complex conjugate roots can also occur and likewise have negative real part $-(\mu_m + \mu_h + \gamma_h) / 2 < 0$.
- **Resolution**: `dfeJacobian_isHurwitzStable_iff_R0_lt_one` (`Papers/arxiv-2409.00795/DiseaseFree.lean`) handles both real and complex conjugate roots.

### 4. Numerical Approximation in Optimal Altitude Prose (`new1.tex:821`)

- **Source location**: `new1.tex`, line 821 (`arXiv:2409.00795v2`, Subsection 2.4).
- **Description**: The symbolic optimal altitude $h = \xi \sqrt{\ln 2}$ for `(2.3)` is exact, whereas the numerical prose approximation on line 821 evaluates $\sqrt{\xi \ln 2}$ rather than $\xi \sqrt{\ln 2}$ when substituting $\xi \in \{20000, 40000\}$.
- **Resolution**: `altFactor_eq_quarter_iff` and `transmissionRate_eq_max_iff` (`Papers/arxiv-2409.00795/TransmissionRate.lean`) formalize the exact symbolic optimum $h = \xi \sqrt{\ln 2}$.

## Source & Attribution

- **Title**: *Analysis of a mathematical model for malaria using data-driven approach*
- **Authors**: Adithya Rajnarayanan, Manoj Kumar, Abdessamad Tridane
- **e-Print**: [arXiv:2409.00795v2](https://arxiv.org/abs/2409.00795) (`q-bio.PE`, `cs.LG`, `math.DS`, submitted 2024-09-01, updated 2024-12-31; formalized from `new1.tex`)
- **Original License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (`SPDX: CC-BY-4.0`)
- **Attribution Notice**: Adapted (AI-generated Lean 4 formalization) from the source paper above; original paper copyright (c) 2024 the authors, licensed under CC BY 4.0, provided without warranties. No endorsement by the original authors is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, and theorems in Section 2 of `arXiv:2409.00795v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Five-compartment SIR–SI malaria model & basic reproduction number (`Basic.lean`)**:
   - The unnormalized five-compartment ODE system `(2.1)` for human compartments `(S_h, I_h, R_h)` and mosquito compartments `(S_m, I_m)` (`sirSiField`), total population balance laws (`sirSiField_human_total`, `sirSiField_mosquito_total`), the population-normalized system `(2.2)` (`normSirSiField`), scaling conjugacy (`sirSiField_scaleCompartments`), the basic reproduction number `R₀ = (β_h β_m Γ_h Γ_m) / (μ_h μ_m² (μ_h + γ_h))` (`basicReproductionNumber`), and the exact Fréchet derivative of the vector field (`sirSiJacobian`, `hasFDerivAt_sirSiField`).
2. **Disease-free steady state & Theorem 2.1 (`DiseaseFree.lean`)**:
   - Normalized and unnormalized disease-free equilibria (`normDfeState`, `dfeState`), equilibrium verification (`sirSiField_dfeState`, `normSirSiField_normDfeState`), exact `5 × 5` Jacobian characteristic polynomial factorization (`aeval_charpoly_dfeJacobian`, `aeval_charpoly_normDfeJacobian`), spectral equivalence `dfeJacobian.IsHurwitzStable ↔ R₀ < 1` (`dfeJacobian_isHurwitzStable_iff_R0_lt_one`), and local exponential asymptotic stability of trajectories of `(2.1)` near the disease-free steady state when `R₀ < 1` (`dfe_locally_stable_of_R0_lt_one`).
3. **Endemic steady state, Lemma 2.3 & Theorem 2.2 (`Endemic.lean`)**:
   - Explicit endemic equilibrium `(S_h*, I_h*, R_h*, S_m*, I_m*)` (`endemicState`), positivity of all five compartments when `R₀ > 1` (`endemicState_pos`), equilibrium verification (`sirSiField_endemicState`), factorization of the `5 × 5` Jacobian characteristic polynomial into `(z + μ_h)(z + μ_m)` and a monic cubic (`aeval_charpoly_sirSiJacobian`), the cubic Routh–Hurwitz criterion under `a > 0` (`cubic_routhHurwitz_iff`, `cubic_routhHurwitz_necessary_of_pos`, `cubic_routhHurwitz_sufficient_of_pos`), automatic satisfaction of `b > 0`, `c > 0`, `d > 0`, and `b c - d > 0` at `endemicState` whenever `R₀ > 1` (`endemicCubic_routhHurwitz_of_R0_gt_one`), local exponential asymptotic stability of the endemic equilibrium (`endemic_locally_stable_of_R0_gt_one`), and an explicit parameter witness from the benchmark parameter set of Section 3.1 (`endemic_benchmark_witness`).
4. **Temperature- and altitude-dependent transmission rate (`TransmissionRate.lean`)**:
   - The joint transmission rate `β(T, h) = β₀ exp(-(T - 25)² / η²) exp(-h² / ξ²)(1 - exp(-h² / ξ²))` (`(2.3)`, `transmissionRate`), its rectangular average integral `β_avg` (`(2.4)`, `avgTransmissionRate`, `avgTransmissionRate_eq_mul`), sea-level vanishing (`transmissionRate_alt_zero`), asymptotic decay as `h → +∞` and `T → +∞` (`tendsto_transmissionRate_atTop_alt`, `tendsto_transmissionRate_atTop_temp`), and exact global maximization `β(T, h) ≤ β₀ / 4` with equality if and only if `T = 25` and `h = ξ √(ln 2)` (`transmissionRate_le_quarter_mul`, `transmissionRate_eq_max_iff`).

Section 2.3 (numerical ODE simulation plots) and Section 3 (neural-network and dynamic mode decomposition empirical experiments on synthetic trajectories) contain numerical experiments rather than formal mathematical theorems and are outside the scope of this formalization.

## Module Structure

| Module | Source (`new1.tex`, `arXiv:2409.00795v2`) | Main Declarations |
| --- | --- | --- |
| [`Basic.lean`](Papers/arxiv_2409_00795/Basic.lean) | Section 2, `(2.1)`, `R₀`, `(2.2)` (`lines 135–222`) | `basicReproductionNumber`, `sirSiField`, `normSirSiField`, `sirSiField_scaleCompartments`, `sirSiJacobian`, `hasFDerivAt_sirSiField` |
| [`DiseaseFree.lean`](Papers/arxiv_2409_00795/DiseaseFree.lean) | Subsection 2.1, Theorem 2.1 (`lines 198–260`) | `normDfeState`, `dfeState`, `dfeJacobian`, `aeval_charpoly_dfeJacobian`, `dfeJacobian_isHurwitzStable_iff_R0_lt_one`, `dfe_locally_stable_of_R0_lt_one` |
| [`Endemic.lean`](Papers/arxiv_2409_00795/Endemic.lean) | Subsection 2.2, Lemma 2.3, Theorem 2.2 (`lines 263–326`), Section 3.1 (`lines 872–878`) | `endemicState`, `endemicState_pos`, `aeval_charpoly_sirSiJacobian`, `cubic_routhHurwitz_iff`, `endemicCubic_routhHurwitz_of_R0_gt_one`, `endemic_locally_stable_of_R0_gt_one`, `endemic_benchmark_witness` |
| [`TransmissionRate.lean`](Papers/arxiv_2409_00795/TransmissionRate.lean) | Subsection 2.4, `(2.3)`, `(2.4)` (`lines 343–822`) | `tempFactor`, `altFactor`, `transmissionRate`, `transmissionRate_eq_max_iff`, `tendsto_transmissionRate_atTop_alt`, `tendsto_transmissionRate_atTop_temp`, `avgTransmissionRate_eq_mul` |
| [`../arxiv-2409.00795.lean`](Papers/arxiv_2409_00795/) | Root export module | Re-exports all four modules above |
