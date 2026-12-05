# Eikonal 2.0: General Solutions for Modified Eikonal Equations (`arXiv:2412.09636v1`)

## Formalization Notes

All entries below refer strictly to compiled text in `main.tex` (`arXiv:2412.09636v1`) and carry compiling counterexamples and amended theorems under standard Lean axioms.

### 1. Case 7 symmetry operator requires skew-symmetry `b^{μκ}(u) = -b^{κμ}(u)`
- **Source location**: `main.tex`, Section 1 (Table line 72 and text line 100), `arXiv:2412.09636v1`.
- **Note**: The general symmetry formula `2 g_{μν} c^μ(u) x_ν x_κ ∂_κ - c^κ(u) g_{μν} x_μ x_ν ∂_κ + g_{μν} b^{μκ}(u) x_ν ∂_κ + d(u) x_κ ∂_κ + a^κ(u) ∂_κ + η(u) ∂_u` states that `b^{μκ}` are arbitrary smooth functions of `u`. Without skew-symmetry `b^{μκ}(u) = -b^{κμ}(u)`, the linear term fails to preserve the null eikonal cone `u_a u_a = u_t^2`.
- **Counterexample**: [`case7_unconstrained_b_not_symmetry`](Papers/arxiv_2412_09636/Symmetries.lean#L839) constructs `b^{00} ≡ 1` with all other coefficients zero, producing `t ∂_t` (whereas `t ∂_t` is not a symmetry of `u_a u_a = u_t^2` unless compensated by the scaling term `x_a ∂_{x_a}`): on the null 1-jet `(0, 0, e_0 + e_1)`, the first prolongation evaluates to `2 ≠ 0`.
- **Formalization**: [`isFirstOrderPdeSymmetryOn_case7`](Papers/arxiv_2412_09636/Symmetries.lean#L766) proves on-shell symmetry in `(1 + 3)` dimensions under the additional skew-symmetry hypothesis `∀ u μ κ, b μ κ u = -b κ μ u`.

### 2. Missing minus sign in the spatial Legendre transformed PDE and integrated solution
- **Source location**: `main.tex`, Section 2 (lines 145–150), `arXiv:2412.09636v1`.
- **Note**: From `H = x_a u_{x_a} - u`, `y_a = u_{x_a}`, `t = y_0`, `H_{y_a} = x_a`, and `H_{y_0} = -u_t`, substituting into `u_a u_a = F(u_t)` gives `y_a y_a = F(-H_{y_0})` rather than `y_a y_a = F(H_{y_0})`, and linearizing via `u_t = Φ(y_b y_b)` gives `H = -y_0 Φ(y_a y_a) - Ψ(-y_d)` (sign choice consistent with `u = -x_a τ_a + t Φ(τ_b τ_b) + Ψ(τ_d)` when `τ_a = -y_a = -u_{x_a}`).
- **Counterexample**: [`legendre_unnegated_pde_counterexample`](Papers/arxiv_2412_09636/RankAndLegendre.lean#L697) exhibits the smooth `C^2` solution `u(t, x) = -x^2 / (2(1 + 2t))` of `u_x^2 = u_t` (`F = id`, `n = 1`, full spatial Hessian rank `1`) on `{ (t, x) | 0 < 1 + 2t }`, where `H_{y_0}(0, 1) = -1` satisfies `y_1^2 = 1 = F(-H_{y_0})` but violates `y_1^2 = F(H_{y_0}) = -1`.
- **Formalization**: [`legendre_transformed_eikonal_eq`](Papers/arxiv_2412_09636/RankAndLegendre.lean#L629), [`legendre_linearized_timeDeriv_eq`](Papers/arxiv_2412_09636/RankAndLegendre.lean#L643), [`exists_legendre_linearized_eq`](Papers/arxiv_2412_09636/RankAndLegendre.lean#L655), and the downstream `n`-parameter / `k`-parameter formulations establish the corrected signs throughout.

### 3. Parameter space dimension of `Ψ` in the `k`-parameter solution formula
- **Source location**: `main.tex`, Section 2 (line 177) and Section 3 (line 216), `arXiv:2412.09636v1`.
- **Note**: The explanatory text describes `Ψ(τ_d)` as an arbitrary smooth function on `n` parameters `τ_d`, whereas in the `k`-parameter ansatz (`0 ≤ k ≤ n`) both `τ_d` and the stationarity conditions `∂/∂τ_b = 0` range over `k` parameters (`SpaceCoord k`). Letting `Ψ` depend nontrivially on an unconstrained extra coordinate `τ_2` breaks the `u_a u_a = F(u_t)` identity when `k < n`.
- **Counterexample**: [`kParam_literal_n_param_counterexample`](Papers/arxiv_2412_09636/ExamplesAndBreadth.lean#L959) takes `n = 2`, `k = 1`, `F = Φ = id`, `w_1 ≡ 0`, and the smooth `2`-parameter function `Ψ(τ_1, τ_2) = τ_2` with `τ_1(t, x) = x_1 / (2 t)`, `τ_2(t, x) = x_2` on `{ (t, x) | 0 < t }`; the `k = 1` stationarity equation `x_1 - t (2 τ_1) - w_{1,τ_1} x_2 - Ψ_{τ_1} = 0` holds identically, while `u(t, x) = -x_1^2 / (4 t) + x_2` evaluates at `(1, 0, 0)` to `u_a u_a = 1 ≠ 0 = u_t`.
- **Formalization**: [`kParamFormula`](Papers/arxiv_2412_09636/GeneralFamilies.lean#L147), [`kParamStationaryEq`](Papers/arxiv_2412_09636/GeneralFamilies.lean#L162), [`isModifiedEikonalSolOn_of_kParam`](Papers/arxiv_2412_09636/GeneralFamilies.lean#L477), and [`exists_isModifiedEikonalSolOn_kParam_of_nondegenerate`](Papers/arxiv_2412_09636/GeneralSolutions.lean#L196) type `Ψ : SpaceCoord k → ℝ` and `w : Fin (n - k) → SpaceCoord k → ℝ` on `k` parameters.

### 4. Omitted `w_m` terms in the Section 3 `k`-parameter exponential stationarity equation
- **Source location**: `main.tex`, Section 3 (lines 211–213), `arXiv:2412.09636v1`.
- **Note**: Differentiating `t ln(τ_d τ_d + w_m w_m)` with respect to `τ_b` yields `t · 2(τ_b + w_m w_{m,τ_b}) / (τ_d τ_d + w_m w_m)`, whereas the display at line 212 writes `2 τ_b / (τ_c τ_c)`, omitting `+ w_m w_m` in the denominator and `+ w_m w_{m,τ_b}` in the numerator.
- **Counterexample**: [`exp_kParam_literal_stationarity_counterexample`](Papers/arxiv_2412_09636/ExamplesAndBreadth.lean#L857) takes `n = 2`, `k = 1`, `w_1 ≡ 1`, `Ψ ≡ 0` on `{ (t, x) | 0 < t ∧ 0 < x_1 }`; solving the literal equation `x_1 - t(2 τ_1 / τ_1^2) = 0` yields `τ_1 = 2t / x_1`, whose generated function evaluates at `(1, 2, 0)` to `u_a u_a = 5/4 ≠ 2/e = exp(u_t)`.
- **Formalization**: [`isModifiedEikonalSolOn_exp_of_kParam`](Papers/arxiv_2412_09636/ExamplesAndBreadth.lean#L831) establishes sufficiency for `u_a u_a = exp(u_t)` and `u_t = ln(u_a u_a)` using the corrected stationarity equation with `kParamNormSq w (τMap p)` in the denominator and `τMap p b + ∑ m, w m (τMap p) * w_{m,τ_b}(τMap p)` in the numerator.

## Source & Attribution

- **Title**: *Eikonal 2.0: General Solutions for Modified Eikonal Equations*
- **Author(s)**: Iryna Yehorchenko
- **Copyright**: Copyright © 2024 Iryna Yehorchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.09636 (`arXiv:2412.09636v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, Lie point symmetry classification results, Hessian rank bounds, Legendre contact transformation and linearization, `k`-parameter and `n`-parameter implicit general solutions, infinite-dimensional breadth arguments, and exponential-eikonal examples from Iryna Yehorchenko, *Eikonal 2.0: General Solutions for Modified Eikonal Equations* (`arXiv:2412.09636v1`, 2024), strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Generalized and modified eikonal classes (`§1`)**: Verified on-shell Lie point symmetries on `Manifold.ScalarJet1 (n + 1)` across Cases 0–12 of `u_a u_a = F(t, u, u_t)` and `u_a u_a = F(u_t)` on arbitrary differentiable jet domains `S` (including complete basis-operator instantiations on the regular loci `{u ≠ 0}`, `{u_t ≠ 0}`, and `{cos u ≠ 0}` for Cases 3, 6, 10, and 11), including the skew-symmetry condition `b^{μκ}(u) = -b^{κμ}(u)` required in Case 7 and the nonexistence of real `C^1` solutions for `(ε₁, ε₂) = (-1, -1)` in Case 8.
- **Rank bounds, Legendre contact transform, and general solutions (`§2`)**: Full spacetime and spatial Hessian rank bounds `0 ≤ rank U ≤ n`, exact rank realization across `0 ≤ k ≤ n`, characterization of zero-rank affine solutions as commuting translation-shift symmetry solutions, contact consistency and repaired Legendre PDE `y_a y_a = F(-H_{y_0})` with linearization, Implicit Function Theorem existence and rank `≤ k` bounds for the `k`-parameter and `n`-parameter implicit families, local completeness for full spatial Hessian rank `n`, and non-containment in any differentiable finite-parameter family.
- **Specific exponential-eikonal examples (`§3`)**: Zero-rank affine, `n`-parameter (plus explicit closed-form `Ψ = 0` witness), and repaired `k`-parameter general solutions for `u_a u_a = exp(u_t)` / `u_t = ln(u_a u_a)`.
- **Non-theorem boundaries**: Historical commentary (`§§1–2`), numerical boundary-value suggestions, open future directions (`§4`), acknowledgements (`§5`), and the backward group-classification exhaustion claim cited externally from Popovych–Yehorchenko (2001) (`§1`, Table Cases 0–12) are outside the formal theorem inventory; all forward symmetry proofs for the tabulated operators and PDE classes are formalized on their smooth regular jet loci.

For statement discrepancies in the source preprint together with compiling counterexamples and proved repairs, see `## Formalization Notes`.

## Module Architecture

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2412_09636.lean` | Public umbrella importing all seven submodules below |
| `Papers/arxiv_2412_09636/Defs.lean` | `SpaceCoord`, `Spacetime`, partial derivatives, `IsModifiedEikonalSolOn`, `IsGeneralizedEikonalSolOn`, spatial/spacetime Hessians & ranks, `IsFirstOrderPdeSymmetryOn`, `FirstOrderContactMap`, `legendreContactMap` |
| `Papers/arxiv_2412_09636/RankAndLegendre.lean` | Differentiating the PDE, `spacetimeHessianRank_le_n`, affine characterization, contact chain rule, Legendre transform, repaired PDE & linearization, un-negated PDE counterexample |
| `Papers/arxiv_2412_09636/Symmetries.lean` | Algebraic 1-jet criterion, prolongation master identities, Lie point symmetries for Cases 0–12 (including singular jet loci Cases 3, 6, 10, 11), Case 7 counterexample, Case 8 `(-1, -1)` nonexistence |
| `Papers/arxiv_2412_09636/InvariantSolutions.lean` | Symmetry characteristics, `IsInvariantSolutionOn`, commuting translation-shift algebra `{∂_t + c₀ ∂_u, ∂_{x_a} + c_a ∂_u}`, and Section 2 zero-rank affine characterization |
| `Papers/arxiv_2412_09636/GeneralFamilies.lean` | `kParamFormula`, `kParamStationaryEq`, `nParamFormula`, `nParamStationaryEq`, `k = n` / `k = 0` specializations, envelope partial-derivative identities and sufficiency |
| `Papers/arxiv_2412_09636/GeneralSolutions.lean` | Local IFT existence (`k`-param and `n`-param), `spacetimeHessianRank_le_k_of_kParam`, exact rank-`k` realization `0 ≤ k ≤ n`, local completeness converse for `spatialHessianRank u p₀ = n` |
| `Papers/arxiv_2412_09636/ExamplesAndBreadth.lean` | Finite-dimensional linear independence of arbitrarily large dimension, non-containment in any differentiable `N`-parameter family, `§3` exponential-eikonal examples, and literal `k`-parameter counterexamples |
