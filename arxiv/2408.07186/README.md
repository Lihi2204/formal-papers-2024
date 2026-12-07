# Analysis of Error Propagation in the RK3GL2 Method (`arXiv:2408.07186`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. S. C. Prentice, *Analysis of error propagation in the RK3GL2 method* (`arXiv:2408.07186`).

## Formalization Notes

Notes on typographical discrepancies between the source preprint (`arXiv:2408.07186v1`) and the exact algebraic/analytic identities formalized in Lean 4.

### 1. Coefficient `γ_{3N-2}` in Section 3.1 (Eq. (5))

- **Source statement**: In Section 3.1 (Eq. (5)), the coefficient `γ_{3N-2}` multiplying `ε_{3N-2}` in `A_{3N-2, 3N-1}` is written as
  `γ_{3N-2} = (1 + α_{3N-2}) C_{3N-2} f_y(x_{3N-2}, ζ_{3N-2})`.
- **Exact algebraic form**: Substituting `Δ_{3N-2} = ε_{3N-2}` and `Δ_{3N-1} = ε_{3N-1} + α_{3N-2} ε_{3N-2}` (in block 1, and analogously with the `Δ_{3(N-1)}` terms separated into `B_{3N}` in general) into `∑_{j=3N-2}^{3N-1} C_j f_y(x_j, ζ_j) Δ_j` yields
  `γ_{3N-2} = C_{3N-2} f_y(x_{3N-2}, ζ_{3N-2}) + α_{3N-2} C_{3N-1} f_y(x_{3N-1}, ζ_{3N-1})`.
  The two expressions agree when `C_{3N-2} f_y(x_{3N-2}, ζ_{3N-2}) = C_{3N-1} f_y(x_{3N-1}, ζ_{3N-1})` (for instance, for autonomous linear ODEs `f(x, y) = λ y`), but differ whenever `f_y` varies between `x_{3N-2}` and `x_{3N-1}`.
- **Formalization & counterexample**: `rk3gl2Gamma` in `Papers/arxiv_2408_07186/Defs.lean` defines the exact coefficient, and `gamma_formula_discrepancy_witness` in `Papers/arxiv_2408_07186/RK3GL2Propagation.lean` verifies the discrepancy on `f(x, y) = x * y`.

### 2. Omitted Cross-Term `B_{12} B_6 h^2` in `G_1, G_2, G_3` (Eq. (7))

- **Source statement**: In Section 3.1 (Eq. (7)), expanding `Δ_{12} = ∑_{i=1}^{12} G_i ε_i` lists
  `G_3 = 1 + B_{12} h + B_9 h + B_6 h + B_{12} B_9 h^2 + B_9 B_6 h^2 + B_{12} B_9 B_6 h^3`,
  with `G_1 = γ_1 h G_3` and `G_2 = γ_2 h G_3`, omitting the quadratic cross-term `B_{12} B_6 h^2` (and `B_{12} B_6 γ_j h^3` in `G_1, G_2`).
- **Exact algebraic form**: Since `Δ_{3m} = (1 + B_{3m} h) Δ_{3(m-1)} + ε_{3m} + A_{3m-2,3m-1} h`, the exact multiplier of `Δ_3` in `Δ_{12}` is
  `(1 + B_{12} h)(1 + B_9 h)(1 + B_6 h) = 1 + (B_{12} + B_9 + B_6) h + (B_{12} B_9 + B_9 B_6 + B_{12} B_6) h^2 + B_{12} B_9 B_6 h^3`.
- **Formalization & counterexample**: `rk3gl2GreenCoeff` in `Papers/arxiv_2408_07186/Defs.lean` and `rk3gl2GreenCoeff_four_one`–`rk3gl2GreenCoeff_four_three` in `Papers/arxiv_2408_07186/RK3GL2Propagation.lean` prove the exact expansion, and `greenCoeff_g3_discrepancy_witness` exhibits a concrete parameter assignment (`B_{12} = 1`, `B_9 = 0`, `B_6 = 1`, `h = 1`) where the exact coefficient is `4` while the truncated expression evaluates to `3`.

### 3. Partial Derivative `F_y(x, y)` in the Appendix

- **Source statement**: In the Appendix, the formula printed for `F_y(x, y) = ∂F(x, y) / ∂y` contains an extra overall factor of `h` (computing `∂(h F(x, y)) / ∂y` rather than `∂F(x, y) / ∂y`) and evaluates the inner partial derivative from `∂k_2 / ∂y` at `x + 3h / 4` instead of `x + h / 2`:
  `(3 h f_y(x + 3h / 4, y + k_1 / 2) / 4) (1 + h f_y(x, y) / 2)`.
- **Exact chain-rule derivative**: Differentiating `k_2 = h f(x + h / 2, y + k_1 / 2)` with respect to `y` yields `∂k_2 / ∂y = h f_y(x + h / 2, y + k_1 / 2) (1 + h f_y(x, y) / 2)`, and dividing `∂(h F(x, y)) / ∂y` by `h` gives `rk3IncrementDerivY`.
- **Formalization & counterexample**: `hasDerivAt_rk3Increment` in `Papers/arxiv_2408_07186/OneStepPropagation.lean` proves the exact derivative formula, and `appendix_formula_discrepancy_witness` exhibits explicit discrepancies on `f(x, y) = x * y`.

### 4. Non-Zero Terminal Factor `α_n ≠ 0` and Asymptotic Order of the Feedback Sum

- **Inverted-factor form in Section 2.3**: Section 2.3 writes `Δ_n = ∑_{j=1}^n (1 / α_n) (∏_{k=j}^n α_k) ε_j`, which requires `α_n ≠ 0` so that `(1 / α_n) α_n = 1`. `OneStepPropagation.lean` proves both the unconditional product form `Δ_n = ∑_{j=1}^n (∏_{k=j}^{n-1} α_k) ε_j` (`oneStepGlobalError_eq_sum_prod`) and the inverted-terminal-factor form under `α_n ≠ 0` (`oneStepGlobalError_eq_sum_inv_prod`).
- **Order of the inter-block feedback sum in Section 3.2**: In Section 3.2 (Eq. (8)), the `N - 1` feedback terms `B_{3m} Δ_{3(m-1)} h` each have size `h · O(h^4) = O(h^5)` (while the non-feedback part `B_{3m} ε_{3k} h` per pair `(k, m)` is `O(h^6)` summed over `O(N^2)` pairs, which also scales as `N^2 h^6 = (N h)^2 h^4 = O(h^4)`). `ErrorAccumulation.lean` establishes the rigorous `O(h^4)` bound for both the individual channel sums and the total global error via discrete Grönwall.

### 5. Local-Error Order of RK3 in Section 4

- **Source statement**: In Section 4 (*Comments*), the prose discussing the second term on the right-hand side of Eq. (8) refers to each RK3 local error as `∝ h^5` and the resulting `h`-multiplied quenched term as `∝ h^6`.
- **Exact scaling**: As stated in Sections 1 and 2.1, an explicit 3rd-order Runge–Kutta method has local error `O(h^4)`. Multiplying by `h` at the Gauss–Legendre nodes quenches each interior RK3 local error to `O(h^5)`, so the sum over `N` subintervals (with `3 N h = b - a`) contributes `N · O(h^5) = O(h^4)` to the global error `Δ_{3N}`, matching the `O(h^4)` global convergence order of RK3GL2. `ErrorAccumulation.lean` proves the uniform `O(h^4)` global error bounds under the true `O(h^4)` RK3 local-error hypothesis.

## Source & Attribution

- **Title**: *Analysis of error propagation in the RK3GL2 method*
- **Author(s)**: J. S. C. Prentice
- **Copyright**: Copyright © 2024 J. S. C. Prentice (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07186 (`arXiv:2408.07186v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems are formalized in `namespace Papers.arxiv_2408_07186` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Ralston's 3-Stage Explicit RK3 & 2-Point Gauss–Legendre Quadrature (`Defs.lean`)**:
  - Formalizes Ralston's 3-stage explicit Runge–Kutta Butcher tableau (`c = (0, 1/2, 3/4)`, `a_{1,0} = 1/2`, `a_{2,1} = 3/4`, `b = (2/9, 3/9, 4/9)`) as a `ButcherTableau 3` and proves explicitness, node-consistency, and all four order-3 Butcher conditions.
  - Formalizes the 2-point Gauss–Legendre nodes `x̃_i = ±√3 / 3`, affine mapping to `[u, v]` with average node separation `h = (v - u) / 3` and weights `C_i = 3 / 2`, proves exactness on all polynomials of degree `≤ 3` (`gl2_exact_on_cubics`), and defines the composite RK3GL2 mesh, trajectory, local errors, and mean-value linearization coefficients.
- **One-Step Error Propagation & Appendix Partial Derivative (`OneStepPropagation.lean`)**:
  - Proves the mean-value step linearization `Δ_{k+1} = ε_{k+1} + α_k Δ_k`, explicit expansions for `Δ_1, Δ_2, Δ_3, Δ_4`, the general product expansion `Δ_n = ∑_{j=1}^n (∏_{k=j}^{n-1} α_k) ε_j` (as well as the paper's `(1 / α_n) ∏_{k=j}^n α_k` form when `α_n ≠ 0`), and classical order-`r` accumulation `Δ_n = β̄ (b - a) h^r`.
  - Proves the exact chain-rule partial derivative `∂F / ∂y` of Ralston's RK3 increment function with respect to `y` (`hasDerivAt_rk3Increment`).
- **RK3GL2 Block Error Propagation & Green's Expansion (`RK3GL2Propagation.lean`)**:
  - Proves existence of mean-value linearization points on every 3-point subinterval block and derives the exact intra-block error recurrences for `Δ_{3q+1}`, `Δ_{3q+2}`, and `Δ_{3(q+1)}`.
  - Proves explicit error expansions for `Δ_1, Δ_2, Δ_3, Δ_4, Δ_5, Δ_6, Δ_9, Δ_{12}`, the general unrolled sum for `Δ_{3N}`, and the closed-form Green's-function expansion `Δ_{3N} = ∑_{i=1}^{3N} G_{N,i} ε_i` (along with all twelve coefficients `G_{4,1}, …, G_{4,12}` for `N = 4`).
- **Fourth-Order Global Convergence & RK3 Quenching (`ErrorAccumulation.lean`)**:
  - Decomposes `Δ_{3N}` into the direct Gauss–Legendre local-error sum, the `h`-quenched RK3 local-error sum, and the inter-block Gauss–Legendre feedback sum.
  - Under uniform derivative bounds on `f_y` and on `F_y` over bounded substeps `|s| ≤ 2 h_max`, `O(h^5)` Gauss–Legendre local errors, and `O(h^4)` RK3 local errors on `[a, b]` with `3 N h = b - a`, proves via discrete Grönwall (`discrete_gronwall_step_affine_exp`) `O(h^4)` bounds on all three individual channels (`abs_rk3gl2GLSum_le`, `abs_rk3gl2QuenchedRKSum_le`, `abs_rk3gl2FeedbackSum_le`) and that `|Δ_n| ≤ C_total h^4 = O(h^4)` holds uniformly across every grid node `0 ≤ n ≤ 3N` (both Gauss–Legendre nodes and interior RK3 nodes), explaining how the `O(h^4)` RK3 local errors are quenched to `O(h^4)` global contribution.
  - Provides concrete intended-domain instantiations on `y'(x) = 4 x^3` and `y'(x) = y` (jointly satisfying the global convergence hypotheses).

Minor typographical discrepancies in the source preprint (`arXiv:2408.07186v1`) and their exact amended statements are documented in `## Formalization Notes`.
