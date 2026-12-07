# Formalization of *On Polar Jacobi Polynomials* (`arXiv:2409.04502v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every discrepancy below was identified in the compiled LaTeX source `mathematics-3160533.tex` (`arXiv:2409.04502v1`) under the paper's stated hypotheses. Each entry gives the compiled location, mathematical obstruction, compiling Lean 4 counterexample, and amended formulation proved under standard Lean axioms.

### 1. Proposition 1(7) (Eq. (13), lines 349–361): Monic vs. Classical Scaling

- **Compiled statement**: Proposition 1 defines $(P_n^{(\alpha, \beta)})$ as the **monic** Jacobi polynomials throughout Sections 1–2, yet Eq. (13) states the exterior asymptotic $P_n^{(\alpha, \beta)}(z) = \frac{\varphi^n(z)}{\sqrt{n}}(c(\alpha, \beta, z) + \mathcal{O}(n^{-1}))$ with nonzero limit $c(\alpha, \beta, z)$ independent of $n$.
- **Obstruction**: The scaling $\varphi^n(z)/\sqrt{n}$ belongs to the **classical** (non-monic) Jacobi polynomial $P_n^{(\alpha, \beta)}$ (whose leading coefficient grows like $2^{-n}\binom{2n+\alpha+\beta}{n} \sim c_{\alpha,\beta} 2^n / \sqrt{n}$), whereas the monic Jacobi polynomial scales as $(\varphi(z)/2)^n$. Dividing the monic polynomial by $\varphi(z)^n/\sqrt{n}$ sends the ratio to $0$ exponentially fast as $\sqrt{n}/2^n \to 0$.
- **Counterexample**: `Papers.arxiv_2409_04502.prop_1_part7_erratum_counterexample` (`Asymptotics.lean`) proves for $\alpha = \beta = -1/2$ and $z = 2$ that `(monicJacobiPoly ℂ (-1/2) (-1/2) n).eval 2 / ((Complex.joukowskyOuterInv 2) ^ n / Real.sqrt n)` converges to `0` as `n → ∞`, so no nonzero limit `c` exists.
- **Formalization**: Formalized both the monic asymptotic with scaling `(φ(z)/2)^n` (`prop_1_part7_monic`, `Polynomial.monicJacobiPoly_outer_asymptotic`) and the classical Jacobi asymptotic with scaling `φ(z)^n/√n` and explicit $O(n^{-1})$ rate (`prop_1_part7_standard`, `Polynomial.jacobiPoly_outer_asymptotic_rate`, `Polynomial.jacobiPoly_outer_asymptotic`).

### 2. Proof of Theorem 2 (Eq. (24), lines 550–570): Small-`n` Restriction in Moment Formula

- **Compiled argument**: In proving Theorem 2, Eq. (24) evaluates $I_{n,m}$ using Theorem 1's Eq. (20) without repeating Theorem 1's assumption $n > 1$.
- **Obstruction**: When $n = 0$, the `m = 0` integral $I_{0,0} = \int_{-1}^1 (x - \xi)(1 + 1)(1 - x)^\alpha (1 + x)^\beta\,dx = -2\int_{-1}^1 x(1 - x)^\alpha(1 + x)^\beta\,dx - 2\xi\|P_0^{(\alpha,\beta)}\|^2$ does not match Eq. (24)'s printed $m = 0$ formula $-2^{\alpha+\beta+1} P_1^{(\alpha-1,\beta-1)}(\xi) \frac{\Gamma(\alpha+1)\Gamma(\beta+1)}{\Gamma(\alpha+\beta+2)}$ (since the $m = 0$ and $m = n$ cases overlap at $n = 0$).
- **Counterexample**: `Papers.arxiv_2409_04502.thm_2_proof_eq_thm2_3_small_n_counterexample` (`AlgebraicProperties.lean`) evaluates both sides at `n = 0, m = 0, α = 1, β = 0, ξ = 0`, showing the integral equals `-4 / 3` whereas the printed Eq. (24) formula equals `-2`.
- **Formalization**: Theorem 2's three-term recurrence (Eq. (21)) itself holds for all $n \ge 0$ under regularity and is proved directly via the differential operator $L_\xi$ (`polarJacobiPoly_three_term_zero`, `polarJacobiPoly_three_term_succ`), while Eq. (24) is proved under its valid hypothesis `1 < n` (`integral_sub_xi_mul_polarDiffOp_add_mul_monicJacobiPoly`).

### 3. Theorem 4 (lines 710–726): Sign Omission in Szegő's Composition Theorem

- **Compiled statement**: Theorem 4 states that the zeros of $c(z) = \sum_{\ell=0}^n a_\ell b_\ell \binom{n}{\ell} z^\ell$ have the form $\lambda_\ell \gamma_\ell$ where $\lambda_\ell$ is a zero of $b(z)$ and $\gamma_\ell \in \overline{D}$ (containing all zeros of $a(z)$).
- **Obstruction**: By Szegő (1922) and Borwein–Erdélyi (Theorem 3.4.1d), the roots of $c(z)$ have the form $-\lambda_\ell \gamma_\ell$ with a minus sign.
- **Counterexample**: `Papers.arxiv_2409_04502.thm_4_erratum_counterexample` (`ZeroLocation.lean`) takes $n = 1$, $a(z) = z - 2$ (single root $2 \in \overline{D}(2, 1/2)$), and $b(z) = z - 3$ (single root $\lambda = 3$). Then $c(z) = z + 6$ has unique root $z = -6$, which would force $\gamma = -2 \notin \overline{D}(2, 1/2)$ under $z = \lambda \gamma$.
- **Formalization**: Restored the `-lam * γ` relation in `Polynomial.exists_isRoot_eq_neg_mul_of_binomial_szegoComposition` and `szego_composition_roots`.

### 4. Theorem 5 (lines 732–736): Complex Parameters with $\Re \alpha, \Re \beta > -1$

- **Compiled statement**: Theorem 5 claims that for all complex $\alpha, \beta \in \mathbb{C}$ with $\Re \alpha, \Re \beta > -1$ and $\xi \in \mathbb{C}$, all zeros of $P_n(z; \alpha, \beta; \xi)$ lie in $\overline{D}(0, 2 + |\xi|)$.
- **Obstruction**: The proof invokes $|z_2| \le 1$ for every zero $z_2$ of $P_n^{(\alpha, \beta)}$, which holds when $\alpha, \beta > -1$ are real but fails when $\alpha, \beta$ have non-zero imaginary parts.
- **Counterexample**: `Papers.arxiv_2409_04502.thm_5_erratum_counterexample` (`ZeroLocation.lean`) exhibits `n = 1, α = 2i, β = -2i, ξ = 0` (`Re α = Re β = 0 > -1`), for which $P_1(z; 2i, -2i; 0) = z + 4i$ has root `z = -4i` with `‖-4i‖ = 4 > 2 = 2 + ‖0‖`.
- **Formalization**: Proved `polarJacobiPoly_isRoot_norm_le_two_add_norm` for real parameters `-1 < α, -1 < β`, together with the general complex disk bound `polarJacobiPoly_isRoot_norm_le_of_closedBall` showing `‖z‖ ≤ 2 * R + ‖ξ‖` whenever all Jacobi roots lie in `closedBall 0 R`.

### 5. Theorem 6 (lines 1815–1849): Parts (2), (3), and (4)

- **Part (2) (pole / multiplicity condition)**: Claims every nonzero zero $\zeta$ of $P_n^{(\alpha,\beta)}$ is a zero of $P_n$. Because $(n+1)P_n^{(\alpha,\beta)}(\zeta) = P_n(\zeta) + (\zeta - \xi)P_n'(\zeta)$, $P_n(\zeta) = 0$ holds iff $\zeta = \xi$ or $\zeta$ is a multiple root of $P_n$. `thm_3_4_part2_erratum_counterexample` (`ZeroLocation.lean`) evaluates `n = 1, α = 0, β = 1, ξ = 2`: `P̂_1^{(0,1)}(z) = z - 1/3` vanishes at `ζ = 1/3 ≠ 0`, while `P_1(z; 0, 1; 2) = z + 4/3` evaluates to `5/3 ≠ 0` at `1/3`. Amended in `isRoot_monicJacobiPoly_and_polarJacobiPoly_iff` and `isRoot_monicJacobiPoly_of_two_le_rootMultiplicity`.
- **Part (3) (complex multiple roots)**: Claims all multiple zeros of $P_n$ lie on $[-1, 1]$ for complex $\Re \alpha, \Re \beta > -1$. While multiplicity $\le 2$ holds for all complex $\Re \alpha, \Re \beta > -1$ (`polarJacobiPoly_rootMultiplicity_le_two`), multiple zeros can be non-real when $\alpha, \beta \notin \mathbb{R}$. `thm_3_4_part3_erratum_counterexample` exhibits `n = 2, α = 2i, β = 2i, ξ = -4/5 + 2i/5`, where $P_2(z; 2i, 2i; \xi) = (z - (2/5 - i/5))^2$ has a double root off `[-1, 1]`. Repaired `(-1, 1)` localization for real `-1 < α, -1 < β` in `polarJacobiPoly_multiple_root_mem_Ioo`.
- **Part (4) (pole exclusion in $\mathscr{Z}_n(\xi)$)**: Claims all zeros of $P_n$ lie in $\mathscr{Z}_n(\xi) = \{z : P_{n+1}^{(\alpha-1,\beta-1)}(z) = P_{n+1}^{(\alpha-1,\beta-1)}(\xi)\} \setminus \{\xi\}$. Whenever $P_n^{(\alpha,\beta)}(\xi) = 0$, the identity $P_n(\xi) = (n+1)P_n^{(\alpha,\beta)}(\xi) = 0$ makes $\xi$ itself a root of $P_n$, yet $\xi \notin \mathscr{Z}_n(\xi)$. `thm_3_4_part4_erratum_counterexample` checks `n = 1, α = β = 0, ξ = 0`, where `P_1(z; 0, 0; 0) = z` vanishes at `0 ∉ polarJacobiLevelSet 0 0 0 1`. Amended in `polarJacobiPoly_isRoot_iff_mem_levelSet` (`z ≠ ξ`) and `polarJacobiPoly_isRoot_iff_mem_levelSet_or_pole` (all `z : ℂ`).

### 6. Remark after Theorem 6 (lines 1863–1864): Sign Typo in `P_5(z; -4, 1; 1)`

- **Compiled statement**: Prints $P_5(z; -4, 1; 1) = (z - 1)^4(z - 5/7)$.
- **Obstruction**: From Eq. (28) ($k = 4$, $n = 1$, $\beta = 1$), $P_5(z; -4, 1; 1)$ satisfies $L_1[P_5] = 6(z - 1)^4 \widehat{P}_1^{(4, 1)}(z) = 6(z - 1)^4(z + 3/7)$. Since $L_1[(z - 1)^4(z + c)] = (z - 1)^4(6z + 5c - 1)$, matching $5c - 1 = 18/7$ yields $c = +5/7$, so the factor is $(z + 5/7)$ rather than $(z - 5/7)$.
- **Counterexample and formalization**: `remark_thm_3_4_erratum_counterexample` and `polarJacobiPoly_neg_four_one_five` (`ZeroLocation.lean`) prove `polarJacobiPoly ℚ (-4) 1 1 5 = (X - 1) ^ 4 * (X + C (5 / 7))` and `≠ (X - 1) ^ 4 * (X - C (5 / 7))`.

### 7. Lemma 3 (lines 1870–1919): Parameters and Exterior-Ellipse Bound

- **Part (1) (`|z| ≤ Δ_ξ + 1`)**: Stated without parameter hypotheses ($\Re \alpha, \Re \beta > -1$ or $\alpha, \beta \ge 0$). Fails for non-real complex parameters via the same counterexample `n = 1, α = 2i, β = -2i, ξ = 0` (`Δ_0 = 1`, root `-4i` has `|-4i| = 4 > 2`, proved in `lem_3_part1_erratum_counterexample`). Repaired for real `α, β ≥ 0` (where the shifted zeros of $P_{n+1}^{(\alpha-1,\beta-1)}$ lie in `[-1, 1]`) in `polarJacobiPoly_isRoot_norm_le_poleMaxDistIcc_add_one`.
- **Part (2) (exterior ellipse `|z+1|+|z-1| > 2a` for `1 < a < δ_ξ`)**: Stated unconditionally in $(\alpha, \beta)$, and its proof appeals to the AM–GM bound $|z - x_{n+1,k}| \le a$ for points on the ellipse $|z+1|+|z-1| = 2a$. That inequality holds along the ellipse near $\pm 1$ only in symmetric root pairings (not termwise when $x_{n+1,k}$ is near $\mp 1$: e.g. at $z = -1, x = 1$, $|z - x| = 2 > a$ whenever $a < 2$). Even for positive real integers $\alpha = 1, \beta = 7$, choosing $\xi = 21/10$, $n = 1$, and $a = 21/20 \in (1, \delta_\xi) = (1, 11/10)$ yields $P_1(z; 1, 7; 21/10) = z + 9/10$, whose unique root $-9/10 \in [-1, 1]$ lies inside every ellipse with $a > 1$ (`lem_3_part2_erratum_counterexample`, `ZeroLocation.lean`).
- **Repairs**:
  - Symmetric case (`α = β ≥ 0`): the exact bound `1 < a < δ_ξ` holds (`polarJacobiPoly_isRoot_exterior_ellipse_symm`), proved by pairing conjugate roots $\pm x_k$ via `|z - x||z + x| ≤ a²`.
  - General asymmetric real case (`α, β ≥ 0`): holds sharply under `a + 1 < δ_ξ` (`polarJacobiPoly_isRoot_exterior_ellipse_general`), and in particular under `2 * a < δ_ξ` (`polarJacobiPoly_isRoot_exterior_ellipse_of_two_mul_lt`).

### 8. Unnormalized Pochhammer Contour $\gamma$ (Eq. (2), Eq. (3), Eq. (10), Theorem 1, Eqs. (23)–(24), lines 158–180, 324–331, 440–476, 537–583) and $n = 0, \alpha + \beta + 1 = 0$ Singularity

- **Compiled statements**: Eqs. (2), (3), (10), Theorem 1 (Eqs. (19)–(20)), and Eqs. (23)–(24) integrate over the **unnormalized Pochhammer double-loop contour** $\gamma$ around $\pm 1$ for general $\alpha, \beta \in \mathbb{C}$, omitting both $-1 < \Re \alpha, -1 < \Re \beta$ and the monodromy normalization factor $\bigl((1 - e^{2\pi i \alpha})(1 - e^{2\pi i \beta})\bigr)^{-1}$. Additionally, even on $(-1, 1)$, Eq. (10) omits the guard $n \neq 0 \vee \alpha + \beta + 1 \neq 0$.
- **Obstruction**:
  1. When $\alpha \in \mathbb{Z}$ or $\beta \in \mathbb{Z}$, the integrand $P(z)(1-z)^\alpha(1+z)^\beta$ is single-valued (and for $\alpha, \beta \in \mathbb{N}$ entire), so by the Fundamental Theorem of Calculus along any closed $C^1$ loop $\gamma$ avoiding $\{\pm 1\}$ the contour integral vanishes identically. In particular, at $\alpha = \beta = 0, n = 0$, Eq. (10) evaluates to $0 \neq 2$, and Eq. (2) collapses to the degenerate rank-1 form $f(\xi)g(\xi)$ (with $\langle X - \xi, g\rangle = 0$ for all $g \in \mathbb{C}[X]$).
  2. Even on $(-1, 1)$ with $-1 < \Re \alpha, -1 < \Re \beta$, at $n = 0$ and $\alpha + \beta + 1 = 0$ (e.g., $\alpha = \beta = -1/2$), Eq. (10) has a removable $\Gamma(0)/\Gamma(0)$ singularity (yielding $0$ under Lean's totalized `Complex.Gamma 0 = 0`, whereas $\int_{-1}^1 (1 - x^2)^{-1/2}\,dx = \pi \neq 0$).
- **Counterexamples**:
  - `Papers.arxiv_2409_04502.pochhammer_unnormalized_contour_erratum` (`AlgebraicProperties.lean`) proves that for every closed $C^1$ curve $\gamma : [a, b] \to \mathbb{C}$ (and exhibits an explicit smooth figure-eight loop $\gamma_0(t) = \frac{3}{2}\cos t + i\sin(2t)$ on $[0, 2\pi]$ avoiding $\{\pm 1\}$), at $\alpha = \beta = 0$ every polynomial integral $\int_a^b P(\gamma(t))(1-\gamma(t))^0(1+\gamma(t))^0\gamma'(t)\,dt = 0$, giving $0 \neq 2$ against Eq. (10) and collapsing Eq. (2) to $f(\xi)g(\xi)$.
  - `Papers.arxiv_2409_04502.eq_JSN_zero_chebyshev_singularity_erratum` (`AlgebraicProperties.lean`) proves at $n = 0, \alpha = \beta = -1/2$ that the `(-1, 1)` squared norm equals `(Real.pi : ℂ)` (`≠ 0`) while the literal Gamma RHS of Eq. (10) evaluates to `0`.
- **Formalization**: Formalized the inner product, orthogonality, and squared-norm formulas (`sobolevJacobiInner`, `sobolevJacobiOrthogPoly_orthogonal`, `prop_jacobi_basic`, Theorem 1, Eq. (23), and Eq. (24)) on the canonical real interval `(-1, 1)` under `-1 < α.re, -1 < β.re` (plus `n ≠ 0 ∨ α + β + 1 ≠ 0` in Eq. (10) and `integral_polarDiffOp_mul_monicJacobiPoly_self_eq_gamma`).

## Source & Attribution

- **Title**: *On Polar Jacobi Polynomials*
- **Author(s)**: Roberto S. Costas-Santos
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (2024).
- **Source**: https://arxiv.org/abs/2409.04502 (`arXiv:2409.04502v1`); DOI: https://doi.org/10.3390/math12172767; Mathematics 12, no. 14 (2024), 2767
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic identities, orthogonality relations, recurrence formulas, negative-integer factorizations, zero-location bounds, multiplicity characterizations, exterior Darboux–Szegő asymptotics, and asymptotic zero-accumulation results in Sections 1–3 of `mathematics-3160533.tex` (`arXiv:2409.04502v1`). Section 3's numerical scatter plots (`Figure 1` and `Figure 3`; there is no `Figure 2` in the compiled source) illustrate zero trajectories and carry no theorem claims.

All theorems are proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or megatheorems. Because the compiled paper's integral formulas (Eq. (2), Eq. (3), Eq. (10), Theorem 1, and Eqs. (23)–(24)) use an unnormalized Pochhammer double-loop contour $\gamma$ that vanishes identically at integer parameters (and Eq. (10) has a removable $\Gamma(0)/\Gamma(0)$ singularity at $n = 0$, $\alpha + \beta + 1 = 0$), the inner-product, orthogonality, and squared-norm statements are formalized on the canonical real interval $(-1, 1)$ under `-1 < α.re` and `-1 < β.re` (plus `n ≠ 0 ∨ α + β + 1 ≠ 0` in Eq. (10) and Theorem 1), while algebraic, differential, zero-location, and asymptotic theorems hold for general complex parameters or their repaired domains. Eight compiled statement discrepancies in `arXiv:2409.04502v1` (in Eq. (2)/Eq. (10)/Theorem 1, Proposition 1(7), Theorem 2's proof, Theorem 4, Theorem 5, Theorem 6(2)–(4), the Remark after Theorem 6, and Lemma 3(1)–(2)) are documented in `## Formalization Notes`, accompanied by compiling counterexamples and sharp amended formulations.

## Module Architecture

### Paper Modules (`Papers/arxiv-2409.04502/`)

All paper-specific declarations live inside `namespace Papers.arxiv_2409_04502` and are re-exported by [Papers/arxiv-2409.04502.lean](Papers/arxiv_2409_04502/):

- **[`Defs.lean`](Papers/arxiv_2409_04502/Defs.lean)**: Sobolev inner product `sobolevJacobiInner`, polar operator `polarDiffOp`, monic polar Jacobi polynomials `polarJacobiPoly`, primitive polynomials `polarPrimitivePoly`, Sobolev orthogonal sequence `sobolevJacobiOrthogPoly`, recurrence coefficients `polarJacobiRecA`/`polarJacobiRecB`, level curve `polarJacobiLevelSet`, and asymptotic ellipse `polarJacobiAsymptoticEllipse`.
- **[`AlgebraicProperties.lean`](Papers/arxiv_2409_04502/AlgebraicProperties.lean)**: Sobolev orthogonality (`sobolevJacobiOrthogPoly_orthogonal`), Proposition 1(1)–(6) (`prop_jacobi_basic`), Lemma 1 (`polarJacobiPoly_mul_X_sub_C_eq_sub`, `polarJacobiPoly_eq_deriv_combination`, `polarJacobiPoly_mul_X_sub_C_eq_structure`), Theorem 1 (`integral_polarDiffOp_mul_monicJacobiPoly`, `integral_sub_xi_mul_polarJacobiPoly_mul_monicJacobiPoly`), Theorem 2 (`polarJacobiPoly_three_term_zero`, `polarJacobiPoly_three_term_succ`, plus Eqs. (22)–(24) and small-`n` counterexample), Corollary 1 (polar ultraspherical recurrence), Corollary 2 (negative-integer factorizations at poles `1` and `-1`), and Lemma 2 (parity relations).
- **[`ZeroLocation.lean`](Papers/arxiv_2409_04502/ZeroLocation.lean)**: Gauss–Lucas (`gauss_lucas_rootSet`, Theorem 3), Szegő's composition theorem (`szego_composition_roots`, Theorem 4 + formalization note), closed-disk bounds (`polarJacobiPoly_isRoot_norm_le_two_add_norm`, Theorem 5 + complex-parameter formalization note), Theorem 6(1)–(4) (symmetry, common-zero characterization, multiplicity `≤ 2` and `(-1, 1)` localization, level-set locus, with counterexamples and adjusted formulations), the Remark after Theorem 6 double-root and negative-parameter witnesses (`polarJacobiPoly_double_root_witness`, `polarJacobiPoly_neg_four_one_five`), and Lemma 3 (`poleMaxDistIcc`, `poleMinDistIcc`, disk bound, exterior-ellipse bounds, and asymmetric counterexample).
- **[`Asymptotics.lean`](Papers/arxiv_2409_04502/Asymptotics.lean)**: Exterior asymptotics (Proposition 1(7) monic/classical variants and scaling counterexample), Theorem 7 (`polarJacobiPoly_zero_accumulation_subset` on `polarJacobiAsymptoticEllipse ξ ∪ [-1, 1]`, `cosh` parameterization, existence and nontriviality witnesses), and the joint intended-domain non-vacuity witness `polar_jacobi_joint_domain_witness`.

### Reusable `PaperLib` Supporting Modules

Paper-independent polynomial and orthogonal-polynomial prerequisites developed on canonical `Mathlib` and `PaperLib` carriers:

- **`PaperLib.Analysis.Complex.LogarithmicPotential.JoukowskyOuterInv`**: Conformal outer inverse `Complex.joukowskyOuterInv` of the Joukowsky map on $\mathbb{C} \setminus [-1, 1]$, outer-radius agreement, holomorphicity, differential identities, and infinity normalization.
- **`PaperLib.Analysis.Polynomial.GraceSzego`**: Apolarity pairing, polar-derivative reduction, Grace's apolarity theorem on closed disks, and Szegő's composition theorem.
- **`PaperLib.Analysis.OrthogonalPolynomials.MonicJacobi`**: Monic Jacobi polynomials `Polynomial.monicJacobiPoly`, three-term recurrence, structure relations, ODE, forward shift, negative-integer factorizations, complex-parameter orthogonality and squared norms (`-1 < α.re, -1 < β.re`), and zero simplicity and interval localization.
- **`PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptoticsExt`**: Szegő outer factor `Polynomial.jacobiOuterFactor`, uniform exterior asymptotics with explicit $O(n^{-1})$ rates for both monic and classical Jacobi polynomials, and maximum-modulus upper bounds on `[-1, 1]`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2409_04502'
lake exe axioms --module 'Papers.arxiv_2409_04502'
```
