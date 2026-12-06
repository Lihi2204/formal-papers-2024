# The Density and Distribution of CM Elliptic Curves over $\mathbb{Q}$ (`arXiv:2411.13526`)

Lean 4 formalization of **Adrian Barquero-Sanchez and Jimmy Calvo-Monge**, *The density and distribution of CM elliptic curves over $\mathbb{Q}$*, `arXiv:2411.13526`, *Journal of Mathematical Analysis and Applications* (2025), DOI: https://doi.org/10.1016/j.jmaa.2024.129192.

## Formalization Notes

**Source**: Adrian Barquero-Sanchez and Jimmy Calvo-Monge, *The density and distribution of CM elliptic curves over $\mathbb{Q}$*, `arXiv:2411.13526` (`Densities.tex`), DOI: https://doi.org/10.1016/j.jmaa.2024.129192 (*Journal of Mathematical Analysis and Applications*, 2025).

All main theorems, propositions, corollaries, and asymptotics of `arXiv:2411.13526` hold as stated. During formalization in `Papers.arxiv_2411_13526`, three local algebraic or counting discrepancies in intermediate equations of Section 2.1 were identified, verified with compiling counterexamples on the paper's canonical carriers, and repaired without altering any main asymptotic result.

---

### 1. Cusp Point $(0, 0)$ in the Non-Asymptotic Bound of Lemma 2.3 (`\label{eq:integral-points-bound}`)

- **Compiled location**: Section 2.1, Lemma 2.3 (`\label{lemma:technical_lemma}`), equation `(2.10)` (`\label{eq:integral-points-bound}`, `Densities.tex`, lines 715–720) and proof step `(2.15)` (`Densities.tex`, lines 763, 787–790).
- **Statement in source**: For $a = \frac{p}{q} \in \mathbb{Q}^\times$ with coprime integers $p, q \in \mathbb{Z}$ and every $T > 0$, equation `(2.10)` (`\label{eq:integral-points-bound}`) states
  $$\#\{(x_0, y_0) \in \mathcal{C}_a(\mathbb{Z}) \mid |x_0| \le T\} \le 2 \sigma_0(q) \sqrt{|p q|}\, T^{1/2},$$
  where $\mathcal{C}_a : y^2 = a x^3$.
- **Note**: At line 763 of the proof, the cusp $(0, 0) \in \mathcal{C}_a(\mathbb{Z})$ ($x_0 = 0$, $t_0 = 0$) is set aside before assuming $x_0 \ne 0$, and equation `(2.15)` (`lines 787–790`) counts only nonzero reduced numerators $r_0 \in \mathbb{Z} \setminus \{0\}$, omitting $+ 1$ for $(0, 0)$. For example, at $p = 1$, $q = 1$, and $T = 1$ ($a = 1 \in \mathbb{Q}^\times$, $\gcd(1, 1) = 1$, $T = 1 > 0$), the integral points $(x_0, y_0) \in \mathbb{Z}^2$ on $y^2 = x^3$ with $|x_0| \le 1$ are $(0, 0)$, $(1, 1)$, and $(1, -1)$ (cardinality $3$), whereas $2 \sigma_0(1) \sqrt{|1 \cdot 1|} \cdot 1^{1/2} = 2$.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2411_13526.cuspidalCubicInt_one_le_one`, `Papers.arxiv_2411_13526.ncard_cuspidalCubicInt_one_le_one`, and `Papers.arxiv_2411_13526.not_ncard_cuspidalCubicInt_le_two_mul_sigma_zero` ([`Papers/arxiv_2411_13526/FixedJDistribution.lean`](Papers/arxiv_2411_13526/FixedJDistribution.lean)) refute the unshifted inequality `(2.10)` at $p = q = 1, T = 1$.
  - `Papers.arxiv_2411_13526.ncard_cuspidalCubicInt_ne_zero_le` proves the exact unshifted bound $2 \sigma_0(|q|) \sqrt{|p q|}\, T^{1/2}$ on nonzero integral points ($x_0 \ne 0$), `Papers.arxiv_2411_13526.ncard_cuspidalCubicInt_le` proves the sharp bound $1 + 2 \sigma_0(|q|) \sqrt{|p q|}\, T^{1/2}$ on all integral points for all $T \ge 0$, and `Papers.arxiv_2411_13526.isBigO_cuspidalCubicInt_ncard` proves Lemma 2.3's asymptotic bound `(2.11)` (`\label{eq:bound_lemma_1}`, $O(T^{1/2})$ as $T \to \infty$) unamended.

---

### 2. Exponent $2^{1/2}$ vs. $2^{1/3}$ in Display Equation `(2.24)` of the Proof of Theorem 2.4

- **Compiled location**: Section 2.1, proof of Theorem 2.4 (`\label{theo:size_of_cm_elliptic_curves_j_inv}`), display equation `(2.24)` (`Densities.tex`, lines 880–882).
- **Statement in source**: In the $j = 1728$ case, line 881 writes
  $$\#\mathcal{E}_{1728}(X) = \frac{2}{2^{2/3}\zeta(4)} X^{1/3} + O(X^{1/12}) = \frac{2^{1/2}}{\zeta(4)} X^{1/3} + O(X^{1/12}).$$
- **Note**: Because $\frac{2}{2^{2/3}} = 2^{1 - 2/3} = 2^{1/3} \ne 2^{1/2}$, the second equality in line 881 records exponent $1/2$ in place of $1/3$, which changes the $X^{1/3}$ main term by $\frac{2^{1/3} - 2^{1/2}}{\zeta(4)} X^{1/3} \notin O(X^{1/12})$. Both Theorem 1.6 (`\label{thm:asymptotic-for-curves-with-given-j}`, line 470) and Theorem 2.4 (`\label{eq:E-0-1728-asymptotics}`, line 840, and line 903) state the true leading coefficient $\frac{2^{1/3}}{\zeta(4)}$.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2411_13526.two_div_two_rpow_two_thirds` and `Papers.arxiv_2411_13526.not_isBigO_minimalShortCurvesOfJLe_1728_ncard_sub_sqrt_two` ([`Papers/arxiv_2411_13526/FixedJDistribution.lean`](Papers/arxiv_2411_13526/FixedJDistribution.lean)) prove directly on `minimalShortCurvesOfJLe 1728` that $\#\mathcal{E}_{1728}(X) - \frac{2^{1/2}}{\zeta(4)} X^{1/3}$ is not $O(X^{1/12})$ as $X \to \infty$.
  - `Papers.arxiv_2411_13526.isBigO_minimalShortCurvesOfJLe_1728_ncard_sub` proves the Theorem 1.6 / Theorem 2.4 asymptotic formula $\#\mathcal{E}_{1728}(X) = \frac{2^{1/3}}{\zeta(4)} X^{1/3} + O(X^{1/12})$ unamended.

---

### 3. Factor of $4$ in the Cuspidal-Cubic Coefficient `(2.25)` of the Proof of Theorem 2.4 (`\label{eq:cuspidal-cubic}`)

- **Compiled location**: Section 2.1, proof of Theorem 2.4 (`\label{theo:size_of_cm_elliptic_curves_j_inv}`), line 886 and equation `(2.25)` (`\label{eq:cuspidal-cubic}`, `Densities.tex`, lines 886–893).
- **Statement in source**: For $j \in \mathbb{Q} \setminus \{0, 1728\}$ and $E_{A, B} \in \mathcal{E}$, lines 886–892 rewrite $1728 \frac{4 A^3}{4 A^3 + 27 B^2} = j$ as $B^2 = \frac{1728 - 4 j}{27 j} A^3$, i.e., $(A, B)$ lying on the cuspidal cubic $y^2 = \frac{1728 - 4 j}{27 j} x^3$.
- **Note**: Rearranging $6912 A^3 = j(4 A^3 + 27 B^2)$ yields $27 j B^2 = (6912 - 4 j) A^3 = 4(1728 - j) A^3$, so
  $$B^2 = \frac{4(1728 - j)}{27 j} A^3 = \frac{6912 - 4 j}{27 j} A^3$$
  rather than $\frac{1728 - 4 j}{27 j} A^3$. For instance, the Table 3 curve $E_{-15, 22} : y^2 = x^3 - 15 x + 22 \in \mathcal{E}_{54000}$ ($j = 54000 \notin \{0, 1728\}$) satisfies $22^2 = 484 = \frac{4(1728 - 54000)}{27 \cdot 54000} (-15)^3$, whereas $\frac{1728 - 4 \cdot 54000}{27 \cdot 54000} (-15)^3 = \frac{-214272}{1458000} \cdot (-3375) = 496 \ne 484$.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2411_13526.not_mem_cuspidalCubicInt_unscaled_table3` ([`Papers/arxiv_2411_13526/FixedJDistribution.lean`](Papers/arxiv_2411_13526/FixedJDistribution.lean)) proves `shortCurve (-15) 22 ∈ minimalShortCurvesOfJ 54000` together with `((-15 : ℤ), (22 : ℤ)) ∉ cuspidalCubicInt ((1728 - 4 * 54000) / (27 * 54000))`.
  - `Papers.arxiv_2411_13526.j_shortCurve_eq_iff_mem_cuspidalCubicInt` and `Papers.arxiv_2411_13526.shortCurve_mem_minimalShortCurvesOfJ_ne_iff` prove the exact equivalence with $(A, B) \in \mathcal{C}_{4(1728 - j)/(27 j)}(\mathbb{Z})$, and `Papers.arxiv_2411_13526.isBigO_minimalShortCurvesOfJLe_ne_ncard` and `Papers.arxiv_2411_13526.isBigO_minimalShortCurvesOfJLe_ncard` prove Theorem 1.6 / Theorem 2.4's bound $\#\mathcal{E}_j(X) = O(X^{1/6})$ (and $O(X^{1/m(j)})$) unamended.

## Axioms

All declarations in `Papers.arxiv_2411_13526` are verified with zero `sorry`s and depend only on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one allowlisted `PaperLib` `@[megatheorem]`:

- `PaperLib.NumberTheory.ClassGroup.effective_imagQuad_classNumber_bounds` (the classical Baker–Heegner–Stark theorem classifying imaginary quadratic fields of class number $1$, used transitively via `WeierstrassCurve.hasGeometricCM_rat_iff` in `PaperLib.NumberTheory.ClassNumberOne.RationalCM` to establish that every rational CM elliptic curve has $j$-invariant in the thirteen-element set $\mathcal{J}^{\mathrm{cm}}$).

## Source & Attribution

- **Title**: *The density and distribution of CM elliptic curves over Q*
- **Author(s)**: Adrian Barquero-Sanchez, Jimmy Calvo-Monge
- **Copyright**: Copyright © 2025 Adrian Barquero-Sanchez, Jimmy Calvo-Monge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13526 (`arXiv:2411.13526`); DOI: https://doi.org/10.1016/j.jmaa.2024.129192; Journal of Mathematical Analysis and Applications (Rank #118)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, corollaries, main theorems, and enumeration algorithms of `Densities.tex` (`arXiv:2411.13526`) are formalized inside `namespace Papers.arxiv_2411_13526` — covering the minimal-pair model family $\mathcal{E}$, Table 3's thirteen CM short Weierstrass representatives and exact singular moduli, the thirteen-stratum decomposition and zero-density asymptotics of $\mathcal{E}^{\mathrm{cm}}$ (Theorems 1.1/2.5, 1.3, 1.5/2.6), Brumer's $O(X^{7/12})$ elliptic curve count (Theorems 1.2 & 2.1), Gegenbauer's $k$-free integer asymptotic (Proposition 2.2), the cuspidal-cubic secant parametrization and integral-point bounds (Figure 1 & Lemma 2.3), fixed-$j$ asymptotics $\#\mathcal{E}_j(X) = O(X^{1/m(j)})$, $\#\mathcal{E}_0(X)$, and $\#\mathcal{E}_{1728}(X)$ (Theorems 1.6 & 2.4), Silverman's twist classifications and height scaling (Proposition 3.1, Corollary 3.2, Lemmas 3.3 & 3.4), the twist-family asymptotics and $100\%$ concentration at $j = 0$ in $\mathcal{ET}^{\mathrm{cm}}$ (Theorems 4.4 & 4.7), and Section 5's computable enumeration functions and Algorithms 1 & 2.

Numerical `SageMath` benchmark rows at large height cutoffs up to $X = 10^{12}$ in Tables 1, 2, 4, 5, and 6 are represented by formalizing the exact Section 5 enumeration functions (`getDistributionFamilyE`, `getDistributionFamilyET`) and proving their equality with `#\mathcal{E}_j(X_{\max})` and `#\mathcal{ET}_j(X_{\max})` for every $X_{\max} \in \mathbb{N}$, alongside certified base-cutoff evaluations ($X = 10$ in Table 1 / Algorithm 1 and $X = 27$ in Algorithm 2) and all thirteen rows of Table 3. Three local intermediate-step discrepancies in Section 2.1 are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

Module directory: [`Papers/arxiv_2411_13526/`](Papers/arxiv_2411_13526/).

| Module | Contents & `Densities.tex` Coverage |
|:--- |:--- |
| [`Papers/arxiv_2411_13526/Defs.lean`](Papers/arxiv_2411_13526/Defs.lean) | Section 1 minimal-pair short Weierstrass family $\mathcal{E}$ (`minimalShortCurves`), unique $\mathbb{Q}$-isomorphism representatives, naive-height box equivalences, finiteness/nonemptiness of $\mathcal{E}(X)$, $X = 10$ evaluations (`Table 1` row 1), relative and curve natural density predicates (`HasNaturalDensityIn`, `HasCurveNaturalDensity`), geometric-CM subfamily $\mathcal{E}^{\mathrm{cm}}$, and fixed-$j$ subfamilies $\mathcal{E}_j$, $\mathcal{E}_j(X)$. |
| [`Papers/arxiv_2411_13526/CMRepresentatives.lean`](Papers/arxiv_2411_13526/CMRepresentatives.lean) | Section 1.2 thirteen rational CM $j$-invariants $\mathcal{J}^{\mathrm{cm}}$ (`cmJInvariants`), agreement with `WeierstrassCurve.rationalCMJInvariants`, and Table 3's thirteen minimal-pair short Weierstrass representatives (`table3Entries`, `table3Curve`) with verified order discriminants $-f^2 d_K$, singular moduli, ellipticity, and $j$-invariants. |
| [`Papers/arxiv_2411_13526/ScalingDecomposition.lean`](Papers/arxiv_2411_13526/ScalingDecomposition.lean) | Section 2 auxiliary short-curve families $\mathcal{D}(X)$, $\mathcal{D}'(X)$, $\mathcal{M}(X)$, $\mathcal{S}(X)$, weighted scaling $d * E_{A, B} = E_{d^4 A, d^6 B}$, disjoint-union decompositions `(2.2)`, and integral parametrization + $O(X^{1/6})$ bound `(2.3)` for singular minimal-pair curves. |
| [`Papers/arxiv_2411_13526/BrumerCount.lean`](Papers/arxiv_2411_13526/BrumerCount.lean) | Section 2 lattice-box count `(2.4)` for $\#\mathcal{D}'(X)$, real-dilation Möbius inversion for $\#\mathcal{M}(X)$, truncated Dirichlet-series and Möbius estimates `(2.5)`–`(2.7)`, and Brumer's theorem `#\mathcal{E}(X) = \frac{2^{4/3}}{3^{3/2} \zeta(10)} X^{5/6} + O(X^{7/12})` (Theorems 1.2 & 2.1). |
| [`Papers/arxiv_2411_13526/FixedJDistribution.lean`](Papers/arxiv_2411_13526/FixedJDistribution.lean) | Section 2.1 $k$-free integer count (Proposition 2.2), cuspidal-cubic secant bijection and integral-point bounds (Figure 1 & Lemma 2.3, plus `(2.10)` counterexample and $+ 1$ repair), thirteen-stratum decomposition of $\mathcal{E}^{\mathrm{cm}}$, fixed-$j$ and total CM curve asymptotics (Theorems 1.3, 1.6, & 2.4, plus `(2.24)` and `(2.25)` counterexamples and repairs), zero natural density $d(\mathcal{E}^{\mathrm{cm}}) = 0$ in $\mathcal{E}$ (Theorems 1.1 & 2.5), and $100\%$ concentration of $\mathcal{E}_0$ in $\mathcal{E}^{\mathrm{cm}}$ (Theorems 1.5 & 2.6). |
| [`Papers/arxiv_2411_13526/TwistDistribution.lean`](Papers/arxiv_2411_13526/TwistDistribution.lean) | Section 3 Silverman twist classifications, $n$-free integer coset representatives, and twist naive-height scaling (Proposition 3.1, Corollary 3.2, Lemmas 3.3 & 3.4); Section 4 twist families $\mathcal{ET}_j$, $\mathcal{ET}^{\mathrm{cm}}$, unique $\mathbb{Q}$-isomorphism representatives, asymptotic twist counts, and $100\%$ concentration at $j = 0$ (Theorems 4.4 & 4.7 + `table3Curve` specializations); Section 5 computable enumeration functions 1–7 (`curveDisc`, `curveNaiveHeight`, `primeCondition`, `getDistributionFamilyE`, `isKPowerFree`, `getPowerFreeIntegers`, `getDistributionFamilyET`) and exact counting proofs for Algorithms 1 & 2. |

Supporting general modules in `PaperLib/`:
- `PaperLib.NumberTheory.ClassNumberOne.SingularModuliValues` — exact evaluation of the thirteen class-number-one singular moduli and linear Hilbert class polynomials under standard Lean axioms.
- `PaperLib.NumberTheory.ClassNumberOne.RationalCM` — algebraic-analytic CM bridge over $\mathbb{Q}$ under standard Lean axioms and complete classification of rational CM $j$-invariants (`@[megatheorem_corollary]`).
- `PaperLib.NumberTheory.ArithmeticFunction.PowerFree` — $k$-free integers, quantitative real Möbius/zeta Dirichlet tails, Gegenbauer's theorem, and canonical $n$-free integer representatives of $\mathbb{Q}^\times / (\mathbb{Q}^\times)^n$.
- `PaperLib.AlgebraicGeometry.EllipticCurve.ShortTwist` — explicit short Weierstrass twists, equation-height scaling, and Silverman's Proposition X.5.4 and Corollary X.5.4.1.
