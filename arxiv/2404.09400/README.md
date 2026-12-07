# Fractional Integral Estimates of Hermite-Hadamard Type in Global Nonpositive Curvature Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Olamide Olanipekun, *"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces"*, `arXiv:2404.09400v1` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled source `main.tex` of Peter Olamide Olanipekun, *"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces"* (`arXiv:2404.09400v1`). Every item below is accompanied by a self-contained Lean 4 counterexample on canonical carriers satisfying all standing assumptions of the preprint, together with the amended theorem proved in `Papers/arxiv_2404_09400/`.

---

### 1. Geodesic $\varphi$-Convexity Example on $\mathbb{R} \times \mathbb{S}^1$ (Section 2, line 210, `arXiv:2404.09400v1`)

- **Printed statement**: On $M = \mathbb{R} \times \mathbb{S}^1$ with $\varphi(x, y) := x^3 - y^3$, the function $f : K \subset M \to \mathbb{R}$ defined by "$f(s, c) = x^3$" (intended: $f(s, c) = s^3$) is geodesically $\varphi$-convex without being geodesically convex.
- **Note**: On the Riemannian cylinder $M = \mathbb{R} \times \mathbb{S}^1$ (`WithLp 2 (ℝ × AddCircle (2 * Real.pi))`), for $f(s, c) = s^3$ and $\varphi(a, b) = a^3 - b^3$, the defining inequality $f(\gamma(t)) \le f(x) + t\,\varphi(f(y), f(x))$ at $x = (-1, c_0)$, $y = (0, c_0)$, $t = 1/2$ evaluates to $(-1/2)^3 = -1/8 \le -1 + \frac{1}{2}(0 - (-1)) = -1/2$, which fails. More generally, on any subset $K \subseteq \mathbb{R} \times \mathbb{S}^1$, if $f(s, c) = s^3$ is geodesically $\varphi$-convex on $K$ for $\varphi(a, b) = a^3 - b^3$, then along any geodesic segment in $K$ its endpoints must have equal first coordinates (since otherwise testing $t = 1$ forward and backward at $s \in \{0, 1/3, 2/3, 1\}$ produces four distinct real roots of $u^3 - u = \text{const}$), so $f$ is automatically geodesically convex on $K$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2404_09400.phiConvex_prod_sphere_counterexample` (`GeodesicConvexity.lean`) refutes geodesic $\varphi$-convexity on $\mathbb{R} \times \mathbb{S}^1$ (`WithLp 2 (ℝ × AddCircle (2 * Real.pi))`) for $\varphi(a, b) = a^3 - b^3$.
  - `Papers.arxiv_2404_09400.phiConvex_prod_sphere_no_subset_counterexample` (`GeodesicConvexity.lean`) shows no subset $K \subseteq \mathbb{R} \times \mathbb{S}^1$ makes $f(s, c) = s^3$ geodesically $\varphi$-convex for $\varphi(a, b) = a^3 - b^3$ without also making it geodesically convex on $K$.
  - `Papers.arxiv_2404_09400.phiConvex_prod_sphere_witness` (`GeodesicConvexity.lean`) establishes a non-convex geodesically $\varphi$-convex example on $\mathbb{R} \times \mathbb{S}^1$ with $f(s, c) = s^3$ and $\varphi(a, b) = 4 \max(a - b, 0)$.

---

### 2. $L^q$-Hölder Katugampola Hermite–Hadamard Estimate (`\eqref{cb1}`, Section 3, lines 394–448, `arXiv:2404.09400v1`)

- **Printed statement**: For $\alpha > 0$, $\rho > 0$, $q > 1$, $h \in L^q[0, 1]$ positive, $f : K \to [0, \infty)$ geodesically $h$-convex, and $0 \le a, b \le 1$, equation `\eqref{cb1}` bounds the middle Katugampola expression from above by
  $$h\!\left(\frac{1}{2}\right)[f(\gamma(a^\rho)) + f(\gamma(b^\rho))]\left[\alpha\left(\frac{q - 1}{\alpha q - 1}\right)^{\frac{q - 1}{q}} \|h\|_{L^q[0, 1]} + \rho^\alpha \Gamma(\alpha + 1)\,{}^\rho I_{0+}^\alpha h(1)\right].$$
- **Note**:
  1. In step `\eqref{hol}` (line 436), applying Hölder's inequality with dual exponent $p = q/(q - 1)$ to $\int_0^1 u^{\alpha - 1} h(u)\,\mathrm{d}u$ requires $(\alpha - 1)\frac{q}{q - 1} > -1$, i.e., $\alpha q > 1$ (and $a < b$ so $(b^\rho - a^\rho)^\alpha > 0$, while nonnegativity $f \ge 0$ is necessary when applying the nonnegative Hölder bound in `\eqref{cnw}`). When $\alpha q \le 1$, $\frac{q - 1}{\alpha q - 1}$ is negative or undefined, and $u^{\alpha - 1} h(u)$ need not be integrable on $(0, 1)$ for $h \in L^q[0, 1]$.
  2. In step `\eqref{jhk}` (line 447), the integral $\int_0^1 (1 - u^\rho)^{\alpha - 1} u^{\rho - 1} h(u^\rho)\,\mathrm{d}u$ equals $\frac{\Gamma(\alpha)}{\rho^{1 - \alpha}}\,{}^\rho I_{0+}^\alpha (u \mapsto h(u^\rho))(1)$ rather than $\frac{\Gamma(\alpha)}{\rho^{1 - \alpha}}\,{}^\rho I_{0+}^\alpha h(1)$ when $\rho \ne 1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2404_09400.cb1_counterexample_alpha_mul_q_le_one` and `Papers.arxiv_2404_09400.cb1_holder_integrand_divergent_witness` (`Errata.lean`) exhibit failure for $\alpha = 1/3, q = 2$ ($\alpha q = 2/3 < 1$).
  - `Papers.arxiv_2404_09400.cb1_counterexample_literal_katugampola_h` (`Errata.lean`) exhibits failure of the literal ${}^\rho I_{0+}^\alpha h(1)$ term even when $\alpha q > 1$ ($\alpha = 1, q = 2, \rho = 10$); `Papers.arxiv_2404_09400.cb1_sharpness_nonneg_f` (`Errata.lean`) verifies sharpness of the hypothesis $f \ge 0$ in `\eqref{cb1}`.
  - `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_Lp` (`HermiteHadamardEstimates.lean`) proves the repaired double inequality for $\alpha q > 1$ and $0 \le a < b \le 1$ with $u \mapsto h(u^\rho)$ (and `katugampola_hermiteHadamard_Lp_rho_one` recovers the literal formula at $\rho = 1$).

---

### 3. Refined Riemann–Liouville / Katugampola Estimate (Remark & `\eqref{cb2}`, Section 3, lines 463–476, `arXiv:2404.09400v1`)

- **Printed statement**: Remark (lines 464–465) writes $\Gamma(\alpha) J_{1-}^\alpha h(0) = \frac{1}{\rho}\int_0^1 u^{\alpha - 1} h(u)\,\mathrm{d}u = \int_0^1 t^{\alpha\rho - 1} h(t^\rho)\,\mathrm{d}t$, and Theorem `\eqref{cb2}` (lines 469–475) states for $f : K \to \mathbb{R}$:
  $$\text{mid} \le h\!\left(\frac{1}{2}\right)[f(\gamma(a^\rho)) + f(\gamma(b^\rho))]\,\Gamma(\alpha + 1)\left[\rho J_{1-}^\alpha h(0) + \rho^\alpha\,{}^\rho I_{0+}^\alpha h(1)\right].$$
- **Note**:
  1. By Definition 3.1, $\Gamma(\alpha) J_{1-}^\alpha h(0) = \int_0^1 u^{\alpha - 1} h(u)\,\mathrm{d}u$ (without the factor $\frac{1}{\rho}$), so $\int_0^1 t^{\alpha\rho - 1} h(t^\rho)\,\mathrm{d}t = \frac{1}{\rho}\Gamma(\alpha) J_{1-}^\alpha h(0)$. Multiplying by $\alpha \rho$ cancels $\rho$, giving $\Gamma(\alpha + 1) J_{1-}^\alpha h(0)$ rather than $\Gamma(\alpha + 1)\rho J_{1-}^\alpha h(0)$.
  2. As in `\eqref{cb1}`, the second integral term from `\eqref{jhk}` evaluates ${}^\rho I_{0+}^\alpha$ on $u \mapsto h(u^\rho)$ (and the denominator $(b^\rho - a^\rho)^\alpha$ requires $a < b$; unlike `\eqref{cb1}`, step `\eqref{cnw}` here is rewritten by exact equality rather than Hölder's inequality, so `\eqref{cb2}` holds for arbitrary signed $f : K \to \mathbb{R}$ without nonnegativity).
- **Counterexample and formalization**:
  - `Papers.arxiv_2404_09400.rmk36_counterexample_spurious_rho`, `Papers.arxiv_2404_09400.cb2_counterexample_spurious_rho`, and `Papers.arxiv_2404_09400.cb2_counterexample_literal_katugampola_h` (`Errata.lean`) verify both points on $M = \mathbb{R}$, $K = [0, 1]$.
  - `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_refined` (`HermiteHadamardEstimates.lean`) proves the amended inequality for arbitrary signed $f$ with $\Gamma(\alpha + 1)\bigl[J_{1-}^\alpha h(0) + \rho^\alpha\,{}^\rho I_{0+}^\alpha (u \mapsto h(u^\rho))(1)\bigr]$.

---

### 4. Four-Point Squared-Distance Corollary (Section 3, lines 547–591, `arXiv:2404.09400v1`)

- **Printed statement**: For geodesics $\gamma = \gamma_{[x_1, x_2]}$ and $\tilde\gamma = \tilde\gamma_{[y_1, y_2]}$ in a global NPC space and $h : [0, 1] \to (0, \infty)$ with $h(t) \ge t$, the penultimate bound in lines 552–558 is written as
  $$\frac{d^2(y_1, x_1) + d^2(y_2, x_2)}{(b^\rho - a^\rho)^\alpha}\mathcal{E}(h) - C(\alpha, \rho)[d(y_1, y_2) d(x_1, x_2)]^2.$$
- **Note**:
  1. Sturm's four-point inequality (used in the proof at lines 564 and 570) subtracts $[d(y_1, y_2) - d(x_1, x_2)]^2$, whereas line 552 omits the minus sign and prints the product $[d(y_1, y_2) d(x_1, x_2)]^2$.
  2. Multiplying the integrated estimate `\eqref{rstu}` by $\alpha \rho h(1/2)$ to match the normalized middle Katugampola operator term scales the integral $C(\alpha, \rho)$ (lines 579–585) by the prefactor $\alpha \rho h(1/2)$ (and requires $0 \le a < b \le 1$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2404_09400.cor39_counterexample_product_defect` and `Papers.arxiv_2404_09400.cor39_counterexample_missing_factor` (`Errata.lean`) refute the product expression and the unscaled $C(\alpha, \rho)$ term on $M = \mathbb{R}$.
  - `Papers.arxiv_2404_09400.katugampola_four_point_dist_sq_bounds` (`SquaredDistanceEstimates.lean`) proves the repaired three-step inequality chain with $\alpha \rho h(1/2) C(\alpha, \rho)[d(y_1, y_2) - d(x_1, x_2)]^2$.

## Source & Attribution

- **Title**: *Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces*
- **Author(s)**: Peter Olamide Olanipekun
- **Copyright**: Copyright © 2024 Peter Olamide Olanipekun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09400 (`arXiv:2404.09400v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, remark, lemma, theorem, and corollary in the compiled source of `arXiv:2404.09400v1` (Sections 1–3) is formalized inside `namespace Papers.arxiv_2404_09400` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, under standard Lean axioms:

1. **Global NPC spaces, Busemann curvature, and classical Hermite–Hadamard bounds (`Preliminaries.lean`)**:
   - Automatic interval integrability and the classical Hermite–Hadamard double inequality (`\eqref{hadaml}`) together with its concave reversal.
   - Local nonpositive Alexandrov curvature (`IsLocallyNonposAlexandrovCurvature`), completeness of the Lorentzian hyperboloid model (`hyperboloidSpace_completeSpace`), and Hadamard-space witnesses on Hilbert spaces, `EuclideanSpace ℝ (Fin 2)`, and `TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`.
   - Local geodesic curves (`IsLocalGeodesicOn`), Busemann global/flat/negative curvature characterizations (`\eqref{fgt1}`), equivalence of global NPC (`TauCeti.IsCATZeroSpace`) with the Bruhat–Tits midpoint CN condition, the three-segment comparison principle, and the four-point reverse comparison inequality.

2. **Geodesic convexity classes, Varošanec powers, and Conde's geodesic Hermite–Hadamard inequality (`GeodesicConvexity.lean`)**:
   - Geodesically convex sets and balls, geodesic convex/concave/affine/strictly convex functions (`\label{srq}`, `\eqref{jklq1}`), strict geodesic convexity of $x \mapsto d(x, y)^k$ for $k > 1$, geodesic power-$p$-convexity (`GeodesicallyPowerPConvexOn`), quasiconvexity, and $\varphi$-convexity (with repaired witness and disproof of the printed $\mathbb{R} \times \mathbb{S}^1$ formula; see `## Formalization Notes`).
   - Geodesic $h$-convexity, super-identity inclusion for nonnegative geodesically convex functions, and Varošanec's exact power-function criterion for $x \mapsto x^r$ relative to $h_k(t) = t^k$.
   - The Sarikaya–Saglam–Yildirim $h$-convex Hermite–Hadamard inequality (`\label{sak1}`, `\eqref{hfg7}`), all three parts of Conde's geodesic segment symmetry lemma, and Conde's geodesic Hermite–Hadamard inequality with strict curved witnesses on $\mathbb{H}^2$.

3. **Fractional integral operators and weighted $X_c^p(a, b)$ spaces (`FractionalOperators.lean`, `WeightedXcpSpaces.lean`)**:
   - Left- and right-sided Riemann–Liouville fractional integrals, Euler's Gamma integral representation, Hadamard fractional integrals, and Katugampola fractional integrals `${}^\rho I_{a+}^\alpha$`, `${}^\rho I_{b-}^\alpha$` on real Banach spaces, `ℂ`, and `ℝ`.
   - Weighted spaces $X_c^p(a, b)$ ($1 \le p \le \infty$), isometric identification $X_{1/p}^p(a, b) = L^p(a, b)$, Schur-type operator boundedness of Katugampola operators on $X_c^p(a, b)$ for $c \le \rho$ ($a > 0$) and $c < \rho$ ($a \ge 0$), boundary sharpness at $a = 0, c = \rho = 1$, and limiting recovery of Riemann–Liouville ($\rho \to 1$) and Hadamard ($\rho \to 0^+$) integrals under bare fractional integrability (holding a.e. for $f \in X_c^p(a, b)$).

4. **Katugampola Hermite–Hadamard estimates and four-point squared-distance bounds (`HermiteHadamardEstimates.lean`, `SquaredDistanceEstimates.lean`, `Errata.lean`)**:
   - Repaired $L^q$-Hölder Katugampola Hermite–Hadamard estimate (`\eqref{cb1}`), repaired refined Riemann–Liouville/Katugampola estimate (`\eqref{cb2}`), and exact agreement with the literal formulas at $\rho = 1$ (when $\alpha q > 1$ and $a < b$), stated cleanly with operator-level fractional integrability hypotheses.
   - Symmetric Katugampola Hermite–Hadamard estimate (`\label{lab}`, `\eqref{ty1}`) with $c = (1 - a^\rho)^{1/\rho}$ and $s = (1 - b^\rho)^{1/\rho}$, its distance-power specialization to $G_y(x) = d(x, y)^k$ ($k \ge 1$), and the repaired four-point squared-distance corollary along pairs of geodesics via Sturm's four-point comparison, paired with joint curved-space non-vacuity witnesses on $\mathbb{H}^2$ and self-contained counterexamples in `Errata.lean` (documented in `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2404_09400.lean`](Papers/arxiv_2404_09400/) — Umbrella export module.
- [`Papers/arxiv_2404_09400/Preliminaries.lean`](Papers/arxiv_2404_09400/Preliminaries.lean) — Sections 1–2 (lines 117–182): classical Hermite–Hadamard, Alexandrov NPC & Hadamard spaces, Busemann curvature, and four-point reverse comparison.
- [`Papers/arxiv_2404_09400/GeodesicConvexity.lean`](Papers/arxiv_2404_09400/GeodesicConvexity.lean) — Section 2 (lines 186–295): geodesic convexity classes, geodesic $h$-convexity, Varošanec's power criterion, Sarikaya's inequality, and Conde's lemma and Hermite–Hadamard theorem.
- [`Papers/arxiv_2404_09400/FractionalOperators.lean`](Papers/arxiv_2404_09400/FractionalOperators.lean) — Section 3 (lines 337–351, 365–371): Riemann–Liouville, Hadamard, and Katugampola fractional integral operators and evaluations.
- [`Papers/arxiv_2404_09400/WeightedXcpSpaces.lean`](Papers/arxiv_2404_09400/WeightedXcpSpaces.lean) — Section 3 (lines 354–363, 373–375): weighted $X_c^p(a, b)$ spaces, operator boundedness, and $\rho \to 1$, $\rho \to 0^+$ limits.
- [`Papers/arxiv_2404_09400/HermiteHadamardEstimates.lean`](Papers/arxiv_2404_09400/HermiteHadamardEstimates.lean) — Section 3 (lines 394–476): Katugampola Hermite–Hadamard estimates (`\eqref{cb1}`, Remark & `\eqref{cb2}`) and change-of-variables / Hölder bridges.
- [`Papers/arxiv_2404_09400/SquaredDistanceEstimates.lean`](Papers/arxiv_2404_09400/SquaredDistanceEstimates.lean) — Section 3 (lines 481–591): symmetric Katugampola Hermite–Hadamard estimate (`\label{lab}`, `\eqref{ty1}`), distance-power specialization, four-point squared-distance corollary, and joint curved hyperbolic witnesses.
- [`Papers/arxiv_2404_09400/Errata.lean`](Papers/arxiv_2404_09400/Errata.lean) — Formal counterexamples for the statement discrepancies documented in `## Formalization Notes`.
