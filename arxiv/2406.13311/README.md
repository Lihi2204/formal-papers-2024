# Certain Subclass of Harmonic Functions Associated with Univalent Functions (`arXiv:2406.13311v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, and remarks of Prachi Prajna Dash and Jugal Kishore Prajapat, *"Certain subclass of harmonic functions associated with univalent functions"* (`arXiv:2406.13311v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Certain subclass of harmonic functions associated with univalent functions*
- **Author(s)**: Prachi Prajna Dash, Jugal Kishore Prajapat
- **Copyright**: Copyright © 2024 Prachi Prajna Dash, Jugal Kishore Prajapat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13311 (`arXiv:2406.13311v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2406_13311` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Metric.ball (0 : ℂ) 1`, `InnerProductSpace.HarmonicOnNhd`, `Complex.harmonicAnalyticPart`, `Complex.harmonicCoanalyticPart`, `Complex.IsNormalizedAnalytic`, `Complex.IsConvexAnalytic`, `Complex.IsHarmonicSchlicht`, `Complex.IsHarmonicSchlichtZero`, `Complex.harmonicConv`, `Complex.hadamardProd`, `Complex.taylorCoeffZero`, `ordinaryHypergeometric`, `Polynomial.ascPochhammer`, `Real.Gamma`, and `BoundedVariationOn`).

1. **[`Papers/arxiv-2406.13311/Defs.lean`](Papers/arxiv_2406_13311/Defs.lean)** — Section 1 definitions and Theorem 2.1:
   - Normalized harmonic classes $\mathcal{H}$ (`IsNormalizedHarmonic`) and $\mathcal{H}^0$ (`IsNormalizedHarmonicZero`), power-series decompositions (1.1) and (1.2), starlike harmonic classes $\mathcal{S}^*_{\mathcal{H}}$ and $\mathcal{S}^{*0}_{\mathcal{H}}$, close-to-convex harmonic classes $\mathcal{C}_{\mathcal{H}}$ and $\mathcal{C}^0_{\mathcal{H}}$, and Ponnusamy et al.'s classes $C^2_{\mathcal{H}} \subseteq C^1_{\mathcal{H}}$.
   - Stable analytic and stable harmonic univalence, convexity, starlikeness, and close-to-convexity (`analyticSlice`, `harmonicSlice`), and Lemma 1.1 (`\label{l2}`, Hernández–Martín 2013) proving the equivalence between stable harmonic and stable analytic univalence, convexity, and starlikeness.
   - Definition 1.1 (`\label{d1}`, `InOmegaHarmonicZero`, `OmegaHarmonicZero`): the harmonic class $\Omega_{\mathcal{H}}^0(\lambda)$.
   - Definition 1.2 (`\label{d2}`, `InOmegaAnalytic`, `OmegaAnalytic`): the analytic class $\Omega(\lambda)$, monotonicity in $\lambda$, and the cubic polynomial witness (1.3) $F(z) = z + \frac{\lambda}{2} z^2 + \frac{\lambda}{4} z^3 \in \Omega(\lambda)$.
   - Theorem 2.1 (`\label{th1}`, `inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic`): $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ if and only if $F_\zeta = h + \zeta g \in \Omega(\lambda)$ for all $|\zeta| = 1$.

2. **[`Papers/arxiv-2406.13311/AnalyticClass.lean`](Papers/arxiv_2406_13311/AnalyticClass.lean)** — Lemmas 1.2–1.6 for $\Omega(\lambda)$:
   - Lemma 1.2 (`\label{l3}`): growth bounds (1.4), derivative bounds (1.5), full upper and lower extremal equality characterizations $F(z) = z + \lambda \eta z^2$ (`exists_eqOn_quadraticOmegaWitness_of_norm_eq`, `exists_eqOn_quadraticOmegaWitness_of_norm_deriv_eq`, `exists_eqOn_quadraticOmegaWitness_of_norm_eq_sub`, `exists_eqOn_quadraticOmegaWitness_of_norm_deriv_eq_sub`), and radius of starlikeness $1/(2\lambda)$ for $\Omega(\lambda)$.
   - Lemma 1.3 (`\label{l4}`): univalence in $|z| < \min(1, 1/(2\lambda))$ and convexity in $|z| < \min(1/2, 1/(4\lambda))$ (yielding $|z| < 1/(4\lambda)$ for $\lambda \ge 1/2$), together with cubic counterexamples `not_convex_image_ball_cubicNonConvexWitness_quarter` ($\lambda = 1/4$) and `not_convex_image_ball_cubicNonConvexWitness_strict` ($\lambda = 13/50$) showing that the unguarded radius $1/(4\lambda)$ fails on $0 < \lambda < 1/2$ (see [Formalization Notes](#formalization-notes)).
   - Lemma 1.4 (`\label{l5}`) and Lemma 1.5 (`\label{l6}`): sufficient second-derivative conditions $|F''(z)| \le 2\lambda$ and $|z^2 F''(z) + z F'(z) - F(z)| \le 3\lambda$ for membership in $\Omega(\lambda)$, with sharpness of $2\lambda$ and $3\lambda$.
   - Lemma 1.6 (`\label{l7}`): Hadamard convolution closure of $\Omega(\lambda)$ for $\lambda \le 1$.

3. **[`Papers/arxiv-2406.13311/AssociationCorollaries.lean`](Papers/arxiv_2406_13311/AssociationCorollaries.lean)** — Corollaries 2.1–2.6 and Remark 2.1 for $\Omega_{\mathcal{H}}^0(\lambda)$:
   - Corollaries 2.1–2.3 (`\label{c1}`, `\label{c2}`, `\label{c3}`): stable harmonic univalence and starlikeness in $|z| < \min(1, 1/(2\lambda))$, stable harmonic convexity in $|z| < \min(1/2, 1/(4\lambda))$ (with cubic counterexamples `not_isStableHarmonicConvexOn_cubicNonConvexWitness_quarter` and `not_isStableHarmonicConvexOn_cubicNonConvexWitness_strict` for $0 < \lambda < 1/2$, see [Formalization Notes](#formalization-notes)), and full unit-disc univalence/starlikeness together with $\mathbb{D}_{1/2}$-convexity when $\lambda \le 1/2$.
   - Corollaries 2.4–2.5 (`\label{c4}`, `\label{c5}`): sharp sufficient second-derivative conditions on $F_\zeta = h + \zeta g$ for $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$.
   - Corollary 2.6 (`\label{c6}`): harmonic convolution closure $f_1 \ast f_2 \in \Omega_{\mathcal{H}}^0(\lambda)$ for $\lambda \le 1$.
   - Remark 2.1 (`inOmegaAnalytic_hadamardProd_of_isConvexAnalytic`, `inOmegaHarmonicZero_harmonicConv_add_mul_conj`): for any $f_1 \in \Omega_{\mathcal{H}}^0(\lambda)$, any analytic convex function $F \in \mathcal{A}$ (`Complex.IsConvexAnalytic F`), and $|\zeta| = 1$, we have $f_1 \ast (F + \zeta \overline{F}) \in \Omega_{\mathcal{H}}^0(\lambda)$ (proved via Marx–Strohhäcker starlikeness of order $1/2$ and the Herglotz probability-measure representation on the unit circle).

4. **[`Papers/arxiv-2406.13311/CoefficientsAndGrowth.lean`](Papers/arxiv_2406_13311/CoefficientsAndGrowth.lean)** — Theorems 2.2–2.7 and Remark 2.2:
   - Theorem 2.2 (`\label{th2}`): sharp Taylor coefficient bounds $|a_n| \le \frac{\lambda}{n-1}$ and $|b_n| \le \frac{\lambda}{n-1}$ for $n \ge 2$, with extremal witnesses $f_a(z) = z + \frac{\lambda}{n-1} z^n$ and $f_b(z) = z - \frac{\lambda}{n-1} \bar{z}^n$.
   - Theorem 2.3 (`\label{th3}`): sufficient coefficient condition (2.2) $\sum_{n=2}^\infty (n-1)(|a_n| + |b_n|) < \lambda$ for membership in $\Omega_{\mathcal{H}}^0(\lambda)$.
   - Theorem 2.4 (`\label{th5}`): growth bounds (2.5), derivative/stretch bounds (2.6) and (2.8), and extremal attainment by $f_3(z) = z + \lambda \eta z^2$.
   - Theorem 2.5 (`\label{th6}`): closure of $\Omega_{\mathcal{H}}^0(\lambda)$ under convex combinations.
   - Theorem 2.6 (`\label{th7}`): sharp complex Jacobian upper bound $J_f(z) \le (1 + 2\lambda |z|)^2$.
   - Theorem 2.7 (`\label{th8}`) and Remark 2.2: Lipschitz continuity (2.10), unified boundary-curve theorem (`exists_continuousOn_closedBall_jordanBoundary_of_inOmegaHarmonicZero`) constructing the continuous extension `fExt` of $f \in \Omega_{\mathcal{H}}^0(\lambda)$ ($\lambda \le 1/2$) to $\overline{\mathbb{D}}$ and proving that $f(\mathbb{D})$ is a connected open domain whose frontier equals the injective rectifiable Jordan curve $f_{\mathrm{ext}}(\partial \mathbb{D})$ (`BoundedVariationOn` with total variation $\le 2\pi(1+2\lambda)$), together with image radius and area bounds.

5. **[`Papers/arxiv-2406.13311/SpecialFunctionsAndPolynomials.lean`](Papers/arxiv_2406_13311/SpecialFunctionsAndPolynomials.lean)** — Lemma 2.1 and Theorems 2.8–2.9:
   - Gaussian hypergeometric series (2.11), Gauss's summation formula (2.12), and Lemma 2.1 (`\label{l9}`, Ponnusamy–Rønning 1998).
   - Theorem 2.8 (`\label{th9}`): sufficient Gamma/hypergeometric conditions (2.13)–(2.15) for the hypergeometric harmonic mappings $f_4, f_5, f_6$ to belong to $\Omega_{\mathcal{H}}^0(\lambda)$.
   - Theorem 2.9 (`\label{th10}`): sufficient Gamma conditions (2.16)–(2.18) for the harmonic polynomials $p_1, p_2, p_3$ (obtained at $a = b = -s$) to belong to $\Omega_{\mathcal{H}}^0(\lambda)$, together with the counterexample and non-vacuity witness for the literal $n = 0$ lower summation index printed in (2.19) for $p_2(z)$ (see [Formalization Notes](#formalization-notes)).

## Formalization Notes

Source paper: Prachi Prajna Dash, Jugal Kishore Prajapat, *"Certain subclass of harmonic functions associated with univalent functions"*, `arXiv:2406.13311v1` (`main.tex`).

### 1. Theorem 2.9 (`\label{th10}`, `main.tex:423–458`): Lower Summation Index in $p_2(z)$ (Eq. 2.19) and Typographical Parameter $m$ in Eqs. (2.16)–(2.18)

- **Location**: `main.tex`, lines 427–448 (`\label{th10}`, `\label{2.16}`, `\label{2.17}`, `\label{2.18}`, `\label{2.19}`).
- **Compiled statement**:
  In Theorem 2.9 (`\label{th10}`), equations (2.16)–(2.18) print the right-hand side Gamma factor as $\left(\Gamma(c+m)\right)^2$ with an unbound symbol $m$, and equation (2.19) (`main.tex:444–445`) prints the second harmonic polynomial $p_2(z)$ with lower summation index $n = 0$:
  $$p_2(z) = z + \overline{\eta \sum_{n=0}^s \binom{s}{n} \frac{(s-n+1)_n}{(c)_n} z^{n+1}}.$$
- **Mathematical analysis**:
  1. As the proof of Theorem 2.9 (`main.tex:456–457`) explicitly states, $p_1(z), p_2(z), p_3(z)$ and conditions (2.16)–(2.18) are obtained by substituting $a = b = -s$ into $f_4(z), f_5(z), f_6(z)$ and conditions (2.13)–(2.15) of Theorem 2.8 (`\label{th9}`, `main.tex:361–379`). Under $a = b = -s$, the denominator factor $\Gamma(c-a)\Gamma(c-b)$ in Gauss's formula (2.12) equals $\left(\Gamma(c+s)\right)^2$, so $m$ in (2.16)–(2.18) is a typographical slip for $s$.
  2. In Theorem 2.8 (`main.tex:378`), $f_5(z) = z + \overline{\eta z\left(F(a,b;c;z) - 1\right)}$ subtracts the $n = 0$ constant term $1$ of $F(a,b;c;z)$ so that the co-analytic series begins at $z^2$ (`main.tex:394`), ensuring $\partial_{\bar z} f_5(0) = 0$ and $f_5 \in \mathcal{H}^0$. In equation (2.19) (`main.tex:444`), writing $\sum_{n=0}^s$ instead of $\sum_{n=1}^s$ retains the $n = 0$ term $\overline{\eta z}$, which gives $\partial_{\bar z} p_2(0) = \overline{\eta} \ne 0$ whenever $\eta \ne 0$. Consequently, for any $\eta \in \mathbb{D} \setminus \{0\}$, the literal $n = 0$ sum does not satisfy the normalization $f_{\bar z}(0) = 0$ required for membership in $\mathcal{H}^0$ and $\Omega_{\mathcal{H}}^0(\lambda)$ (Definition 1.1, `main.tex:55, 83–86`).
- **Formalization (counterexample and repaired theorem)**:
  - **Refutation of the literal $n = 0$ lower index**: `Papers.arxiv_2406_13311.not_inOmegaHarmonicZero_harmonicPolyP2LiteralZeroIndex` (and the joint non-vacuity witness `Papers.arxiv_2406_13311.exists_counterexample_harmonicPolyP2LiteralZeroIndex`) proves under standard Lean axioms that for every $\eta \in \mathbb{D} \setminus \{0\}$, the literal $n = 0$ polynomial `harmonicPolyP2LiteralZeroIndex` fails to belong to $\Omega_{\mathcal{H}}^0(\lambda)$ even when condition (2.17) holds.
  - **Sharp repair**: `Papers.arxiv_2406_13311.harmonicPolyP2` defines $p_2(z) = z + \overline{\eta \sum_{n=1}^s \binom{s}{n} \frac{(s-n+1)_n}{(c)_n} z^{n+1}}$ starting at $n = 1$ (matching $f_5(z)$ at $a = b = -s$ as proved in `main.tex:457`), and `Papers.arxiv_2406_13311.inOmegaHarmonicZero_harmonicPolyP2` (together with `Papers.arxiv_2406_13311.inOmegaHarmonicZero_harmonicPolyP1` and `Papers.arxiv_2406_13311.inOmegaHarmonicZero_harmonicPolyP3`) proves Theorem 2.9(a)–(c) in full with $m = s$.

### 2. Lemma 1.3 (`\label{l4}`, `main.tex:107–109`) and Corollary 2.2 (`\label{c2}`, `main.tex:159–161`): Convexity Radius $1/(4\lambda)$ Requires $\lambda \ge 1/2$

- **Location**: `main.tex`, lines 107–109 (`\label{l4}`) and lines 159–161 (`\label{c2}`).
- **Compiled statements**:
  - Lemma 1.3 (`main.tex:108`): *"Let $F(z) \in \Omega(\lambda)$. Then $F(z)$ is univalent in $|z| < 1/2\lambda$, and convex in $|z| < 1/4\lambda$."*
  - Corollary 2.2 (`main.tex:160`): *"Let $f(z) = h(z) + \overline{g(z)} \in \Omega_{\mathcal{H}}^0(\lambda)$. Then $f(z)$ is stable harmonic convex in $|z| < 1/4\lambda$. In particular, a harmonic function $f(z) \in \Omega_{\mathcal{H}}^0(\lambda)$ is convex in $|z| < 1/4\lambda$."*
- **Mathematical analysis**:
  For $\lambda \ge 1/2$, we have $1/(4\lambda) \le 1/2$, and the sharp second-derivative bound $|F''(z)| \le \frac{2\lambda}{(1 - |z|)^2}$ (from Cauchy's integral formula on $w \mapsto w F'(w) - F(w)$) yields convexity on every disc $|z| < r$ with $0 < r \le \min(1/2, 1/(4\lambda))$. In particular, when $\lambda \ge 1/2$, both Lemma 1.3 and Corollary 2.2 hold verbatim on $|z| < 1/(4\lambda)$, and Corollary 2.3 (`\label{c3}`, `main.tex:162–164`) — which asserts convexity on $\mathbb{D}_{1/2}$ for $\lambda \le 1/2$ — holds unconditionally.
  However, for $0 < \lambda < 1/2$ (where $1/(4\lambda) > 1/2$), the stated radius $1/(4\lambda)$ is false even when $1/(4\lambda) < 1$ (so the disc lies strictly inside $\mathbb{D}$). Indeed, for any $\lambda > 0$, the cubic polynomial $F_\lambda(z) = z + \frac{\lambda}{2} z^3$ satisfies $|F_\lambda(z) - z F_\lambda'(z)| = \lambda |z|^3 < \lambda$ on $\mathbb{D}$, so $F_\lambda \in \Omega(\lambda)$ and $f_\lambda(z) = F_\lambda(z) + \overline{0} \in \Omega_{\mathcal{H}}^0(\lambda)$. Near the top of $|z| < r$, the chord joining $F_\lambda(x + it)$ and $F_\lambda(-x + it)$ has midpoint on the imaginary axis whose imaginary part $t + \frac{\lambda}{2}(3 x^2 t - t^3)$ exceeds the supremum $r - \frac{\lambda}{2} r^3$ of $\operatorname{Im} F_\lambda(w)$ over points of $|w| < r$ with $\operatorname{Re} F_\lambda(w) = 0$ (already at $\lambda = 13/50$ with $r = 1/(4\lambda) = 25/26 < 1$, and at $\lambda = 1/4$ with $r = 1/(4\lambda) = 1$).
- **Formalization (counterexamples and repaired theorems)**:
  - **Refutations for $0 < \lambda < 1/2$ (analytic and harmonic)**:
    - `Papers.arxiv_2406_13311.not_convex_image_ball_cubicNonConvexWitness_quarter` ($\lambda = 1/4$, $1/(4\lambda) = 1$) and `Papers.arxiv_2406_13311.not_convex_image_ball_cubicNonConvexWitness_strict` ($\lambda = 13/50$, $1/(4\lambda) = 25/26 < 1$) prove under standard Lean axioms that $F_\lambda \in \Omega(\lambda)$ fails to map $|z| < 1/(4\lambda)$ onto a convex set.
    - `Papers.arxiv_2406_13311.not_isStableHarmonicConvexOn_cubicNonConvexWitness_quarter` and `Papers.arxiv_2406_13311.not_isStableHarmonicConvexOn_cubicNonConvexWitness_strict` prove the corresponding refutations of Corollary 2.2 for $f_\lambda(z) = F_\lambda(z) + \overline{0} \in \Omega_{\mathcal{H}}^0(\lambda)$ (neither convex nor stable harmonic convex on $|z| < 1/(4\lambda)$).
  - **Repaired theorems and downstream Corollary 2.3**:
    - `Papers.arxiv_2406_13311.convex_image_ball_of_inOmegaAnalytic` and `Papers.arxiv_2406_13311.isStableHarmonicConvexOn_of_inOmegaHarmonicZero` prove convexity and stable harmonic convexity on $|z| < r$ for every $0 < r \le \min(1/2, 1/(4\lambda))$ (and `convex_image_ball_inv_four_mul_of_inOmegaAnalytic`, `isStableHarmonicConvexOn_inv_four_mul_of_inOmegaHarmonicZero` specialize to $r = 1/(4\lambda)$ whenever $\lambda \ge 1/2$).
    - Downstream Corollary 2.3 (`Papers.arxiv_2406_13311.isStarlikeHarmonicZero_and_convex_half_of_inOmegaHarmonicZero`) holds in full for all $0 < \lambda \le 1/2$ since $1/2 \le \min(1/2, 1/(4\lambda))$.
