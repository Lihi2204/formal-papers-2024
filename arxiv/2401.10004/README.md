# Continuous Analogues for the Pochhammer Symbol

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Rafael Díaz
- **Source**: `arXiv:2401.10004v2` (*Continuous Analogues for the Pochhammer Symbol*, 2024)
- **Entrypoint**: `Papers/arxiv_2401_10004.lean` (`Papers.arxiv_2401_10004`)

## Formalization Notes

The notes below record two statement discrepancies identified in the compiled source
`main.tex` (`arXiv:2401.10004v2`), together with formal
counterexamples and the amended statements proved in `Papers/arxiv_2401_10004/`.

---

### 1. Omitted Power Factor in the First Series Expansion of $\widetilde{r}(x, y, z)$ (Theorem 12, Example 13(a))

- **Source location**: `main.tex` (`arXiv:2401.10004v2`),
  Section 3, Theorem 12 (first displayed equation and proof) and Example 13(a).
- **Note**: In the power series expansion of the lower incomplete gamma function
  $\gamma(z, u) = u^z \sum_{k=0}^{\infty} \frac{(-1)^k u^k}{k!(z + k)}$ (NIST DLMF 8.7.1),
  the compiled source omits the prefactor $u^z$ — where $u = \frac{y(z - 1)^2}{2x}$
  in Theorem 12 and $u = \frac{(z - 1)^2}{2}$ in Example 13(a) —
  multiplying $\frac{1}{\Gamma(z)}$ in the expression for
  $\frac{\Gamma(z, u)}{\Gamma(z)} = 1 - \frac{\gamma(z, u)}{\Gamma(z)}$. In addition,
  smoothness (`contDiffOn_rTildeCont`) holds on the open locus $x > 0$, $y > 0$, $z > 0$, $z \neq 1$
  where $u > 0$ avoids the fractional-power branch locus $u = 0$.
- **Formal counterexample**: `Papers.arxiv_2401_10004.thm_2012a_unscaled_counterexample`
  (`Papers/arxiv_2401_10004/FirstAnalogueExtension.lean`), showing that at
  $(x, y, z) = (1, 1, 2) \in \mathbb{R}_{>0} \times \mathbb{R}_{\ge 0} \times \mathbb{R}_{>0}$,
  where $u = 1 / 2$ and $u^z = 1 / 4 \neq 1$, the unscaled formula strictly disagrees with
  $\widetilde{r}(1, 1, 2) = 3 / 2$.
- **Amended statements**: `Papers.arxiv_2401_10004.rTildeCont_eq_tsum_one` and
  `Papers.arxiv_2401_10004.rTildeCont_one_one_tsum_one`
  (`Papers/arxiv_2401_10004/FirstAnalogueExtension.lean`), which include the factor
  $\bigl(\frac{y(z - 1)^2}{2x}\bigr)^z$ (respectively $\bigl(\frac{(z - 1)^2}{2}\bigr)^z$).

---

### 2. Reversed Sign of $\gamma$ in the Log-Convexity Upper Bounds (Proposition 18(j), Theorem 19(e)–(f))

- **Source location**: `main.tex` (`arXiv:2401.10004v2`),
  Section 4, Proposition 18(j) (statement and proof) and Theorem 19(e)–(f) (statements and proof).
- **Note**: Because $\log \Gamma$ is convex on $(0, \infty)$ with derivative
  $(\log \Gamma)'(1) = \psi(1) = -\gamma$ (`Real.digamma_one`), its supporting tangent line at
  $t + 1 = 1$ yields the lower bound $\Gamma(t + 1) \ge e^{-\gamma t}$ for all $t \ge 0$
  (`exp_neg_eulerMascheroni_mul_le_Gamma`), rather than $\Gamma(t + 1) \ge e^{\gamma t}$ as written
  in the proof of Proposition 18(j) (on $(0, 1)$, $\Gamma(t + 1) < 1 < e^{\gamma t}$). Propagating
  the true lower bound $\Gamma(t + 1) \ge e^{-\gamma t}$ reverses the sign of $\gamma$:
  1. In Proposition 18(j), $E(e^{-\gamma}, z) \le z$ and
     $E(x, z) \le \frac{x^z e^{\gamma z} - 1}{\log x + \gamma}$ for $x > 0$, $x \neq e^{-\gamma}$,
     $z \ge 0$.
  2. In Theorem 19(e)–(f), $\rho(e^{\gamma}, \frac{2}{(z - 1)^2}, z) \le
     (z - 1) e^{\gamma z}$ and $\rho(x, \frac{2}{(z - 1)^2}, z) \le
     \frac{x^z - x e^{\gamma (z - 1)}}{\log x - \gamma}$ for $x > 0$, $x \neq e^{\gamma}$,
     $z > 1$.
- **Formal counterexamples**:
  - `Papers.arxiv_2401_10004.prop_2812a_j_counterexample`
    (`Papers/arxiv_2401_10004/IncompleteNuSeries.lean`), proving $1 < E(e^\gamma, 1)$.
  - `Papers.arxiv_2401_10004.thm_2812b_e_counterexample`
    (`Papers/arxiv_2401_10004/SecondAnalogueSeries.lean`), proving
    $(2 - 1) e^{-2\gamma} < \rho(e^{-\gamma}, 2 / (2 - 1)^2, 2)$.
- **Amended statements**:
  - `Papers.arxiv_2401_10004.incompleteNu_exp_neg_eulerMascheroni_le` and
    `Papers.arxiv_2401_10004.incompleteNu_le_exp_eulerMascheroni`
    (`Papers/arxiv_2401_10004/IncompleteNuSeries.lean`).
  - `Papers.arxiv_2401_10004.thm_2812b_e_repaired` and
    `Papers.arxiv_2401_10004.thm_2812b_f_repaired`
    (`Papers/arxiv_2401_10004/SecondAnalogueSeries.lean`).

## Source & Attribution

- **Title**: *Continuous Analogues for the Pochhammer Symbol*
- **Author(s)**: Rafael Díaz
- **Copyright**: Copyright © 2024 Rafael Díaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10004 (`arXiv:2401.10004v2`); arXiv math.CO, math.CA, math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a `sorry`-free Lean 4 formalization of Rafael Díaz's preprint
`arXiv:2401.10004v2` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no custom axioms or external pillar assumptions.

All definitions, propositions, lemmas, theorems, corollaries, examples, and remarks in Sections 1–4
of `main.tex` are formalized on canonical Mathlib, TauCeti, and
PaperLib carriers:

- **Sections 1–2 (`Polytopes.lean`)**: three-parameter Pochhammer symbol $r(x, y, n)$ over an
  arbitrary commutative semiring, specializations to factorials, rising/falling factorials, odd
  double factorials, and the Pochhammer $k$-symbol, the continuous extension $r(x, y, z) =
  \Gamma_y(x + yz) / \Gamma_y(x)$ via the $y$-Gamma function (Eq. (1)), Stirling representations
  (Proposition 1, Example 2), and ordered simplex volumes and weighted moments
  $\mathrm{vol}(\Delta^k_x) = x^k / k!$ and $a_{x, k} = x^{2k} / (2^k k!)$ (Lemma 3).
- **Section 3 — Combinatorics and Groupoids (`PaperLib.CategoryTheory.Groupoid.Cardinality`,
  `FirstAnalogueGroupoids.lean`)**: rational groupoid cardinality $|G| = \sum_{\bar{a}} 1 /
  |\mathrm{Aut}(a)|$ and Burnside's orbit–stabilizer formula $|X_G| = |X| / |G|$ in
  `PaperLib`, applied to the signed-permutation action groupoids $G_{n, k}$, $G^e_{n, k}$, and
  $G^o_{n, k}$ under $\mathbb{Z}_2^{n-k} \rtimes S_{n-k}$, lower-triangular inversion between
  $\widetilde{s}_{n, k}$ and $\widetilde{S}_{n, k}$ (Eq. (2)), Möbius chain inversion
  (Theorem 4 and Corollary 5), and power-sum vs. continuous power-integral asymptotics (Remark 6).
- **Section 3 — Algebra, Extension, and Asymptotics (`FirstAnalogueAlgebra.lean`,
  `FirstAnalogueExtension.lean`, `FirstAnalogueAsymptotics.lean`)**: truncated-exponential
  representation $\widetilde{r}(x, y, n) = x^n e_{n-1}(y(n-1)^2 / (2x))$ (Theorem 7),
  algebraic specializations (Example 8), exponential limits
  (Corollary 9), differential recurrences (Proposition 10), standard
  Gaussian expectation identity (Theorem 11), smooth extension $\widetilde{r}(x, y, z)$ (Eq. (3)),
  series representations (Theorem 12 with repaired prefactor; see `## Formalization Notes`),
  specializations (Example 13), and Stirling asymptotics for $r(x, y, z)$ and all
  five regimes of $\widetilde{r}(x, y, z)$ (Theorem 14).
- **Section 4 — Second Analogue, Reciprocal Gamma Series, and Bounds (`RecipGammaSeries.lean`,
  `IncompleteNuSeries.lean`, `SecondAnalogue.lean`, `SecondAnalogueSeries.lean`)**: Wrench's
  product-exponential expansion of $1 / \Gamma(t + 1)$ (Eqs. (5)–(6), Remark 17),
  Maclaurin coefficient recurrences, composition expansion, termwise derivatives/iterated integrals,
  smoothness, Euler operator identity, and log-convexity upper bounds for $E(x, z)$
  (Proposition 18 with amended sign of $\gamma$; see `## Formalization Notes`), integral
  representations of $\rho(x, y, z)$ (Eq. (4), Remarks 15–16), partial differential equations, Euler
  homogeneity, and upper bounds (Theorem 19), minimum of $\Gamma(t + 1)$ on
  $[0, \infty)$, truncated-exponential comparison bounds (Proposition 20 and
  Theorem 21), and asymptotic bounds and limits (Theorem 22).

## Section-to-Module Mapping

| Paper section / item | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §1 (Eq. (1)) | `Defs.lean`, `Polytopes.lean` | `pochhammerSymbol`, specializations to factorials, rising/falling factorials, double factorials, Pochhammer $k$-symbol, `yGamma`, and `pochhammerCont` |
| §2 (Proposition 1, Example 2, Lemma 3) | `Defs.lean`, `Polytopes.lean` | Subset-product and strict-simplex representations of Stirling numbers, homogeneous expansion of $r(x, y, n)$, Stirling inversion, and ordered simplex volume/moment formulas |
| §3 (Eq. (2), Theorem 4, Corollary 5, Remark 6) | `PaperLib.CategoryTheory.Groupoid.Cardinality`, `FirstAnalogueGroupoids.lean` | Lower-triangular inversion of $\widetilde{s}_{n, k}$ and $\widetilde{S}_{n, k}$, rational cardinalities of $G_{n, k}$, $G^e_{n, k}$, $G^o_{n, k}$, Möbius chain inversion, and power-sum limit |
| §3 (Theorem 7, Example 8, Corollary 9, Proposition 10, Theorem 11) | `FirstAnalogueAlgebra.lean` | Continuity and truncated-exponential formula for $\widetilde{r}(x, y, n)$, algebraic identities, exponential limits, differential recurrences, and standard normal expectation |
| §3 (Eq. (3), Theorem 12, Example 13) | `FirstAnalogueExtension.lean` | Smooth extension $\widetilde{r}(x, y, z)$, repaired series expansions, specializations, and upper bound |
| §3 (Stirling formula, Theorem 14) | `FirstAnalogueAsymptotics.lean` | Stirling asymptotic equivalence for $r(x, y, z)$ and all five asymptotic regimes of $\widetilde{r}(x, y, z)$ |
| §4 (Eqs. (5)–(6), Remark 17, Proposition 18(a)–(c)) | `RecipGammaSeries.lean` | Wrench's product-exponential and Maclaurin expansions of $1 / \Gamma(t + 1)$, coefficient recurrence, composition formula, and exponential-zeta expansion |
| §4 (Proposition 18(d)–(j)) | `IncompleteNuSeries.lean` | Maclaurin series, termwise derivatives and iterated integrals, smoothness, Euler operator identity, and repaired log-convexity bounds for $E(x, z)$ |
| §4 (Eq. (4), Remarks 15–16, Proposition 20, Theorem 21, Theorem 22) | `SecondAnalogue.lean` | Integral representations of $\rho(x, y, z)$, continuous geometric integral remark, minimum of $\Gamma(t + 1)$, comparison bounds, and asymptotic bounds and limits |
| §4 (Theorem 19(a)–(f)) | `SecondAnalogueSeries.lean` | Power series, smoothness, partial derivatives in $y$ and $z$, Euler homogeneity, and repaired upper bounds for $\rho(x, y, z)$ |
