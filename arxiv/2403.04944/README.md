# Formalization of *The area of Hügelschäffer curves via Taylor series* (`arXiv:2403.04944v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of every section, definition, proposition, theorem,
remark, and polynomial approximation table of Maja Petrović and Branko Malešević, *"The area of
Hügelschäffer curves via Taylor series"*, `arXiv:2403.04944v1`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Maja Petrović and Branko Malešević, *"The area of Hügelschäffer curves via Taylor series"*,
`arXiv:2403.04944v1` (`PrePrint_arXiv-The_area_of_Hugelschaffer_curves_via_Taylor_series.TeX`).

1. **Origin value in the piecewise definition of $\mathbf{D}(x)$ (Eq. (50), Section 3.2)**
   - **Compiled source statement**: Equation (50) defines $\mathbf{D}(x) = (\mathbf{K}(x) - \mathbf{E}(x)) / x^2$ for $x \in (-1, 1) \setminus \{0\}$ and $\mathbf{D}(0) = 0$, citing Gradshteyn & Ryzhik (2015), formula 8.112/5. Immediately afterwards, Eq. (51), Eq. (54), and Table 3 evaluate $\mathbf{D}(0) = \pi / 4$.
   - **Note**: Because $\mathbf{K}(x) - \mathbf{E}(x) = \frac{\pi}{4} x^2 + O(x^4)$ as $x \to 0$, both Gradshteyn & Ryzhik's integral $\int_0^{\pi/2} \sin^2 \theta / \sqrt{1 - x^2 \sin^2 \theta}\,d\theta$ and the Maclaurin series (Eq. (51)) evaluate to $\pi / 4$ at $x = 0$. Setting $\mathbf{D}(0) = 0$ disagrees with Eq. (51) at $x = 0$, violates the lower bound $\pi / 4 \le \mathbf{D}(0)$ in Eq. (54), and introduces a removable discontinuity at $x = 0$.
   - **Lean counterexamples and amended statement** (`Papers/arxiv_2403_04944/EllipticSeries.lean`):
     - Verbatim piecewise definition and counterexamples: `HugelschafferCurve.ellipticDRaw`, `HugelschafferCurve.ellipticDRaw_zero_ne_series`, `HugelschafferCurve.not_pi_div_four_le_ellipticDRaw_zero`, and `HugelschafferCurve.not_continuousAt_ellipticDRaw_zero`.
     - Amended definition and properties ($\mathbf{D}(0) = \pi / 4$): `HugelschafferCurve.ellipticD`, `HugelschafferCurve.ellipticD_eq_integral`, `HugelschafferCurve.hasSum_ellipticD`, and `HugelschafferCurve.continuousOn_ellipticD`.

2. **Odd-degree sign reversal on $[-\beta, 0)$ in Eqs. (48), (49), and (54) (Sections 3.1–3.2)**
   - **Compiled source statement**: Equations (48), (49), and (54) state full-degree monotonicity chains across all $j \in \mathbb{N}$ for the second Taylor approximations $\mathbb{T}_j^{f; 0, \beta}(x)$ for fixed $\beta \in (0, 1)$ (or $\beta \in (0, 1]$ for $\mathbf{E}$) and arbitrary $x \in [-\beta, \beta]$, citing Malešević, Rašajski & Lutovac (2019).
   - **Note**: In Malešević, Rašajski & Lutovac (2019), the double-sided Taylor chain at $\alpha = 0$ is stated on the right-hand interval $[0, \beta]$. Because $\mathbb{T}_j^{f; 0, \beta}(x) = T_{j-1}^{f, 0}(x) + (x / \beta)^j (f(\beta) - T_{j-1}^{f, 0}(\beta))$, when $j$ is odd and $x \in [-\beta, 0)$ the factor $(x / \beta)^j < 0$ reverses the sign of the remainder term (for example, at $j = 1$ and $x = -\beta$, $\mathbb{T}_1^{\mathbf{K}; 0, \beta}(-\beta) = \pi - \mathbf{K}(\beta) < \pi / 2 < \mathbf{K}(-\beta)$).
   - **Lean counterexamples and amended statements** (`Papers/arxiv_2403_04944/EllipticTaylorBounds.lean`):
     - Counterexamples at $\beta = 1/2, x = -1/2, j = 1$ (and $\beta = 1, x = -1, j = 1$ for $\mathbf{E}$): `HugelschafferCurve.not_legendreK_le_secondTaylorPolyK_neg`, `HugelschafferCurve.not_secondTaylorPolyK_two_le_one_neg`, `HugelschafferCurve.not_secondTaylorPolyE_le_legendreEc_neg_one`, `HugelschafferCurve.not_secondTaylorPolyE_one_le_two_neg_one`, `HugelschafferCurve.not_secondTaylorPolyE_le_legendreEc_neg_half`, `HugelschafferCurve.not_ellipticD_le_secondTaylorPolyD_neg`, and `HugelschafferCurve.not_secondTaylorPolyD_two_le_one_neg`.
     - Repaired chains (holding across all degrees $j \in \mathbb{N}$ on $[0, \beta]$ and across all even degrees $2m$ on $[-\beta, \beta]$): `HugelschafferCurve.antitone_secondTaylorPolyK`, `HugelschafferCurve.legendreK_le_secondTaylorPolyK`, `HugelschafferCurve.antitone_secondTaylorPolyK_two_mul`, `HugelschafferCurve.legendreK_le_secondTaylorPolyK_two_mul`, `HugelschafferCurve.monotone_secondTaylorPolyE`, `HugelschafferCurve.secondTaylorPolyE_le_legendreEc`, `HugelschafferCurve.monotone_secondTaylorPolyE_two_mul`, `HugelschafferCurve.secondTaylorPolyE_two_mul_le_legendreEc`, `HugelschafferCurve.antitone_secondTaylorPolyD`, `HugelschafferCurve.ellipticD_le_secondTaylorPolyD`, `HugelschafferCurve.antitone_secondTaylorPolyD_two_mul`, and `HugelschafferCurve.ellipticD_le_secondTaylorPolyD_two_mul`.

3. **Algebraic rewrite of $\Delta_q$ in Theorem 5.1 (Eq. (64), Section 5)**
   - **Compiled source statement**: Theorem 5.1 states $\frac{8}{3} a b q + \Delta_q \le \mathcal{A}(k) \le \pi a b q - \nabla_q$ (Eq. (64)) for $k \in [0, 1]$ with $\Delta_q = a b q \pi (1 - k)$ (Eq. (65)). In the proof, Eq. (66) starts from the valid degree-1 second Taylor polynomial $\mathbb{T}_1^{\mathcal{A}; 0, 1}(k) = a b q \pi + a b q (\frac{8}{3} - \pi) k \le \mathcal{A}(k)$, and Eq. (67) rewrites this lower bound as $\frac{8}{3} a b q + a b q \pi (1 - k)$.
   - **Note**: Expanding $a b q \pi + a b q (\frac{8}{3} - \pi) k$ yields $\frac{8}{3} a b q k + a b q \pi (1 - k) = \frac{8}{3} a b q + a b q (\pi - \frac{8}{3})(1 - k)$, rather than $\frac{8}{3} a b q + a b q \pi (1 - k)$. Without the factor $(\pi - \frac{8}{3})$ in $\Delta_q$ (or the factor $k$ on $\frac{8}{3} a b q$), whenever $a, b, q > 0$ and $0 \le k < \frac{8}{3\pi} \approx 0.8488$, the expression $\frac{8}{3} a b q + a b q \pi (1 - k)$ strictly exceeds the ellipse upper bound $\pi a b q \ge \mathcal{A}(k)$. In particular, for the non-degenerate Case I curve $(a, b, w) = (2, 1, 1)$ ($w < a$, $q = 1$, $k = 1/2$) and Case II curve $(a, b, w) = (1, 1, 2)$ ($a < w$, $q = 1/2$, $k = 1/2$), the stated lower bound exceeds the actual planar Lebesgue area of the egg region.
   - **Lean counterexamples and amended statements** (`Papers/arxiv_2403_04944/AreaEstimates.lean`):
     - Verbatim increment and counterexamples on genuine Hügelschäffer curves: `HugelschafferCurve.eggAreaLowerIncrementRaw`, `HugelschafferCurve.secondTaylorPolyArea_one_one_eq_mul_add_raw`, `HugelschafferCurve.not_raw_lower_bound_of_lt`, `HugelschafferCurve.not_raw_lower_bound_caseI`, and `HugelschafferCurve.not_raw_lower_bound_caseII`.
     - Sharp repaired increment $\Delta_q = a b q (\pi - \frac{8}{3})(1 - k)$ and full four-step inequality chains: `HugelschafferCurve.eggAreaLowerIncrement`, `HugelschafferCurve.eggAreaLowerIncrement_of_lt`, `HugelschafferCurve.eggAreaLowerIncrement_of_gt`, `HugelschafferCurve.secondTaylorPolyArea_one_one_eq_add_lowerIncrement`, `HugelschafferCurve.eggArea_bounds_refined`, `HugelschafferCurve.eggArea_strict_bounds_refined`, and `HugelschafferCurve.volume_real_eggRegion_strict_bounds_refined`.

## Source & Attribution

- **Title**: *The area of Hügelschäffer curves via Taylor series*
- **Author(s)**: Maja Petrovic, Branko Malesevic
- **Copyright**: Copyright © 2024 Maja Petrovic, Branko Malesevic (figures: © First Author; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04944 (`arXiv:2403.04944v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Module Mapping

All declarations live inside `namespace Papers.arxiv_2403_04944` (under sub-namespaces
`DoubleSidedTaylor` and `HugelschafferCurve`) and are stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, including Legendre elliptic integrals (`TauCeti.Real.legendreF`,
`TauCeti.Real.legendreE`, `TauCeti.Real.legendreK`, `TauCeti.Real.legendreEc`), Green's-theorem
signed curve area (`TauCeti.signedArea`), planar Lebesgue measure (`MeasureTheory.volume.real`),
central binomial ratios (`Real.centralBinomHalf`), and double factorials (`Nat.doubleFactorial`,
`Int.doubleFactorial`):

| Paper section (`arXiv:2403.04944v1`) | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Sections 1–2 | `Papers/arxiv_2403_04944/CurveAndArea.lean` | Cubic locus $\mathcal{F} = \mathcal{F}_{\mathrm{egg}} \cup \mathcal{F}_{\mathrm{hyp}}$, unifying parameter $q$ and curve $\mathcal{F}_q$, two-circle parametrization $P_t$ and upper-arc decomposition $\ell_1 \cup \ell_2$, bridges to `TauCeti.signedArea` and `MeasureTheory.volume.real`, closed forms of $I_1, I_2, I_3, J_1, J_2, J_3$, and exact Legendre elliptic-integral formulas for $\mathcal{A}_{q,\mathrm{egg}}$ and $\mathcal{A}_{q,2} - \mathcal{A}_{q,1}$. |
| Section 3 (general theory) | `Papers/arxiv_2403_04944/DoubleSidedTaylor.lean` | One-sided iterated-derivative limits, first and second Taylor approximations at interval endpoints, Wu–Debnath double-sided Taylor bounds (strict and non-strict, at both endpoints), and even power-series monotonicity chains. |
| Sections 3.1, 3.2, and 4 (series & $1/\pi$) | `Papers/arxiv_2403_04944/EllipticSeries.lean` | Maclaurin series, boundary convergence/divergence, continuity, and monotonicity for $\mathbf{K}(x)$, $\mathbf{E}(x)$, $\mathbf{D}(x)$, and $\mathcal{A}(k)$, together with the infinite-series identity for $1 / \pi$. |
| Sections 3.1–3.2 (Tables 1–3) | `Papers/arxiv_2403_04944/EllipticTaylorBounds.lean` | First and second Taylor approximations and monotonicity chains for $\mathbf{K}$, $\mathbf{E}$, and $\mathbf{D}$, explicit degree $0\dots 10$ polynomial formulas (Tables 1–3), and odd-degree sign-reversal counterexamples on $[-\beta, 0)$. |
| Sections 1 and 4 (Table 4) | `Papers/arxiv_2403_04944/AreaTaylorBounds.lean` | Parametric surjectivity identifying $\mathcal{F}_{\mathrm{egg}}$ and $\mathcal{F}_{q,\mathrm{egg}}^{\pm}$ with `eggPoint`, bridges from `eggAreaIntegral`, `MeasureTheory.volume.real`, and `TauCeti.signedArea` to `eggArea`, degenerate ellipse ($k = 0$) and parabola-plus-line ($k = 1$) factorizations, double-sided Taylor chains for $\mathcal{A}(k)$, and explicit degree $0\dots 10$ formulas (Table 4). |
| Section 5 | `Papers/arxiv_2403_04944/AreaEstimates.lean` | Coarse parabolic-to-elliptic bounds, refined degree-1/degree-2 double-sided estimates (recording both counterexamples to the unscaled $\Delta_q$ rewrite and the sharp amended estimate), higher-degree Table 4 refinements, and joint intended-domain witnesses in both Case I ($w < a$) and Case II ($a < w$). |

See `## Formalization Notes` for a concise summary of the three statement discrepancies
encountered in `arXiv:2403.04944v1`, their compiling counterexamples, and their amended statements.
