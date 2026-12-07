# Best Constants in Reverse Riesz-Type Inequalities for Analytic and Co-Analytic Projections (`arXiv:2408.02453`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2408.02453v3` inside `namespace Papers.arxiv_2408_02453`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Petar Melentijević, *"Best constants in reverse Riesz-type inequalities for analytic and co-analytic projections"*, `arXiv:2408.02453v3` (`main.tex`), *Journal of Mathematical Analysis and Applications* (2025), DOI: `10.1016/j.jmaa.2025.129336`.

All main results of the paper (Theorem 1.1, Parts 1–3, and the sharpness of all constants) hold as stated. During formalization we recorded two typographical discrepancies in intermediate formulas of `arXiv:2408.02453v3`, verified each with a compiling counterexample on genuine carriers under the paper's standing assumptions, and formalized the intended mathematical statements.

---

### 1. Evenness of the Angular Profile $v_p(t)$ in Lemma 3.2 (`main.tex`, lines 237–244)

- **Source location**: Section 3, Lemma 3.2, Eq. (2) and the accompanying display for $v_p(t)$ (`main.tex`, lines 237–244).
- **Printed statement vs. intended formula**: Lemma 3.2 defines $\Phi_2(z, w) = |zw|^{p/2} v_p(t + u)$ for $t = \arg z$ and $u = \arg w$, with
  $$v_p(t) = \begin{cases} -\cos\frac{pt}{2}, & 0 \le |t| \le \frac{2\pi}{p}, \\ -\cos\frac{p(2\pi - t)}{2}, & 2\pi - \frac{2\pi}{p} \le |t| \le 2\pi, \\ \max\bigl\{\bigl|\cos\frac{pt}{2}\bigr|, \bigl|\cos\frac{p(2\pi - t)}{2}\bigr|\bigr\}, & \frac{2\pi}{p} \le |t| \le 2\pi - \frac{2\pi}{p}. \end{cases}$$
  In the second and third branches (lines 241–242), $2\pi - t$ is printed without absolute values around $t$. When $t = \arg z + \arg w \in (-2\pi, 0)$ is negative, $2\pi - t \in (2\pi, 4\pi)$ differs from $2\pi - |t| \in (0, 2\pi)$ and breaks both evenness $v_p(-t) = v_p(t)$ and $2\pi$-periodicity (compare D. Kalaj, *Trans. Amer. Math. Soc.* **372** (2019), 4031–4051, where the profile is defined on $[0, 2\pi]$ and extended evenly via $|t|$).
- **Formal counterexample to the literal typography**: `Papers.arxiv_2408_02453.kalajAngularProfileLiteral` and `Papers.arxiv_2408_02453.rieszMinorantLargeLiteral` (`Papers/arxiv_2408_02453/PlurisubharmonicMinorants.lean`) encode the literal expression with $2\pi - t$, and `Papers.arxiv_2408_02453.not_forall_lemma32_literal` disproves the resulting inequality at $p = 9/2 \ge 4$, $s = 9/7 = \frac{p}{p-1}$, and $z = w = \exp(-11\pi i / 12) \in \mathbb{C}$.
- **Formalization**: `Papers.arxiv_2408_02453.kalajAngularProfile` and `Papers.arxiv_2408_02453.rieszMinorantLarge` replace $2\pi - t$ with $2\pi - |t|$. Under this even profile, plurisubharmonicity (`Papers.arxiv_2408_02453.isPlurisubharmonicOn_rieszMinorantLarge`), circle-integral nonnegativity (`Papers.arxiv_2408_02453.integral_rieszMinorantLarge_proj_nonneg`), Lemma 3.2 (`Papers.arxiv_2408_02453.rieszComplexLarge_le_zero`), and Theorem 1.1(2) (`Papers.arxiv_2408_02453.norm_le_two_rpow_mul_cos_mul_rieszProjPairNorm`) all hold unconditionally.

---

### 2. Critical Exponent Threshold in Section 2, Cases 1) and 3) (`main.tex`, lines 191 and 199)

- **Source location**: Section 2, Case 1) (lines 191–195) and Case 3) (lines 199–202) of `main.tex`.
- **Printed statement vs. intended threshold**: For $1 < p \le 2$ and $\Psi(t) = t^{s - 1} - t + \cos\frac{\pi}{p}(1 - t^s)$ on $[0, 1]$, the endpoint derivative at $t = 1$ is
  $$\Psi'(1) = s - 2 - s\cos\frac{\pi}{p} = s\left(1 - \cos\frac{\pi}{p}\right) - 2 = 2s\sin^2\frac{\pi}{2p} - 2.$$
  Thus $\Psi'(1) \ge 0$ holds if and only if $s \ge \frac{1}{\sin^2(\pi / (2p))} \in [1, 2]$. On lines 191 and 199, this threshold is written as $\frac{1}{\cos^2(\pi / (2p))}$ (which corresponds to $1 + \cos\frac{\pi}{p} = 2\cos^2\frac{\pi}{2p}$, i.e. the dual $p > 2$ regime on lines 209–210). Because $\cos^2\frac{\pi}{2p} < \frac{1}{2}$ for $1 < p < 2$, the printed Case 1) range $\frac{1}{\cos^2(\pi / (2p))} \le s < 2$ is empty for $1 < p \le 2$, while for $s \in \bigl[\frac{1}{\sin^2(\pi / (2p))}, 2\bigr) \subset \bigl(1, \frac{1}{\cos^2(\pi / (2p))}\bigr)$ we have $\Psi'(1) \ge 0$ rather than $\Psi'(1) < 0$.
- **Formal counterexample to the literal Case 3) range**: `Papers.arxiv_2408_02453.not_forall_section2_case3_literal` (`Papers/arxiv_2408_02453/TestFunctionProfile.lean`) proves at $p = 3/2 \in (1, 2)$ and $s = 3/2 \in \bigl(1, \frac{1}{\cos^2(\pi / 3)}\bigr) = (1, 4)$ that $\Psi(t) = \frac{1}{2}(\sqrt{t} - 1)(t - \sqrt{t} + 1) < 0$ for all $t \in (0, 1)$, so $\Psi$ has no root in $(0, 1)$.
- **Formalization**: Replacing the $1 < p \le 2$ threshold by $\frac{1}{\sin^2(\pi / (2p))} \le p$ (`Papers.arxiv_2408_02453.inv_sin_sq_le_self`) yields both the boundary-minimum bound for all $s \ge \frac{1}{\sin^2(\pi / (2p))}$ (`Papers.arxiv_2408_02453.rieszRadialProfile_one_le_small`, `Papers.arxiv_2408_02453.two_rpow_mul_sin_le_bestReverseRieszConst_of_inv_sin_sq_le`) and the unique interior root $\tilde{t} \in (0, 1)$ for $1 < s < \frac{1}{\sin^2(\pi / (2p))}$ (`Papers.arxiv_2408_02453.existsUnique_rieszRadialAux_eq_zero_small`, `Papers.arxiv_2408_02453.existsUnique_root_and_le_bestReverseRieszConst_small`), while the dual $p > 2$ regime uses $\frac{1}{\cos^2(\pi / (2p))} \le \frac{p}{p - 1}$ (`Papers.arxiv_2408_02453.existsUnique_root_and_le_bestReverseRieszConst_large`).

## Source & Attribution

- **Title**: *Best constants in reverse Riesz-type inequalities for analytic and co-analytic projections*
- **Author(s)**: Petar Melentijević
- **Copyright**: Copyright © 2025 Petar Melentijević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02453 (`arXiv:2408.02453`, formalized version `arXiv:2408.02453v3`); DOI: https://doi.org/10.1016/j.jmaa.2025.129336; *Journal of Mathematical Analysis and Applications* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, intermediate lemma, test-function lower bound, plurisubharmonic minorant argument, and main theorem of `arXiv:2408.02453v3` is formalized on Mathlib's periodic circle `AddCircle T` (`[Fact (0 < T)]`, normalized Haar probability measure `haarAddCircle`) and complex Lebesgue spaces `Lp ℂ (ENNReal.ofReal p) haarAddCircle`:

- **Main results (`Theorem 1.1` and exact optimal constants `B_{p,s}`)**:
  1. For $1 < p \le 2$ and $s \ge p$:
     $$\|f\|_{L^p} \le 2^{1 - 1/s} \sin\frac{\pi}{2p} \left\|\bigl(|P_+ f|^s + |P_- f|^s\bigr)^{1/s}\right\|_{L^p}, \qquad B_{p,s} = 2^{1 - 1/s} \sin\frac{\pi}{2p}$$
     (`norm_le_two_rpow_mul_sin_mul_rieszProjPairNorm`, `bestReverseRieszConst_eq_two_rpow_mul_sin`).
  2. For $p \ge 4$ and $s \ge \frac{p}{p - 1}$:
     $$\|f\|_{L^p} \le 2^{1 - 1/s} \cos\frac{\pi}{2p} \left\|\bigl(|P_+ f|^s + |P_- f|^s\bigr)^{1/s}\right\|_{L^p}, \qquad B_{p,s} = 2^{1 - 1/s} \cos\frac{\pi}{2p}$$
     (`norm_le_two_rpow_mul_cos_mul_rieszProjPairNorm`, `bestReverseRieszConst_eq_two_rpow_mul_cos`).
  3. For $0 < s \le 1$ and $1 < p < \infty$:
     $$\|f\|_{L^p} \le \left\|\bigl(|P_+ f|^s + |P_- f|^s\bigr)^{1/s}\right\|_{L^p}, \qquad B_{p,s} = 1$$
     (`norm_le_rieszProjPairNorm_of_mem_Ioc`, `bestReverseRieszConst_eq_one`).
- **Source discrepancies**: Two typographical discrepancies in intermediate formulas of `arXiv:2408.02453v3` ($2\pi - t$ vs. $2\pi - |t|$ in Lemma 3.2, and $\cos^{-2}\frac{\pi}{2p}$ vs. $\sin^{-2}\frac{\pi}{2p}$ in Section 2 Cases 1 and 3) are documented in `## Formalization Notes` together with compiling counterexamples (`not_forall_lemma32_literal`, `not_forall_section2_case3_literal`) and adjusted formulations.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_02453/Defs.lean` | Sections 1 & 2 (case 4) | Boundary Hardy subspace `circleHardySubspace`, Riesz projection `circleRieszProj`, co-analytic projection `circleCoanalyticProj`, pair norm `rieszProjPairNorm`, sharp constant `bestReverseRieszConst`, and Theorem 1.1(3) |
| `Papers/arxiv_2408_02453/HardyTestFamily.lean` | Section 2 (lines 124–152) | Cayley-power Hardy family `hardyCayleyTest` and `rieszTestFamily` on `AddCircle T`, exact `P_+`/`P_-` action, `L^p` norm divergence as $\gamma \to (\frac{\pi}{2p})^-$, and ratio limit |
| `Papers/arxiv_2408_02453/TestFunctionProfile.lean` | Section 2 (lines 153–210) | Two-variable ratio `rieszTestRatio`, radial profile `rieszRadialProfile` and `rieszRadialAux`, all four $(p, s)$ regimes, dual $p > 2$ analysis, mid-angle bounds, and literal Case 3 counterexample |
| `Papers/arxiv_2408_02453/LowerBounds.lean` | Section 2 (lines 147–212) | Lower estimates on `bestReverseRieszConst` across all $(p, s)$ regimes |
| `Papers/arxiv_2408_02453/PoissonSubmean.lean` | Section 3 | Unit-disc Poisson extension continuity and local-to-global circle-average submean principle |
| `Papers/arxiv_2408_02453/PlurisubharmonicMinorants.lean` | Section 3 (lines 220–284) | Minorants `rieszMinorantSmall` ($\Phi_1$), `kalajAngularProfile` ($v_p$), and `rieszMinorantLarge` ($\Phi_2$), plurisubharmonicity on $\mathbb{C} \times \mathbb{C}$, analytic circle-average nonnegativity, and literal Lemma 3.2 counterexample |
| `Papers/arxiv_2408_02453/ProjectionMinorantIntegral.lean` | Section 3 (lines 259–278) | Haar-integral integrability and nonnegativity of $\Phi_1(P_+ f, \overline{P_- f})$ and $\Phi_2(P_+ f, \overline{P_- f})$ |
| `Papers/arxiv_2408_02453/PolarStationary.lean` | Section 4 (lines 285–406) | Polar functionals `rieszPolarSmall` and `rieszPolarLarge`, angular monotonicity reductions, interior stationary-point bounds, and $r = 1$ boundary estimates |
| `Papers/arxiv_2408_02453/ComplexInequalities.lean` | Sections 3 & 4 | Global polar nonpositivity and Lemma 3.1 (`rieszComplexSmall_le_zero`) & Lemma 3.2 (`rieszComplexLarge_le_zero`) |
| `Papers/arxiv_2408_02453/BoundarySmallP.lean` | Section 5 (lines 409–525) | Small-exponent boundary inequalities ($1 < p \le 2$, $t = \pi$) |
| `Papers/arxiv_2408_02453/HyperbolicTransition.lean` | Section 6, Lemma 6.1 | Hyperbolic-trigonometric transition bound at $y_0 = \frac{\pi}{4\sqrt{p}}$ ($p \ge 4$) |
| `Papers/arxiv_2408_02453/BoundaryLargeP.lean` | Section 6 (lines 527–714) | Large-exponent boundary inequalities ($p \ge 4$, $t = 0$) |
| `Papers/arxiv_2408_02453/ReverseRiesz.lean` | Sections 1 & 3 | Theorem 1.1(1)–(2), exact evaluations of `bestReverseRieszConst`, and non-vacuity checks on `AddCircle (2 * π)` |
| `Papers/arxiv_2408_02453.lean` | Umbrella | Public export of all modules for `arXiv:2408.02453` |
