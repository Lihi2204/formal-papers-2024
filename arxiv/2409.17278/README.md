# Kermack--McKendrick Epidemic Model with Double Threshold Phenomenon (`arXiv:2409.17278v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers below refer to the compiled preprint source `main.tex`
of Joan Ponce and Horst R. Thieme, *"A Kermack--McKendrick type epidemic model with double
threshold phenomenon (and a possible application to Covid-19)"* (`arXiv:2409.17278v1`).

1. **Second-order behavior of the abstract final-size curve at $0$ (`re:behav-zero`, `main.tex`, lines 1753–1776)**
   - *Source statement*: Under $F'(0) < 1$ and $C^2$ regularity of $F$ near $0$, line 1760 states
     $$\frac{z(x) - x}{x^2} \to \frac{1}{2} (1 - F(0))^{-3} F''(0), \qquad x \to 0,$$
     and line 1770 writes $z''(x) = (1 - F(x))^{-3} F''(z(x))$.
   - *Formalization note*: Differentiating $z'(x) = (1 - F'(z(x)))^{-1}$ yields
     $z''(0) = (1 - F'(0))^{-3} F''(0)$ (involving $F'(0)$ rather than $F(0)$), and expanding around
     $z(0) = 0$ gives
     $$z(x) = (1 - F'(0))^{-1} x + \frac{1}{2} (1 - F'(0))^{-3} F''(0) x^2 + o(x^2).$$
     When $F'(0) \ne 0$, the linear term $((1 - F'(0))^{-1} - 1) x$ is nonzero, so
     $(z(x) - x) / x^2$ diverges as $x \to 0^+$ rather than converging to a finite limit.
   - *Counterexample and repair*: `Papers.arxiv_2409_17278.behav_zero_printed_false` in
     `AbstractConvexJumps.lean` verifies divergence on the smooth resistance-free
     Kermack--McKendrick kernel `fixedKernel (1 / 2) 0` ($F(y) = \frac{1}{2}(1 - e^{-y})$,
     $F'(0) = 1 / 2 < 1$). `Papers.arxiv_2409_17278.behav_zero_repaired` (and
     `behav_zero_repaired_of_contDiffOn_two`) proves the general second-order limit for
     $(z(x) - (1 - F'_+(0))^{-1} x) / x^2$, and `Papers.arxiv_2409_17278.behav_zero_of_deriv_zero`
     specializes to $F'_+(0) = 0$ (which holds for the distributed-resistance kernel in Section 6,
     where $F(0) = F'(0) = 0$ and Theorem `re:behav-zero-dis` holds as stated).

2. **Subthreshold convexity of $E$ and concavity of $z$ across $m > 0$ (`exp:fixed`, `main.tex`, lines 1521–1525)**
   - *Source statement*: For fixed resistance $m > 0$ and $\mathcal{R}_0 \le 1$, lines 1521–1525
     state that $E(y) = y - \mathcal{R}_0 (1 - e^{-[y - m]_+})$ is convex on $\mathbb{R}_+$ and its
     inverse function $z$ is concave.
   - *Formalization note*: When $m > 0$ and $0 < \mathcal{R}_0 \le 1$, the derivative $E'$ jumps
     downward at the corner $y = m$ from $E'(m^-) = 1$ on $[0, m)$ to $E'(m^+) = 1 - \mathcal{R}_0 < 1$
     on $(m, \infty)$, so global convexity of $E$ and global concavity of $z$ across $m$ do not hold
     on $[0, \infty)$; rather, $E(y) = y$ and $z(x) = x$ on $[0, m]$, $E$ is strictly convex on
     $[m, \infty)$, and $z$ is strictly concave on $[m, \infty)$ (matching Theorem
     `re:threshold-two-elab`).
   - *Counterexample and repair*: `Papers.arxiv_2409_17278.exp_fixed_not_convex_global` in
     `FixedResistance.lean` refutes global convexity of $E$ and global concavity of $z$ on
     $[0, \infty)$ for $m = 1$, $\mathcal{R}_0 = 1 / 2$, and
     `Papers.arxiv_2409_17278.exp_fixed_subthreshold` proves the sharp subthreshold properties on
     $[0, \infty)$ and $[m, \infty)$.

3. **Inequality direction in the secant remark after `re:sol-jumps01` (`main.tex`, lines 1629–1636)**
   - *Source statement*: For $F(y) = \mathcal{R}_\diamond \tilde F(y)$ as in Remark `re:F-R0`, line
     1630 assumes $0 \le z_1 < z_2 < \infty$ with $\tilde F(z_1) > \tilde F(z_2)$ to obtain
     $E(z_1) > E(z_2)$ when $\mathcal{R}_\diamond > (z_2 - z_1) / (\tilde F(z_2) - \tilde F(z_1))$.
   - *Formalization note*: Under Remark `re:F-R0`, $\tilde F$ is monotone increasing on
     $[0, \infty)$, so $\tilde F(z_1) > \tilde F(z_2)$ cannot hold for $z_1 < z_2$ (and a negative
     denominator reverses the secant inequality, giving $E(z_1) < E(z_2)$). The intended hypothesis
     is $\tilde F(z_1) < \tilde F(z_2)$.
   - *Counterexample and repair*: `Papers.arxiv_2409_17278.remark_sol_jumps01_printed_false` and
     `Papers.arxiv_2409_17278.remark_sol_jumps01_repaired` in `AbstractJumps.lean`.

4. **Omitted $\mathcal{R}_0$ factor in the boundary remark after `re:threshold-two-elab` (`main.tex`, lines 913–915)**
   - *Source statement*: Line 914 writes that if $\mathcal{R}_0 > 1$ and $0 < x = f(x)$, then
     $z = f([z - m]_+) + m$ has solutions $z = m$ and $z = m + x$.
   - *Formalization note*: Because $f(x) = 1 - e^{-x} < x$ for all $x > 0$, no positive $x$
     satisfies $x = f(x)$; the intended equations include the factor $\mathcal{R}_0$, namely
     $0 < x = \mathcal{R}_0 f(x)$ and $z = \mathcal{R}_0 f([z - m]_+) + m$.
   - *Counterexample and repair*: `Papers.arxiv_2409_17278.remark_fixed_at_m_printed_false` and
     `Papers.arxiv_2409_17278.remark_fixed_at_m_repaired` in `FixedResistance.lean`.

5. **Boundary $C^2$ regularity at $x = 0$ in the subthreshold Gamma example for $-1 < \alpha < 0$ (`subsec:subth`, `main.tex`, lines 2222 & 2299)**
   - *Source statement*: Under the Section 7 parameter condition $\alpha > -1$ and subthreshold
     hypothesis $\mathcal{T} < 1$, line 2299 states that the final-size curve $z$ is twice
     continuously differentiable on $\mathbb{R}_+$.
   - *Formalization note*: On the open half-line $(0, \infty)$, $F$, $E$, and $z$ are $C^\infty$
     (hence $C^2$) for all $\alpha > -1$, and on the closed half-line $[0, \infty)$, $z$ is $C^1$
     for all $\alpha > -1$ and $C^2$ for all $\alpha \ge 0$. When $-1 < \alpha < 0$, however,
     $F'(y) \propto y^{\alpha + 1} e^{-y}$ has infinite right slope at $y = 0$, so the right-hand
     derivative of $z'$ at the boundary point $x = 0$ diverges to $+\infty$. (Similarly, on lines
     2235–2236 the interval $[0, \alpha]$ on which $\sigma$ increases is nondegenerate for
     $\alpha > 0$, while for $-1 < \alpha \le 0$ the density $\sigma$ is strictly decreasing on
     $(0, \infty)$.)
   - *Counterexample and repair*: `Papers.arxiv_2409_17278.gamma_subthreshold_not_c2_at_zero` in
     `GammaExample.lean` verifies boundary non-differentiability of $z'$ at $0$ for
     $\alpha = -1 / 2$, $\mathcal{R}_\diamond = 1 / 2$, and
     `Papers.arxiv_2409_17278.gamma_subthreshold` proves $C^1([0, \infty)) \cap C^\infty((0, \infty))$
     regularity for all $\alpha > -1$ together with $C^2([0, \infty))$ regularity for all
     $\alpha \ge 0$.

## Source & Attribution

- **Title**: *A Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible application to Covid-19)*
- **Author(s)**: Joan Ponce, Horst R. Thieme
- **Copyright**: Copyright © 2024 Joan Ponce, Horst R. Thieme (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17278 (`arXiv:2409.17278v1`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, model derivations, lemmas, propositions,
corollaries, and theorems of `arXiv:2409.17278v1` in Lean 4 inside
`namespace Papers.arxiv_2409_17278`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero unproved conjecture
hypotheses. Figures 1 and 2 in Section 7.3 are illustrative plots of the final-size curves whose
underlying analytical formulas, inversion characterizations, and numerical threshold enclosure
$2 e^3 / 9 \in (4.46, 4.47)$ are formalized in `FixedResistance.lean` and `GammaExample.lean`.
Minor statement discrepancies in the preprint, together with counterexamples and adjusted formulations, are
documented in `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_17278/Defs.lean` | Secs. 1–7 | Core nonlinearities (`posPart`, `skellam`, `skellamRoot`), final-size recursion and curve (`finalSizeIter`, `finalSizeCurve`, `kernelLimit`, `excessMap`, `jumpThreshold`), infectivity-age and Volterra operators, and Gamma-resistance definitions |
| `Papers/arxiv_2409_17278/InfectivityAge.lean` | Secs. 1.2, 2.1–2.4, 3.1 | Infectivity-age density integrals, Tonelli change-of-variables for $J_0(t)$ and $J_0^\infty$, susceptible ODE $S'(t) = -S(t) I(t)$, and threshold-delay sets $L(t, m)$, $\tau_\diamond(t, m)$, $\tau^\diamond(t, m)$ |
| `Papers/arxiv_2409_17278/VolterraModel.lean` | Secs. 2.5, 3.2 | General monotone Picard and Bielecki-weighted contraction Volterra engine, fixed-resistance Volterra well-posedness, sub-resistance invariance $J = J_0$, and convergence $J(t) \to J^\infty$ to the minimal final-size solution |
| `Papers/arxiv_2409_17278/DistributedVolterra.lean` | Sec. 4 | Distributed-resistance susceptible dynamics, density normalization, Volterra well-posedness, zero-support invariance, asymptotic final-size convergence, and Skellam-root lower bound |
| `Papers/arxiv_2409_17278/AbstractFinalSize.lean` | Secs. 5.0, 5.1, 5.4 | Abstract final-size curve $z(x) = F(z(x)) + x$: minimality, left-continuity, asymptotics, excess-map $E(y) = y - F(y)$ jump equivalences, convexity/concavity inheritance, and finite-measure kernels |
| `Papers/arxiv_2409_17278/AbstractJumps.lean` | Sec. 5.3 | Smooth inverse-function regime $F' < 1$ with $z'(x) = (1 - F'(z(x)))^{-1}$, secant and derivative jump criteria, threshold $\mathcal{T} = \sup F'$, and flat-plateau jumps |
| `Papers/arxiv_2409_17278/AbstractConvexJumps.lean` | Secs. 5.3, 5.4 | Second-order behavior of $z(x)$ at $0$ and convexity-induced derivative blow-up $z'(x) \to \infty$ as $x \to x_1^-$ with post-jump lower bounds |
| `Papers/arxiv_2409_17278/FixedResistance.lean` | Secs. 1.3, 3, 5.2 | Reproduction number $\mathcal{R}_0$, susceptible threshold $S^\sharp$, fixed-resistance double-threshold theorems, excess-map convexity/jump structure, and concrete epidemiological witness |
| `Papers/arxiv_2409_17278/DistributedFinalSize.lean` | Sec. 6 | Leibniz formulas for $F'$ and $F''$, asymptotics, convexity/concavity inheritance, $C^2$ subthreshold curve, unique critical point and jump under increasing $\sigma$, and threshold $\mathcal{T} < \mathcal{R}_\diamond$ |
| `Papers/arxiv_2409_17278/GammaExample.lean` | Sec. 7 | Gamma resistance density $\sigma(m) = \beta m^\alpha e^{-m}$ ($\alpha > -1$), mean $\alpha + 1$, subthreshold and superthreshold final-size curve analysis, $\alpha = 2$ closed form, and $2 e^3 / 9 \in (4.46, 4.47)$ |
