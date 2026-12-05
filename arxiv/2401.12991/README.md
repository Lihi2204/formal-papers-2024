# Formalization of *Catenary and Mercator projection* (`arXiv:2401.12991v1`)

## Formalization Notes

All compiled mathematical statements in `article.tex` (`arXiv:2401.12991v1`) are formalized without modification on their natural radian domains:

- **Radian latitude domain (`article.tex`, Sections 2 and 2.1)**: Equations `(1)`–`(3)` hold on the open southern-to-northern latitude interval $\varphi \in (-\pi/2, \pi/2)$; Equations `(4)`–`(5)` hold on the northern hemisphere interval $\varphi \in [0, \pi/2)$ explicitly assumed in the text (`0 \leq \varphi < \pi/2`); and Subsection `2.1` Equations `(7)`–`(8)` (where prose refers to "$\alpha$ degrees of north and south latitudes" while evaluating $\tan \alpha$ directly) are stated for radian latitude bounds $\alpha \in (0, \pi/2)$ and positive physical map height $H > 0$.
- **Oriented vs. Euclidean segment lengths (`article.tex`, Equations `(2)`–`(3)`)**: The signed identities $\tan \varphi = \sinh \psi$ and $(\cos \varphi)^{-1} = \cosh \psi$ hold for all $\varphi \in (-\pi/2, \pi/2)$, while the Euclidean distances $|AB| = |\tan \varphi| = |\sinh \psi| = |MP|$ and $|OB| = (\cos \varphi)^{-1} = \cosh \psi = |OP|$ hold on $(-\pi/2, \pi/2)$ (reducing to $|AB| = \tan \varphi$ on $[0, \pi/2)$).

## Source & Attribution

- **Title**: *Catenary and Mercator projection*
- **Author(s)**: Mikhail A. Akhukov, Vasiliy A. Es'kin, Mikhail E. Smorkalov
- **Copyright**: Copyright © 2024 Mikhail A. Akhukov, Vasiliy A. Es'kin, Mikhail E. Smorkalov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12991 (`arXiv:2401.12991v1`); arXiv `math.NA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, trigonometric-hyperbolic identities, geometric constructions, catenary arc-length calculation, isometric bending equivalence, loxodrome straightening property, and physical bending parameters of Mikhail A. Akhukov, Vasiliy A. Es'kin, and Mikhail E. Smorkalov, *Catenary and Mercator projection* (`arXiv:2401.12991v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Module Layout

- `PaperLib.Analysis.SpecialFunctions.Gudermannian`: reusable library theory of the Gudermannian function $\mathrm{gd}(\psi) = \arctan(\sinh \psi)$ and inverse Gudermannian $\mathrm{gd}^{-1}(\varphi) = \mathrm{arsinh}(\tan \varphi)$, including parity, mutual inverse laws, circular-hyperbolic compositions, half-angle / exponential / logarithmic / $\mathrm{artanh}$ / $\mathrm{arcosh}$ identities, order isomorphism and homeomorphism $\mathbb{R} \simeq (-\pi/2, \pi/2)$, derivatives, and definite-integral formulas.
- `Papers.arxiv_2401_12991.Projections`: central cylindrical projection $(\lambda, \varphi) \mapsto (R\lambda, R\tan\varphi)$ and Mercator projection $(\lambda, \varphi) \mapsto (R\lambda, R\,\mathrm{gd}^{-1}(\varphi))$ in `EuclideanSpace ℝ (Fin 2)`, the equal-scale differential equation $\mathrm{d}\psi/\mathrm{d}\varphi = (\cos\varphi)^{-1}$, secant-integral and logarithmic half-angle formulas (`\eqref{eq:psi_ln}`), conformality, straight-line images of loxodromes, trigonometric-hyperbolic identities (`\eqref{eq:tan_sinh}`–`\eqref{eq:psi_ln_arcosh}`), and planar Euclidean unit-circle / unit-hyperbola constructions (Figures 1 and 2).
- `Papers.arxiv_2401_12991.CatenaryBending`: catenary profile $t \mapsto (R\cosh(t/R), t)$, step-by-step arc-length derivation $L_{\mathrm{catenary}}(\psi) = \sinh\psi$ (`\eqref{eq:L_catenary_psi}`), equality with the central cylindrical vertical height $L = \tan\varphi$ (Figure 3), isometric bending (unit meridional speed) of a central cylindrical sheet into a catenary surface in `EuclideanSpace ℝ (Fin 3)` whose orthogonal projection onto the edge plane equals the Mercator projection and straightens loxodromes, and the exact Subsection 2.1 bending parameters $R = \frac{H}{2\tan\alpha}$ (`\eqref{eq:R}`) and $D = \frac{H}{\tan\alpha}\,\mathrm{arsinh}(\tan\alpha)$ (`\eqref{eq:D}`).
- `Papers.arxiv_2401_12991`: root umbrella module exporting `Projections` and `CatenaryBending`.

### Conventions

- All latitude parameters $\varphi$ and bounding latitudes $\alpha$ are formalized in radian measure ($\varphi \in (-\pi/2, \pi/2)$, $\varphi \in [0, \pi/2)$, and $\alpha \in (0, \pi/2)$), matching the trigonometric expressions in `article.tex` (`arXiv:2401.12991v1`).
