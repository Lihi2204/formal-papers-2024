# Bertrand Types of Regular Curves and Bertrand Framed Curves in the Euclidean 3-Space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nozomi Nakatsuyama and Masatomo Takahashi, *Bertrand types of regular curves
and Bertrand framed curves in the Euclidean 3-space* (`arXiv:2403.19138v2`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bertrand types of regular curves and Bertrand framed curves in the Euclidean 3-space*
- **Author(s)**: Nozomi Nakatsuyama, Masatomo Takahashi
- **Copyright**: Copyright © 2024 Nozomi Nakatsuyama, Masatomo Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19138 (`arXiv:2403.19138v2`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2403.19138v2`). No endorsement by or affiliation with the original authors is implied.

## Mathematical Scope

Every compiled definition, proposition, theorem, mathematical remark, and concrete example in
`arXiv:2403.19138v2` is formalized inside `namespace Papers.arxiv_2403_19138` under standard Lean
axioms, using canonical Euclidean 3-space (`EuclideanSpace ℝ (Fin 3)`), interval Frenet–Serret
apparatus (`InnerProductGeometry.IsNonDegenerateCurveOn`, `curveTangentWithin`,
`principalNormalWithin`, `curveBinormalWithin`, `frenetCurvatureWithin`, `frenetTorsionWithin`),
framed curves (`InnerProductGeometry.IsFramedCurveOn`, `IsFramedCongruentOn`, `framedEll`,
`framedM`, `framedN`, `framedAlpha`), and spherical Legendre curves
(`InnerProductGeometry.IsSphericalLegendreOn`):

1. **Preliminaries on Regular Bertrand and Mannheim Curves (Section 2.2)**:
   - Existence characterization of Bertrand mates for unit-speed non-degenerate curves without
     assuming nonvanishing torsion, covering both the case
     $\exists s_0 \in I,\, \tau(s_0) \neq 0$ ($A\kappa + B\tau = 1$ with
     $\tau(B\kappa - A\tau) \neq 0$) and the planar case $\tau \equiv 0$, together with curvature
     and torsion formulas for Bertrand mates.
   - Existence characterization of Mannheim mates for unit-speed non-degenerate curves without
     assuming nonvanishing torsion a priori (`\label{regular-Mannheim-equivalent}`,
     $A(\kappa^2 + \tau^2) = \kappa$ and $\tau(\kappa\tau' - \kappa'\tau) \neq 0$), together with
     curvature and torsion formulas for Mannheim mates.
2. **Preliminaries on Framed Curves and Framed Bertrand / Mannheim Curves (Sections 2.3–2.4)**:
   - Framed curves, framed base curves, congruence via $\mathrm{SO}(3) \ltimes \mathbb{R}^3$,
     curvature realization and congruence uniqueness, Bishop-type adapted frames, and
     normal-frame swap.
   - Curvature characterizations of Bertrand and Mannheim framed curves, mate curvature
     formulas (`\label{framed-Bertrand_curvature}`; see `## Formalization Notes` Item 1), and
     equivalence of Bertrand and Mannheim framed curves.
3. **Bertrand Types of Non-Degenerate Space Curves (Section 3)**:
   - Complete classification of $(\boldsymbol{v}, \overline{\boldsymbol{w}})$-Bertrand type curves
     for $\boldsymbol{v}, \boldsymbol{w} \in \{\boldsymbol{t}, \boldsymbol{n}, \boldsymbol{b}\}$:
     non-existence for $(\boldsymbol{t}, \overline{\boldsymbol{t}})$,
     $(\boldsymbol{t}, \overline{\boldsymbol{b}})$, and
     $(\boldsymbol{b}, \overline{\boldsymbol{t}})$; planar involutes for
     $(\boldsymbol{t}, \overline{\boldsymbol{n}})$; planar evolutes
     for $(\boldsymbol{n}, \overline{\boldsymbol{t}})$; torsion ODE
     $A\tau' = \kappa(A^2\tau^2 + 1)$ with $\tau \neq 0$ for
     $(\boldsymbol{b}, \overline{\boldsymbol{n}})$; and planar
     parallel translations $\tau \equiv 0$ for $(\boldsymbol{b}, \overline{\boldsymbol{b}})$, along with mate curvature and torsion formulas in every case.
4. **Bertrand Framed Curves and Examples (Section 4)**:
   - Complete classification, structural remarks (constant-direction lines, framed involutes,
     circular evolutes, normal-frame swaps, and adapted frames), and mate curvature formulas for all
     remaining $(\boldsymbol{v}, \overline{\boldsymbol{w}})$-Bertrand framed types with
     $\boldsymbol{v}, \boldsymbol{w} \in \{\nu_1, \nu_2, \mu\}$:
     $(\mu, \overline{\mu})$,
     $(\mu, \overline{\nu}_1)$ and $(\mu, \overline{\nu}_2)$ (`\label{mu-nu1}`,
     `\label{mu-nu1_curvature}` — see `## Formalization Notes` Item 2 — and `\label{mu-nu2}`),
     $(\nu_1, \overline{\mu})$,
     $(\nu_2, \overline{\nu}_1)$ and $(\nu_2, \overline{\nu}_2)$, and $(\nu_2, \overline{\mu})$.
   - Concrete trigonometric framed curve family on $[0, 2\pi)$ realizing all eight non-$(\mu,
     \overline{\mu})$ Bertrand framed types (`main.tex` lines 1707–1740), and canonical framed
     embeddings $(\gamma, \gamma, \nu)$ and $(\gamma, \nu, \gamma)$ of spherical Legendre curves
     (`main.tex` lines 1765–1798).

## Formalization Notes

1. **Frame assignment in Proposition 2.14 (`\label{framed-Bertrand_curvature}`, `main.tex:783–791`, `arXiv:2403.19138v2`)**:
   - The printed statement assumes that $(\gamma, \nu_1, \nu_2)$ and $(\overline{\gamma}, \overline{\nu}_1, \overline{\nu}_2) : I \to \mathbb{R}^3 \times \Delta$ are Bertrand mates with $\overline{\gamma}(t) = \gamma(t) + \lambda\nu_1(t)$, $\overline{\nu}_1(t) = \sin\theta(t)\nu_2(t) + \cos\theta(t)\mu(t)$, and $\overline{\nu}_2(t) = \nu_1(t)$, and states $\overline{\ell}(t) = \ell(t)\cos\theta(t) - m(t)\sin\theta(t)$, $\overline{m}(t) = \ell(t)\sin\theta(t) + m(t)\cos\theta(t)$, $\overline{n}(t) = n(t) - \dot{\theta}(t)$, and $\overline{\alpha}(t) = \lambda\ell(t)\sin\theta(t) + (\alpha(t) + \lambda m(t))\cos\theta(t)$.
   - By Definition 2.12 (`\label{Bertrand.framed}`, `main.tex:768–772`), Bertrand mates satisfy $\nu_1(t) = \overline{\nu}_1(t)$, whereas the hypothesis writes the Mannheim mate frame $\overline{\nu}_2(t) = \nu_1(t)$. Combining this with $\overline{\nu}_2(t) = \nu_1(t)$ forces $\overline{\nu}_1(t) = \overline{\nu}_2(t)$ and contradicts $(\overline{\nu}_1(t), \overline{\nu}_2(t)) \in \Delta$ (`\langle\overline{\nu}_1(t), \overline{\nu}_2(t)\rangle = 0`) on any nonempty domain (`Papers.arxiv_2403_19138.not_areFramedBertrandMatesOn_of_nu2bar_eq_nu1`, proved under standard Lean axioms). Conversely, under the Mannheim mate condition $\overline{\nu}_2(t) = \nu_1(t)$ with the printed frame, the unit circle $\gamma(t) = (\cos t, \sin t, 0)$ with $\nu_1(t) = (-\cos t, -\sin t, 0)$, $\nu_2(t) = (0, 0, 1)$, $\lambda = 1$, and $\theta \equiv \pi/2$ yields $\overline{\ell}(0) = 0 \neq 1 = \ell(0)\cos(\pi/2) - m(0)\sin(\pi/2)$ (`Papers.arxiv_2403_19138.exists_mannheim_frame_refuting_printed_bertrand_curvature`, proved under standard Lean axioms).
   - **Formalized repair**: For Bertrand mates with $\overline{\gamma}(t) = \gamma(t) + \lambda\nu_1(t)$, $\overline{\nu}_1(t) = \nu_1(t)$, and $\overline{\nu}_2(t) = \cos\theta(t)\nu_2(t) - \sin\theta(t)\mu(t)$ (so $\overline{\mu}(t) = \sin\theta(t)\nu_2(t) + \cos\theta(t)\mu(t)$, matching Theorem 2.13, `main.tex:776–781`), all four displayed curvature formulas hold (`Papers.arxiv_2403_19138.framedBertrandMate_curvatures`), verified non-vacuously on a circular helix in `Papers.arxiv_2403_19138.exists_framedBertrandMatesOn_helix`.

2. **Sign of $\overline{\alpha}(t)$ in Proposition 4.7 (`\label{mu-nu1_curvature}`, `main.tex:1448–1457`, `arXiv:2403.19138v2`)**:
   - For $(\mu, \overline{\nu}_1)$-mates written as $\overline{\gamma}(t) = \gamma(t) - A(t)\mu(t)$ with $A'(t) = \alpha(t)$, $\overline{\nu}_2(t) = \cos\theta(t)\nu_1(t) - \sin\theta(t)\nu_2(t)$, and $\overline{\mu}(t) = \sin\theta(t)\nu_1(t) + \cos\theta(t)\nu_2(t)$, `main.tex:1455` prints $\overline{\alpha}(t) = -A(t)(m(t)\sin\theta(t) + n(t)\cos\theta(t))$.
   - In the proof (`main.tex:1468`), the authors obtain $\overline{\alpha}(t) = -\lambda(t)(m(t)\sin\theta(t) + n(t)\cos\theta(t))$ for $\overline{\gamma}(t) = \gamma(t) + \lambda(t)\mu(t)$; substituting $\lambda(t) = -A(t)$ cancels the leading minus sign to give $+A(t)(m(t)\sin\theta(t) + n(t)\cos\theta(t))$. On the spherical unit circle $\gamma(t) = (\cos t, 0, \sin t)$, $\nu_1 = \gamma$, $\nu_2 = (0, 1, 0)$ (where $m \equiv 1$, $n \equiv 0$, $\alpha \equiv 1$) with $A(t) = t$ and $\theta \equiv \pi/2$, one has $\overline{\alpha}(1) = 1 \neq -1$ (`Papers.arxiv_2403_19138.exists_mu_nu1_mates_refuting_printed_alpha_sign`, proved under standard Lean axioms).
   - **Formalized repair**: The corrected identity $\overline{\alpha}(t) = A(t)(m(t)\sin\theta(t) + n(t)\cos\theta(t))$ is proved in `Papers.arxiv_2403_19138.framedBertrandTypeMate_mu_nu1_curvatures`.

## Module Map

| Source section | Lean module | Contents |
| :--- | :--- | :--- |
| Sections 2.2–4 definitions | `Papers/arxiv_2403_19138/Defs.lean` | Bertrand/Mannheim mates & curves, framed base curves, regular & framed $(\boldsymbol{v}, \overline{\boldsymbol{w}})$-mates & curves |
| Section 2.2 (Bertrand) | `Papers/arxiv_2403_19138/RegularBertrand.lean` | Theorem `\label{regular-Bertrand-equivalent}`, Bertrand mate curvature/torsion, helix & circle witnesses |
| Section 2.2 (Mannheim) | `Papers/arxiv_2403_19138/RegularMannheim.lean` | Theorem `\label{regular-Mannheim-equivalent}`, Mannheim mate curvature/torsion, positive & negative witnesses |
| Section 2.3–2.4 | `Papers/arxiv_2403_19138/FramedBertrand.lean` | Existence/uniqueness recalls, adapted frames, frame swap, Theorems `\label{framed-Bertrand-equivalent}`, repaired Proposition `\label{framed-Bertrand_curvature}` + counterexamples & helix witness |
| Section 3 ($\boldsymbol{t}, \boldsymbol{n}$ types) | `Papers/arxiv_2403_19138/RegularBertrandTypes.lean` | Non-existence of $(\boldsymbol{t}, \overline{\boldsymbol{t}})$, $(\boldsymbol{t}, \overline{\boldsymbol{b}})$, $(\boldsymbol{b}, \overline{\boldsymbol{t}})$; $(\boldsymbol{t}, \overline{\boldsymbol{n}})$ involutes & $(\boldsymbol{n}, \overline{\boldsymbol{t}})$ evolutes; $(\boldsymbol{n}, \overline{\boldsymbol{n}})$ & $(\boldsymbol{n}, \overline{\boldsymbol{b}})$ bridges |
| Section 3 ($\boldsymbol{b}$ types) | `Papers/arxiv_2403_19138/RegularBertrandTypesBinormal.lean` | Theorems `\label{bn-Bertrand-type}` and `\label{bb-Bertrand-type}`, mate curvature/torsion, positive & negative witnesses |
| Section 4 ($\mu$ types) | `Papers/arxiv_2403_19138/FramedBertrandTypes.lean` | Theorems `\label{mu-mu}`, remarks, mate curvatures + repaired Proposition `\label{mu-nu1_curvature}` |
| Section 4 ($\nu_1, \nu_2$ types) | `Papers/arxiv_2403_19138/FramedBertrandTypesNu.lean` | Theorems `\label{nu1-mu}`, remarks, mate curvatures, adapted-frame properties |
| Section 4 (witnesses) | `Papers/arxiv_2403_19138/FramedBertrandTypesWitnesses.lean` | Non-vacuity witnesses for Section 4 curvature formulas and Proposition `\label{mu-nu1_curvature}` sign counterexample |
| Section 4 (examples) | `Papers/arxiv_2403_19138/FramedBertrandExamples.lean` | Trigonometric framed curve family on $[0, 2\pi)$ and spherical Legendre framed curve embeddings |
| Umbrella export | `Papers/arxiv_2403_19138.lean` | Public re-export of all paper modules |
