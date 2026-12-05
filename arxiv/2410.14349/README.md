# Ruler and compass constructions in the Lemniscate and the 17-gon

Lean 4 formalization of M. A. Gómez-Molleda and Joan-C. Lario, *Ruler and compass constructions in the Lemniscate and the 17-gon* (`arXiv:2410.14349v1`), proved entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *Ruler and compass constructions in the Lemniscate and the 17-gon*
- **Author(s)**: Mariángeles Gómez-Molleda, Joan-C. Lario
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2410.14349 (`arXiv:2410.14349v1`); arXiv math.HO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, algebraic identities, and geometric ruler-and-compass constructions proved in `arXiv:2410.14349v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction & Background)**:
  - The Bernoulli lemniscate $\{(x, y) \in \mathbb{R}^2 \mid (x^2 + y^2)^2 = x^2 - y^2\}$ and its polar equation $r^2 = \cos(2\theta)$.
  - The lemniscate arc-length elliptic integral $s(r) = \int_0^r (1 - x^4)^{-1/2}\,dx$, the petal length $\omega = 2 s(1)$, the real lemniscate sine $\varphi(s)$ inverting $s(r)$, its complex extension $\varphi_{\mathbb{C}}(z)$ with period lattice $\Lambda = \mathbb{Z}(1 + i)\omega + \mathbb{Z}(1 - i)\omega$ and conjugation symmetry $\varphi_{\mathbb{C}}(\overline{z}) = \overline{\varphi_{\mathbb{C}}(z)}$, and the Fagnano–Euler addition and subtraction laws.
  - Gauss's period tower $\alpha_1, \alpha_2, \alpha_3, \zeta_{17}$ for $p = 17$ (*Disquisitiones Arithmeticae* §354), their four quadratic equations, $\alpha_3 = 2\cos(2\pi/17)$, Gauss's nested radical formula for $\cos(2\pi/17)$, the real quadratic unit $\varepsilon = 1 + \frac{1}{2}\sqrt{17} - \frac{1}{2}\sqrt{4\sqrt{17} + 17}$, and the Gaussian prime splitting $17 = (1 + 4i)(1 - 4i)$ in $\mathbb{Z}[i]$.
  - Note: Abel's general theorem (1827) for arbitrary $n = 2^a p_1 \cdots p_m$ ($p_j$ distinct Fermat primes) is quoted in the introduction as historical motivation, and the cases $n = 3, 5$ are cited to the authors' earlier paper; the inductive steps $N \mapsto 2N$ and $(N, M) \mapsto NM$ ($\gcd(N, M) = 1$) as well as the complete construction for $N = 17$ are formalized under standard Lean axioms.
- **Section 2 (Auxiliary Constructions)**:
  - Step-aggregated planar ruler-and-compass constructibility built directly on `EuclideanGeometry.ConstructibleWithinSteps` on `EuclideanSpace ℝ (Fin 2)` from base points $O = (0, 0)$ and $I = (1, 0)$, including the right-angled trapezium (RAT) method for quadratic equations, Thales multiplication and division, square roots, complex arithmetic, and folding segments onto the lemniscate.
  - **Section 2.1 (Halving arcs)**: the degree-$8$ equation $u^2 r^8 + 4r^6 + 2u^2 r^4 - 4r^2 + u^2 = 0$, its quartic factorization into $(T^2 + 2(\sec 2\varphi \pm \tan 2\varphi)T - 1)$ for $T = r^2 = \cos(2\theta)$, and ruler-and-compass construction of both half-arc points.
  - **Section 2.2 (Doubling arcs)**: the identity $\sec(2\varphi) + \tan(2\varphi) = \tan(\varphi + \pi/4)$, the quadratic $T^2 + 2\tan(\varphi + \pi/4)T - 1 = 0$, and ruler-and-compass construction of the doubled arc point.
  - **Section 2.3 (Addition and subtraction of arcs)**: the quadratic $X^2 + BX + C = 0$ with $B = -2r\sqrt{1 - u^4}/(1 + r^2 u^2)$ and $C = (r^2 - u^2)/(1 + r^2 u^2)$, the auxiliary angles $\tan\alpha = \cos(2\theta)$ and $\tan\beta = \cos(2\varphi)$ giving $C = \tan(\alpha - \beta)$ and $B^2 = 2\sin(2\alpha)\cos(2\beta)\sec^2(\alpha - \beta)$, and ruler-and-compass construction of $s(r) \pm s(u)$.
  - **Section 2.4 (Other constructions)**: arc transfer $s(w) = s(u) - s(r) + s(t)$, arbitrary arc bisection $s(u) = (s(r) + s(t))/2$, constructing the regular $2N$-gon from the regular $N$-gon (odd and even $N$), and constructing the regular $NM$-gon from coprime $N$-gon and $M$-gon via Bézout's identity.
- **Section 3 (The 17-gon)**:
  - **Section 3.1 (Radical expressions for the radii of the lemniscate 17-gon)**: complex multiplication of $\varphi_{\mathbb{C}}(z)$ by $i, 2, 4$, Abel's $(1 + 4i)$-multiplication formula $\varphi_{\mathbb{C}}((1 + 4i)z) = \varphi_{\mathbb{C}}(z) P(\varphi_{\mathbb{C}}(z)^4) / Q(\varphi_{\mathbb{C}}(z)^4)$, verification that $\varphi_{\mathbb{C}}(k\omega/(1 + 4i))^4$ ($1 \le k \le 4$) are roots of $P(z)$, Abel's radical expression for $U = \varphi_{\mathbb{C}}(\omega/(1 + 4i))^4$, the Fagnano–Abel identity for $\varphi(2\omega/17)$, and the real square-root formula $\varphi(2\omega/17) = 2\mathrm{Re}(\sqrt{W - m\overline{W}}) / (1 + m)$.
  - **Section 3.2 (Construction of the 17-gon by ruler and compass)**: trigonometric rewrite of $U$ in terms of $P = -1/2 + i/4$, $Q = 1/4 + i$, and $Q^* = -1/4 + i$, the 9-step construction of $U$, the 7-step construction of $W$ and $V_1$, the explicit construction of $V_2, V_3, V_4, V_6, V_8, V_7, V_5$ and their reflections $V_9, \dots, V_{16}$ across $O$, and the main theorem `lemniscateHeptadecagon_constructible`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`\label{intro}`, lemniscate & Fagnano) | [`Papers/arxiv_2410_14349/Lemniscate.lean`](Papers/arxiv_2410_14349/Lemniscate.lean) | `lemniscateSet`, `polarLemniscatePoint_mem_lemniscateSet_iff`, `lemniscateArcLength`, `lemniscatePetalLength`, `lemniscateSin`, `complexLemniscateSin`, `complexLemniscateSin_add_lattice`, `lemniscateSin_add`, `fagnano_arcLength_add` |
| Section 1 (`\label{intro}`, Gauss periods & $\mathbb{Z}[i]$) | [`Papers/arxiv_2410_14349/GaussPeriods17.lean`](Papers/arxiv_2410_14349/GaussPeriods17.lean) | `gaussPeriod17Alpha1`–`3`, `gaussZeta17`, `firstApproachEpsilon`, `gaussPeriod17Alpha3_eq_two_mul_cos`, `cos_two_pi_div_seventeen_eq_nested_radical`, `gaussianPi17`, `gaussianPi17_prime` |
| Section 2 preamble (RAT & planar constructibility) | [`Papers/arxiv_2410_14349/RulerCompassToolbox.lean`](Papers/arxiv_2410_14349/RulerCompassToolbox.lean) | `ConstructibleFrom`, `ConstructiblePoint`, `ConstructibleReal`, `ConstructibleComplex`, `constructibleReal_rat_roots`, `constructibleReal_sqrt`, `constructiblePoint_fold_onto_lemniscate` |
| Sections 2.1–2.4 (Arc operations & $N$-gons) | [`Papers/arxiv_2410_14349/ArcConstructions.lean`](Papers/arxiv_2410_14349/ArcConstructions.lean) | `arcHalving_poly_factor`, `constructible_lemniscateHalf`, `constructible_lemniscateDouble`, `arcAddSub_trig_formulas`, `constructible_lemniscateAdd`, `constructible_lemniscateSub`, `constructible_lemniscateTransfer`, `constructible_lemniscateBisect`, `constructibleLemniscatePolygon_two_mul`, `constructibleLemniscatePolygon_mul_of_coprime` |
| Section 3.1 (Abel $(1+4i)$-multiplication) | [`Papers/arxiv_2410_14349/ComplexLemniscateMul.lean`](Papers/arxiv_2410_14349/ComplexLemniscateMul.lean) | `abelPolyP`, `abelPolyQ`, `complexLemniscateSin_I_mul`, `complexLemniscateSin_two_mul`, `complexLemniscateSin_four_mul`, `complexLemniscateSin_one_add_four_I_mul` |
| Section 3.1–3.2 (Radical expressions & $\varphi(2\omega/17)$) | [`Papers/arxiv_2410_14349/HeptadecagonAlgebra.lean`](Papers/arxiv_2410_14349/HeptadecagonAlgebra.lean) | `lemniscateDivisionU`, `lemniscateDivisionW`, `abelPolyP_lemniscateSin_div_one_add_four_I_pow_four`, `uRadicalFormula`, `lemniscateDivisionU_eq_uRadicalFormula`, `lemniscateSin_two_omega_div_seventeen_eq_fagnano`, `lemniscateSin_two_omega_div_seventeen_eq_re_sqrt` |
| Section 3.2 (Construction of the 17-gon) | [`Papers/arxiv_2410_14349/HeptadecagonConstruction.lean`](Papers/arxiv_2410_14349/HeptadecagonConstruction.lean) | `lemniscateDivisionU_eq_trig_construction`, `constructibleComplex_lemniscateDivisionU`, `constructibleComplex_lemniscateDivisionW`, `constructible_lemniscateHeptadecagonVertex_one`, `constructible_lemniscateHeptadecagonVertex`, `lemniscateHeptadecagon_constructible` |
| Root entry point | [`Papers/arxiv_2410_14349.lean`](Papers/arxiv_2410_14349/) | Re-exports all seven modules |
