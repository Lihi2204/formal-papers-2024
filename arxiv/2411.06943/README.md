# Asymptotic Stability of Many Numerical Schemes for Phase-Field Modeling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Pansheng Li and Dongling Wang**, *"Asymptotic Stability of Many Numerical Schemes for Phase-Field Modeling"*, `arXiv:2411.06943v1` (`arXiv:2411.06943`, staged TeX manuscript `V4.tex`; published in *Journal of Scientific Computing*, DOI: https://doi.org/10.1007/s10915-025-03147-x).

## Source & Attribution

- **Title**: *Asymptotic Stability of Many Numerical Schemes for Phase-Field Modeling*
- **Author(s)**: Pansheng Li, Dongling Wang
- **Copyright**: Copyright © 2025 Pansheng Li, Dongling Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06943 (`arXiv:2411.06943`, `arXiv:2411.06943v1`; staged manuscript `V4.tex`); DOI: https://doi.org/10.1007/s10915-025-03147-x; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every mathematical definition, lemma, theorem, remark, and summary threshold relation in Sections 1–5 of `V4.tex` is formalized in Lean 4 inside `namespace Papers.arxiv_2411_06943` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses:

1. **Exact Scalar Allen–Cahn ODE Dynamics (Section 1)**:
   Cubic reaction $f(u) = u^3 - u$, double-well potential $F(u) = \frac{1}{4}(u^2 - 1)^2$, scalar free energy $E_\varepsilon(u) = \frac{1}{\varepsilon^2} F(u)$, closed-form exact trajectory $u(t) = u_0 / \sqrt{e^{-2t/\varepsilon^2} + u_0^2(1 - e^{-2t/\varepsilon^2})}$, verification of the ODE $u_t + \varepsilon^{-2} f(u) = 0$, strict monotonicity on $(0, 1)$ and $(1, \infty)$, continuous energy dissipation $\frac{\mathrm{d}}{\mathrm{d}t} E_\varepsilon(u(t)) = -|u_t(t)|^2 \le 0$, and quantitative $O(e^{-2t/\varepsilon^2})$ convergence to $\mathrm{sign}(u_0)$ as $t \to +\infty$.
2. **First-Order Schemes (Section 2)**:
   - **Explicit Euler (Section 2.1, Lemma 2.1, Theorems 2.1 & 2.2)**: Relational difference equation and explicit recursion; existence for every $h > 0$ of initial values $|u_0| > 1$ of either sign converging to the wrong equilibrium $\mp 1 \neq \mathrm{sign}(u_0)$; critical monotonicity step threshold $h^*(u_0, \varepsilon) = \frac{\varepsilon^2}{u_0^2 + |u_0|}$ ($|u_0| > 1$) and $\frac{\varepsilon^2}{2}$ ($0 < |u_0| < 1$) with $\inf_{u_0 \in \mathbb{R}} h^*(u_0, \varepsilon) = 0$, monotone steady-state convergence for $h \in (0, h^*]$, pointwise overshoot refutation for $|u_0| > 1$ and $h > h^*$, and original-energy stability $E_\varepsilon(u_n) \le E_\varepsilon(u_{n-1})$ for $h \in (0, h^*]$.
   - **Implicit Euler (Section 2.2, Theorem 2.3)**: Unique solvability via monotone real cubic inversion for $0 < h \le \varepsilon^2$ (and three-root non-uniqueness for $h > \varepsilon^2$), initial-datum-independent critical threshold $h^*(\varepsilon) = \varepsilon^2$, monotone convergence to $\mathrm{sign}(u_0)$, and energy stability for all $u_0 \in \mathbb{R}$ and $h \in (0, \varepsilon^2]$.
3. **Second-Order Schemes (Section 3)**:
   - **Crank–Nicolson (Section 3.1, Lemma 3.1, Theorem 3.1, Remark 3.1, Theorem 3.2)**: Unique solvability and modified-energy decay $E_\varepsilon(u_n) + \frac{h}{4\varepsilon^4}(u_n^3 - u_n)^2 \le E_\varepsilon(u_{n-1}) + \frac{h}{4\varepsilon^4}(u_{n-1}^3 - u_{n-1})^2$ for $0 < h \le 2\varepsilon^2$; wrong-equilibrium initial data $|u_0| > 1$ for every $h > 0$; critical threshold $h^*(u_0, \varepsilon) = \frac{2\varepsilon^2}{u_0^2 + |u_0|}$ ($|u_0| > 1$) and $\varepsilon^2$ ($0 < |u_0| < 1$) with $\inf_{u_0 \in \mathbb{R}} h^*(u_0, \varepsilon) = 0$; strict oscillatory loss of monotonicity in the gap $h \in (\varepsilon^2, 2\varepsilon^2]$ for $0 < |u_0| < 1$; and original-energy stability $E_\varepsilon(u_n) \le E_\varepsilon(u_{n-1})$ for $h \in (0, h^*]$.
   - **Modified Crank–Nicolson (Section 3.2, Lemma 3.2, Theorem 3.3)**: Equivalence of the divided-difference reaction $\tilde{f}(u_n, u_{n-1})$ with the quartic-difference polynomial form; unique solvability for $0 < h \le 2\varepsilon^2$; exact discrete energy dissipation $E_\varepsilon(u_n) + \frac{(u_n - u_{n-1})^2}{h} = E_\varepsilon(u_{n-1})$; wrong-equilibrium initial data $|u_0| > 1$ for every $h > 0$; and monotone convergence for $h \in (0, h^*]$ with $h^*(u_0, \varepsilon) = \frac{4\varepsilon^2}{u_0^2 + 2|u_0| + 1}$ ($|u_0| > 1$) and $\varepsilon^2$ ($0 < |u_0| < 1$).
   - **Implicit Midpoint & Variational IM-min (Section 3.3, Lemma 3.3, Theorems 3.4 & 3.5)**: Variational step functional $E_{\mathrm{IM}}^n(v) = \frac{(v - u_{n-1})^2}{4h} + \frac{1}{\varepsilon^2} F\bigl(\frac{v + u_{n-1}}{2}\bigr)$, proof that global minimizers solve IM for all $h > 0$, refutation of the converse for $h > 2\varepsilon^2$, exact equivalence of IM and IM-min with unique solvability for $0 < h \le 2\varepsilon^2$, wrong-equilibrium initial data $|u_0| > 1$, monotone convergence under $h^*(u_0, \varepsilon) = \frac{8\varepsilon^2}{u_0^2 + 4|u_0| + 3}$ ($|u_0| > 1$) and $\varepsilon^2$ ($0 < |u_0| < 1$), and original-energy stability $E_\varepsilon(u_n) \le E_\varepsilon(u_{n-1})$ for $h \in (0, h^*]$.
   - **Convex Splitting of modCN (Section 3.4, Lemma 3.4, Theorem 3.6)**: Unconditional unique solvability and unconditional energy dissipation $E_\varepsilon(u_n) - E_\varepsilon(u_{n-1}) = -\bigl(\frac{1}{h} + \frac{1}{2\varepsilon^2}\bigr)(u_n - u_{n-1})^2 \le 0$ for every $h > 0$, existence of wrong-equilibrium initial data $|u_0| > 1$ for every $h > 0$, and monotone convergence under $h^*(u_0, \varepsilon) = \frac{4\varepsilon^2}{u_0^2 + 2|u_0| - 1}$ ($|u_0| > 1$) and $2\varepsilon^2$ ($0 < |u_0| < 1$).
4. **Numerical Benchmarks & Table 1 Summary (Sections 4 & 5)**:
   Section 4's trajectory plots (`Figures 1–6`) are empirical illustrations; the exact Section 4 parameter thresholds ($\varepsilon = 0.1$, $u_0 \in \{0.7, 3\}$), concrete joint non-vacuity witnesses, and the Table 1 cross-scheme ordering of critical step thresholds across both $|u_0| \le 1$ and $|u_0| > 1$ regimes are formally proved.

## Module Architecture

| Module | Source Sections | Summary |
|:--- |:--- |:--- |
| `PaperLib/Algebra/Polynomial/MonotoneCubic.lean` | General cubic prerequisite | Monotone real cubic bijectivity criteria ($b^2 \le 3ac$), `OrderIso`/`Homeomorph` constructors, and continuous unique root inversion `Polynomial.monotoneCubicRoot` |
| `Papers/arxiv_2411_06943/Basic.lean` | Section 1 | Reaction, double-well potential, energy, closed-form exact ODE trajectory, exponential decay, continuous energy dissipation, and discrete trajectory predicates |
| `Papers/arxiv_2411_06943/EulerSchemes.lean` | Sections 2.1 & 2.2 | Explicit Euler (Lemma 2.1, Theorems 2.1 & 2.2) and Implicit Euler (Theorem 2.3) |
| `Papers/arxiv_2411_06943/CrankNicolson.lean` | Sections 3.1 & 3.2 | Crank–Nicolson (Lemma 3.1, Theorem 3.1, Remark 3.1, Theorem 3.2) and Modified Crank–Nicolson (Lemma 3.2, Theorem 3.3) |
| `Papers/arxiv_2411_06943/ImplicitMidpoint.lean` | Section 3.3 | Implicit Midpoint, variational IM-min equivalence, Lemma 3.3, and Theorems 3.4 & 3.5 |
| `Papers/arxiv_2411_06943/ConvexSplitting.lean` | Sections 3.4 & 4 | Convex Splitting modCN (Lemma 3.4, Theorem 3.6) and Section 4 parameter/non-vacuity benchmarks |
| `Papers/arxiv_2411_06943/Umbrella.lean` | Root & Section 5 (Table 1) | Root umbrella module and cross-scheme Table 1 critical-threshold comparisons |

## Formalization Notes

- No source discrepancies were encountered in `V4.tex`; all 14 lemmas and theorems, along with the Section 1 exact ODE properties and Section 5 Table 1 comparisons, are formalized faithfully as stated.
- While Section 1 of `V4.tex` introduces $\varepsilon \in (0, 1)$ physically as the interfacial width, all formal theorems naturally hold and are stated for every $\varepsilon > 0$.
