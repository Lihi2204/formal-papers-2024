# Peaked Stokes Waves as Solutions of Babenko's Equation (`arXiv:2410.20452v1`)

## Source & Attribution

- **Title**: *Peaked Stokes waves as solutions of Babenko's equation*
- **Author(s)**: Spencer Locke, Dmitry E. Pelinovsky
- **Copyright**: Copyright © 2024 Spencer Locke, Dmitry E. Pelinovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20452 (`arXiv:2410.20452v1`); Applied Mathematics Letters (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, lemmas, propositions, theorems, and remarks of `main.tex` (`arXiv:2410.20452v1`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry` placeholders:

- **Finite-depth Babenko symbol and transcendental root equations** (`TrigonometricRoots.lean`): formalizes $n \coth(h n)$, solves the leading-order equation $\tan(\pi \beta) + \tan(\pi \beta / 2) = 0$ on $(0, 1) \setminus \{1/2\}$ ($\beta = 2/3$), and proves existence, uniqueness, and localization ($17/12 < \mu < 3/2$) of the second root $\mu = \text{grantSecondRoot} \approx 1.469$ of Grant's transcendental equation on $(1, 2)$.
- **Bernoulli crest bound, Babenko operators, and fixed-point equivalence** (`SpectralOperator.lean`): formalizes Bernoulli's free-surface equation, maximal crest elevation $c^2 / 2$, the finite-depth and deep-water Babenko spectral operators $K_h, K_\infty$ on $2\pi$-periodic Sobolev Hilbert spaces $H^m_{\mathrm{per}}([0, 2\pi])$ together with strong convergence $K_h \to K_\infty$ as $h \to +\infty$, the physical zero-mean constraint $\oint \eta (1 + K_h \eta)\,\mathrm{d}u = 0$, and the algebraic equivalence with the crest-deviation fixed-point equation.
- **Periodic Hilbert power decompositions and singular coefficients** (`SingularTransforms.lean`): formalizes Lemma 1 decomposing $\mathcal{H}(|u|^{\nu - 1})$ on $(-u_0, u_0) \subset (-\pi, \pi)$ and Lemma 2 decomposing $\mathcal{H}(|u|^{\nu - 1} \operatorname{sgn}(u))$ on the punctured interval $(-u_0, u_0) \setminus \{0\}$ (and almost everywhere on $(-u_0, u_0)$ in `PaperLib.Analysis.PeriodicHilbertPV.PeriodicPower`) for $\nu \in (0, 1)$, together with the deep-water residual `deepWaterBabenkoResidual` and fixed-point operator `deepWaterFixedPointOp`.
- **Conormal crest asymptotics and periodic Dirichlet-to-Neumann bounds** (`CrestAsymptotics.lean`, `PeriodicDtNBounds.lean`): formalizes the $2\pi$-periodic $C^2$-conormal remainder predicate `IsConormalPeriodicRem`, its algebraic closure under products and squares, coefficient extraction at $u = 0$ on power and logarithmic scales, pointwise linearity of `HasPeriodicDtN`, and the uniform $O(1)$ bound on `periodicDtN R` for conormal order $\alpha > 1$.
- **Leading exponent Theorem 1 and Remark 1** (`LeadingExponent.lean`): assuming $2\pi$-periodic $C^2$-conormal remainder regularity (`IsConormalPeriodicRem R β`) and that $\eta$ solves Babenko's deep-water equation pointwise (`deepWaterBabenkoResidual c periodicDtN η u = 0`) on a punctured neighborhood $(-\delta, \delta) \setminus \{0\}$, proves `theorem_1_peaked_stokes_exponent` ($\beta = 2/3$ across all four regimes $2\beta < 1$, $2\beta = 1$, $1 < 2\beta < 2$, and $\beta = 1$) and `theorem_1_excludes_corner_exponent_one`.
- **Subleading exponent Theorem 2 and Remark 2** (`PeakedStokesExponents.lean`): under the same $2\pi$-periodic $C^2$-conormal remainder assumption (`IsConormalPeriodicRem R μ`) and punctured-neighborhood Babenko equation on $(-\delta, \delta) \setminus \{0\}$, proves both the unrestricted form `theorem_2_subleading_coeff_vanishing` for arbitrary $B \in \mathbb{R}$ (showing $(\mu = 1 \to B = 0) \land (\mu \neq 1 \to B \cdot \operatorname{grantFn}(\mu) = 0)$) and the non-degenerate specialization `theorem_2_subleading_exponent` under the tacit non-vanishing subleading-term convention $B \neq 0$, together with `remark_2_subleading_profile_contDiffAt_one` ($\eta(u) + A|u|^{2/3} \in C^1((-\pi, \pi))$ and $C^1$ at $0$), `theorem_2_nondegeneracy_sharpness`, and concrete non-vacuity witnesses.

As noted in Remarks 3 and 4 of the paper, the local singular analysis does not determine specific admissible values $(A, B, c)$ or prove global existence of peaked Stokes waves in Babenko's equation.

## Module Inventory

| Module | Contents | Source anchors (`main.tex`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2410_20452.TrigonometricRoots` | Babenko Fourier symbol, leading root $\beta = 2/3$, Grant's equation and `grantSecondRoot` | `\label{operator-K}`, `\label{Grant-eq}` |
| `Papers.arxiv_2410_20452.SpectralOperator` | Bernoulli bound, $K_h$ and $K_\infty$ on $H^m_{\mathrm{per}}$, $K_h \to K_\infty$, zero-mean constraint, fixed-point equivalence | `\label{pressure}`, `\label{fixed-point}` |
| `Papers.arxiv_2410_20452.SingularTransforms` | Lemmas 1–2 for periodic Hilbert power kernels, `deepWaterBabenkoResidual`, `deepWaterFixedPointOp` | `\label{lem-sing}`, `\label{Grant-eq}` |
| `Papers.arxiv_2410_20452.CrestAsymptotics` | Asymptotic dominance, symmetric second-difference $O(|u|^2)$ bound, coefficient extraction, `IsConormalPeriodicRem` | Supporting proofs for `\label{theorem-1}`, `\label{theorem-2}` |
| `Papers.arxiv_2410_20452.PeriodicDtNBounds` | Pointwise `HasPeriodicDtN` linearity, conormal $K_\infty$ asymptotic bounds, supercritical $O(1)$ bound | Supporting proofs for `\label{theorem-1}`, `\label{theorem-2}` |
| `Papers.arxiv_2410_20452.LeadingExponent` | Fixed-point reduction, Theorem 1 ($\beta = 2/3$), Remark 1 ($\beta = 1$ exclusion) | `\label{theorem-1}`, `\label{exp-1}`–`\label{exp-6}`, Remark 1 |
| `Papers.arxiv_2410_20452.PeakedStokesExponents` | Theorem 2 (`theorem_2_subleading_coeff_vanishing`, `theorem_2_subleading_exponent`), Remark 2, sharpness & witnesses | `\label{theorem-2}`, Remark 2 |
| `Papers.arxiv_2410_20452` | Top-level paper entry module re-exporting all paper modules | Entire paper (`arXiv:2410.20452v1`) |
