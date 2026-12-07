# Inverse Variational Problem for Equations in the Riccati Chain (`arXiv:2406.17529v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Inverse variational problem for equations in the Riccati chain* (`arXiv:2406.17529v1`).

## Source & Attribution

- **Title**: *Inverse variational problem for equations in the Riccati chain*
- **Author(s)**: Pranab Sarkar, Pratik Majhi, Madan Mohan Panja, Benoy Talukdar
- **Copyright**: Copyright © 2024 Pranab Sarkar, Pratik Majhi, Madan Mohan Panja, Benoy Talukdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17529 (`arXiv:2406.17529v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes the complete mathematical content of Sections 1–5 and the Appendix of `apstemplate.tex` (`arXiv:2406.17529v1`): the `N`-th order Riccati chain and Cole–Hopf linearization, `n`-th order formal adjoints and Lagrange–Green identities, higher-order Euler–Lagrange calculus with null Lagrangians and dependent-variable pullback covariance, Hojman's linear-operator Lagrangian theorem, the `2n`-th order self-adjointness recurrence and combinatorial closed form, the first-order Riccati integrating-factor and regular quadratic reduced Lagrangians, and the odd-order Riccati chain Lagrangians.
- **Repaired statements**: Three mathematical discrepancies in `arXiv:2406.17529v1` are documented with compiling `C^∞` counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes) (namely, treating the Cole–Hopf potential $W = \int \omega\,dx$ as the variational variable for nonlocal Eq. (18), (27)–(29), and (A.8); retaining the self-adjointness / integrating-factor constraints in Section 4 and Appendix Eq. (A.7)–(A.8); and correcting the last binomial coefficient and $C^{2n-i}$ regularity in Appendix Condition (i) and Eq. (A.4)).
- **Shared canonical carriers**: States results directly on `Mathlib`'s `iteratedDeriv` / `ContDiffOn`, `TauCeti`'s first-order variational operators (`TauCeti.eulerLagrange1D`, `TauCeti.lagrangianVelDeriv`, `TauCeti.lagrangianPosDeriv`, `TauCeti.lagrangianMomentum`, `TauCeti.eulerLagrange1D_affineVel_eq_sub`), and `PaperLib`'s `ODE.nthOrderLinearOp`, `ODE.IsRiccatiSol`, `ODE.nthOrderFormalAdjoint`, `ODE.IsSelfAdjointLinearOpOn`, and `CalculusOfVariations.{jetVec,eulerLagrangeOrder,totalJetDeriv,pullbackJetLagrangian,linearOpLagrangian}`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2406.17529v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1 (Eqs. 1–5, Sec. 4 Eq. 19) | `Papers/arxiv_2406_17529/RiccatiChain.lean` | `riccatiDiffOp`, `iterRiccatiOp`, `riccatiChainExpr`, `IsRiccatiChainSol`, `isRiccatiChainSol_one_iff_isRiccatiSol`, `riccatiChainExpr_three`, `iterRiccatiOp_logDeriv_eq`, `isRiccatiChainSolOn_iff_nthOrderLinearOp`, `isRiccatiChainSol_deriv_exp_iff` |
| Sec. 2 (Eqs. 7–10, general theory) | `PaperLib/Analysis/ODE/FormalAdjoint.lean` | `ODE.nthOrderFormalAdjoint`, `ODE.lagrangeConcomitant`, `ODE.lagrange_identity`, `ODE.green_identity`, `ODE.nthOrderAdjointCoeff_invol`, `ODE.IsSelfAdjointLinearOpOn`, `ODE.secondOrder_isSelfAdjointOn_iff`, `ODE.exp_integral_mul_secondOrderLinearOpOn`, `ODE.fourthOrder_isSelfAdjointOn_iff` |
| Sec. 1–2 (Eqs. 6, 10, general theory) | `PaperLib/Analysis/Variational/JetEulerLagrange.lean` | `CalculusOfVariations.jetVec`, `CalculusOfVariations.jetPartial`, `CalculusOfVariations.eulerLagrangeOrder`, `CalculusOfVariations.eulerLagrangeOrder_one_eq_neg_eulerLagrange1D`, `CalculusOfVariations.eulerLagrangeOrder_totalJetDeriv_eq_zero`, `CalculusOfVariations.eulerLagrangeOrder_comp_dependent`, `CalculusOfVariations.eulerLagrangeOrder_linearOpLagrangian` |
| Sec. 3 & Sec. 5 (Eqs. 11–18) | `Papers/arxiv_2406_17529/FirstOrderRiccati.lean` | `harmonicLagrangian`, `harmonicReducedLagrangian`, `fourthHarmonicLagrangian`, `fourthHarmonicReducedLagrangian`, `riccati1IntegratingFactor`, `riccati1PotentialLagrangian`, `eulerLagrangeOrder_riccati1PotentialLagrangian`, `riccati1ReducedLagrangian`, `eulerLagrange1D_riccati1ReducedLagrangian`, `riccati1ReducedLagrangian_regular`, `no_firstOrder_affineVel_lagrangian_for_riccati1`, `erratum_riccati1_frozen_firstOrder_counterexample` |
| Sec. 4 (Eqs. 21–25) & Appendix (Eqs. A.3–A.6) | `Papers/arxiv_2406_17529/EvenOrderSelfAdjoint.lean` | `evenRevCoeff`, `evenOrderLinearOp`, `oddCoeffRecurrenceRHS`, `evenOrder_isSelfAdjointOn_iff_oddRecurrence`, `oddEvenCompositions`, `selfAdjointComboWeight`, `oddCoeffClosedForm`, `evenOrder_isSelfAdjointOn_iff_oddClosedForm`, `evenOrder_selfAdjoint_two_iff`, `evenOrderLinearOp_two_eq_divergence`, `erratum_appendix_recurrence_last_coeff_counterexample` |
| Sec. 4 (Eqs. 20–29) & Appendix (Eqs. A.1–A.8) | `Papers/arxiv_2406_17529/OddOrderRiccati.lean` | `evenOrderLinearLagrangian`, `oddOrderRiccatiPotentialLagrangian`, `eulerLagrangeOrder_four_evenOrderLinearLagrangian_selfAdjoint`, `riccati3S1`, `riccati3S2`, `oddOrderRiccatiPotentialLagrangian_unit_eq`, `eulerLagrangeOrder_evenOrderLinearLagrangian_repaired`, `eulerLagrangeOrder_oddOrderRiccati_repaired`, `eulerLagrangeOrder_riccati3_multiplier_repaired`, `eulerLagrangeOrder_riccati3_unit_repaired`, `erratum_appendix_oddRiccati_counterexample`, `erratum_sec4_riccati3_counterexample`, `no_oddOrder_frozen_lagrangian_alpha0` |
| Umbrella module | `Papers/arxiv_2406_17529.lean` | Re-exports all four paper modules inside `namespace Papers.arxiv_2406_17529` |

## Building

```bash
lake build
```

## Formalization Notes

All references below are to the compiled source text in `apstemplate.tex` (`arXiv:2406.17529v1`).

### 1. Nonlocal integral dependence in Eq. (18) and first-order characterization (Sec. 3 & Sec. 5)

- **Source location**: `apstemplate.tex`, Section 3, Eq. (18) (`\label{psbtrhdrafteq18}`, lines 215–219), and Section 5 (line 280), `arXiv:2406.17529v1`.
- **Source statement**: Eq. (18) writes
  $$L = a^2 e^{\int \alpha_1(x)\,dx + 2\int \omega(x)\,dx} \bigl(\omega'(x) + \omega(x)^2 + \alpha_1(x)\omega(x) + \alpha_0(x)\bigr),$$
  and lines 218–219 state that *$L$ in Eq. (18) leads to the Riccati equation via the traditional first-order Euler–Lagrange equation*; Section 5 (line 280) refers to this as a first-order Lagrangian depending linearly on $\omega'(x)$.
- **Discrepancy**: Because of the nonlocal term $\int \omega(x)\,dx$, Eq. (18) is not a local first-order Lagrangian $L(\omega', \omega, x)$.
  1. If $e^{2\int \omega(x)\,dx}$ is frozen as an $x$-dependent multiplier $\mu_0(x)$ so that $L(\omega', \omega, x) = \mu_0(x)(\omega' + \omega^2 + \alpha_1(x)\omega + \alpha_0(x))$, its first-order Euler–Lagrange expression is $\mu_0'(x) - \mu_0(x)(2\omega(x) + \alpha_1(x))$, which is completely independent of $\alpha_0(x)$ and vanishes on $\omega \equiv 0$ when $\alpha = (1, 0)$ (where $\mu_0 \equiv 1$ while $\omega' + \omega^2 + \alpha_1\omega + \alpha_0 = 1 \neq 0$).
  2. More generally, no $C^1$ affine-velocity local first-order Lagrangian $B(\omega, x)\omega' + C(\omega, x)$ can produce a nonzero multiple of $\omega' + \omega^2 + \alpha_1(x)\omega + \alpha_0(x)$ as its first-order Euler–Lagrange equation, because its Euler–Lagrange expression $\partial_x B + \partial_\omega B \cdot \omega' - \partial_\omega B \cdot \omega' - \partial_\omega C = \partial_x B - \partial_\omega C$ has no $\omega'$-dependence.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_17529.no_firstOrder_affineVel_lagrangian_for_riccati1` (`Papers/arxiv_2406_17529/FirstOrderRiccati.lean`)
  - `Papers.arxiv_2406_17529.eulerLagrange1D_riccati1FrozenLagrangian` (`Papers/arxiv_2406_17529/FirstOrderRiccati.lean`)
  - `Papers.arxiv_2406_17529.erratum_riccati1_frozen_firstOrder_counterexample` (`Papers/arxiv_2406_17529/FirstOrderRiccati.lean`)
- **Repaired formulation**: Treating the Cole–Hopf potential $W(x) = \int \omega(x)\,dx$ (so $\omega = W'$ and $y = a e^W$) as the variational coordinate makes Eq. (18) a **second-order** Lagrangian (`riccati1PotentialLagrangian`) whose second-order Euler–Lagrange expression is $2 a^2 \mu(x) e^{2W(x)} (\omega' + \omega^2 + \alpha_1\omega + \alpha_0)$ (`eulerLagrangeOrder_riccati1PotentialLagrangian`, `eulerLagrangeOrder_riccati1PotentialLagrangian_eq_zero_iff`). Moreover, subtracting the total derivative $\frac{d}{dx}(a^2 \mu(x) e^{2W} W')$ yields a **regular quadratic first-order** Lagrangian $a^2 \mu(x) e^{2W} (\alpha_0(x) - (W')^2)$ (`riccati1ReducedLagrangian`, `riccati1ReducedLagrangian_regular`, `eulerLagrange1D_riccati1ReducedLagrangian`).

### 2. Omitted self-adjointness constraints and nonlocal variable in Sec. 4 and Appendix Eq. (A.7)–(A.8)

- **Source location**: `apstemplate.tex`, Section 4, Eqs. (26)–(29) (`\label{psbtrhdrafteq26}`–`\label{psbtrhdrafteq29}`, lines 258–278), and Appendix, Eqs. (A.7)–(A.8) (`\label{psbtrhdraftappendixeq7}`–`\label{psbtrhdraftappendixeq8}`, lines 334–346), `arXiv:2406.17529v1`.
- **Source statement**: After deriving the self-adjointness constraints `\label{psbtrhdrafteq23}` ($n=2$) and `\label{psbtrhdraftappendixeq4}`–`\label{psbtrhdraftappendixeq5}` (general $n \ge 1$), the paper substitutes $r_0(x) = 1$ and $r_j(x) = \alpha_{2n-j}(x)$ ($j = 1, \dots, 2n-1$) into $L = y \sum_{i=0}^{2n} r_i(x) y^{(2n-i)}$ without imposing the self-adjointness conditions on $\alpha$, and substitutes $y = a e^{\int \omega\,dx}$ to state Eqs. (27)–(29) and (A.8) as Lagrangians for the $(2n-1)$-th order Riccati equation.
- **Discrepancy**:
  1. By Hojman's identity, the $2n$-th order Euler–Lagrange operator applied to $y M(y)$ produces $M(y) + N(y)$, where $N$ is the formal adjoint; it yields $2 M(y)$ only when $M$ is formally self-adjoint (or equivalently when an integrating factor $r_0(x)$ makes $r_0 M$ formally self-adjoint). For example, for every $n \ge 2$, the constant-coefficient linear equation $y^{(2n)} + y^{(2n-1)} - y = 0$ (in particular $y^{(4)} + y''' - y = 0$ at $n = 2$) evaluated at the smooth nonvanishing function $y(x) = e^x$ ($W(x) = x$, $\omega(x) = 1$) satisfies $\mathcal{E}_{2n}(L)[e^x] = e^x + (-e^x) = 0$ identically, whereas $M(e^x) = e^x \neq 0$ and the corresponding $(2n-1)$-th order Riccati expression evaluates to $1 \neq 0$.
  2. Just as in Eq. (18), freezing the nonlocal prefactor $e^{2\int \omega\,dx}$ in Eqs. (27)–(29) yields a third-order Lagrangian in $(\omega, \omega', \omega'', \omega''')$ whose Euler–Lagrange operator is independent of $\alpha_0(x)$ (vanishing identically at $\omega \equiv 0$ when $\alpha = (1, 0, 0, 0)$ while the Riccati-3 RHS equals $1 \neq 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2406_17529.erratum_appendix_oddRiccati_counterexample` (`Papers/arxiv_2406_17529/OddOrderRiccati.lean`)
  - `Papers.arxiv_2406_17529.erratum_sec4_riccati3_counterexample` (`Papers/arxiv_2406_17529/OddOrderRiccati.lean`)
  - `Papers.arxiv_2406_17529.no_oddOrder_frozen_lagrangian_alpha0` (`Papers/arxiv_2406_17529/OddOrderRiccati.lean`)
- **Repaired formulation**: Working in the Cole–Hopf potential $W$ (`oddOrderRiccatiPotentialLagrangian`) and requiring the rescaled coefficients $r_i = r_0 \alpha_{2n-i}$ ($r_0 \alpha_{2n} = r_0$) to satisfy $r_i \in C^{2n-i}$ and the odd-index self-adjointness conditions (`r_{2k+1} = oddCoeffClosedForm n k r`) gives the exact $2n$-th order Euler–Lagrange factor $2 a^2 r_0(x) e^{2W(x)}$ multiplying the $(2n-1)$-th order Riccati expression (`eulerLagrangeOrder_evenOrderLinearLagrangian_repaired`, `eulerLagrangeOrder_oddOrderRiccati_repaired`, `eulerLagrangeOrder_riccati3_multiplier_repaired`, `eulerLagrangeOrder_riccati3_unit_repaired`).

### 3. Last binomial index in Appendix Eq. (A.4) and regularity in Condition (i)

- **Source location**: `apstemplate.tex`, Appendix, Condition (i) (line 308) and Eq. (A.4) (`\label{psbtrhdraftappendixeq4}`, line 312), `arXiv:2406.17529v1`.
- **Source statement**: Condition (i) requires only continuity of $r_0, r_2, \dots, r_{2n}$, and Eq. (A.4) writes the final term inside the bracket for $r_{2k+1}$ ($k \ge 1$) as $+\binom{2n-2k-1}{2n-2k-1} r_{2k}'$ (alongside a capitalization typo `2K-1` in `\binom{2n-2}{2n-2K-1}` on the same line).
- **Discrepancy**:
  1. In Eq. (A.4), the upper index of the final binomial coefficient should be $2n - 2k$ rather than $2n - 2k - 1$, giving $\frac{1}{2}\binom{2n-2k}{2n-2k-1} r_{2k}' = (n - k) r_{2k}'$, in agreement with the final term $\frac{1}{2}\binom{2n-2k}{1} r_{2k}'$ in Eq. (A.5) (`apstemplate.tex:322`). With the printed $\binom{2n-2k-1}{2n-2k-1} = 1$, the recurrence fails at $n = 2$, $k = 1$ on the formally self-adjoint fourth-order operator $L_4(y) = y^{(4)} + x y'' + y'$ ($r = (1, 0, \mathrm{id}, 1, 0)$ with $r_0 \equiv 1 \neq 0$), where the corrected RHS evaluates at $x = 0$ to $1 = r_3(0)$ whereas the printed RHS evaluates to $1/2 \neq r_3(0)$.
  2. Condition (i) also requires the higher smoothness $r_i \in C^{2n-i}$ ($0 \le i \le 2n$) so that the derivatives in Eq. (A.4), Eq. (A.5), and the formal adjoint exist classically.
- **Lean counterexample**:
  - `Papers.arxiv_2406_17529.oddCoeffRecurrenceTypoRHS` (`Papers/arxiv_2406_17529/EvenOrderSelfAdjoint.lean`)
  - `Papers.arxiv_2406_17529.erratum_appendix_recurrence_last_coeff_counterexample` (`Papers/arxiv_2406_17529/EvenOrderSelfAdjoint.lean`)
- **Repaired formulation**: `evenOrder_isSelfAdjointOn_iff_oddRecurrence` and `evenOrder_isSelfAdjointOn_iff_oddClosedForm` (`Papers/arxiv_2406_17529/EvenOrderSelfAdjoint.lean`) establish the iff characterization on open $S \subseteq \mathbb{R}$ under $r_i \in C^{2n-i}(S)$ with the corrected binomial coefficients $\binom{2n-i}{2n-2k-1}$.
