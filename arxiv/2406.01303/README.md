# A Behavioural Approach to Port-Controlled Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jonas Kirchhoff, *"A behavioural approach to port-controlled systems"*,
`arXiv:2406.01303v1` (2024).

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips encountered while
formalizing Jonas Kirchhoff, *"A behavioural approach to port-controlled systems"*
(`arXiv:2406.01303v1`, `Behavioural_arxiv.tex`), together with the
corresponding Lean 4 counterexamples and amended statements inside
`namespace Papers.arxiv_2406_01303`.

1. **Maximal domain of the scalar Riccati initial value problem (`Behavioural_arxiv.tex`, Section 2,
   lines 118–125, `arXiv:2406.01303v1`)**:
   - *Source text*: For $x_0 \neq 0$, the maximal solution $t \mapsto (x_0^{-1} - t)^{-1}$ of
     $\dot{x} = x^2$, $x(0) = x_0$ is displayed with the symmetric domain
     $(-1/|x_0|, 1/|x_0|)$.
   - *Discrepancy & repair*: Because $x_0^{-1} - t$ vanishes only at $t = x_0^{-1}$, the maximal
     open interval containing $0$ is one-sided: $(-\infty, x_0^{-1})$ for $x_0 > 0$ and
     $(x_0^{-1}, \infty)$ for $x_0 < 0$. At $x_0 = 1$, `riccati_symmetric_interval_not_maximal`
     (`IntervalSheaves.lean`) shows $(-1, 1) \subsetneq (-\infty, 1)$ while $t \mapsto (1 - t)^{-1}$
     solves $\dot{x} = x^2$ across all of $(-\infty, 1)$. The sharp maximal intervals and
     non-existence of a common nontrivial time axis are proved in `riccatiMaxInterval`,
     `riccatiBlowupSol_unique_and_maximal`, and `not_exists_common_timeAxis_riccati`.

2. **Continuous interval sheaf axioms and time-shift sign (`Behavioural_arxiv.tex`, Section 2,
   Definition 2.5 lines 178 & 186, Example 2.6 line 227, and Example 2.10 lines 256, 270, 272,
   `arXiv:2406.01303v1`)**:
   - *Source text*:
     - Definition 2.5 prints $\varphi_{t,\tau,0}(x) = \varphi_{t,\tau,0}(x)$ in the locality axiom
       (instead of $\varphi_{t,\tau,0}(x) = \varphi_{t,\tau,0}(y)$) and omits $= x_2$ on the second
       conjunct of the gluing condition.
     - Example 2.6 (line 227) and Example 2.10 (line 272) associate a trajectory on $[t_0, t_1]$
       with shift parameter $+t_0$ in $\mathfrak{B}_f(t_1 - t_0)$ and $\mathfrak{B}_{f,g}(t_1 - t_0)$,
       where trajectories satisfy $\dot{y}(s) = f(s - \vartheta, \dots)$.
     - Example 2.10 prints $f(t - \tau, x(t), u(t))$ (using interval length $\tau$ rather than
       $\vartheta$) on line 256 and writes $\varphi(x, u, \vartheta) = ((g(\cdot - \vartheta, x, u),
       \vartheta), (u, \vartheta)) \in \mathfrak{A} \times \mathfrak{E}$ on line 270, reversing the
       $\mathbb{R}^m$-valued $\mathfrak{A}$ factor and $\mathbb{R}^p$-valued $\mathfrak{E}$ factor.
   - *Discrepancy & repair*:
     - `not_literal_typo_locality_contCurveShiftSheaf` (`IntervalSheaves.lean`) exhibits distinct
       sections of `contCurveShiftSheaf 1` at $t = \tau = 1$ satisfying the literal line-178
       antecedent; `IsContIntervalSheaf` formalizes the standard locality and gluing axioms of
       Schultz–Spivak–Vasilakopoulou (2020, Definition 3.1.1).
     - Since $\frac{\mathrm{d}}{\mathrm{d}s} x(s + t_0) = f(s + t_0, \dots) = f(s - (-t_0), \dots)$,
       the matching shift parameter is $\vartheta = -t_0$, witnessed by `ode_positive_shift_not_sol`
       (`Behaviours.lean`) and repaired in `odeIntervalSolEquiv` and `isoIntervalSolEquiv`.
     - `iso_literal_tau_shift_not_invariant` (`PortControlled.lean`) shows that literal
       $(t - \tau)$-shifted ODE solutions are not closed under restriction; `ISOBehaviourSection`
       and `isoMachine` use $\vartheta$ and place $(u, \vartheta)$ in $\mathfrak{A}$ and
       $(g(\cdot - \vartheta, x, u), \vartheta)$ in $\mathfrak{E}$ for arbitrary $m, p$.

3. **Swapped machine morphism labels and constant continuous interval sheaves (`Behavioural_arxiv.tex`,
   Section 3.2, Definition 3.1 line 374 and Lemma 3.4 lines 394–399, `arXiv:2406.01303v1`)**:
   - *Source text*: In the second diagram of Definition 3.1 (swapped morphisms with $\eta:
     \mathfrak{E} \to \mathfrak{A}'$ and $\alpha : \mathfrak{A} \to \mathfrak{E}'$), the right-hand
     projections out of $\mathfrak{B}'$ to $\mathfrak{A}'$ and $\mathfrak{E}'$ retain the unswapped
     labels $\varphi_{\mathfrak{E}'}$ and $\varphi_{\mathfrak{A}'}$. Lemma 3.4 states both that
     every constant presheaf over $\mathbf{Int}$ is a continuous interval sheaf and that all
     constant continuous interval sheaves are isomorphic.
   - *Discrepancy & repair*: `ContMachineHom.swapped` (`PortControlled.lean`) uses the well-typed
     projections $\varphi_{\mathfrak{A}'} : \mathfrak{B}' \to \mathfrak{A}'$ and
     $\varphi_{\mathfrak{E}'} : \mathfrak{B}' \to \mathfrak{E}'$. In Lemma 3.4, while every
     constant presheaf $\underline{X}$ is indeed a continuous interval sheaf (`constSheaf`), two
     constant sheaves $\underline{X}$ and $\underline{Y}$ are isomorphic if and only if $X \simeq Y$
     (`nonempty_constSheaf_iso_iff`). `not_nonempty_constSheaf_iso_fin1_fin2` proves that
     `constSheaf (Fin 1)` and `constSheaf (Fin 2)` are not isomorphic, while
     `nonempty_constSheaf_iso_of_unique` establishes isomorphism across all singleton constant
     sheaves (matching the singleton closed-system output sheaf $\mathfrak{O}$ used in
     Definition 3.5 and Section 4).

4. **Enclosing port-Hamiltonian gauge normalization and reading sheaves (`Behavioural_arxiv.tex`,
   Section 4.1, lines 447–495, `arXiv:2406.01303v1`)**:
   - *Source text*: In $\mathfrak{B}(\tau)$, $H_\alpha \in \mathcal{C}^{0,1}([0, \tau] \times
     \mathbb{R}^m, \mathbb{R})$ is evaluated at $t - \vartheta$ in line 449 while line 453 shifts
     both $\vartheta \mapsto \vartheta - \sigma$ and $H_\alpha \mapsto H_\alpha(\cdot + \sigma,
     \cdot)$ (and line 447 writes $\mathbb{R}^n$ for the ambient trajectory dimension
     $\mathbb{R}^{n+m}$). Lines 457 and 493 define $A$ and $\Xi_0$ with auxiliary coordinate
     $\zeta(t) = -\int_0^t B(x(w))^\top \nabla H(x(w))\,\mathrm{d}w$ under unnormalized curve shift
     $\xi \mapsto \xi(\cdot + \sigma)$, and lines 469–482 equip the sectionwise images of
     $\varphi_{\mathfrak{A}}, \varphi_{\mathfrak{E}}, \varphi_{\widehat{\mathfrak{A}}},
     \varphi_{\widehat{\mathfrak{E}}}$ with sheaf structures and identify $\varphi_{\mathfrak{E}}
     \circ A$ with the singleton zero sheaf $\mathfrak{O}$.
   - *Discrepancy & repair*: In `PortHamiltonian.lean`, `double_shift_auxPot_discrepancy` shows
     simultaneous $\vartheta$- and $H_\alpha$-shifting shifts time by $2\sigma$;
     `raw_integral_embedding_not_shift_commuting` shows on `linearPotentialPH` that unnormalized
     translation does not preserve $\zeta(0) = 0$; and `pointwise_output_image_not_gluing` shows on
     `unitIntegratorPH` that the sectionwise image of $\varphi_{\widehat{\mathfrak{E}}}$ is not
     closed under interval gluing. Evaluating $H_\alpha(t, \cdot)$ on $[0, \tau]$, normalizing the
     pure-gauge auxiliary coordinate and potential by $\zeta(0) = 0$ and $H_\alpha(t, 0) = 0$ via
     `TimeVaryingPortPotential.shiftGauge`, using the ambient continuous-curve sheaf
     `contCurveSheaf m` for readings, and using a `ContMachineHom.swapped` closed embedding $\Psi$
     (since $\varphi_{\mathfrak{A}} \circ A = 0$ while $\varphi_{\mathfrak{E}} \circ A =
     B(x)^\top \nabla H(x)$) yields the complete theorem
     `PortHamiltonianStructure.isPortControlledSystem`.

5. **Enclosing metriplectic noninteraction and strong noninteraction (`Behavioural_arxiv.tex`,
   Section 4.2, lines 533, 536–538, 552, and 560, `arXiv:2406.01303v1`)**:
   - *Source text*: Line 533 writes $\widetilde{J}(\cdot)\nabla(H \oplus H_\alpha)(\cdot) =
     \widetilde{G}(\cdot)\nabla(S \oplus S_\alpha)(\cdot) \equiv 0$ (applying $m \times m$ matrices
     to $(n + m)$-vectors), line 552 writes $G(\cdot)u \equiv 0$ in place of $A(\cdot)u \equiv 0$,
     and the strong noninteraction condition $B(\cdot)^\top \nabla S(\cdot) =
     A(\cdot)^\top \nabla H(\cdot) \equiv 0$ is introduced on line 560 after defining the closed
     embedding $A(x, \vartheta)$ on lines 536–538.
   - *Discrepancy & repair*: `EnclosingMetriplecticSection` (`PortMetriplectic.lean`) imposes the
     extended metriplectic degeneracy condition $\mathcal{J}(\xi)\nabla(S \oplus S_\alpha)(\xi) =
     \mathcal{G}(\xi)\nabla(H \oplus H_\alpha)(\xi) = 0$. As witnessed on a concrete closed
     metriplectic trajectory by `strong_noninteraction_necessary_for_closed_embedding`, strong
     noninteraction is already required on line 536 so that $A(x, \vartheta)$ (where $H_\alpha = 0,
     S_\alpha = 0$) satisfies $\mathcal{J}\nabla(S \oplus 0) = 0$ and $\mathcal{G}\nabla(H \oplus 0)
     = 0$. Including strong noninteraction in `PortMetriplecticStructure` yields
     `ext_noninteraction_iff_admissible` and `PortMetriplecticStructure.isPortControlledSystem`.

## Source & Attribution

- **Title**: *A behavioural approach to port-controlled systems*
- **Author(s)**: Jonas Kirchhoff
- **Copyright**: Copyright © 2024 Jonas Kirchhoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01303 (`arXiv:2406.01303v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, examples, lemmas, diagrams, and application
constructions of `arXiv:2406.01303v1` (Sections 2, 3, and 4) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or unproved
conjectural assumptions. All declarations reside inside `namespace Papers.arxiv_2406_01303`.

Minor statement discrepancies and typographical slips in `arXiv:2406.01303v1` (such as the
cardinality condition for constant continuous interval sheaves in Lemma 3.4 and the gauge
normalization of auxiliary port coordinates in Section 4) are documented with Lean counterexamples
and amended theorems in `## Formalization Notes`.

## Module Overview

- [`IntervalSheaves.lean`](Papers/arxiv_2406_01303/IntervalSheaves.lean) — **Section 2 (Definitions 2.1, 2.2, 2.5, Remark
  2.3, Example 2.4)**: Willems dynamical systems, finite-time blow-up of $\dot{x} = x^2$ and
  non-existence of a common nontrivial time axis, the presheaf $\mathfrak{B}_{f,0}$ over open
  intervals containing $0$, the continuous interval category $\mathbf{Int}$, continuous interval
  sheaves (with binary products and the pointwise-injectivity characterization of monomorphisms),
  and continuous curve sheaves.
- [`Behaviours.lean`](Papers/arxiv_2406_01303/Behaviours.lean) — **Section 2 (Example 2.6, Definition 2.7, Remark 2.8)**:
  $C^1$ curves and time-varying ODE solutions on compact intervals $[0, \tau]$, $C^1$ gluing across
  interval decompositions $[0, t] = [0, \tau] \cup [\tau, t]$, the ODE behaviour sheaf
  $\mathfrak{B}_f$ and its correspondence with trajectories on $[t_0, t_1]$, and continuous and
  linear continuous dynamical systems.
- [`PortControlled.lean`](Papers/arxiv_2406_01303/PortControlled.lean) — **Section 2 (Definition 2.9, Example 2.10) &
  Section 3 (Sections 3.1–3.2, Figure 1, Definitions 3.1, 3.3, 3.5, Remark 3.2, Lemma 3.4)**:
  continuous machines, the nonlinear input-state-output control machine $\mathfrak{B}_{f,g}$,
  the motivating planar mass-spring system and port-Hamiltonian power balance, the category of
  continuous machines (with direct and swapped morphisms, port-swap isomorphism, and componentwise
  monomorphism characterization), subsystems, constant continuous interval sheaves, and
  port-controlled systems with a given interface.
- [`PortPotential.lean`](Papers/arxiv_2406_01303/PortPotential.lean) — **Section 4 Analytic & Algebraic Infrastructure**:
  Euclidean state-port vector splitting on $\mathbb{R}^{n+m}$, block skew-symmetric and positive
  semidefinite structure matrices, gradient chain rules, gauge-normalized time-varying port
  potentials $\mathcal{C}^{0,1}([0, \tau] \times \mathbb{R}^m, \mathbb{R})$ with restriction and
  gluing, and $C^1$ antiderivative curves.
- [`PortHamiltonian.lean`](Papers/arxiv_2406_01303/PortHamiltonian.lean) — **Section 4.1**: finite-dimensional dissipative
  port-Hamiltonian systems on $\mathbb{R}^n$, differential power balance and passivity, the
  enclosing time-varying Hamiltonian sheaf $\mathfrak{B}$ and interface machine, the closed-system
  monomorphism $A : \mathfrak{B}_0 \hookrightarrow \mathfrak{B}$, the theorem that every
  port-Hamiltonian system is a port-controlled dissipative Hamiltonian system, and the planar
  damped/undamped mass-spring witness.
- [`PortMetriplectic.lean`](Papers/arxiv_2406_01303/PortMetriplectic.lean) — **Section 4.2 (Definitions 4.1–4.2)**: closed
  metriplectic systems with energy conservation (First Law) and nonnegative entropy production
  (Second Law), port-metriplectic systems with reversible energy balance $\dot{H} = \langle y, u
  \rangle$ and the Clausius–Duhem inequality $\dot{S} \ge \langle y, \tau \rangle$, the enclosing
  time-varying metriplectic sheaf and interface machine, the theorem that every port-metriplectic
  system is a port-controlled metriplectic system, and a coupled 3-state, 2-port thermo-mechanical
  oscillator witness.
