# Formalization of `arXiv:2408.10598v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex`
(`arXiv:2408.10598v3`, *Ann. Phys.* 478, 170033 (2025)). Each discrepancy is localized and
repaired in the main formalization, with compiling counterexamples and compatibility theorems
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv_2408_10598/Errata.lean`.

1. **Missing $1/S^2$ factor in Eqs. (3.10b)–(3.10c) (`\label{BAEgeneqs2}`, `main.tex:354–355`)**
   - *Source text*: Eq. (3.7) (`\label{eq332}`, `main.tex:318`) writes the lower-degree terms as
     $(\xi_2 r^2 + \frac{\xi_1}{S^2} r + \frac{\xi_0}{S^2}) \mathcal{R}_{1,n}(r)$, whereas
     Eqs. (3.10b)–(3.10c) (`main.tex:354–355`) omit the $1/S^2$ divisor on $\xi_1$ and $\xi_0$.
   - *Repair*: `IsCorrectedBetheEquations` (`Papers/arxiv_2408_10598/ZhangPolynomial.lean`) uses
     $\xi_1 / S^2$ and $\xi_0 / S^2$, which matches Eq. (3.7) (`zhangPolyOp_bethePoly_eq_zero_iff`)
     and agrees with Eqs. (3.14a–b) (`isCorrectedBetheEquations_iff_vwExpr`).
   - *Counterexample*: `Papers.arxiv_2408_10598.erratum1_n1_solution_valid` constructs an
     explicit $n = 1$ bound-state solution ($\alpha = 1/2$, $\cos 2\eta = 4/5$, $\sin 2\eta = 3/5$,
     $\varepsilon_1 = 3/5$, $a = 44/7$, $b = 428/35$, $u = -1$, $v = 45/16$, $w = -225/64$,
     $r_1 = 15/4$) satisfying Eq. (2.5), Eq. (2.10), Eq. (3.2), `IsCorrectedBetheEquations`,
     `IsBetheRootSystem`, and $L^2((0,\infty))$ normalizability; on this solution,
     `Papers.arxiv_2408_10598.erratum1_printedBetheEquations_counterexample` proves that the
     printed Eqs. (3.10b)–(3.10c) (`PrintedBetheEquations`) give nonzero residuals $96/25$ and
     $-36/5$.

2. **Typographical factor `c` in $\mathcal{P}$ below Eq. (3.14b) (`main.tex:398`)**
   - *Source text*: The display for $\mathcal{P}$ at `main.tex:398` prints
     $(n+1) S \sqrt{\alpha^2 (b - a c C)^2 / S^2} (3 S - 2 \alpha u (b - a C))$ instead of
     $(b - a C)$ inside the square root.
   - *Repair*: `potentialVExpr` (`Papers/arxiv_2408_10598/GeneralSolution.lean`) uses `b - a * C`,
     matching Eq. (3.10b), Eq. (3.19a) at $n = 0$, and Eq. (3.22a) at $n = 1$.
   - *Counterexample*: `Papers.arxiv_2408_10598.erratum2_printedPotentialVExpr_counterexample`
     proves that `potentialVExpr` recovers $v = 45/16$ on the $n = 1$ witness above, while the
     printed expression (`printedPotentialVExpr`) disagrees with $45/16$ both at $c = 1/\alpha = 2$
     (from `main.tex:218`) and at $c = 0$.

3. **Sign conditions $u, v, w < 0$ (Eq. 3.1, `main.tex:269`) and $\beta < 0$ (`main.tex:296`)**
   - *Source text*: Eq. (3.1) states $u, v, w < 0$ and `main.tex:296` states $\lambda, \beta, \gamma < 0$
     with $\delta > 0$. Because $\beta = -(v/w)\sigma$ with $\sigma > 0$, $v < 0$ and $w < 0$
     would force $\beta < 0$.
   - *Incompatibility and scope*:
     - For $n = 1$, `Papers.arxiv_2408_10598.no_neg_v_for_first_excited_bethe` proves that for
       any nonzero $\alpha, S, b - aC, r_1$ with $u < 0$, $w < 0$, and $\varepsilon^2 \le 1$, any
       solution of the $n = 1$ Bethe equations forces $v > 0$ and $\beta > 0$ (witnessed by
       `firstExcitedState_witness` with $v = 45/16 > 0$).
     - For $n = 0$ with $\alpha S (b - a C) > 0$, `Papers.arxiv_2408_10598.pos_v_of_ground_state_pos_k`
       likewise proves that any $n = 0$ Bethe solution with $u < 0, w < 0, \varepsilon^2 \le 1$
       forces $v > 0$ and $\beta > 0$ (witnessed by `erratum3_ground_state_pos_v_witness` and
       `groundState_posBranch_witness`).
     - When $\alpha (b - a C) / S < 0$ at $n = 0$,
       `Papers.arxiv_2408_10598.erratum3_ground_state_neg_signs_zero_denom` exhibits a genuine
       $L^2((0,\infty))$ ODE solution with $u, v, w < 0$ and $\beta < 0$ for which the denominators
       in Eqs. (3.14a–b) and (3.19a–b) evaluate to $0$.
   - *Repair*: `BetheAnsatz.lean`, `GeneralSolution.lean`, and `SpecialStates.lean` avoid
     requiring $v < 0$ or $\beta < 0$ globally (`tendsto_generalWavefunction_nhdsGT_zero` and
     `generalWavefunction_memLp_two` hold for every $\beta \in \mathbb{R}$ because $\gamma < 0$
     dominates $\gamma/r^2 + \beta/r$ as $r \to 0^+$), while proving `ansatzBeta_neg` whenever
     $v < 0$ and $w < 0$.

4. **Pure Coulomb formulas Eqs. (3.24)–(3.25) off the vanishing locus (`\label{ABv01}`, `main.tex:499–516`)**
   - *Source text*: At $n = 0$, Eqs. (3.19a–b) give $v = w = 0$ along $(b - aC)\alpha = 3S/(2u)$.
     Substituting this relation into only one factor of $\mathcal{A}$ and $\mathcal{B}$ in
     `main.tex:501–504` produces Eqs. (3.24)–(3.25), retaining $\mathcal{F} = 3S - 2\alpha u(b-aC)$.
   - *Clarification and counterexamples*: On the locus $(b - aC)\alpha = 3S/(2u)$ (equivalently
     $\mathcal{F} = 0$), Eqs. (3.24)–(3.25) agree with `auxA`, `auxB`, `groundEnergy`, and the
     Coulomb ODE indicial relation (`coulombAuxA_eq_auxA_of_locus`, `coulombAuxB_eq_auxB_of_locus`,
     `coulombEnergy_eq_groundEnergy_of_locus`, `isReducedDiracEq_coulombEnergy` in
     `SpecialStates.lean`), while `groundPotentialV_eq_zero_of_locus` and `groundPotentialW_zero`
     vanish whenever the Eqs. (3.19a–b) denominators are nonzero (e.g. `coulomb_posU_witness` for
     $u > 0$, whereas those denominators hit $0/0$ for $u < 0$ such as `coulomb_negU_witness`).
     Away from that locus, `coulomb_indicial_iff_param_relation` and the
     counterexamples `erratum4_coulomb_aux_and_indicial_counterexample`,
     `erratum4_coulomb_neg_u_energy_counterexample`, and
     `erratum4_coulomb_unit_energy_counterexample` (`Errata.lean`) show that Eqs. (3.24)–(3.25)
     differ from `auxA`, `auxB`, and `generalEnergy`, and violate the Coulomb ODE indicial relation.

5. **Infinite summation upper limit in Eq. (A.6) (`main.tex:602`)**
   - *Source text*: Eq. (A.6) prints $\mathcal{L}(f^{(n)}(t)) = s^n F(s) - \sum_{k=1}^{\infty} s^{n-k} f^{(k-1)}(0^-)$.
   - *Repair*: `laplaceTransform_iteratedDeriv` (`Papers/arxiv_2408_10598/Appendix.lean`) formalizes
     the exact unilateral Laplace derivative identity with finite upper limit $\sum_{k=1}^{n} s^{n-k} f^{(k-1)}(0^+)$.
   - *Counterexamples*: On $f(t) = e^{-t}$ and $n = 1$,
     `Papers.arxiv_2408_10598.erratum5_laplace_deriv_s_half` proves that the infinite tail
     diverges at $s = 1/2$, while `Papers.arxiv_2408_10598.erratum5_laplace_deriv_s_two` proves
     that at $s = 2$ the infinite series converges to $2/3$, giving $2 F(2) - 2/3 = 0 \neq -1/3 = \mathcal{L}(f')(2)$.

## Source & Attribution

- **Title**: *Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational Field*
- **Author(s)**: M. Baradaran, L. M. Nieto, S. Zarrinkamar
- **Copyright**: Copyright © 2025 M. Baradaran, L. M. Nieto, S. Zarrinkamar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10598 (`arXiv:2408.10598v3`); DOI: https://doi.org/10.1016/j.aop.2025.170033; Ann. Phys. 478, 170033 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, algebraic and analytic reductions,
Bethe-ansatz solvability characterizations, special-state specializations, normalizability proofs,
and appendix obstruction arguments in `main.tex` (`arXiv:2408.10598v3`).
All declarations live inside `namespace Papers.arxiv_2408_10598` and compile with zero `sorry`
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external axiomatized theorems.

- **Section 2 (Curved spacetime Dirac system, Eqs. 2.2–2.10)**: Constructs the diagonal metric
  $g_{\mu\nu} = \mathrm{diag}(e^{2f(r)}, -e^{2g(r)}, -r^2, -r^2 \sin^2\theta)$ as a smooth
  $(3,1)$-Lorentzian `TauCeti.Manifold.ContMDiffNondegenerateMetric`, the spinor spherical harmonics
  $\mathcal{Y}_l^{j=l\pm 1/2, m}$ on `SphericalHarmonic.sphericalHarmonic` (using integer shift
  `mShift : ℤ` with $m = m_{\mathrm{shift}} - 1/2$, noting that Eq. (2.3) prints $|m|$ where
  signed $m$ enters Eq. (2.4)), and the $SU(2)$ rotation $U'(\eta) = \exp(i\eta\sigma_2)$ via
  `NormedSpace.exp` and `TauCeti.pauli`. (In Section 2, the separation from the 4D covariant Dirac
  equation (2.1) to the radial first-order system (2.5) is cited by the paper to de Oliveira and
  Schmidt; starting from Eq. (2.5), the equivalence chain through Eqs. (2.6), (2.8)–(2.9), and
  (2.10) is proved in full.)
- **Section 3 (Bethe-ansatz solutions, Eqs. 3.1–3.25)**: Proves the equivalence from Eq. (2.10)
  to Eq. (3.2), the Riccati equation for $\Delta'(r)$ via `ODE.IsRiccatiSolOn`, the gauge
  reduction to Zhang's equation (3.7), the polynomial Bethe-ansatz characterization on $\mathbb{R}[X]$
  (with the corrected $1/S^2$ factors in Eqs. 3.10b–c), the closed-form energy $\epsilon_n$
  (Eqs. 3.12–3.13) and potential constraints (Eqs. 3.14a–b with corrected $\mathcal{P}$ factor
  `b - a * C`), end-to-end solutions back to Eqs. (3.2), (2.10), and (2.5), boundary decay at $0^+$
  and $\infty$, $L^2((0, \infty))$ `MemLp 2` membership, the specializations for $n = 0$ (Section 3.2),
  $n = 1$ (Section 3.3), and the Coulomb case $v = w = 0$ on the locus $(b - aC)\alpha = 3S/(2u)$
  (Section 3.4), together with explicit non-vacuity witnesses for $n = 0$ (both sign branches),
  $n = 1$, and Coulomb $u = \pm 1$.
- **Section 4 (Concluding remarks)**: Prose summary in the source paper; introduces no additional
  mathematical claims.
- **Appendix A (Unsolvability by other approaches, Eqs. A.1–A.6)**: Formalizes the doubly confluent
  Heun reduction when $w = 0$ (Appendix A.1), the $\mathfrak{sl}(2)$ Lie-algebraic QES representation
  via Mathlib's `IsSl2Triple` and the non-expressibility proof for bound states $|\epsilon| < 1$
  (Appendix A.2), and the unilateral Laplace transform derivative/power laws (finite sum up to $n$)
  plus the third-order ODE escalation in $s$-space (Appendix A.3).
- **Statement discrepancies and repairs (`## Formalization Notes`)**: Five minor typographical/scope
  discrepancies in `main.tex` are amended in the main modules and witnessed by compiling
  counterexamples in `Errata.lean` (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2408_10598.lean`: Umbrella module re-exporting all submodules below.
- `Papers/arxiv_2408_10598/Basic.lean`: Pauli matrices, $U'(\eta) = \exp(i\eta\sigma_2)$,
  Lorentzian curved-spacetime metric (Eq. 2.2), spinor spherical harmonics (Eq. 2.4), separable
  spinor ansatz (Eq. 2.3), and quantum-corrected potential $z(r)$ (Eq. 3.1).
- `Papers/arxiv_2408_10598/RadialReduction.lean`: Gauge field $A_r(r)$ and equivalences between
  Eqs. (2.5), (2.6), (2.8)–(2.9), and (2.10), plus a direct Coulomb ODE check.
- `Papers/arxiv_2408_10598/BetheAnsatz.lean`: Eqs. (3.2)–(3.3), ansatz exponents (Eqs. 3.4–3.6),
  `ODE.IsRiccatiSolOn` verification, and gauge equivalence to Zhang's Eq. (3.7).
- `Papers/arxiv_2408_10598/ZhangPolynomial.lean`: Differential operator `zhangPolyOp`, monic root
  product `bethePoly` (Eq. 3.9), and exact equivalence to Eqs. (3.10a), corrected (3.10b)–(3.10c),
  and (3.11).
- `Papers/arxiv_2408_10598/GeneralSolution.lean`: General energy formula (Eqs. 3.12–3.13),
  potential constraints (Eqs. 3.14a–b), wavefunction (Eq. 3.15), explicit Bethe root system
  (Eq. 3.16), end-to-end solution theorems, decay at $0^+$ and $\infty$, and $L^2((0, \infty))$
  normalizability.
- `Papers/arxiv_2408_10598/SpecialStates.lean`: Ground state ($n = 0$), first excited state
  ($n = 1$), Coulomb limit ($v = w = 0$), and concrete non-vacuity witnesses.
- `Papers/arxiv_2408_10598/Appendix.lean`: Appendix A.1 (doubly confluent Heun), Appendix A.2
  (`IsSl2Triple` QES obstruction), and Appendix A.3 (Laplace transform laws and order escalation).
- `Papers/arxiv_2408_10598/Errata.lean`: Compiling counterexamples and structural theorems for
  the source discrepancies documented in `## Formalization Notes`.
- `## Formalization Notes`: Detailed correspondence of source discrepancies, repairs, and
  counterexample declarations.
