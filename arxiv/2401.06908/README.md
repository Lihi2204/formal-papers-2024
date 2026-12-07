# Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading to MEC

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (verified under standard Lean axioms) of the analytical communication models,
resource allocation formulations, and convexity theorems (Lemmas 1–3) from Pavel Mach, Zdenek
Becvar, and Mohammadsaleh Nikooroo, *"Multi-hop Relaying with Mixed Half and Full Duplex Relays
for Offloading to MEC"* (`arXiv:2401.06908v1`).

## Source & Attribution

- **Title**: *Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading to MEC*
- **Author(s)**: Pavel Mach, Zdenek Becvar, Mohammadsaleh Nikooroo
- **Copyright**: Copyright © 2024 Pavel Mach, Zdenek Becvar, Mohammadsaleh Nikooroo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06908 (`arXiv:2401.06908v1`); Paper presented at IEEE GLOBECOM Workshop 2023 (4th Workshop on Emerging Topics in 6G Communications)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all mathematical definitions, algebraic reductions, and convexity theorems
in Sections II, III, and IV of `arXiv:2401.06908v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **System Model & General Resource Allocation (Sections II–III)**:
   - Shannon capacities $C_n^{hd}$, $C_n^{fd_o}$, $C_1^{fd_s}$, and $C_2^{fd_s}$ under noise
     spectral density $\sigma$, background interference $I_b$, self-interference $p_2 g_{1,1}$, and
     cross-hop interference $p_1 g_{1,2}$ (Eqs. (1), (6), (7)).
   - Exact equivalence between link capacity targets $C_n^{hd} = D/t_n$ (and $D/t_n \le C_n^{hd}$)
     and closed-form transmit power expressions $p_n = \frac{b_n(\sigma + I_b)}{g_n}(2^{D/(t_n b_n)} - 1)$
     (Eq. (12)).
   - Half-duplex, full-duplex orthogonal-bandwidth, and full-duplex shared-bandwidth communication
     delays and sum transmission energies (Eqs. (2)–(5), (8)–(9)), MEC server processing delay
     $t^{cp} = c D / F_M$ (Eq. (10)), and convexity of the general $N$-hop constraint set `(P0)`
     (Eq. (11)).
2. **HD+HD Relaying & Lemma 1 (Section IV.A)**:
   - Strict decrease of per-hop energy $E_n^{hd}(t_n, b_n)$ in bandwidth $b_n > 0$ and optimality of
     full bandwidth allocation $b_n = B_{\max}$ in `(P1)` (Eqs. (13)–(14)).
   - Linear equivalence $t_n^{hd} \ge \frac{D}{B_{\max}\log_2(1 + g_n P_{\max}/K_n)}$ of the peak
     power bound $p_n \le P_{\max}$ (Eq. (16)).
   - Positive definiteness of the $3 \times 3$ diagonal Hessian matrix $H$ (Eq. (15)) and strict
     convexity and convexity of the objective and feasible set of `(P1)` (**Lemma 1**).
3. **HD+FD--Orthogonal Relaying & Lemma 2 (Section IV.B)**:
   - Optimality of first-hop bandwidth $b_1 = B_{\max}$ and reduced four-variable formulation `(P2)`
     in $(t_1^{hd}, t_2^{fd_o}, b_2, b_3)$ (Eqs. (17)–(18)).
   - Positive definiteness of the $2 \times 2$ Hessian quadratic form of $(t_2, b_2) \mapsto E_2^{fd_o}$
     for all $(t_2, b_2) \in (0, \infty)^2$ (Eqs. (19)–(22), proved globally for all $t_2 b_2 > 0$
     via $e^x(2x^2 - x + 1) > 1$ for $x = D\ln 2 / (t_2 b_2) > 0$), joint strict convexity of the
     objective and nonlinear power constraints $p_n(t_n, b_n) \le P_{\max}$, and convexity of the
     feasible set of `(P2)` (**Lemma 2**).
4. **HD+FD--Shared Relaying & Lemma 3 (Section IV.C)**:
   - Algebraic equivalence between the coupled SINR power equations (Eqs. (23)–(24)) and the
     decoupled closed-form powers $p_2, p_3$ (Eq. (25)), together with the exact interference
     stability characterization $\beta \Gamma^2 < 1 \iff (p_2 > 0 \land p_3 > 0)$.
   - Factorization of $E_2^{fd_s}$ and $E_3^{fd_s}$ into three positive, decreasing, convex factors
     on the stability domain $\beta \Gamma(t_2)^2 < 1$, proving convexity of the objective and
     feasible set of `(P3)` (**Lemma 3**).
   - Concrete intended-domain feasibility witnesses for `(P1)`, `(P2)`, and `(P3)` evaluated at the
     6G/MEC physical parameter regime of Table I.

Section V ("Performance evaluation", Monte Carlo simulations over 200,000 random drops using CVX
and the COST 231 Hata path loss model) presents numerical benchmarks rather than deductive theorems
and is not formalized as theorem statements.

## Module Map

| Source Section / Item | Lean File | Key Declarations |
|:--- |:--- |:--- |
| Section II (`\label{II}`, Eqs. (1)–(10)) | [`Papers/arxiv_2401_06908/SystemModel.lean`](Papers/arxiv_2401_06908/SystemModel.lean) | `shannonCapacity`, `shannonCapacity_eq_div_iff`, `hdTotalDelay`, `totalEnergy`, `fdOrthoDelay`, `fdSharedCapacity₁`, `fdSharedCapacity₂`, `fdSharedDelay`, `mecComputeDelay` |
| Section III (`\label{III}`, Eq. (11) `(P0)`) | [`Papers/arxiv_2401_06908/SystemModel.lean`](Papers/arxiv_2401_06908/SystemModel.lean) | `IsGeneralFeasible`, `convex_isGeneralFeasible` |
| Analytic & Hessian Foundations | [`Papers/arxiv_2401_06908/ConvexCalculus.lean`](Papers/arxiv_2401_06908/ConvexCalculus.lean) | `rpowTwoDiv`, `mulRpowTwoDiv`, `fdOrthoHopQuadForm_pos`, `strictConvexOn_bivariateEnergy`, `strictConvexOn_bivariatePower`, `convexOn_mul_of_antitoneOn`, `strictConvexOn_mul_of_deriv2` |
| Section IV.A (`\label{IVa}`, Eqs. (12)–(16), Lemma 1) | [`Papers/arxiv_2401_06908/HalfDuplex.lean`](Papers/arxiv_2401_06908/HalfDuplex.lean) | `hdHopPower`, `hdHopEnergy_strictAntiOn_bandwidth`, `hdHopPower_le_iff_minSlotTime_le`, `hdHessianMatrix_posDef`, `lemma1_hdObjective_strictConvexOn`, `lemma1_hdObjective_convexOn`, `lemma1_hdFeasible_convex` |
| Section IV.B (`\label{IVb}`, Eqs. (17)–(22), Lemma 2) | [`Papers/arxiv_2401_06908/FdOrthogonal.lean`](Papers/arxiv_2401_06908/FdOrthogonal.lean) | `fdOrthoTotalEnergy`, `fdOrthoReducedEnergy_le_fdOrthoTotalEnergy`, `fdOrthoHopEnergy_strictConvexOn`, `lemma2_fdOrthoObjective_strictConvexOn`, `lemma2_fdOrthoObjective_convexOn`, `lemma2_fdOrthoPower_convexOn`, `lemma2_fdOrthoFeasible_convex` |
| Section IV.C (`\label{IVc}`, Eqs. (23)–(27), Lemma 3) | [`Papers/arxiv_2401_06908/FdShared.lean`](Papers/arxiv_2401_06908/FdShared.lean) | `fdSharedPower₂`, `fdSharedPower₃`, `fdSharedPower_solve_iff`, `fdSharedPower_pos_iff`, `lemma3_fdSharedHopEnergy₂_convexOn`, `lemma3_fdSharedHopEnergy₃_convexOn`, `lemma3_fdSharedObjective_convexOn`, `lemma3_fdSharedFeasible_convex`, `exists_intendedDomain_fdSharedFeasible` |
| Top-level export | [`Papers/arxiv_2401_06908.lean`](Papers/arxiv_2401_06908/) | Re-exports all five modules in `namespace Papers.arxiv_2401_06908` |
