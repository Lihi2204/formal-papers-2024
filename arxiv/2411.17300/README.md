# Locally Conformal Higher Order Lagrangian Dynamics (`arXiv:2411.17300v1`)

Lean 4 formalization of Serdar Çite and Oğul Esen, *Locally Conformal Higher Order Lagrangian Dynamics* (`arXiv:2411.17300v1`).

## Source & Attribution

- **Title**: *Locally Conformal Higher Order Lagrangian Dynamics*
- **Author(s)**: Serdar Çite, Oğul Esen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.17300 (`arXiv:2411.17300v1`); arXiv `math-ph` / `math.MP` (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, examples, and proofs across Sections 2–9 of `arXiv:2411.17300v1` are formalized inside `namespace Papers.arxiv_2411_17300` under standard Lean axioms.

## Section-to-Module Map

| Paper Section | Compiled TeX Labels | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |:--- |
| Section 2: Locally Conformally Symplectic Geometry | `\label{sec:lcs}`, `\label{LCSHE}` | `Papers/arxiv_2411_17300/LCSGeometry.lean` | Lichnerowicz–de Rham differential $d_\varphi$ (`ldrDeriv`, $d_\varphi^2 = 0$), LCS manifolds (`IsLCS`), LCS Hamiltonian vector fields (`IsLCSHamiltonianVectorField`), cotangent bundle LCS geometry (`cotangentLeeForm`, `cotangentLCSForm`), local-to-global conformal gluing, and Darboux coordinate LCS Hamilton equations (`lcsHamiltonEquations_iff`, Proposition 2.1). |
| Sections 3–5: First- and Second-Order Locally Conformal Lagrangian Dynamics | `\label{LCEL-sec}`, `\label{A-2}` | `Papers/arxiv_2411_17300/LowOrderLagrangian.lean` | Conformal Lagrangian rescaling, local Legendre transform, first-order LCEL equations (`locallyConformalEulerLagrange1_iff`, Proposition 3.1), second-order LCEL equations (`locallyConformalEulerLagrange2_iff`, Proposition 5.1), and trivial-factor and acceleration-independent reductions. |
| Section 7: Some Combinatorial Notations and Bell's Polynomials | `\label{sec:-Bell-}`, `\label{Phi-1}`–`\label{Phi-3}`, `\label{B-1}`–`\label{B-3}` | `Papers/arxiv_2411_17300/BellDerivatives.lean` | Conformal partial derivative tensors $\Phi_m$ (`phiTensor`, Examples 7.1–7.3), partial exponential Bell polynomials $B_{s,m}$ (`expBellPoly`, multinomial sum formula `expBellPoly_eq_sum_counts`), contracted Bell operators $\mathcal{B}_s$ (`conformalBell`), higher-order derivative identity `iteratedDeriv_exp_neg_comp`, and low-order expansions (Examples 7.4–7.6). |
| Sections 6 & 8: Locally Conformal Higher Order Euler–Lagrange Equations | `\label{sec:-Bell}`, `\label{3rd-ord-example}` | `Papers/arxiv_2411_17300/HigherOrderEulerLagrange.lean` | $n$-th order jet prolongation (`jetCurve`), $n$-th order variational integration-by-parts identity (`deriv_higherOrderAction_conformalLagrangianN`, `eulerLagrangeN_conformalLagrangianN_expanded`), main equivalence (`locallyConformalEulerLagrangeN_iff`, Proposition 8.1), and specializations for $n = 1, 2, 3$ (Examples 8.1–8.3). |
| Section 9: A Locally Conformal Chiral Oscillator | `\label{sec:examp}`, `\label{chiral-osc}` | `Papers/arxiv_2411_17300/ChiralOscillator.lean` | Punctured plane $Q = \mathbb{R}^2 \setminus \{0\}$, closed non-exact Lee $1$-form $\vartheta = 2\frac{x\,dy - y\,dx}{x^2 + y^2}$ (`isClosed_leeOneForm`, `not_exact_leeOneForm`), local polar primitive $\sigma_\alpha = 2\arctan(y/x)$, chiral oscillator Lagrangian (`chiralLagrangian`), locally conformal chiral oscillator equations (`locallyConformalEulerLagrange2_chiralOscillator_iff`), and non-degenerate trajectory witness (`chiralOscillator_polarWitness`). |
