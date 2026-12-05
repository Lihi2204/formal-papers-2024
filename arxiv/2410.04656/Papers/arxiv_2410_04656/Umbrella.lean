module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, "Nonuniform complete
   observability; preservation by output feedback and duality results", arXiv:2410.04656,
   https://arxiv.org/abs/2410.04656. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04656.ControllabilityKalman
public import Papers.arxiv_2410_04656.Defs
public import Papers.arxiv_2410_04656.DualityAndExample
public import Papers.arxiv_2410_04656.InputFeedback
public import Papers.arxiv_2410_04656.LinearObservability
public import Papers.arxiv_2410_04656.OutputFeedback
public import Papers.arxiv_2410_04656.TransitionMatrix
public import Papers.arxiv_2410_04656.UniquenessAndDuhamel

/-!
# Nonuniform Complete Observability; Preservation by Output Feedback and Duality Results

Root module exporting the Lean 4 formalization of Ignacio Huerta, *"Nonuniform complete
observability; preservation by output feedback and duality results"*, `arXiv:2410.04656v1`
(October 2024), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

* `Papers.arxiv_2410_04656.TransitionMatrix`: locally bounded measurable matrix regularity on
  $[0, +\infty)$ and Carathéodory state-transition matrix $\Phi_A(t, s)$ with cocycle, inverse,
  norm lower bound, and adjoint identity $\Phi_{-A^\top}(t, \tau) = \Phi_A(\tau, t)^\top$
  (`\eqref{Psi}`).
* `Papers.arxiv_2410_04656.UniquenessAndDuhamel`: Carathéodory integral uniqueness, constant
  exponential specialization, left/right Duhamel perturbation identities (`\eqref{SolucionA-KC}`),
  and Section 1 observability Gramians (`\eqref{gramianobservability}`, `\eqref{UCO}`).
* `Papers.arxiv_2410_04656.Defs`: class $\mathcal{B}$, nonuniform bounded growth,
  controllability Gramians $W$ and $K$, NUCC, nonuniform Kalman property, NUCO, uniform
  exponential stability, and uniform exponential detectability.
* `Papers.arxiv_2410_04656.LinearObservability`: Section 1 LTV/LTI observability Gramian
  positivity and invertibility criteria, $C^q$ derivative-matrix rank criterion, and UCO
  implications (`\eqref{LTIsystem1a}`–`\eqref{LTIsystem1b}`, Definition 1.1).
* `Papers.arxiv_2410_04656.ControllabilityKalman`: Section 2 unconditional directions between
  $W$, $K$, and the nonuniform Kalman property, smooth $1 \times 1$ counterexample for unbounded
  $\sigma_0(t)$, and repaired three-way equivalence under uniform $\bar{\sigma} > 0$
  (`\eqref{crec-acot}`).
* `Papers.arxiv_2410_04656.DualityAndExample`: Section 3 Remark 3.1 (a)–(c), Section 3.1
  duality between NUCO and NUCC (`\eqref{RelacionObsCont}`, Theorem 3.1 `\label{dualidad}`),
  Section 3.2 quantitative NUCO bounds under nonuniform bounded growth, and counterexamples to
  the literal $c_0^2, c_1^2$ and swapped exponent formulas.
* `Papers.arxiv_2410_04656.OutputFeedback`: Section 4.1 robustness of nonuniform bounded growth
  (Lemma 4.1 `\label{RobustezNUBG}`) and preservation of NUCO under output feedback
  $A \mapsto A - KC$ (Theorem 4.1 `\label{observableconK}`), plus Section 5 observer error decay
  and detectability (`\eqref{SistError}`, Definition 5.1).
* `Papers.arxiv_2410_04656.InputFeedback`: Section 4.2 preservation of NUCC under input
  feedback $A \mapsto A - BL$ (Theorem 4.2) and a non-degenerate `Fin 2` joint benchmark.
-/

public section

namespace Papers.arxiv_2410_04656

end Papers.arxiv_2410_04656
