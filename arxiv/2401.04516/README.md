# Hyers-Ulam Stability for Finite-Dimensional Nonautonomous Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Davor Dragičević, *Hyers-Ulam stability for finite-dimensional
nonautonomous dynamics* (`arXiv:2401.04516v1`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing
Davor Dragičević, *Hyers-Ulam stability for finite-dimensional nonautonomous dynamics*
(`arXiv:2401.04516v1`), together with compiling counterexamples and amended statements in
`Papers/arxiv_2401_04516/`.

### 1. Direct-sum vs. non-direct sum in Lemma 7 (Equation (28), `main.tex:515–520`)

- **Source statement**: In the proof of Theorem 3, $(a) \implies (b)$, Lemma 7
  (Equation (28), `main.tex:515–520`) states under continuous-time Hyers–Ulam stability alone that
  $$\mathbb{R}^d = \mathcal{S} \oplus \mathcal{U},$$
  where $\mathcal{S} = \{v \in \mathbb{R}^d : \sup_{t \ge 0} |T(t, 0)v| < +\infty\}$ and
  $\mathcal{U} = \{v \in \mathbb{R}^d : \sup_{t \le 0} |T(t, 0)v| < +\infty\}$.
- **Note**: The proof in `main.tex:521–538` establishes $\mathbb{R}^d = \mathcal{S} +
  \mathcal{U}$ (`main.tex:536`), which is all that is required in `main.tex:556–559` to choose
  complementary subspaces $Z \subseteq \mathcal{U}$ with $\mathbb{R}^d = \mathcal{S} \oplus Z$
  and $Z' \subseteq \mathcal{S}$ with $\mathbb{R}^d = Z' \oplus \mathcal{U}$. Without uniqueness
  in the Hyers–Ulam stability definition, $\mathcal{S} \cap \mathcal{U}$ can be nontrivial (the
  non-trivial bounded solutions of $x' = A(t)x$ on $\mathbb{R}$), so $\mathcal{S} + \mathcal{U}$
  need not be direct.
- **Counterexample**: Consider $d = 1$ (`EuclideanSpace ℝ (Fin 1)`) and $A(t) = -\tanh(t)\,
  \mathrm{Id}$ (`tanhNegGen` in `Papers/arxiv_2401_04516/ContinuousExamples.lean`). Its evolution
  family is $T(t, s) = (\cosh s / \cosh t)\, \mathrm{Id}$ (`linearODEEvol_tanhNegGen`), which is
  bounded by $1$ on all of $\mathbb{R}$ (`contStableSubspace_tanhNegGen_eq_top_and_contUnstableSubspace_eq_top`),
  so $\mathcal{S} = \mathcal{U} = \mathbb{R}^1$ and $\mathcal{S} \cap \mathcal{U} \neq \{0\}$,
  while $x' = -\tanh(t)x$ is Hyers–Ulam stable with constant $L = 1$
  (`isContHyersUlamStableWith_tanhNegGen`) and admits an exponential (hence summable) trichotomy
  (`hasContExpTrichotomy_tanhNegGen`). Theorem
  `not_isCompl_contStableSubspace_contUnstableSubspace_tanhNegGen` packages this disproof.
- **Formalization**: `contStableSubspace_sup_contUnstableSubspace_eq_top` in
  `Papers/arxiv_2401_04516/ContinuousDefs.lean` proves $E = \mathcal{S} + \mathcal{U}$ under
  Hyers–Ulam stability, from which `exists_le_isCompl_of_sup_eq_top` extracts complements
  $Z \subseteq \mathcal{U}$ and $Z' \subseteq \mathcal{S}$ in `ContinuousTheorems.lean`; under
  Hyers–Ulam stability with uniqueness, `isCompl_contStableSubspace_contUnstableSubspace_of_unique`
  proves the direct-sum decomposition $E = \mathcal{S} \oplus \mathcal{U}$.

### 2. Complementary projection in the backward uniform bound (`main.tex:562`)

- **Source statement**: At the beginning of the proof of Theorem 3, $(b) \implies (a)$
  (`main.tex:562`), the text states that under a summable trichotomy there exists $N \ge 1$ such
  that $\|T(t, 0) P^+(0)\| \le N$ for $t \ge 0$ and $\|T(t, 0) P^-(0)\| \le N$ for $t \le 0$.
- **Note**: For a summable dichotomy on $\mathbb{R}^- = (-\infty, 0]$ with projections
  $P^-(t)$, the integral bound in Equation (21) controls
  $\int_t^0 \|T(t, s)(\mathrm{Id} - P^-(s))\|\, ds$ for $t \le 0$, so Coppel's bound
  (`norm_linearODEEvol_comp_id_sub_proj_le_of_summableDichotomyOn`) yields
  $\|T(t, 0)(\mathrm{Id} - P^-(0))\| \le N$ for $t \le 0$ (which is precisely the bound applied
  in `main.tex:576` to $x_1(0) \in \ker P^+(0) \subseteq \ker P^-(0) =
  \mathrm{Im}(\mathrm{Id} - P^-(0))$), whereas $\|T(t, 0) P^-(0)\|$ can grow unboundedly as
  $t \to -\infty$.
- **Counterexample**: Consider $d = 1$ (`EuclideanSpace ℝ (Fin 1)`) and $A(t) = -\mathrm{Id}$
  (`negIdGen` in `Papers/arxiv_2401_04516/ContinuousExamples.lean`) with $P^+(t) = P^-(t) =
  \mathrm{Id}$. This system admits a summable trichotomy (`hasSummableTrichotomy_negIdGen`), yet
  $T(t, 0) P^-(0) = e^{-t}\,\mathrm{Id}$ satisfies $\|T(t, 0) P^-(0)\| = e^{-t} \to +\infty$ as
  $t \to -\infty$ (`not_bdd_linearODEEvol_comp_proj_neg_negIdGen`, bundled in
  `negIdGen_trichotomy_unbounded_proj_neg`).
- **Formalization**: `ContinuousDefs.lean` proves
  `norm_linearODEEvol_comp_id_sub_proj_le_of_summableDichotomyOn` ($\|T(t, 0)(\mathrm{Id} - P^-(0))\| \le N$
  for $t \le 0$), and `ContinuousTheorems.lean` applies it in `trichotomy_fwd_part` using
  $x_1(0) \in \ker P^+(0) \subseteq \ker P^-(0)$.

## Source & Attribution

- **Title**: *Hyers-Ulam stability for finite-dimensional nonautonomous dynamics*
- **Author(s)**: Davor Dragičević
- **Copyright**: Copyright © 2024 Davor Dragičević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04516 (`arXiv:2401.04516v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, remarks, auxiliary lemmas, counterexamples, and main
theorems of `arXiv:2401.04516v1` in both discrete and continuous time:

1. **Discrete-time dynamics** ($x_{n+1} = A_n x_n$, $n \in \mathbb{Z}$, with possibly
   non-invertible operators $A_n$):
   - Characterization of Hyers–Ulam stability via discrete exponential trichotomy under uniqueness
     of bounded backward solutions starting at $x_0 = 0$ (Theorem 1).
   - Necessity of the backward-uniqueness assumption via an explicit 1D piecewise-constant
     example (Example 1).
   - Characterization of Hyers–Ulam stability with uniqueness via discrete exponential dichotomy
     on $\mathbb{Z}$ (Theorem 2).
2. **Continuous-time dynamics** ($x'(t) = A(t)x(t)$, $t \in \mathbb{R}$, with continuous
   $t \mapsto A(t)$ and no bounded-growth assumption):
   - Characterization of Hyers–Ulam stability via summable trichotomy (Theorem 3).
   - Separation between summable dichotomy and exponential dichotomy on $[0, \infty)$ via
     Coppel's equation $x' = (\phi'(t)/\phi(t) - 1)x$ (Remark 4, Equation (24)).
   - Characterization of Hyers–Ulam stability with uniqueness via global summable dichotomy on
     $\mathbb{R}$ (Theorem 4).

## Scope & Formalization Notes

- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Carrier generality**: Following Section 2 (`main.tex:76`), results are formalized over an
  arbitrary finite-dimensional real normed space `{E: Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]` (with operator norm on `E →L[ℝ] E`), specializing
  directly to $\mathbb{R}^d$ equipped with any norm.
- **Formalization notes**: Two minor statement discrepancies in `arXiv:2401.04516v1` (the direct-sum
  notation $\mathcal{S} \oplus \mathcal{U}$ vs. $\mathcal{S} + \mathcal{U}$ in Lemma 7 / Equation (28)
  without uniqueness, and $P^-(0)$ vs. $\mathrm{Id} - P^-(0)$ in the backward uniform bound in the
  proof of Theorem 3 at `main.tex:562`) are documented with compiling counterexamples and amended
  statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2401_04516.lean`](Papers/arxiv_2401_04516/) | Top-level umbrella re-exporting all discrete and continuous modules |
| [`DiscreteDefs.lean`](Papers/arxiv_2401_04516/DiscreteDefs.lean) | Discrete cocycle, Hyers–Ulam stability (with/without uniqueness), exponential dichotomy/trichotomy, Remarks 1–2, Lemmas 1–3, Example 1 |
| [`DiscreteAdmissibility.lean`](Papers/arxiv_2401_04516/DiscreteAdmissibility.lean) | Unique bounded inhomogeneous solvability on $\mathbb{Z}^+$ (Lemma 4) and $\mathbb{Z}^-$ (Lemma 5), exponential-decay helpers, closed-graph Green operator |
| [`DiscreteForwardDichotomy.lean`](Papers/arxiv_2401_04516/DiscreteForwardDichotomy.lean) | Forward half-line admissibility to exponential dichotomy on $\mathbb{Z}^+$ |
| [`DiscreteBackwardDichotomy.lean`](Papers/arxiv_2401_04516/DiscreteBackwardDichotomy.lean) | Backward half-line admissibility to exponential dichotomy on $\mathbb{Z}^-$ |
| [`DiscreteTheorems.lean`](Papers/arxiv_2401_04516/DiscreteTheorems.lean) | Sufficiency of exponential trichotomy for Hyers–Ulam stability, Theorem 1, Theorem 2 |
| [`ContinuousDefs.lean`](Papers/arxiv_2401_04516/ContinuousDefs.lean) | Linear ODE propagators, variation of constants, continuous Hyers–Ulam stability, summable/exponential dichotomies & trichotomies, Coppel's inequality, Remark 5, Lemmas 6–8 |
| [`ContinuousAdmissibility.lean`](Papers/arxiv_2401_04516/ContinuousAdmissibility.lean) | Half-line bounded Green operators, time-reversal symmetries, Coppel's half-line admissibility theorem on $[0, \infty)$ and $(-\infty, 0]$ |
| [`ContinuousTheorems.lean`](Papers/arxiv_2401_04516/ContinuousTheorems.lean) | Lemma 9, Theorem 3, global dichotomy gluing, Theorem 4 |
| [`ContinuousExamples.lean`](Papers/arxiv_2401_04516/ContinuousExamples.lean) | Coppel's example (Equation (24)), 2D hyperbolic saddle witness (`saddleGen`), and formalization note counterexamples (`tanhNegGen`, `negIdGen`) |

## Main Results & Source Correspondence

| Source Reference | Lean Declaration | Module |
|:--- |:--- |:--- |
| Definitions 1–2 | `IsDiscreteHyersUlamStable`, `IsDiscreteHyersUlamStableUnique` | `DiscreteDefs.lean` |
| Definitions 3–4 (Equation (6)) | `AdmitsDiscreteExpDichotomyOn`, `AdmitsDiscreteExpTrichotomy` | `DiscreteDefs.lean` |
| Remark 2 | `HasDiscreteExpDichotomyOn.range_proj_eq_boundedForward`, `HasDiscreteExpDichotomyOn.ker_proj_eq_boundedBackward` | `DiscreteDefs.lean` |
| Lemmas 1–2 | `exists_inhomogeneous_ge_neg_of_hyersUlam`, `exists_bounded_inhomogeneous_of_hyersUlam` | `DiscreteDefs.lean` |
| Lemma 3 (Equation (14)) | `discreteStableSubspace_sup_discreteUnstableSubspace_eq_top` | `DiscreteDefs.lean` |
| Lemmas 4–5 | `existsUnique_bounded_inhomogeneous_Ici_of_isCompl`, `existsUnique_bounded_inhomogeneous_Iic_of_isCompl` | `DiscreteAdmissibility.lean` |
| Half-line dichotomy bridges (Henry Cors. 1.10–1.11) | `hasDiscreteExpDichotomyOn_Ici_of_isCompl`, `hasDiscreteExpDichotomyOn_Iic_of_isCompl` | `DiscreteForwardDichotomy.lean`, `DiscreteBackwardDichotomy.lean` |
| Theorem 1 | `isDiscreteHyersUlamStable_iff_admitsDiscreteExpTrichotomy` | `DiscreteTheorems.lean` |
| Example 1 | `isDiscreteHyersUlamStable_example1Op`, `not_admitsDiscreteExpTrichotomy_example1Op` | `DiscreteDefs.lean` |
| Theorem 2 | `isDiscreteHyersUlamStableUnique_iff_admitsDiscreteExpDichotomyOn_univ` | `DiscreteTheorems.lean` |
| Definition 5 | `IsContHyersUlamStable`, `IsContHyersUlamStableUnique` | `ContinuousDefs.lean` |
| Definitions 6–7 (Equations (21) & (25)) | `AdmitsSummableDichotomyOn`, `AdmitsSummableTrichotomy` | `ContinuousDefs.lean` |
| Remark 4 (Equation (24)) | `hasSummableDichotomyOn_coppelGen`, `not_admitsContExpDichotomyOn_coppelGen` | `ContinuousExamples.lean` |
| Remark 5 | `range_proj_zero_eq_contStableSubspace`, `ker_proj_zero_eq_contUnstableSubspace` | `ContinuousDefs.lean` |
| Lemmas 6–8 | `exists_bounded_inhomogeneous_of_contHyersUlam`, `contStableSubspace_sup_contUnstableSubspace_eq_top`, `exists_bounded_inhomogeneous_Ici_of_contHyersUlam`, `exists_bounded_inhomogeneous_Iic_of_contHyersUlam` | `ContinuousDefs.lean` |
| Coppel's half-line admissibility theorem | `hasSummableDichotomyOn_Ici_of_contHyersUlam`, `hasSummableDichotomyOn_Iic_of_contHyersUlam` | `ContinuousAdmissibility.lean` |
| Lemma 9 | `exists_bounded_inhomogeneous_of_summableTrichotomy` | `ContinuousTheorems.lean` |
| Theorem 3 | `isContHyersUlamStable_iff_admitsSummableTrichotomy` | `ContinuousTheorems.lean` |
| Theorem 4 | `isContHyersUlamStableUnique_iff_admitsSummableDichotomyOn_univ` | `ContinuousTheorems.lean` |
