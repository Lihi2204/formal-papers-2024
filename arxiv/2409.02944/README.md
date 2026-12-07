# Why and How the Definition of the Conformable Derivative in the Lower Terminal Should be Changed

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hristo Kiskinov, Milena Petkova, and Andrey Zahariev, *Why and How the Definition of the Conformable Derivative in the Lower Terminal Should be Changed* (`arXiv:2409.02944v1`), built on `Mathlib` and `PaperLib.Analysis.FractionalCalculus.Conformable`.

All definitions, propositions, lemmas, theorems, corollaries, and counterexamples in the preprint are formalized and proved completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two numerator-sign discrepancies in the printed quotient rules (`Theorem 2.5(iii)` and `Theorem 5.2(iii)`) are repaired and accompanied by explicit counterexamples, and an explicit local `IntervalIntegrable` hypothesis added to the fundamental theorem of conformable calculus (`Proposition 2.10`, `Proposition 2.11`, and `Theorem 5.5`) is documented in `## Formalization Notes`.

## Formalization Notes

Formalization notes for Hristo Kiskinov, Milena Petkova, and Andrey Zahariev, *Why and How the Definition of the Conformable Derivative in the Lower Terminal Should be Changed* (`arXiv:2409.02944v1`, `main.tex`). All results in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Sign Reversal in the Interior Conformable Quotient Rule (`Theorem 2.5(iii)`)

- **Location**: `main.tex`, Section 2 (`Preliminaries`), line 228 (`Theorem 2.5(iii)`).
- **Printed statement**: Under $\alpha \in (0, 1]$, $J \subset (a, \infty)$, and $f, g \in C_a^\alpha(J, \mathbb{R})$, item $(iii)$ writes
  $$T_a^\alpha(f g^{-1}) = \bigl(f\,T_a^\alpha g - g\,T_a^\alpha f\bigr)\,g^{-2}.$$
- **Note**: Because $T_a^\alpha h(t) = (t - a)^{1-\alpha} h'(t)$ on $(a, \infty)$, the ordinary quotient rule $(f/g)' = (g f' - f g') g^{-2}$ yields the opposite numerator sign:
  $$T_a^\alpha(f g^{-1})(t) = \bigl(g(t)\,T_a^\alpha f(t) - f(t)\,T_a^\alpha g(t)\bigr)\,g(t)^{-2} \qquad (g(t) \ne 0).$$
- **Formalized counterexample**: `Papers.arxiv_2409_02944.khalil_div_paper_sign_counterexample` in [`Papers/arxiv_2409_02944/ClassicalCalculus.lean`](Papers/arxiv_2409_02944/ClassicalCalculus.lean). Taking $a = 0$, any $\alpha \in (0, 1]$, $J = (0, \infty)$, $f(t) = t$, $g(t) = 1$, and $t = 1 \in J$, all hypotheses of `Theorem 2.5` hold ($f, g \in C_0^\alpha((0, \infty), \mathbb{R})$ and $g(1) = 1 \ne 0$), while
  $$T_0^\alpha(f g^{-1})(1) = T_0^\alpha(\mathrm{id})(1) = 1 \ne -1 = \bigl(f(1)\,T_0^\alpha g(1) - g(1)\,T_0^\alpha f(1)\bigr)\,g(1)^{-2}.$$
- **Amended formalization**: `Papers.arxiv_2409_02944.khalil_div` in [`Papers/arxiv_2409_02944/ClassicalCalculus.lean`](Papers/arxiv_2409_02944/ClassicalCalculus.lean) proves the corrected identity with the explicit nonvanishing hypothesis $g(t) \ne 0$.

### 2. Sign Reversal in the Extended Conformable Quotient Rule (`Theorem 5.2(iii)`)

- **Location**: `main.tex`, Section 5 (`Some Consequences`), line 516 (`Theorem 5.2(iii)`).
- **Printed statement**: Under $\alpha \in (0, 1]$, $J \subset [a, \infty)$, and $f, g \in C_a^\alpha(J, \mathbb{R})$, item $(iii)$ repeats the numerator order
  $$T_a^\alpha(f g^{-1}) = \bigl(f\,T_a^\alpha g - g\,T_a^\alpha f\bigr)\,g^{-2}.$$
- **Note**: For $t \in J \cap (a, \infty)$ (all $\alpha \in (0, 1]$) as well as for $t = a$ when $\alpha = 1$ (where $T_a^1 h(a) = h'_+(a)$), the numerator is $(g(t)\,T_a^\alpha f(t) - f(t)\,T_a^\alpha g(t))$, whereas for $t = a$ and $\alpha \in (0, 1)$ both sides vanish.
- **Formalized counterexample**: `Papers.arxiv_2409_02944.new_div_paper_sign_counterexample` in [`Papers/arxiv_2409_02944/ModifiedTerminal.lean`](Papers/arxiv_2409_02944/ModifiedTerminal.lean), showing on $a = 0$, $\alpha \in (0, 1]$, $f(t) = t$, $g(t) = 1$, and $t = 1$ that $T_0^\alpha(f g^{-1})(1) = 1 \ne -1$.
- **Amended formalization**: `Papers.arxiv_2409_02944.new_div` in [`Papers/arxiv_2409_02944/ModifiedTerminal.lean`](Papers/arxiv_2409_02944/ModifiedTerminal.lean) proves the corrected identity for all $t \in J \subseteq [a, \infty)$ with $g(t) \ne 0$.

### 3. Local Integrability Hypothesis in the Fundamental Theorem of Conformable Calculus (`Proposition 2.10`, `Proposition 2.11`, and `Theorem 5.5`)

- **Location**: `main.tex`, Section 2 (`Preliminaries`), `Proposition 2.10` (Eq. (4)) and `Proposition 2.11` (Eq. (5)); Section 5 (`Some Consequences`), `Theorem 5.5` (Eq. (7)).
- **Printed statements**: `Proposition 2.10`, `Proposition 2.11`, and `Theorem 5.5` assume $f \in C_a^\alpha((a, \infty), \mathbb{R})$ (or $f \in C_a^\alpha([a, \infty), \mathbb{R})$ in `Theorem 5.5`) for $\alpha \in (0, 1)$ and conclude $I_a^\alpha T_a^\alpha f(t_0) = f(t_0) - \lim_{t \to a+} f(t)$ (respectively $f(t_0) - f(a)$) for every $t_0 \in (a, \infty)$ by applying the fundamental theorem of calculus to $\int_{a+\varepsilon}^{t_0} f'(s)\,ds$ on each compact subinterval $[a+\varepsilon, t_0] \subset (a, t_0]$.
- **Note**: By `Corollary 2.7`, $f \in C_a^\alpha((a, \infty), \mathbb{R})$ is equivalent to ordinary differentiability of $f$ on $(a, \infty)$, and the integrand $(s - a)^{\alpha - 1} T_a^\alpha f(s)$ coincides with $f'(s)$ on $(a, \infty)$. Because ordinary differentiability on $(a, \infty)$ does not by itself imply that $f'$ is Riemann or Lebesgue integrable on compact subintervals $[u, t_0] \subset (a, t_0]$, the Bochner/Riemann fundamental theorem of calculus requires a local integrability assumption on $(a, t_0]$.
- **Amended formalization**: The formalized statements include an explicit local `IntervalIntegrable` hypothesis `hint`:
  - `Papers.arxiv_2409_02944.hasConformableIntegral_khalil_deriv_of_tendsto` and `Papers.arxiv_2409_02944.conformableIntegral_khalil_deriv_of_tendsto` (`Proposition 2.10`) in [`Papers/arxiv_2409_02944/ClassicalCalculus.lean`](Papers/arxiv_2409_02944/ClassicalCalculus.lean),
  - `Papers.arxiv_2409_02944.hasConformableIntegral_khalil_deriv_of_continuousWithinAt` and `Papers.arxiv_2409_02944.conformableIntegral_khalil_deriv_of_continuousWithinAt` (`Proposition 2.11`) in [`Papers/arxiv_2409_02944/ClassicalCalculus.lean`](Papers/arxiv_2409_02944/ClassicalCalculus.lean), and
  - `Papers.arxiv_2409_02944.hasConformableIntegral_new_deriv` and `Papers.arxiv_2409_02944.conformableIntegral_new_deriv` (`Theorem 5.5`) in [`Papers/arxiv_2409_02944/ModifiedTerminal.lean`](Papers/arxiv_2409_02944/ModifiedTerminal.lean)

  each assume `hint : ∀ u ∈ Set.Ioc a t₀, IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * T f s) MeasureTheory.volume u t₀` (where `T` is `khalilConformableDeriv a α` in `Propositions 2.10`–`2.11` and `newConformableDeriv a α` in `Theorem 5.5`), which holds automatically whenever $f'$ (equivalently $T_a^\alpha f$) is continuous on $(a, \infty)$.

## Source & Attribution

- **Title**: *Why and How the Definition of the Conformable Derivative in the Lower Terminal Should be Changed*
- **Author(s)**: Hristo Kiskinov, Milena Petkova, Andrey Zahariev
- **Copyright**: Copyright © 2024 Hristo Kiskinov, Milena Petkova, Andrey Zahariev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02944 (`arXiv:2409.02944v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2409_02944.lean`](Papers/arxiv_2409_02944/) — Root umbrella module re-exporting all formalization components under `namespace Papers.arxiv_2409_02944`.
- [`Papers/arxiv_2409_02944/Defs.lean`](Papers/arxiv_2409_02944/Defs.lean) — Core definitions (`Definition 2.1`, `Definition 2.2`, `Definition 2.3`, `Definition 4.1`) and basic APIs.
- [`Papers/arxiv_2409_02944/ClassicalCalculus.lean`](Papers/arxiv_2409_02944/ClassicalCalculus.lean) — Interior calculus and integral inverse results (`Theorem 2.4`, `Theorem 2.5`, `Theorem 2.6`, `Corollary 2.7`, `Proposition 2.9`, `Proposition 2.10`, `Proposition 2.11`).
- [`Papers/arxiv_2409_02944/TerminalPathologies.lean`](Papers/arxiv_2409_02944/TerminalPathologies.lean) — Lower-terminal jump sensitivity, order vanishing, and Section 3 counterexamples (`Remark 2.12` and `Example 2.13`, `Theorem 2.14`, `Corollary 2.15`, order trichotomy, and Section 3 items 2–5).
- [`Papers/arxiv_2409_02944/ModifiedTerminal.lean`](Papers/arxiv_2409_02944/ModifiedTerminal.lean) — Section 3 desiderata under `Definition 4.1`, Section 5 theorems (`Theorem 5.1`, `Theorem 5.2`, `Theorem 5.3`, `Corollary 5.4`, `Theorem 5.5`), and joint domain non-vacuity witness.
- `## Formalization Notes` — Statement discrepancies in `Theorem 2.5(iii)` and `Theorem 5.2(iii)` with formalized counterexamples and repairs, and the local `IntervalIntegrable` hypothesis added in `Proposition 2.10`, `Proposition 2.11`, and `Theorem 5.5`.

## Source Correspondence

| Preprint item (`arXiv:2409.02944v1`) | Lean declaration(s) in `Papers.arxiv_2409_02944` | Module |
|:--- |:--- |:--- |
| `Definition 2.1` (Eq. (1)) | `conformableDiffQuotAt`, `HasInteriorConformableDerivAt`, `InteriorConformableDifferentiableAt`, `interiorConformableDeriv` | `Defs.lean` |
| `Definition 2.2` | `HasKhalilTerminalConformableDeriv`, `HasKhalilConformableDerivAt`, `KhalilConformableDifferentiableAt`, `KhalilConformableDifferentiableOn`, `khalilConformableDeriv` | `Defs.lean` |
| `Definition 2.3` (Eq. (2)) | `HasConformableIntegral`, `ConformableIntegrableOn`, `conformableIntegral` | `Defs.lean` |
| `Theorem 2.4` | `khalil_continuousAt_of_interior_differentiableAt` | `ClassicalCalculus.lean` |
| `Theorem 2.5(i)–(v)` | `khalil_linear_comb`, `khalil_mul`, `khalil_div` (amended sign), `khalil_div_paper_sign_counterexample`, `khalil_const_one`, `khalil_eq_rpow_mul_deriv_of_differentiableAt` | `ClassicalCalculus.lean` |
| `Theorem 2.6` | `khalil_order_change_interior` | `ClassicalCalculus.lean` |
| `Corollary 2.7` (Eq. (3)) | `khalil_iff_hasDerivAt_interior`, `khalil_differentiableAt_iff_interior`, `khalil_eq_rpow_mul_deriv_interior` | `ClassicalCalculus.lean` |
| `Proposition 2.9` | `hasConformableIntegral_of_continuousOn`, `khalil_conformableIntegral_right_inverse` | `ClassicalCalculus.lean` |
| `Proposition 2.10` (Eq. (4)) | `hasConformableIntegral_khalil_deriv_of_tendsto`, `conformableIntegral_khalil_deriv_of_tendsto` | `ClassicalCalculus.lean` |
| `Proposition 2.11` (Eq. (5)) | `hasConformableIntegral_khalil_deriv_of_continuousWithinAt`, `conformableIntegral_khalil_deriv_of_continuousWithinAt` | `ClassicalCalculus.lean` |
| `Remark 2.12` & `Example 2.13` | `jumpAtTerminal`, `khalilConformableDeriv_jumpAtTerminal`, `jumpAtTerminal_counterexample`, `jumpAtTerminal_concrete_witness` | `TerminalPathologies.lean` |
| `Theorem 2.14` | `hasKhalilConformableDerivAt_terminal_zero_of_lt`, `khalil_terminal_eq_zero_of_lt` | `TerminalPathologies.lean` |
| `Corollary 2.15` & trichotomy | `not_khalil_terminal_differentiable_of_gt`, `khalil_terminal_order_trichotomy` | `TerminalPathologies.lean` |
| Section 3 (`Problem Statement`) | `khalil_terminal_violates_right_continuity`, `khalil_terminal_violates_simultaneous_orders`, `khalil_terminal_violates_first_deriv_equivalence` | `TerminalPathologies.lean` |
| `Definition 4.1` & Section 4 | `HasNewTerminalConformableDeriv`, `HasNewConformableDerivAt`, `NewConformableDifferentiableAt`, `NewConformableDifferentiableOn`, `newConformableDeriv`, `new_terminal_simultaneous_orders`, `new_terminal_iff_differentiableWithinAt`, `new_terminal_depends_on_terminal_value` | `Defs.lean`, `ModifiedTerminal.lean` |
| `Theorem 5.1` | `new_continuousWithinAt_of_differentiableAt`, `new_continuousAt_of_differentiableAt_Ioi` | `ModifiedTerminal.lean` |
| `Theorem 5.2(i)–(v)` | `new_linear_comb`, `new_mul`, `new_div` (amended sign), `new_div_paper_sign_counterexample`, `new_const_one`, `new_eq_rpow_mul_derivWithin` | `ModifiedTerminal.lean` |
| `Theorem 5.3` | `newConformableDifferentiableAt_of_order_change`, `new_order_change`, `new_order_change_terminal_lt` | `ModifiedTerminal.lean` |
| `Corollary 5.4` (Eq. (6)) | `new_iff_hasDerivWithinAt`, `new_differentiableAt_iff`, `new_eq_rpow_mul_derivWithin_Ici` | `ModifiedTerminal.lean` |
| `Theorem 5.5` (Eq. (7)) | `hasConformableIntegral_new_deriv`, `conformableIntegral_new_deriv` | `ModifiedTerminal.lean` |
