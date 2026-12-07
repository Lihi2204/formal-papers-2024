# Formalization of arXiv:2403.05507

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Michaelis--Menten reaction at low substrate concentrations:
Pseudo-first-order kinetics and conditions for timescale separation* (`arXiv:2403.05507v1`, dated
`2024-03-08`, compiled from `sm_5.tex`).

## Formalization Notes

Formalization notes for compiled LaTeX source
`sm_5.tex` (`arXiv:2403.05507`, dated `2024-03-08`). All
counterexamples below are machine-checked on canonical Euclidean/ODE carriers in
`Papers/arxiv_2403_05507/Errata.lean`.

### 1. Proposition 1 (lines 196–203): Omitted domain invariance for the comparison trajectory

- **Source location**: `sm_5.tex`, Proposition 1, lines 196–203
  (`arXiv:2403.05507`, dated `2024-03-08`).
- **Note**: Proposition 1 assumes that `D ⊆ U` is convex and positively invariant for the
  cooperative system `\dot{x} = f(x)`, and that `f(x) ≺ g(x)` (respectively `g(x) ≺ f(x)`) for
  all `x ∈ D`, concluding `F(t, y) ≺ G(t, z)` (respectively `G(t, z) ≺ F(t, y)`) whenever `y ≺ z`
  (respectively `z ≺ y`) for all `t ≥ 0` where both solutions exist. Because `D` is only assumed
  positively invariant for `f` and not for `g`, the comparison trajectory `G(t, z)` may start
  outside `D` or exit `D` at positive times into a region where the inequality between `f` and `g`
  on `D` no longer controls `g(G(t, z))`.
- **Counterexamples (`Papers/arxiv_2403_05507/Errata.lean`)**:
  - Bullet 1 (`Papers.arxiv_2403_05507.erratum1_prop1_upper_counterexample`): take `U = ℝ²`,
    `D = [0, 1]²`, `f(x) = (0, 0)`, and `g(x₀, x₁) = (1 - x₁, 1)`. Then `f` is smooth and
    cooperative on the convex, `f`-positively invariant set `D`, `g` is smooth on `ℝ²`, and
    `f(x) ≤ g(x)` for all `x ∈ D`. Starting from `y₀ = z₀ = (0, 1) ∈ D`, both global flows exist,
    with `F(t, y₀) = (0, 1)` and `G(t, z₀) = (-t²/2, 1 + t)`, yielding
    `G(1, z₀)₀ = -1/2 < 0 = F(1, y₀)₀`.
  - Bullet 2 (`Papers.arxiv_2403_05507.erratum1_prop1_lower_counterexample`): with the same `U, D, f`
    and `g(x₀, x₁) = (-x₁, -1)`, one has `g(x) ≤ f(x)` for all `x ∈ D`. Starting from
    `z₀ = y₀ = (0, 0) ∈ D`, the global flows `F(t, y₀) = (0, 0)` and `G(t, z₀) = (t²/2, -t)`
    yield `F(1, y₀)₀ = 0 < 1/2 = G(1, z₀)₀`.
- **Amended statement (`Papers/arxiv_2403_05507/Comparison.lean`, `PaperLib/Analysis/ODE/KamkeComparison.lean`)**:
  Requiring `G(t, z) ∈ D` throughout `[0, T]` restores both inequalities
  (`Papers.arxiv_2403_05507.prop1_kamke_upper`, `Papers.arxiv_2403_05507.prop1_kamke_lower`). Alternatively,
  for linear comparison systems `ẋ = A x` with a Metzler matrix `A` (which is globally cooperative
  on `ℝⁿ`), `ODE.kamke_le_of_le_linear_mulVec_Ici` and `ODE.kamke_le_linear_mulVec_of_le_Ici`
  require only that the nonlinear trajectory remain in `D` — which applies in Lemma 1(c) even when
  `s₀ > K` and the upper linear trajectory leaves `D`.

### 2. Lemma 2 (lines 342–365): Sign reversal in the first displayed expression

- **Source location**: `sm_5.tex`, Lemma 2, first
  displayed formula on lines 350–355 (`arXiv:2403.05507`, dated `2024-03-08`).
- **Note**: The first displayed expression for `(\widetilde{s}, \widetilde{c})ᵀ` has the
  opposite overall sign: its prefactor is `+s₀ / (2 β √Δ)` while the bracketed combination evaluates
  at `t = 0` to `[-2 β √Δ, 0]ᵀ`, giving `(-s₀, 0)ᵀ` instead of `(s₀, 0)ᵀ`. Consequently, for all
  `α, β, γ > 0` with `γ > β` and `s₀ ≠ 0`, the first display equals neither `(s₀, 0)ᵀ` at `t = 0`,
  nor the second displayed formula (lines 356–361, which is the exact IVP solution), nor the true
  solution of the differential equation.
- **Counterexample (`Papers/arxiv_2403_05507/Errata.lean`)**:
  `Papers.arxiv_2403_05507.erratum2_lemma2_first_display_counterexample` proves universally for all
  `α, β > 0`, `γ > β`, and `s₀ ≠ 0` that the literal first display evaluates at `t = 0` to
  `![-s₀, 0] ≠ ![s₀, 0]`, witnessed concretely at `(α, β, γ, s₀) = (1, 1, 2, 1)` where the first
  display gives `-1` in the first coordinate at `t = 0` while the IVP initial value and second
  display give `1`.
- **Amended statement (`Papers/arxiv_2403_05507/Comparison.lean`)**:
  Negating the prefactor of the first display to `-s₀ / (2 β √Δ)` (`placeholderSolFirstDisplay`)
  matches both `placeholderSol` (the second display) and `matrixMulVecSol` identically for all
  `t ≥ 0` (`Papers.arxiv_2403_05507.placeholderSolFirstDisplay_eq_placeholderSol`,
  `Papers.arxiv_2403_05507.lemma2_firstDisplay_eq_matrixMulVecSol`).

### 3. Remark 3 (line 518): Reversed inequality `s₀ / K_S < s₀ / K_M`

- **Source location**: `sm_5.tex`, Remark 3, line 518
  (`arXiv:2403.05507`, dated `2024-03-08`).
- **Note**: Remark 3 writes `ε := s₀ / K_S < s₀ / K_M`. Under the paper's standing
  positivity assumptions (`k₁, k_{-1}, k₂, s₀ > 0`), the derived constants (4)
  satisfy `0 < K_S = k_{-1} / k₁ < (k_{-1} + k₂) / k₁ = K_M`, which strictly reverses the stated
  inequality to `s₀ / K_M < s₀ / K_S`.
- **Counterexample (`Papers/arxiv_2403_05507/Errata.lean`)**:
  `Papers.arxiv_2403_05507.erratum3_remark3_reversed_ineq` proves both universally for all
  `k₁, km₁, k₂, s₀ > 0` and concretely at `(1, 1, 1, 1)` that `s₀ / K_M < s₀ / K_S` and hence
  `¬ (s₀ / K_S < s₀ / K_M)`.
- **Amended note**: The valid ordering is `s₀ / K_M < s₀ / K_S`, so requiring `s₀ / K_S ≪ 1`
  bounds both `s₀ / K_M` and `s₀ / K_S` (`Papers/arxiv_2403_05507/Equations.lean`,
  `Papers.arxiv_2403_05507.dissociationConst_lt_michaelisConst`).

## Source & Attribution

- **Title**: *The Michaelis--Menten reaction at low substrate concentrations: Pseudo-first-order
  kinetics and conditions for timescale separation*
- **Authors**: Justin Eilertsen, Santiago Schnell, and Sebastian Walcher
- **Copyright**: Copyright © 2024 Justin Eilertsen, Santiago Schnell, and Sebastian Walcher
  (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2403.05507](https://arxiv.org/abs/2403.05507)
  (`arXiv:2403.05507`, dated `2024-03-08`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 Section 5 "as-is"
  without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2403_05507.lean`
  and `Papers/arxiv_2403_05507/*.lean`) together with `README.md` is an
  AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

All formalizable propositions, lemmas, and mathematical remarks from Sections 1–2 of the compiled
source (`sm_5.tex`, ending at `\end{document}`) are formalized in
Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s or custom axioms. Three statement discrepancies in the source
preprint (Proposition 1 missing domain invariance for the comparison trajectory, Lemma 2's first
displayed sign, and Remark 3's reversed inequality) are amended in the formal statements and
accompanied by machine-checked counterexamples in `Errata.lean` and `## Formalization Notes`; two minor
typographical slips ((2) for (1) on line 106 and an omitted `s₀`
factor in an intermediate proof step on line 493) are handled quietly.

## Section-to-Module Map

| Source section | Lean module | Main results |
|:--- |:--- |:--- |
| §1–§2.1 (Eqs. (1), (2), (4), (5)) | `Papers/arxiv_2403_05507/Equations.lean` | Derived constants `K_S, K_M, K`; vector field `mmField`, Jacobian `mmJac`, bridge to `ODE.michaelisMentenNetwork`; matrices `Df(0), G, H`, Metzler properties, `mmDomain` invariance, global `mmIrrevSol` & `matrixMulVecSol` |
| §2 (Prop. 1), §2.1 (Lem. 1, Rem. 1, Eq. (5)), §2.2 (Eq. (6), Lem. 2) | `Papers/arxiv_2403_05507/Comparison.lean` | Repaired Kamke comparison (`prop1_kamke_upper`, `prop1_kamke_lower`), cooperativity and lower/upper linear estimates (`lemma1a_*`, `lemma1b_*`, `lemma1c_*`), matrix convergence to `Df(0)`, closed-form solution `placeholderSol` and repaired first display, spectral dichotomy for `H` (`s₀ > K` vs `s₀ < K`) |
| §2.2 (Eq. (7), Prop. 2 (a)–(e)) | `Papers/arxiv_2403_05507/GlobalApprox.lean` | Closed-form solution `mmNiceLinSol`, parameter substitutions for `G` and `H`, global componentwise bracketing (8) (`prop2d_global_estimates`), uniform-in-time `O(s₀²)` error estimate on compact subsets of `ℝ⁴_{>0}` (`prop2e_uniform_quadratic_error`) |
| §2.3 (Eq. (9), Rem. 5, Prop. 3, Rem. 6) | `Papers/arxiv_2403_05507/Timescales.lean` | Dimensionless parameter `δ = 4 K e₀ / (K_M + e₀)²`, eigenvalue ratio `|λ₁|/|λ₂|`, equal-timescales witness, smallness bounds, quantitative Taylor error bounds and uniform reduced 1D ODE bound, Goeke--Walcher singular perturbation projections (`k₂ → 0` and `e₀ → 0`) |
| Prop. 1, Lem. 2, Rem. 3 | `Papers/arxiv_2403_05507/Errata.lean` | Machine-checked counterexamples on canonical ODE/parameter carriers |
| Umbrella re-export | `Papers/arxiv_2403_05507.lean` | Public re-export of all paper modules |

## Supporting Reusable Infrastructure

- `PaperLib/Analysis/ODE/KamkeComparison.lean`: general Kamke comparison theorem on convex
  domains, global `[0, ∞)` variants, and Metzler linear upper/lower comparison theorems
  (`ODE.kamke_le_of_le_linear_mulVec_Ici`, `ODE.kamke_le_linear_mulVec_of_le_Ici`).
- `PaperLib/Analysis/ODE/MassAction.lean`: general mass-action chemical reaction network
  framework and 4-species `ODE.michaelisMentenNetwork`.
- `PaperLib/Analysis/ODE/CompactExit.lean`: autonomous forward ODE solutions and global
  existence/uniqueness via compact trapping (`ODE.existsUnique_globalForwardODESol_of_compact_trap`).
