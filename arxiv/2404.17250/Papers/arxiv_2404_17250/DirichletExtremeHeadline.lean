module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.DirichletExtremeCount

import PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis

/-!
# Dirichlet-GRH Headline Bounds for `-L'/L` Near the `1`-Line

This module specializes the conditional Dirichlet-GRH bounds for Dirichlet $L$-functions from
`Defs` and `DirichletExtremeCount` via `PaperLib.DirichletCharacter.riemannHypothesis` and
`PaperLib.DirichletCharacter.generalizedRiemannHypothesis` (backed by the registered canonical
Dirichlet `GRH` megatheorem `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`), keeping
the $0$-axiom `*_of_riemannHypothesis` and `*_of_generalizedRiemannHypothesis` lemmas strictly free
of conjecture axioms.

## Main declarations

- `isZeroFreeRectDirichlet`: zero-free rectangle $(\sigma_0, 1] \times [t - Y - 2, t + Y + 2]$ for
  $L(s, \chi)$ when $\chi \neq 1$ and $\sigma_0 \ge 1 / 2$.
- `card_largeLogDerivFinset_ge`: **Theorem 1.4 (`\label{thm4}`, Dirichlet-GRH headline)** —
  for every `A > 0`, `x > 0`, and `ε > 0`, for all sufficiently large primes `q`,
  `((largeLogDerivFinset A q x).card : ℝ) ≥ (q : ℝ) ^ (1 - exp (-x) - ε)`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`):
  - Theorem 1.4 (`\label{thm4}`, lines 214–220: `"Assuming GRH."`) and Section 6
    (`\label{proofthm4}`, line 649: `"Assuming GRH, we can neglect the contribution from ..."`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for the Section 5 resonator weight
erratum and Section 6 typographical notes inherited through `DirichletExtremeCount`).
-/

public section

open Complex Real Filter Set Finset

namespace Papers.arxiv_2404_17250

/-- Dirichlet-GRH specialization of `isZeroFreeRectDirichlet_of_riemannHypothesis`: for every
nonprincipal Dirichlet character $\chi \neq 1$, every rectangle
$(\sigma_0, 1] \times [t - Y - 2, t + Y + 2]$ with $\sigma_0 \ge 1 / 2$ is zero-free for
$L(s, \chi)$.

Specializes `isZeroFreeRectDirichlet_of_riemannHypothesis` via
`PaperLib.DirichletCharacter.riemannHypothesis χ` (backed by the registered canonical Dirichlet
`GRH` megatheorem `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`). -/
theorem isZeroFreeRectDirichlet {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {σ₀ : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) (t Y : ℝ) :
    IsZeroFreeRectDirichlet χ σ₀ t Y :=
  isZeroFreeRectDirichlet_of_riemannHypothesis
    (PaperLib.DirichletCharacter.riemannHypothesis χ) hχ hσ₀ t Y

/-- **Theorem 1.4 (`\label{thm4}`, Dirichlet-GRH headline)**: for every `A > 0`, `x > 0`, and
`ε > 0`, for all sufficiently large primes `q`,
`((largeLogDerivFinset A q x).card : ℝ) ≥ (q : ℝ) ^ (1 - exp (-x) - ε)`.

Specializes `card_largeLogDerivFinset_ge_of_generalizedRiemannHypothesis` via
`PaperLib.DirichletCharacter.generalizedRiemannHypothesis` (backed by the registered canonical
Dirichlet `GRH` megatheorem `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`). -/
theorem card_largeLogDerivFinset_ge {A x ε : ℝ} (hA : 0 < A) (hx : 0 < x) (hε : 0 < ε) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧
      ∀ {q : ℕ} [NeZero q], q₀ ≤ q → q.Prime →
        (q : ℝ) ^ (1 - Real.exp (-x) - ε) ≤ ((largeLogDerivFinset A q x).card : ℝ) :=
  card_largeLogDerivFinset_ge_of_generalizedRiemannHypothesis
    PaperLib.DirichletCharacter.generalizedRiemannHypothesis hA hx hε

end Papers.arxiv_2404_17250

end
