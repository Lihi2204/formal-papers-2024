# On a version of the problem B of Mahler involving derivatives (`arXiv:2401.01907`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of:

> Diego Alves, *On a version of the problem B of Mahler involving derivatives*,
> Communications in Mathematics 32 (2024), Issue 1, pp. 305–316,
> [`arXiv:2401.01907`](https://arxiv.org/abs/2401.01907),
> DOI [`10.46298/cm.12784`](https://doi.org/10.46298/cm.12784).

## Formalization Notes

Formalization notes for Diego Alves, *"On a version of the problem B of Mahler involving derivatives"*, `arXiv:2401.01907` (`cimart.tex`).

## Source & Attribution

- **Title**: *On a version of the Problem B of Mahler involving derivatives*
- **Author(s)**: Diego Alves
- **Copyright**: Copyright © 2023 Diego Alves (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01907 (`arXiv:2401.01907v3`); DOI: https://doi.org/10.46298/cm.12784; Communications in Mathematics, Volume 32 (2024), Issue 1 (April 3, 2024) cm:12784
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, intermediate step, and theorem from the compiled paper (`cimart.tex`) is formalized and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero conjecture or external axioms.

In particular, the formalization covers:
- **Transcendental analytic functions over $\mathbb{C}(z)$** (`IsTranscendentalOn`), the entire-function characterization (`isTranscendentalOn_univ_iff`), and the concrete examples $\exp$, $\sin$, $\cos$.
- **Stäckel's 1902 theorem** (`stackel_theorem_1902`): constructing a transcendental function $f(z) = -z + \sum_{h=2}^{\infty} f_h z^h$ with rational coefficients and an analytic local inverse near $0$ such that all derivatives of both $f$ and $f^{-1}$ map algebraic points in that neighborhood into $\overline{\mathbb{Q}}$.
- **Mahler's Problem B and Theorem 1 of Marques–Moreira (2017)** (`not_injective_of_isTranscendentalEntire` explaining why no transcendental entire function is globally one-to-one, and `marques_moreira_theorem_1` establishing uncountably many transcendental entire functions with rational coefficients satisfying $f(\overline{\mathbb{Q}}) = f^{-1}(\overline{\mathbb{Q}}) = \overline{\mathbb{Q}}$).
- **Main Theorem (`alves_theorem_aqf`, `alves_theorem_aqf_eq`, `alves_problem_B_derivatives`)**: uncountably many transcendental entire functions $f(z)$ with rational Taylor coefficients at $0$ such that $f^{(j)}(\overline{\mathbb{Q}}) = \overline{\mathbb{Q}}$ and $(f^{(j)})^{-1}(\overline{\mathbb{Q}}) = \overline{\mathbb{Q}}$ for every $j \ge 0$ (hence establishing both inclusions in the paper's main theorem).
- **Rouché's and Hurwitz's theorems** (`rouche_ball`, `rouche_jordanDomain`, `hurwitz_ball`) used in the inductive preimage stabilization and limit-function preimage proof, together with concrete intended-domain non-vacuity checks (`rouche_jordanDomain_nonvacuous`, `hurwitz_ball_nonvacuous`).

## Module Map

- `Papers/arxiv_2401_01907.lean` — Top-level export importing all paper modules.
- `Papers/arxiv_2401_01907/Defs.lean` — Complex and real algebraic numbers (`algebraicComplex`, `realAlgebraic`), `IsTranscendentalOn`, `HasRationalCoeffs`, rational approximation (`exists_two_rat_ne_zero_abs_sub_lt`), and the conjugate-paired enumeration `algEnum`.
- `Papers/arxiv_2401_01907/AnalyticTools.lean` — Characterization of transcendental entire functions, Rouché's theorem on closed balls and bounded closed Jordan domains, Hurwitz's theorem on closed balls, countable circle avoidance, root-multiplicity preservation, and algebraic closure of iterated derivatives of local holomorphic inverses.
- `Papers/arxiv_2401_01907/PolyAlgebra.lean` — Polynomials with real algebraic coefficients (`IsRealAlgPoly`), iterated formal derivative divisibility, preimage finsets `preimageFinset`, multiplier polynomials `nextMultiplierPoly`, and polynomial bounds on circles.
- `Papers/arxiv_2401_01907/Construction.lean` — Inductive construction parameterized by initial linear coefficient `c₁ : ℚ` (`c₁ = 0` for Alves, `c₁ = -1` for Stäckel) and binary choice sequence `s : ℕ → Bool`, establishing properties `(i)`–`(v)`, Rouché preimage invariance, algebraic stabilization, and coefficient branching.
- `Papers/arxiv_2401_01907/LimitProperties.lean` — Locally uniform convergence on $\mathbb{C}$ to `limitFun`, entirety, rational Taylor coefficients, transcendence, injectivity in `s : ℕ → Bool`, exact image/preimage invariance on $\overline{\mathbb{Q}}$ for all derivatives, and Stäckel's local inverse theorem.
- `Papers/arxiv_2401_01907/Main.lean` — All headline theorems of `arXiv:2401.01907` and intended-domain non-vacuity checks.
- `## Formalization Notes` — Formalization formalization notes.
