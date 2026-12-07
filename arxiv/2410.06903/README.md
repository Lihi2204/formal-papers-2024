# On the Restriction to Unitarity for Rational Approximations to the Exponential Function (`arXiv:2410.06903`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobias Jawecki, *On the restriction to unitarity for rational approximations to the exponential function* (`arXiv:2410.06903`).

## Formalization Notes

Formalization notes for Tobias Jawecki, *On the restriction to unitarity for rational approximations to the exponential function* (`arXiv:2410.06903`, `unitarityrestriction.tex`).

None.

## Source & Attribution

- **Title**: *On the restriction to unitarity for rational approximations to the exponential function*
- **Author(s)**: Tobias Jawecki
- **Copyright**: Copyright © 2024 Tobias Jawecki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06903v1 (`arXiv:2410.06903v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `unitarityrestriction.tex` (`arXiv:2410.06903v1`, compiled lines 1–519).
- **Mathematical scope**: Every definition, remark, example, proposition, theorem, and corollary in the compiled paper is formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2410_06903` and are exported via `Papers/arxiv_2410_06903.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2410_06903/Basic.lean`](Papers/arxiv_2410_06903/Basic.lean) | Rational evaluation (`ratEval`), variable scaling (`ratScale`), imaginary/real intervals, bounded-degree rational class $\mathcal{R}_n$ (`ratApproxClass`), pole-freeness (`IsPoleFreeOn`), Chebyshev uniform error $E_{n,\omega}^c$ (`chebyshevError`), Remark 3 scaled-domain identity & monotonicity, para-conjugate $p^\dag$ (`paraConj`), unitary class $\mathcal{U}_n$ (`unitaryApproxClass`) with $p^\dag / p$ characterization, and unitary error $E_{n,\omega}^u$ (`unitaryError`). |
| [`Papers/arxiv_2410_06903/Existence.lean`](Papers/arxiv_2410_06903/Existence.lean) | Existence of Chebyshev and unitary best rational approximants for all $n \in \mathbb{N}$ and $\omega \in \mathbb{R}$, exactness and uniqueness of $r \equiv 1$ at $\omega = 0$, and strict positivity $E_{n,\omega}^c, E_{n,\omega}^u > 0$ for $\omega > 0$. |
| [`Papers/arxiv_2410_06903/ValleePoussin.lean`](Papers/arxiv_2410_06903/ValleePoussin.lean) | Proposition 6 (de la Vallée Poussin-type lower bound under non-uniform interpolation and extrema), large-frequency characterization $\omega \ge (n + 1)\pi$ ($E_{n,\omega}^c = 1$, $r^c \equiv 0$, $E_{n,\omega}^u = 2$), and Example 4 (complete $n = 0$ analysis). |
| [`Papers/arxiv_2410_06903/UnitaryPhase.lean`](Papers/arxiv_2410_06903/UnitaryPhase.lean) | Sub-threshold strict upper bound $E_{n,\omega}^u < 2$ for $\omega \in (0, (n + 1)\pi)$, smooth phase lift $r(\mathrm{i}x) = \mathrm{e}^{\mathrm{i}g(x)}$, rational derivative formula, tangent-space surjectivity, and phase-error alternation. |
| [`Papers/arxiv_2410_06903/UnitaryEquioscillation.lean`](Papers/arxiv_2410_06903/UnitaryEquioscillation.lean) | Full equioscillation and interpolation theorem at $2n + 2$ extrema and $2n + 1$ nodes, uniqueness of the unitary best approximant on $(0, (n + 1)\pi)$, Ruttan's local Kolmogorov criterion, Proposition 5 ($r^u$ is not a Chebyshev approximant), and strict bound $E_{n,\omega}^c < E_{n,\omega}^u$ on $(0, (n + 1)\pi)$. |
| [`Papers/arxiv_2410_06903/AsymptoticsUpper.lean`](Papers/arxiv_2410_06903/AsymptoticsUpper.lean) | Diagonal Padé remainder identity for $\mathrm{e}^z$, closed-form leading constant $\frac{2^{-2n}(n!)^2}{(2n)!(2n+1)!}$ (`asympErrorCoeff`), and $\mathcal{O}(\omega^{2n+2})$ small-frequency upper bound for $E_{n,\omega}^u$. |
| [`Papers/arxiv_2410_06903/Asymptotics.lean`](Papers/arxiv_2410_06903/Asymptotics.lean) | Chebyshev small-frequency lower bound via $2n + 1$ real-axis interpolation nodes and $\mathcal{O}(\omega^{2n+2})$ asymptotic expansions for both $E_{n,\omega}^c$ and $E_{n,\omega}^u$ as $\omega \to 0^+$. |
| [`Papers/arxiv_2410_06903/MainResults.lean`](Papers/arxiv_2410_06903/MainResults.lean) | Theorem 1 (`unitaryError_div_two_le_chebyshevError_lt`, `theorem_one_error_inequalities`), non-unitarity of Chebyshev approximants (`not_mem_unitaryApproxClass_of_isChebyshevApproximant`), Proposition 2 (`proposition_two_asymptotic_error`), and degree $n = 1$ non-vacuity checks. |

## Main Theorems

- **Theorem 1** (`unitaryError_div_two_le_chebyshevError_lt`, `theorem_one_error_inequalities`): For every $n \in \mathbb{N}$ and $\omega > 0$,
  $$E_{n,\omega}^u / 2 \le E_{n,\omega}^c < E_{n,\omega}^u,$$
  including the large-frequency regime $\omega \ge (n + 1)\pi$ where $E_{n,\omega}^c = 1$ (attained by $r^c \equiv 0$) and $E_{n,\omega}^u = 2$ (attained by every $r^u \in \mathcal{U}_n$), as well as exactness $E_{n,0}^c = E_{n,0}^u = 0$ (uniquely attained by $r \equiv 1$) at $\omega = 0$.
- **Non-unitarity of Chebyshev approximants** (`not_mem_unitaryApproxClass_of_isChebyshevApproximant`, `disjoint_isChebyshevApproximant_isUnitaryBestApproximant`): For every $n \in \mathbb{N}$ and $\omega > 0$, no Chebyshev best approximant belongs to $\mathcal{U}_n$, and the sets of Chebyshev and unitary best approximants are disjoint.
- **Proposition 2** (`proposition_two_asymptotic_error`): As $\omega \to 0$ ($\omega \ge 0$),
  $$E_{n,\omega}^u, E_{n,\omega}^c = \frac{2^{-2n}(n!)^2}{(2n)!(2n+1)!}\,\omega^{2n+1} + \mathcal{O}(\omega^{2n+2}).$$
- **Remark 3** (`chebyshevError_eq_scaled`, `chebyshevError_mono`): Scaled-domain representation of $E_{n,\omega}^c$ on $\mathrm{i}[-\omega, \omega]$ and monotonicity $E_{n,\omega_1}^c \le E_{n,\omega_2}^c$ for $0 \le \omega_1 \le \omega_2$.
- **Example 4** (`chebyshevError_zero_deg`, `unitaryError_zero_deg`, `unitaryError_div_two_le_chebyshevError_lt_zero_deg`): Exact closed forms $E_{0,\omega}^c = \min(\sin\omega, 1)$ (for $\omega \le \pi/2$ vs. $\omega > \pi/2$) and $E_{0,\omega}^u = 2\sin(\omega/2)$ on $(0, \pi)$ (and $2$ for $\omega \ge \pi$), unique approximants, and direct verification of Theorem 1 and Proposition 2 at $n = 0$.
- **Proposition 5** (`not_isLocalChebyshevApproximant_of_isUnitaryBestApproximant`, `not_isChebyshevApproximant_of_isUnitaryBestApproximant`): For $\omega \in (0, (n + 1)\pi)$, the unique unitary best approximant fails Ruttan's local Kolmogorov criterion and is not a Chebyshev approximant.
- **Proposition 6** (`le_realRatBestError_of_nonuniformInterpExtrema`, `le_chebyshevError_of_imag_nonuniformInterpExtrema`, `half_mul_le_chebyshevError_of_imag_equioscillation`): De la Vallée Poussin-type lower bound $\frac{1}{2}\min_{j} |\zeta(\eta_j) - f(\eta_j)| \le \min_{r \in \mathcal{R}_n} \max_{x \in [-1,1]} |r(x) - f(x)|$ for defect-$d$ rational functions with $2n - d + 1$ interpolation nodes interlaced with $2n - d + 2$ extrema.
