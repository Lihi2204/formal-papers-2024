# Roots and Logarithms of Multipliers (`arXiv:2405.14401`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jingbo Xia, Congquan Yan, Danjun Zhao, and Jingming Zhu, *"Roots and
logarithms of multipliers"* (`arXiv:2405.14401`, DOI: `10.1090/proc/17094`, *Proceedings of the
American Mathematical Society*, 2025).

## Source & Attribution

- **Title**: *Roots and logarithms of multipliers*
- **Author(s)**: Jingbo Xia, Congquan Yan, Danjun Zhao, Jingming Zhu
- **Copyright**: Copyright © 2025 Jingbo Xia, Congquan Yan, Danjun Zhao, Jingming Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14401 (`arXiv:2405.14401v1`); DOI: https://doi.org/10.1090/proc/17094; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and theorems in `main.tex`
(`arXiv:2405.14401`) are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Higher radial-derivative identities for real powers and logarithms** (Propositions 1.5 and 1.6,
   equations (1.3)–(1.4)): for holomorphic functions $f, h$ on the open Euclidean unit ball
   $\mathbb{B}_n \subset \mathbb{C}^n$ with $f$ nowhere vanishing on $\mathbb{B}_n$,
   $$R^m(f^t h) - f^t R^m h = f^t \sum_{k=1}^m \frac{\rho_k}{f^k}\bigl(R^m(f^k h) - f^k R^m h\bigr) \qquad (t \in \mathbb{R}),$$
   $$R^m((\log f) h) - (\log f) R^m h = \sum_{k=1}^m \frac{a_k}{f^k}\bigl(R^m(f^k h) - f^k R^m h\bigr),$$
   derived via the multi-index Faà di Bruno formula (equation (3.1)) and linear-algebraic inversion
   of the falling-factorial matrix $[\beta_{i,k}]$ (Lemma 3.1, equations (3.2)–(3.10)). Specialization
   at $t = -1$ recovers the Cao–He–Zhu reciprocal formula (equation (1.2)).
2. **Closed-form multiplier coefficients** (Section 4, equations (4.1)–(4.4)): via the nilpotent
   matrix-exponential factorizations $[\beta_{i,k}] = e^N F$ and $[c_{k,r}] = F^{-1} e^{-N}$, the
   rational and real coefficients are evaluated explicitly as
   $$a_k = \frac{(-1)^{k+1}}{k}\binom{m}{k}, \qquad \rho_k(t) = \frac{(-1)^k}{k!(m-k)!}\prod_{i \in \{0,\dots,m\}\setminus\{k\}} (i - t) \qquad (1 \le k \le m).$$
3. **Boundedness of multipliers on Besov–Dirichlet spaces** (Lemma 2.1): every pointwise multiplier
   $f$ of $\mathcal{H}_{m,s}(\mathbb{B}_n)$ ($m \in \mathbb{N}$, $s > -1$) satisfies
   $\|f\|_\infty \le \|M_f\| < \infty$, proved via the reproducing-kernel adjoint eigenvalue
   identity $M_f^* K^{(m,s)}_w = \overline{f(w)}\,K^{(m,s)}_w$.
4. **Real powers, reciprocals, and logarithms of multipliers** (Theorems 1.1, 1.2, 1.3, and 1.4):
   - If $f$ is a multiplier of $\mathcal{H}_{m,s}(\mathbb{B}_n)$ with $|f(z)| \ge c > 0$ on
     $\mathbb{B}_n$, then $f^t$ is a multiplier of $\mathcal{H}_{m,s}(\mathbb{B}_n)$ for every
     $t \in \mathbb{R}$ (Theorem 1.3), and in particular $f^{-1}$ is a multiplier (Theorem 1.2).
   - If $f$ is a non-vanishing multiplier of $\mathcal{H}_{m,s}(\mathbb{B}_n)$, then $\log f$ is a
     multiplier of $\mathcal{H}_{m,s}(\mathbb{B}_n)$ if and only if $\log f$ is bounded on
     $\mathbb{B}_n$ (Theorem 1.4).
   - Via the two-sided norm equivalence $c\|h\|_{m_0,k_0} \le \|h\|_{H^2_n} \le C\|h\|_{m_0,k_0}$
     for $2m_0 - k_0 = n$ (equation (1.1)), the same real-power, reciprocal (one-function corona,
     Theorem 1.1), and logarithmic multiplier theorems hold on the Drury–Arveson space $H^2_n$.

## Module Structure

- `Papers/arxiv_2405_14401.lean`: top-level entry module re-exporting all formalization submodules.
- `Papers/arxiv_2405_14401/ExplicitCoefficients.lean`: falling-factorial matrix $[\beta_{i,k}]$,
  nilpotent matrix exponential factorizations $[\beta_{i,k}] = e^N F$ and $[c_{k,r}] = F^{-1} e^{-N}$,
  and explicit closed forms for $a_k$ and $\rho_k(t)$ (Section 3 eqs. (3.2)–(3.3), (3.5), (3.8) and
  Section 4 eqs. (4.1)–(4.4)).
- `Papers/arxiv_2405_14401/DifferentiationFormulas.lean`: multi-index Faà di Bruno formula (eq. (3.1)),
  auxiliary radial-derivative inversion identity (Lemma 3.1 / eq. (3.4)), higher radial-derivative
  formulas for $f^t$ and $\log f$ (Propositions 1.5–1.6 / eqs. (1.3)–(1.4)), and the Cao–He–Zhu
  reciprocal identity at $t = -1$ (eq. (1.2)).
- `Papers/arxiv_2405_14401/BesovMultipliers.lean`: reproducing-kernel boundedness of multipliers on
  $\mathcal{H}_{m,s}(\mathbb{B}_n)$ (Lemma 2.1), real-power and reciprocal multiplier theorems
  (Theorems 1.2 and 1.3), logarithmic multiplier characterization (Theorem 1.4), and a concrete
  witness on $\mathcal{H}_{1,1}(\mathbb{B}_2)$.
- `Papers/arxiv_2405_14401/DruryArvesonMultipliers.lean`: real-power, reciprocal (Theorem 1.1), and
  logarithmic multiplier theorems on the Drury–Arveson space $H^2_n$ via norm equivalence
  (eq. (1.1)), plus a concrete witness on $H^2_2$.

### Supporting `PaperLib` Modules

- `PaperLib/Analysis/UnitBallSpace/RadialDerivative.lean`: open Euclidean unit ball
  `Complex.unitBall`, holomorphic logarithms on simply connected domains, canonical
  `Complex.unitBallLog` and `Complex.unitBallRpow`, and the radial derivative `Complex.radialDeriv`.
- `PaperLib/Analysis/UnitBallSpace/WeightedMeasure.lean`: normalized Euclidean ball volume and
  weighted Bergman measures `Complex.weightedBallMeasure n s` ($s > -1$) with exact monomial moments.
- `PaperLib/Analysis/UnitBallSpace/Parseval.lean`: multivariate Taylor expansion, weighted
  $L^2$-Parseval and polarization identities, and holomorphic reconstruction from $\ell^2$ data.
- `PaperLib/Analysis/UnitBallSpace/Multiplier.lean`: scalar RKHS multiplier algebra, automatic
  boundedness via the closed graph theorem, and adjoint kernel eigenvalue bounds.
- `PaperLib/Analysis/UnitBallSpace/BesovDirichlet.lean`: weighted Bergman spaces and
  Besov–Dirichlet Hilbert spaces `Complex.BesovDirichletSpace n m s` with RKHS structure.
- `PaperLib/Analysis/UnitBallSpace/DruryArveson.lean`: Drury–Arveson space
  `Complex.DruryArvesonSpace n` and exact Szegő reproducing kernel $(1 - \langle \zeta, z \rangle)^{-1}$.
- `PaperLib/Analysis/UnitBallSpace/NormEquivalence.lean`: two-sided norm equivalence and
  multiplier-algebra equality between `Complex.DruryArvesonSpace n` and
  `Complex.BesovDirichletSpace n m₀ k₀` for $2m_0 - k_0 = n$ (equation (1.1)).
