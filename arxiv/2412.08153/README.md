# A New Notion of Semiprime Submodules (`arXiv:2412.08153v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Masood Aryapoor's paper *"A new notion of semiprime submodules"* (`arXiv:2412.08153v1`, `SemiPrimeSubmodules.tex`).

## Scope

- **Scope**: Every numbered definition, proposition, and theorem in `arXiv:2412.08153v1` (Definition 2.1, Propositions 2.1–2.5, Theorem 2.6, and Theorem 2.7), together with the dyadic $\mathbb{Z}$-module from the Section 2.2 remark and explicit separating and multi-step witnesses, is formalized without `sorry` or extra axioms.
- **Generalizations proved**: Theorem 2.6 and Theorem 2.7 are proved directly for **arbitrary** modules over any commutative ring (via Zorn's lemma, localization at the prime colon ideal `(Q : m)`, and coatom extension over the resulting local ring), without relying on external results or requiring finite generation (`Module.Finite`) or properness (`N ≠ ⊤`).

## Formalization Notes

Masood Aryapoor, *"A new notion of semiprime submodules"*, `arXiv:2412.08153v1` (`SemiPrimeSubmodules.tex`).

All numbered definitions, propositions, and theorems in `arXiv:2412.08153v1` (Definition 2.1, Propositions 2.1–2.5, Theorem 2.6, and Theorem 2.7) hold as stated and are formalized unconditionally under standard Lean axioms. Moreover, Theorems 2.6 and 2.7 generalize without modification to arbitrary modules over commutative rings (removing the finite-generation and properness hypotheses).

### Note

#### 1. Prime submodules of the dyadic $\mathbb{Z}$-module (Section 2.2, unnumbered Remark / Remark 2.1, `SemiPrimeSubmodules.tex` lines 139–145)

- **Source statement (`arXiv:2412.08153v1`)**: The remark states that Theorem 2.6 need not hold when $M$ is not finitely generated, asserting that for the $\mathbb{Z}$-module
  $$M = \left\{\frac{m}{2^n} \;\middle|\; m, n \in \mathbb{Z}\right\},$$
  the zero submodule $\{0\} \le M$ is colon-semiprime while $M$ contains no prime submodules, so that $\sqrt{\{0\}} = M$.
- **Note**: Viewed as a $\mathbb{Z}$-submodule of $\mathbb{Q}$, $M = \mathbb{Z}[1/2]$ is nonzero and torsion-free over the integral domain $\mathbb{Z}$. Consequently $\{0\} \le M$ is itself a prime $\mathbb{Z}$-submodule (with $(\{0\} :_{\mathbb{Z}} M) = \{0\}$), and every odd prime $p$ gives a maximal (hence prime) submodule $p M < M$. Thus $\sqrt{\{0\}} = \{0\} \neq M$, even though $M$ is indeed not finitely generated over $\mathbb{Z}$ and $\{0\} \le M$ is colon-semiprime. (The remark appears to conflate $M = \mathbb{Z}[1/2]$ with the $2$-divisible torsion quotient $M / \mathbb{Z}$, the Prüfer $2$-group $\mathbb{Z}[1/2]/\mathbb{Z}$, which does lack prime submodules; however, $\{0\} \le M / \mathbb{Z}$ is not colon-semiprime either since $(\{0\} :_{\mathbb{Z}} (x + \mathbb{Z})) = 2^k \mathbb{Z}$ gives $(\{0\} :_{\mathbb{Z}} (x + \mathbb{Z})) (M / \mathbb{Z}) = M / \mathbb{Z}$ for every element.) Furthermore, Theorem 2.6 holds in full generality for all modules over commutative rings without requiring finite generation.
- **Lean formalization (`Papers/arxiv_2412_08153/Radical.lean`)**:
  - `Submodule.dyadicRationals : Submodule ℤ ℚ` defines $M = \{m / 2^n \mid m, n \in \mathbb{Z}\}$ and `Submodule.not_finite_dyadicRationals` proves `¬ Module.Finite ℤ dyadicRationals`.
  - `Submodule.isColonSemiprime_bot_dyadicRationals` verifies that $\{0\} \le M$ is colon-semiprime.
  - `Submodule.isPrime_bot_dyadicRationals` and `Submodule.primeRadical_bot_dyadicRationals_ne_top` refute the second claim by proving `(⊥ : Submodule ℤ dyadicRationals).IsPrime` and `(⊥ : Submodule ℤ dyadicRationals).primeRadical ≠ ⊤`.
  - `Submodule.isLeast_primeRadical_isColonSemiprime` and `Submodule.isColonSemiprime_iff_isRadicalSubmodule` prove Theorem 2.6 unconditionally for all modules over commutative rings.

## Source & Attribution

- **Title**: *A new notion of semiprime submodules*
- **Author**: Masood Aryapoor
- **Copyright**: Copyright © 2024 Masood Aryapoor (retained under the Creative Commons license below)
- **Source**: [arXiv:2412.08153v1](https://arxiv.org/abs/2412.08153) (version `arXiv:2412.08153v1`, published in *Journal of Algebra and Its Applications*, 2025, DOI `10.1142/s0219498826502026`)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at [creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided on an "as-is" basis without warranties of any kind (see Section 5 of the CC BY 4.0 license).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2412_08153.lean`, `Papers/arxiv_2412_08153/*.lean`, and `Papers/arxiv_2412_08153/README.md`) is an AI-generated adaptation derived from the original LaTeX preprint `arXiv:2412.08153v1`.
- **Non-Endorsement**: Neither the original author nor any affiliated institution endorses this formalization.

## Paper-to-Module Map

| Source section & label | Lean module & main declarations |
|:--- |:--- |
| Section 2, Definition 2.1 | [`Semiprime.lean`](Papers/arxiv_2412_08153/Semiprime.lean): `Submodule.IsColonSemiprime`, `Submodule.isColonSemiprime_def`, `Submodule.isColonSemiprime_iff`, `Submodule.isColonSemiprime_top` |
| Section 2.1, Proposition 2.1 | [`Semiprime.lean`](Papers/arxiv_2412_08153/Semiprime.lean): `Submodule.isColonSemiprime_pi_iff`, `Submodule.isColonSemiprime_fin_pi_iff`, `Submodule.isColonSemiprime_ideal_iff` |
| Section 2.1, Proposition 2.2 | [`Semiprime.lean`](Papers/arxiv_2412_08153/Semiprime.lean): `Submodule.isColonSemiprime_sInf`, `Submodule.isColonSemiprime_iInf`, `Submodule.IsColonSemiprime.inf` |
| Section 2.1, Proposition 2.3 | [`Semiprime.lean`](Papers/arxiv_2412_08153/Semiprime.lean): `Submodule.IsPrime.isColonSemiprime` |
| Section 2.1, Proposition 2.4 | [`Semiprime.lean`](Papers/arxiv_2412_08153/Semiprime.lean): `Submodule.IsColonSemiprime.smul_mem_of_sq_smul_mem`, `Submodule.IsColonSemiprime.isRadical_colon_singleton`, `Submodule.IsColonSemiprime.isSemiprime` |
| Section 2.1, Proposition 2.5 | [`Semiprime.lean`](Papers/arxiv_2412_08153/Semiprime.lean): `Submodule.isColonSemiprime_comap_iff_of_surjective`, `Submodule.isColonSemiprime_comap_mkQ_iff`, `Submodule.isColonSemiprime_map_mkQ_iff`, `Submodule.colonSemiprimeQuotientOrderIso` |
| Dauns vs colon-semiprime separation witness | [`Semiprime.lean`](Papers/arxiv_2412_08153/Semiprime.lean): `Submodule.daunsNotColonWitness`, `Submodule.isSemiprime_daunsNotColonWitness`, `Submodule.not_isColonSemiprime_daunsNotColonWitness` |
| Section 2.2, prime radical & Theorem 2.6 | [`Radical.lean`](Papers/arxiv_2412_08153/Radical.lean): `Submodule.primeRadical`, `Submodule.IsRadicalSubmodule`, `Submodule.isLeast_primeRadical_isColonSemiprime`, `Submodule.isColonSemiprime_iff_isRadicalSubmodule`, `Submodule.exists_isPrime_ge_of_isColonSemiprime_ne_top` |
| Section 2.2, Remark 2.1 (dyadic $\mathbb{Z}$-module) | [`Radical.lean`](Papers/arxiv_2412_08153/Radical.lean): `Submodule.dyadicRationals`, `Submodule.not_finite_dyadicRationals`, `Submodule.isColonSemiprime_bot_dyadicRationals`, `Submodule.isPrime_bot_dyadicRationals`, `Submodule.primeRadical_bot_dyadicRationals_ne_top` (see `## Formalization Notes`) |
| Section 2.2, iterated radicals & Theorem 2.7 | [`Radical.lean`](Papers/arxiv_2412_08153/Radical.lean): `Submodule.firstRadical`, `Submodule.iterRadical`, `Submodule.iterRadical_mono`, `Submodule.primeRadical_eq_iSup_iterRadical`, `Submodule.primeRadical_eq_iSup_succ_iterRadical` |
| Intended-domain & multi-step witnesses | [`Radical.lean`](Papers/arxiv_2412_08153/Radical.lean): `Submodule.witnessSubmoduleFinTwoInt`, `Submodule.witnessSubmoduleFinTwoInt_properties`, `Submodule.iterRadical_span_eight_int_strict_chain` |
