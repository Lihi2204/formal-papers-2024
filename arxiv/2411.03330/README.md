# Composite Numbers in an Arithmetic Progression (`arXiv:2411.03330v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hung Viet Chu, Steven J. Miller, and Joshua M. Siktar, *Composite Numbers in an Arithmetic Progression* (`arXiv:2411.03330v1`).

## Source & Attribution

- **Title**: *Composite Numbers in an Arithmetic Progression*
- **Author(s)**: Hung Viet Chu, Steven J. Miller, Joshua M. Siktar
- **Copyright**: Copyright © 2024 Hung Viet Chu, Steven J. Miller, Joshua M. Siktar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03330 (`arXiv:2411.03330v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, propositions, and theorems across Sections 1–4 and Appendix A of `arXiv:2411.03330v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Results in Sections 3 and 4 that explicitly assume the Twin Prime Conjecture take `(htwin : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite)` as an explicit hypothesis.
- Pedagogical commentary, open-ended student exploration prompts, and uncompiled commented-out blocks in the source TeX are excluded from formalization.

## Module Structure

- [`Papers/arxiv-2411.03330.lean`](Papers/arxiv_2411_03330/): root export module re-exporting all formalization submodules.
- [`Papers/arxiv-2411.03330/ZeroDensityOfPrimes.lean`](Papers/arxiv_2411_03330/ZeroDensityOfPrimes.lean): Proposition 2.1 (`Prop: ZeroDense`, $\lim_{x \to \infty} \pi(\lfloor x \rfloor)/x = 0$) and its elementary central-binomial and dyadic-decomposition proof from Appendix A (`sec:proofpropzerodense`).
- [`Papers/arxiv-2411.03330/TelhciridProgression.lean`](Papers/arxiv_2411_03330/TelhciridProgression.lean): Section 1 remark on non-coprime moduli and Proposition 1.2 (`Prop: Telhcirid`, infinitely many composites congruent to $b \pmod a$ for $a \neq 0$) proved by all three methods in Section 2 (zero density of primes, quadratic algebraic witnesses, and odd-power cyclotomic factorizations).
- [`Papers/arxiv-2411.03330/RefinedProgression.lean`](Papers/arxiv_2411_03330/RefinedProgression.lean): Section 3 (`Sec: refined`) on arbitrarily long blocks of consecutive composites in $an + b$ (both zero-density and factorial proofs), asymptotic natural density $1$ of composite terms, the asymptotic upper bound $a^2$ on prime runs, sharpness at $a = 1$, and the exact asymptotic run length $2$ for $2n + 1$.
- [`Papers/arxiv-2411.03330/AdvancedExtensions.lean`](Papers/arxiv_2411_03330/AdvancedExtensions.lean): Section 4 on infinitely many squarefree $k$-composites in $an + b$ ($\gcd(a, b) = 1$), infinitely many composite values of non-constant integer polynomials $f \in \mathbb{Z}[X]$, infinitely many $3$-composites in $4n + 3$ under `TwinPrimeConjecture`, and existence of a real exponent $s \in (2, 3)$ solving $4^s + 5^s = 6^s$.

## Formalization Notes

- The conditional results in Sections 3 and 4 that assume the Twin Prime Conjecture take `{p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite` directly as an explicit hypothesis.
