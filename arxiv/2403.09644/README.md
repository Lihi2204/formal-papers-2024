# Formalization of *An extension of Wilson's Theorem* (`arXiv:2403.09644v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source reference: Konstantinos Gaitanas, *An extension of Wilson's Theorem*, `arXiv:2403.09644v1` (`main.tex`).

### Note

None. Every formalizable compiled lemma, proposition, theorem, and corollary in `arXiv:2403.09644v1` holds as stated and is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Minor Notation & Proof-Exposition Notes

- **Standing primality convention (Section 2, `main.tex:90`)**: The preprint fixes the standing convention that $p$ always denotes a prime number; in the second theorem of Section 4 (`main.tex:192`, `theorem_prime_multiple`), this assumption is made explicit via `(hp : Nat.Prime p)`.
- **Multiset vs. subset-indexed sum (`main.tex:81-82`, `102`)**: The preprint writes $\mathcal{N}[k]$ for the multiset of products of $k$-subsets of $\{1, \ldots, n - 1\}$ and $\mathcal{N}_1[c]$ for those divisible by $\prod_{p \mid m,\, m < n} m$. Because $(n - 1)!$ is the product of $\{1, \ldots, n - 1\}$, a $c$-subset product is divisible by $\prod_{p \mid m,\, m < n} m$ if and only if the $c$-subset contains all multiples of $p$ strictly less than $n$; the formalization indexes directly over `(Finset.Ico 1 n).powersetCard c`.
- **Minor typographical slips in proof exposition**: In `main.tex:167`, the inequality $x \le \frac{\ln n}{\ln 2}$ is printed with a typographical slip as $x \le \frac{\ln x}{\ln 2}$, and `main.tex:184` cites equation `(2)` where equation `(4)` (Lagrange's polynomial congruence) is intended. Both steps are formalized using the intended expressions.

## Source & Attribution

- **Title**: *An extension of Wilson's Theorem*
- **Author(s)**: Konstantinos Gaitanas
- **Copyright**: Copyright © 2023 Konstantinos Gaitanas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09644 (`arXiv:2403.09644v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Konstantinos Gaitanas's preprint *An extension of Wilson's Theorem* (`arXiv:2403.09644v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, intermediate inequalities, modular and polynomial reductions, theorems, and the main corollary are formalized inside `namespace Papers.arxiv_2403_09644`:

- **Section 1 (Introduction)**: Classical Wilson's Theorem (`wilson_theorem`) and its subset-product reformulation (`wilson_theorem_subsetProdSum`).
- **Section 2 (Notation and preliminaries)**: Subset-product sums $\sum_{M \in \mathcal{N}[k]} M$ (`subsetProdSum`), coprime factorials $(n - 1)!_p$ (`coprimeFactorial`), complement duality (`subsetProdSum_sub_eq_sum_div`, Eq. `(2)`), floor lower bound (`floor_pred_div_ge`, Item `(3)`), Legendre's prime-power divisibility criterion (`pow_dvd_factorial_of_legendre`), modular filtering (`subsetProdSum_zmod_eq_sum_multiples`, Eq. `(3)`), and Lagrange's polynomial congruence (`prod_Ico_X_sub_C_eq_X_pow_sub_one`, Eq. `(4)`).
- **Section 3 (Some useful Lemmas)**: Real-analytic estimates (`lemma_three_one` for $n \ge 25$ and `lemma_three_two` for $3 \le p \le \sqrt{n}$) and their integer valuation step bounds (`two_valuation_step_bound`, `odd_prime_valuation_step_bound`).
- **Section 4 (Main results)**:
  - `theorem_main`: if $n \ge (2c + 3)^2$ and $n$ is not of the form $(c + 1)p$ for any prime $p$, then $\sum_{M \in \mathcal{N}[n - 1 - c]} M \equiv 0 \pmod{n}$.
  - `theorem_prime_multiple`: if $n = (c + 1)p$ with $p$ prime, then $((-1)^c + \sum_{M \in \mathcal{N}[n - 1 - c]} M) \cdot (c + 1) \equiv 0 \pmod{n}$.
  - `corollary_wilson_extension` (and `corollary_wilson_extension_intModEq`): for $n \ge (2c + 3)^2$, $((-1)^c + \sum_{M \in \mathcal{N}[n - 1 - c]} M) \cdot (c + 1) \equiv 0 \pmod{n}$ holds if and only if $n = (c + 1)p$ for some prime $p$.
  - `nonvacuity_witness_c1`: explicit verification for $c = 1$ at $n = 26 = 2 \cdot 13$ (positive) and $n = 25$ (negative).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_09644.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_2403_09644/Defs.lean` | Core definitions, complement duality, floor bound, and Legendre valuation bounds |
| `Papers/arxiv_2403_09644/AnalyticLemmas.lean` | Section 3 logarithmic inequalities and integer valuation bounds |
| `Papers/arxiv_2403_09644/PolynomialCongruence.lean` | Modular filtering, Lagrange polynomial identity, and Vieta coefficient reduction |
| `Papers/arxiv_2403_09644/MainResults.lean` | Wilson's Theorem, Theorem 4.1, Theorem 4.2, Corollary 4.3, and non-vacuity witness |
| `## Formalization Notes` | Formalization notes and comparison with compiled source statements |
