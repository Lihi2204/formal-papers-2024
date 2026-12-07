# Formalization of `arXiv:2403.03549v1` — *The restricted sumsets in finite abelian groups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *The restricted sumsets in finite abelian groups*
- **Authors**: Shanshan Du and Hao Pan
- **Source**: [https://arxiv.org/abs/2403.03549](https://arxiv.org/abs/2403.03549) (`arXiv:2403.03549v1`, submitted 2024-03-06; `main.tex`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (`CC0 1.0`).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) (legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties or conditions of any kind (see Section 4(b) of the CC0 1.0 legal code).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2403_03549/`, the top-level entry module `Papers/arxiv_2403_03549.lean`, and the accompanying documentation `README.md` are an AI-generated Lean 4 formalization adapted from `arXiv:2403.03549v1`. No endorsement by or affiliation with the original authors is implied.

## Scope

- **Coverage**: Complete formalization of `arXiv:2403.03549v1` (Abstract, all cited background inequalities `(1.1)`–`(1.6)` of Section 1, Theorem 1.1 `(1.7)`, and both coset-count regimes `m ≥ k + 1` and `m ≤ k` of Section 2), together with non-cyclic composite-group sharpness witnesses at `k = 2` and `k = 3`.
- **Verification Basis**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only); zero `sorry`, `admit`, custom axioms, or imported megatheorems.

## Mathematical Overview

Let $G$ be a finite additive abelian group with $|G| > 1$, let $\emptyset \neq A \subseteq G$ be a nonempty subset, and let $k \in \mathbb{N}$. Writing
$$k^\wedge A := \{a_1 + \cdots + a_k : a_1, \dots, a_k \in A,\; a_i \neq a_j \text{ for } i \neq j\}$$
for the restricted $k$-fold sumset (`A.val.subsumSet k` on `Finset G`) and $p(G) = \mathrm{minFac}(|G|)$ for the least prime divisor of $|G|$ (`(Fintype.card G).minFac`), Theorem 1.1 (`Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac`) establishes that
$$|k^\wedge A| \ge \min\{p(G),\; k|A| - k^2 + 1\}$$
in $\mathbb{Z}$ for every $k \in \mathbb{N}$ (and in $\mathbb{N}$ whenever $k \le |A|$, via `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac_of_le`), generalizing both the Dias da Silva–Hamidoune theorem in $\mathbb{Z}/p\mathbb{Z}$ and Károlyi's $k = 2$ Erdős–Heilbronn theorem in finite abelian groups.

The proof proceeds by strong induction on $|G|$, choosing an additive subgroup $H \le G$ of prime index $[G : H] = p(G)$ when $|G|$ is composite and partitioning $A$ into $m = |\pi(A)|$ coset fibers $a_i + A_i$ ordered so that $|A_1| \ge \cdots \ge |A_m| \ge 1$:

1. **Large coset count ($m \ge k + 1$)**: Omitting one of the first $k + 1$ coset fibers at a time yields $k + 1$ disjoint coset slices $b_j + U_j \subseteq k^\wedge A$ bounded via the iterated Cauchy–Davenport theorem in $H$. When $m \ge k + 2$ and $k^\wedge \bar{A} \subsetneq G / H$, telescoping coset shells $V_s \subseteq G / H$ bounded via the Dias da Silva–Hamidoune theorem in $G / H \cong \mathbb{Z}/p(G)\mathbb{Z}$ combine with discrete Abel summation to yield $|k^\wedge A| \ge \min\{p(G), k|A| - k^2 + 1\}$.
2. **Small coset count ($m \le k$)**: When $k \ge 3$ and $|A| \ge k + 1$, a water-filling multiplicity vector $(n_1, \dots, n_m)$ summing to $k + 1$ equalizes the fiber slacks $|A_i| - n_i$ up to a single step at index $r \le t$. Perturbing $(n_1, \dots, n_m)$ across $(t - r + 1)$-subsets $I \subseteq \{1, \dots, t\}$ produces at least $\min\{p(G), m + (t - r + 1)(r - 1)\}$ occupied cosets in $G / H$, combining the inductive restricted-sumset bounds on $n_i^\wedge A_i \subseteq H$ with a pairwise Lagrange quadratic inequality to close the induction.

## Module Mapping

| Module | Contents & Source Correspondence (`arXiv:2403.03549v1`) |
|:--- |:--- |
| `PaperLib/Combinatorics/Additive/RestrictedSumset/Basic.lean` | `Finset` restricted $k$-subsum API, `AddMonoid.minOrder G = (Fintype.card G).minFac`, binary and iterated finite-group Cauchy–Davenport bounds (`(1.1)`–`(1.3)`), index-$p$ subgroup existence, sorted coset-fiber decomposition, and discrete Abel summation. |
| `PaperLib/Combinatorics/Additive/RestrictedSumset/PrimeField.lean` | Falling-factorial Vandermonde determinant (`Matrix.det_eval_descPochhammer`, `Matrix.det_descFactorial`), multinomial–Vandermonde coefficient identity (`MvPolynomial.coeff_vandermonde_mul_sum_pow`), and the Alon–Nathanson–Ruzsa polynomial-method proof of the Dias da Silva–Hamidoune theorem (`(1.4)`–`(1.5)`, `ZMod.card_subsumSet_ge_dias_da_silva_hamidoune`, `AddCommGroup.card_subsumSet_ge_of_prime_card`). |
| `PaperLib/Combinatorics/Additive/RestrictedSumset/Karolyi.lean` | Károlyi's theorem for $2^\wedge A$ in finite abelian groups (`(1.6)`, `Finset.card_subsumSet_two_ge_min_minFac`, `Finset.card_subsumSet_two_ge_min_minFac_of_le`) and sharpness witnesses in `ZMod 2 × ZMod 2` and `ZMod 5 × ZMod 5`. |
| `Papers/arxiv_2403_03549/LargeCosetCount.lean` | Section 2, $m \ge k + 1$ regime (lines 207–262, `(2.1)`–`(2.2)`): `Papers.arxiv_2403_03549.coset_erase_subsumSet_subset_and_card_ge`, `Papers.arxiv_2403_03549.sum_card_subsumSet_coset_shell_ge`, and `Papers.arxiv_2403_03549.card_subsumSet_ge_of_coset_card_ge_succ`. |
| `Papers/arxiv_2403_03549/SmallCosetCount.lean` | Section 2, $m \le k$ regime (lines 264–471, `(2.3)`–`(2.16)`): `Papers.arxiv_2403_03549.exists_water_filling_multiplicities`, `Papers.arxiv_2403_03549.perturbedMult`, `Papers.arxiv_2403_03549.perturbedMult_update_sum_nsmul`, `Papers.arxiv_2403_03549.nonempty_sum_subsumSet_perturbedMult`, `Papers.arxiv_2403_03549.card_fiber_subsumSet_sum_ge_min_minFac`, `Papers.arxiv_2403_03549.fiber_quadratic_sum_eq`, `Papers.arxiv_2403_03549.minFac_le_or_sum_fiber_add_le_card_subsumSet`, and `Papers.arxiv_2403_03549.water_filling_quadratic_le`. |
| `Papers/arxiv_2403_03549/MainTheorem.lean` | Theorem 1.1 (`(1.7)`) and Section 2 inductive synthesis: `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac`, `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minFac_of_le`, `Papers.arxiv_2403_03549.card_subsumSet_ge_min_minOrder`, and $k = 3$ sharpness witnesses in `ZMod 5 × ZMod 5`. |
| `Papers/arxiv_2403_03549.lean` | Top-level paper entry module exporting `LargeCosetCount`, `SmallCosetCount`, and `MainTheorem`. |
