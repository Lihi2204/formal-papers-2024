# Exponential Odd-Distance Sets under the Manhattan Metric (`arXiv:2410.18281`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Alberto Espuny Díaz, Emma Hogan, Freddie Illingworth, Lukas Michel, Julien Portier, and Jun Yan,
> *Exponential Odd-Distance Sets under the Manhattan Metric*, Electronic Journal of Combinatorics
> (2025), `arXiv:2410.18281`.

## Source & Attribution

- **Title**: *Exponential odd-distance sets under the Manhattan metric*
- **Author(s)**: Alberto Espuny Díaz, Emma Hogan, Freddie Illingworth, Lukas Michel, Julien Portier, Jun Yan
- **Source**: [https://arxiv.org/abs/2410.18281](https://arxiv.org/abs/2410.18281) (latest arXiv record: [`arXiv:2410.18281v1`](https://arxiv.org/abs/2410.18281v1), 2024-10-23)
- **Copyright**: Copyright © 2024 Alberto Espuny Díaz, Emma Hogan, Freddie Illingworth, Lukas Michel, Julien Portier, Jun Yan (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2410_18281.lean` and `Papers/arxiv_2410_18281/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Canonical Carriers & Junk-Value Safeguards

- **$\ell_p$ and Manhattan spaces**: Modeled directly on Mathlib's canonical
  `PiLp p (fun _ : Fin n ↦ ℝ)` (`Mathlib.Analysis.Normed.Lp.PiLp`), with $p = 1$ giving the
  Manhattan metric $\lVert x - y \rVert_1 = \sum_{i \in \mathrm{Fin}\,n} \lvert x_i - y_i \rvert$.
- **Coordinate lattices**: `Real.halfIntSet` ($\frac{1}{2}\cdot\mathbb{Z}$), `Rat.dyadicSet`
  ($\mathcal{T} = \{q \in \mathbb{Q} \mid \exists k \in \mathbb{N},\ q.\mathrm{den} = 2^k\}$,
  proved equivalent to integer quotients $m / 2^k$ via `TauCeti.Data.Rat.NumDenDvd` and to
  `Set.range Dyadic.toRat`), and coordinate grids `PiLp.intGrid`, `PiLp.halfIntGrid`,
  `PiLp.dyadicGrid`, and `PiLp.ratGrid`.
- **Unconditional finiteness & extremal-size well-definedness**: Rather than adding extra
  `(hfin : P.Finite)` binders to paper theorems or leaving `sSup` on `ℕ` unguarded, `Defs.lean`
  proves unconditionally via finite-color Ramsey theory on coordinate-order colorings that every
  Manhattan odd-distance set $P \subseteq \mathbb{R}^n$ is finite (`Set.IsOddDistanceSet.finite`)
  with uniformly bounded cardinality (`PiLp.bddAbove_ncard_isOddDistanceSet`). Consequently,
  `PiLp.manhattanOddDistanceNumber n : ℕ` is junk-free, attained
  (`PiLp.exists_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber`), and agrees via coercion
  with the extended-natural `PiLp.oddDistanceNumber 1 n : ℕ∞`
  (`PiLp.coe_manhattanOddDistanceNumber`).

## Source-to-Lean Correspondence (`main.tex`)

| Source item | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 (`sec:intro`, lines 373, 391): equilateral sets, odd-distance sets, $e_p(n) \le \mathrm{odd}_p(n)$ | `Defs.lean` | `Set.IsEquilateral`, `Set.IsOddDistanceSet`, `PiLp.equilateralNumber`, `PiLp.oddDistanceNumber`, `PiLp.manhattanOddDistanceNumber`, `Set.IsEquilateral.exists_smul_isOddDistanceSet`, `PiLp.equilateralNumber_le_oddDistanceNumber` |
| Section 1 (`sec:intro`, lines 416–417): $\mathbb{Z}^n$ parity congruence and size-$3$ obstruction | `HalfIntOptimality.lean` | `PiLp.exists_dist_intCast_and_add_modEq_two_of_sub_mem_intGrid`, `PiLp.ncard_le_two_of_subset_intGrid_of_isOddDistanceSet`, `PiLp.not_exists_subset_intGrid_isOddDistanceSet_three_le_ncard`, `PiLp.not_exists_subset_intGrid_isOddDistanceSet_ncard_eq_two_pow` |
| Lemma 4 (`lem:dim2`, lines 437–451) | `Construction.lean` | `PiLp.exists_halfIntGrid_two_isOddDistanceSet_of_mem_halfIntSet` |
| Theorem 1 (`thm:main`, lines 411–414, 457–498) | `Construction.lean` | `PiLp.exists_halfIntGrid_succ_isOddDistanceSet_two_mul_ncard`, `PiLp.two_pow_le_oddDistanceNumber_and_exists_halfIntGrid`, `PiLp.exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow_of_pos`, `PiLp.two_pow_le_manhattanOddDistanceNumber_of_pos`, `PiLp.two_pow_le_oddDistanceNumber_one_of_pos`, `PiLp.exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow`, `PiLp.two_pow_le_manhattanOddDistanceNumber`, `PiLp.two_pow_le_oddDistanceNumber_one` |
| Proposition 2 (`prop:best`, lines 421–424, 503–524) | `HalfIntOptimality.lean` | `PiLp.ncard_le_two_pow_of_subset_halfIntGrid_of_isOddDistanceSet`, `PiLp.encard_le_two_pow_of_subset_halfIntGrid_of_isOddDistanceSet` |
| Lemma 5 (`lem:rational`, lines 533–573) | `RationalDyadic.lean` | `PiLp.exists_isOddDistanceSet_ncard_eq_and_two_le_abs_sub`, `PiLp.exists_ratGrid_isOddDistanceSet_ncard_eq` |
| Proposition 3 (`prop:powerof2`, lines 428–431, 577–582) | `RationalDyadic.lean` | `Rat.dyadicSet`, `PiLp.dyadicGrid`, `PiLp.exists_dyadicGrid_isOddDistanceSet_ncard_eq`, `PiLp.exists_dyadicGrid_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber` |

## Concrete Intended-Domain Non-Vacuity Benchmarks

- `PiLp.planarHalfIntFour_spec` (`Construction.lean`): explicit 4-point half-integer subset
  $\{(1/2, -1/2), (0, 0), (2, 1), (3/2, 3/2)\} \subseteq (\frac{1}{2}\cdot\mathbb{Z})^2$ achieving
  the sharp $2^2 = 4$ size bound while realizing two distinct odd Manhattan distances ($1$ and $3$),
  so `¬ PiLp.planarHalfIntFour.IsEquilateral`.
- `PiLp.planarIntTriple_spec` (`HalfIntOptimality.lean`): explicit 3-point integer subset
  $\{(0, 0), (1, 0), (0, 1)\} \subseteq \mathbb{Z}^2$ failing `Set.IsOddDistanceSet`.
- `PiLp.planarNonDyadicRatPair_spec` (`RationalDyadic.lean`): explicit 2-point rational odd-distance
  subset $\{(0, 0), (1/3, 2/3)\} \subseteq \mathbb{Q}^2 \setminus \mathcal{T}^2$ whose odd-scalar
  image $3 \cdot P = \{(0, 0), (1, 2)\}$ lies in $\mathcal{T}^2$ and remains an odd-distance set.
