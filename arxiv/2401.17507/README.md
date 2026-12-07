# On Skew Corner-Free Sets (`arXiv:2401.17507v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Cosmin Pohoata and Dmitrii Zakharov**, *On skew corner-free sets*
(`arXiv:2401.17507v1`).

## Formalization Notes

Both main theorems of Cosmin Pohoata and Dmitrii Zakharov, *On skew corner-free sets*
(`arXiv:2401.17507v1`, Theorems 1.1 and 1.2), hold verbatim as stated without modification. Two
minor typographical slips in intermediate display equations in Section 3 of `arXiv:2401.17507v1` are
recorded below together with their concrete witnesses and exact formalized forms in
`Papers/arxiv_2401_17507/CrootLevPach.lean`.

### 1. Strict Inequality Shift in the Complement Monomial Count (`arXiv:2401.17507v1`, Section 3, line 213)

- **Source location**: `arXiv:2401.17507v1`, Section 3 (`main.tex`,
  line 213).
- **Source statement**: Having defined $M_d(q, n)$ as the set of $q$-power-free monomials of total
  degree *at most* $d$ and $m_d(q, n) = |M_d(q, n)|$ (line 191), the proof notes that
  $q^n - m_d(q, n)$ counts $q$-power-free monomials of degree strictly greater than $d$, which are
  in bijection with monomials of degree *strictly less than* $(q - 1)n - d$, and then writes the
  equality $q^n - m_d(q, n) = m_{(q - 1)n - d}(q, n)$.
- **Formalization note**: Because strict inequality $\deg < (q - 1)n - d$ for integer degrees is
  equivalent to $\deg \le (q - 1)n - 1 - d$, the exact identity for $d < (q - 1)n$ is
  $$q^n - m_d(q, n) = m_{(q - 1)n - 1 - d}(q, n),$$
  while $q^n - m_d(q, n) \le m_{(q - 1)n - d}(q, n)$ holds as an inequality for all $d$. At the
  cap-set parameters $(q, n, d) = (3, 3, 4)$ ($q = 3$ prime, $n = 3$, $d = 2(q - 1)n / 3 = 4$),
  $3^3 - m_4(3, 3) = 27 - 23 = 4$, whereas $m_{(3 - 1)\cdot 3 - 4}(3, 3) = m_2(3, 3) = 10$.
  Moreover, retaining the exact $-1$ shift allows the choice $d = \lfloor 2(q - 1)n / 3 \rfloor$ on
  line 215 to yield $2 m_{\lfloor d / 2 \rfloor}(q, n) + (q^n - m_d(q, n)) \le
  3 m_{\lfloor (q - 1)n / 3 \rfloor}(q, n)$ across all residue classes of $(q - 1)n \bmod 3$.
- **Lean declarations** (`Papers/arxiv_2401_17507/CrootLevPach.lean`):
  - Witness: `pow_sub_monomialCount_three_three_four_ne` (with `monomialCount_three_three_four` and
    `monomialCount_three_three_two`).
  - Amended identities and bounds: `pow_sub_monomialCount_eq_card_lt`,
    `pow_sub_monomialCount_eq_sub_one`, `pow_sub_monomialCount_le`, and
    `two_mul_monomialCount_add_pow_sub_le`.

### 2. Missing Exponent $n$ in the Section 3 Chernoff Display (`arXiv:2401.17507v1`, Section 3, line 218)

- **Source location**: `arXiv:2401.17507v1`, Section 3 (`main.tex`,
  line 218).
- **Source statement**: Line 218 writes
  $$m_{(q - 1)n / 3}(q, n) \le \inf_{0 < x < 1} x^{-(q - 1)n / 3}(1 + x + \dots + x^{q - 1}) =
    q^{(1 - c_q)n}.$$
- **Formalization note**: The factor $(1 + x + \dots + x^{q - 1})$ in the middle expression omits
  the exponent $n$. At $(q, n) = (3, 3)$ and $x = 1 / 2 \in (0, 1)$, the un-exponentiated expression
  evaluates to $(1 / 2)^{-2}(1 + 1 / 2 + 1 / 4) = 7 < 10 = m_2(3, 3)$, so the infimum without the
  $n$-th power is strictly smaller than $m_{(q - 1)n / 3}(q, n)$. Restoring the intended $n$-th
  power $(1 + x + \dots + x^{q - 1})^n$ makes both the Chernoff upper bound and the identity with
  $q^{(1 - c_q)n}$ hold for all $q \ge 2$ and $n \ge 0$.
- **Lean declarations** (`Papers/arxiv_2401_17507/CrootLevPach.lean`):
  - Witness: `sInf_image_unexpChernoff_three_three_lt_monomialCount`.
  - Amended identity and bound: `sInf_image_chernoffPow_eq_rpow_one_sub_skewCornerExp` and
    `monomialCount_le_rpow_one_sub_skewCornerExp`.

## Source & Attribution

- **Title**: On skew corner-free sets
- **Authors**: Cosmin Pohoata and Dmitrii Zakharov
- **Copyright**: Copyright © 2024 Cosmin Pohoata, Dmitrii Zakharov (retained under the Creative
  Commons license below)
- **Source**: <https://arxiv.org/abs/2401.17507v1> (formalized version: `arXiv:2401.17507v1`,
  submitted January 30, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical deed <https://creativecommons.org/licenses/by/4.0/> and legal code
  <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The original source paper is provided "as-is" and without
  warranties of any kind, as set forth in Section 5 of `CC BY 4.0`
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2401_17507/` (and
  `Papers/arxiv_2401_17507.lean`) together with `README.md` are an AI-generated
  formalization (authored by Google DeepMind and licensed under `Apache-2.0`) adapted from the
  source preprint `arXiv:2401.17507v1`, translating its mathematical definitions, lemmas, and
  proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original
  authors or copyright holders is implied.

## Scope

Every definition, intermediate lemma, and main theorem of `arXiv:2401.17507v1` is formalized inside
`namespace Papers.arxiv_2401_17507` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external
axioms:

- **Theorem 1.1 (`exists_skewCornerFree_Icc_int`, `exists_skewCornerFree_Icc_nat`,
  `exists_no_skew_corners_Icc_int`, `rpow_five_div_four_isBigO_maxSkewCornerFreeCard`)**: There
  exists an absolute constant $c > 0$ such that for every $n \in \mathbb{N}$, $[n]^2$ contains a
  skew corner-free subset $S$ of size $|S| \ge c n^{5/4}$, disproving Pratt's $O(n^{1+\varepsilon})$
  conjecture (`not_forall_eps_skewCornerFree_bound`).
- **Theorem 1.2 (`card_le_three_mul_rpow_of_isSkewCornerFree`,
  `card_le_three_mul_rpow_of_no_skew_corners`, `exists_pos_exp_skewCornerFree_bound`)**: For every
  prime $q \ge 2$, the constant $c_q$ defined by
  $q^{1 - c_q} = \inf_{0 < x < 1} x^{-(q - 1) / 3}(1 + x + \dots + x^{q - 1})$ satisfies $c_q > 0$
  (`skewCornerExp_pos`, `rpow_one_sub_skewCornerExp`), and every skew corner-free subset
  $S \subseteq \mathbb{F}_q^n \times \mathbb{F}_q^n$ satisfies $|S| \le 3 q^{(2 - c_q)n}$.
- **Lemma 3.1 (`rank_matrix_le_two_mul_monomialCount`, `rank_translateSubMatrix_le`)**: The
  Croot–Lev–Pach rank bound $\mathrm{rank}(A) \le 2 m_{\lfloor d / 2 \rfloor}(q, n)$ formalized on
  the bivariate $q$-power-free total-degree-$\le d$ polynomial space (matching its citation to
  Petrov–Pohoata and its application to $A_{y, z} = P(x + y - z)$ for $P \in \mathcal{V}_d(q, n)$).

## Module Guide

| Paper Section (`arXiv:2401.17507v1`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1, equation (1) & Section 2 shift/Freiman tools | `Papers/arxiv_2401_17507/SkewCorner.lean` | `IsSkewCorner`, `IsSkewCornerFree`, group triple equivalences, `IsSkewCornerFree.isCornerFree`, Freiman $2$-homomorphism permanence, random-shift box averaging |
| Section 2 (first half: Hermitian unital in $\mathbb{F}_{p^2}^2$) | `Papers/arxiv_2401_17507/HermitianUnital.lean` | Galois conjugation, Hermitian norm, affine Hermitian unital $Q$ ($|Q| = p^3 - p$), Nikodym tangent lines $\ell_x$, skew corner-free incidence set $S'$ and $\mathbb{F}_p^4$ transport |
| Section 1 (Theorem 1.1) & Section 2 (second half: box embedding) | `Papers/arxiv_2401_17507/GridConstruction.lean` | Box $[p / 10]^4$, no-carry base-$p$ map $\psi$, Bertrand prime selection, Theorem 1.1 ($\Omega(n^{5/4})$ lower bound in $[n]^2$), refutation of Pratt's conjecture |
| Section 3 (monomials, Lemma 3.1, Chernoff exponent $c_q$) | `Papers/arxiv_2401_17507/CrootLevPach.lean` | $q$-power-free polynomial spaces $\mathcal{V}_d(q, n)$ via `MvPolynomial`, Lemma 3.1 (Croot–Lev–Pach), maximum-support subspace lemma, degree-complement duality, $c_q > 0$ |
| Section 1 (Theorem 1.2) & Section 3 (column bound) | `Papers/arxiv_2401_17507/FiniteFieldBound.lean` | Column decomposition $|S| = \sum_{x \in X} |C_x|$, vanishing subspace $V$, diagonal submatrix rank bound, Theorem 1.2 ($|S| \le 3 q^{(2 - c_q)n}$), diagonal & Hermitian witnesses |
| Umbrella | `Papers/arxiv_2401_17507.lean` | Public re-export of all paper modules |
