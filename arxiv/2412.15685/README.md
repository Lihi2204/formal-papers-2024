# Shiftable Heffter Spaces (`arXiv:2412.15685v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Marco Buratti** and **Anita Pasotti**, *Shiftable Heffter spaces* (`arXiv:2412.15685v1`).

## Formalization Notes

Formalization notes for Marco Buratti and Anita Pasotti, *Shiftable Heffter spaces* (`arXiv:2412.15685v1`, `main.tex`).

### 1. Proposition 1.5 (`main.tex`, lines 239–243): Omitted $3 \le k \le n$ Parameter Bounds

- **Compiled statement (`arXiv:2412.15685v1`, `main.tex:239–243`)**:
  > There exists an integer $(nk, k; 2)$ Heffter space if and only if $nk \equiv 0$ or $3 \pmod 4$.
  > There exists a shiftable $(nk, k; 2)$ Heffter space if and only if $k$ is even and $nk \equiv 0 \pmod 4$.

- **Note**:
  Proposition 1.5 summarizes the characterization of square integer and shiftable Heffter arrays $H(n; k)$ from Archdeacon, Dinitz, Donovan, and Yazıcı (*Des. Codes Cryptogr.* **77** (2015), 409–426, Theorem 1.2) and Dinitz and Wanless (*Ars Math. Contemp.* **13** (2017), 81–93, Theorem 1.1), leaving implicit the Heffter-array parameter bounds $n \ge k \ge 3$ recalled earlier in `main.tex:126`. Without $3 \le k \le n$ (and $4 \le k$ when $k$ is even), the backward ("if") implication does not hold for positive integers $n, k \ge 1$:
  1. **$(n, k) = (3, 1)$** (`Papers.arxiv_2412_15685.prop_1_5_counterexample_three_one` in `Papers/arxiv_2412_15685/DegreeTwo.lean`): $n = 3 \ge 1$, $k = 1 \ge 1$, and $nk = 3 \equiv 3 \pmod 4$, yet no integer $(3, 1; 2)$ Heffter space exists because $0 \notin V$ precludes singleton zero-sum blocks (`IsIntHeffterSpace.three_le_k`).
  2. **$(n, k) = (2, 2)$** (`Papers.arxiv_2412_15685.prop_1_5_counterexample_two_two` in `Papers/arxiv_2412_15685/DegreeTwo.lean`): $n = 2 \ge 1$, $k = 2$ is even, and $nk = 4 \equiv 0 \pmod 4$, yet no shiftable (or integer) $(4, 2; 2)$ Heffter space exists because $x \in V \implies -x \notin V$ precludes $2$-element zero-sum blocks (`IsShiftableHeffterSpace.four_le_k`).
  3. **$(n, k) = (1, 4)$** (`Papers.arxiv_2412_15685.prop_1_5_counterexample_one_four` in `Papers/arxiv_2412_15685/DegreeTwo.lean`): $n = 1 \ge 1$, $k = 4 \ge 3$ is even, and $nk = 4 \equiv 0 \pmod 4$, yet neither a shiftable nor an integer $(4, 4; 2)$ Heffter space exists because two parallel classes of $4$-element blocks on a $4$-element set must share a $4$-element block, violating orthogonality ($k^2 \le nk$, i.e. $k \le n$, `IsIntHeffterSpace.k_le_n_of_two`).

- **Formalization**:
  In `Papers/arxiv_2412_15685/DegreeTwo.lean`, we formalize both:
  - the equivalences under the standing Heffter-array bounds $3 \le k \le n$, `Papers.arxiv_2412_15685.exists_isIntHeffterSpace_two_iff_of_bounds` and `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_two_iff_of_bounds`; and
  - the unconditional equivalences for all $n, k \in \mathbb{N}$, `Papers.arxiv_2412_15685.exists_isIntHeffterSpace_two_iff` ($3 \le k \land k \le n \land (4 \mid nk \lor nk \bmod 4 = 3)$) and `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_two_iff` ($4 \le k \land k \le n \land \mathrm{Even}\,k \land 4 \mid nk$).
  All three counterexamples above are proved strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *Shiftable Heffter spaces*
- **Author(s)**: Marco Buratti, Anita Pasotti
- **Copyright**: Copyright © 2024 Marco Buratti, Anita Pasotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15685 (`arXiv:2412.15685v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Sections 1–3 constructions, theorems, and examples**: Formalizes every definition, lemma, proposition, theorem, remark, and concrete example in Sections 1–3 of `arXiv:2412.15685v1` — including integer and shiftable $(v, k; r)$ Heffter spaces and their reduction to $\mathbb{Z}/(2v+1)\mathbb{Z}$, the recursive $\star$-product construction of shiftable $(vw, kn; r)$ Heffter spaces (Theorem 2.1), diagonal resolvable spaces on $n \times n$ arrays (Proposition 3.1), Margossian's construction of pandiagonal conjugate-paired magic squares of doubly-even order (Lemma 3.2), the direct construction of shiftable $(n^2, n; 3)$ Heffter spaces and square Heffter arrays $H(n; n)$ for $4 \mid n$ (Theorem 3.5 and Remark 3.8), $(mn, n; 3)$ resolvable spaces for $m \ge n \ge 1$, the combined existence of shiftable $(16\ell^2 mn, 4\ell n; 3)$ Heffter spaces (Theorem 3.9), the infinitude of degree-$3$ Heffter spaces where $2v + 1$ is not a prime power, and all eight explicit examples.
- **Degree-2 spectrum (`DegreeTwo.lean`, Proposition 1.5)**: Formalizes the two-way equivalence between $(nk, k; 2)$ Heffter spaces and square integer Heffter arrays $H(n; k)$, all necessary parameter conditions, base-case $(12, 3; 2)$ and $(16, 4; 2)$ witnesses, the boundary counterexamples documented in `## Formalization Notes`, and the full existence spectrum of degree-$2$ integer and shiftable $(nk, k; 2)$ Heffter spaces via Dinitz–Wanless (2017) and Archdeacon–Dinitz–Donovan–Yazıcı (2015) (`PaperLib.Combinatorics.BlockDesign.HeffterArrayExistence`).

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2412_15685` and are re-exported by `Papers/arxiv_2412_15685.lean`:

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/BlockDesign/HeffterSpace.lean` | Group half-sets (`BlockDesign.IsGroupHalfSet`), integer half-sets (`BlockDesign.IsIntHalfSet`), resolvable $(v, k; r)$ spaces (`BlockDesign.IsResolvableSpace`) with bridges to `Finpartition`, `BlockDesign.IsParallelClass`, `BlockDesign.IsResolution`, `Configuration.PartialLinear`, and `Configuration.IsTactical`, and $(v, k; r)$ Heffter spaces (`BlockDesign.IsHeffterSpace`) under standard Lean axioms. |
| `PaperLib/Combinatorics/BlockDesign/HeffterArray.lean` | Square integer and shiftable Heffter arrays $H(n; k)$ (`BlockDesign.IsIntegerHeffterArray`, `BlockDesign.IsShiftableHeffterArray`), cell/set equivalences, two-way equivalence with degree-$2$ zero-sum resolvable spaces on integer half-sets, necessary bounds, and $H(4; 3)$ and $H(4; 4)$ witnesses under standard Lean axioms. |
| `PaperLib/Combinatorics/BlockDesign/HeffterArrayExistence.lean` | Published external existence pillars `BlockDesign.exists_isIntegerHeffterArray` and `BlockDesign.exists_isShiftableHeffterArray`, `@[megatheorem_corollary]` characterizations, and unmarked base-case and sharpness theorems under standard Lean axioms. |
| `Papers/arxiv_2412_15685/Defs.lean` | Positive/negative parts `posPart` and `negPart`, `IsHeffterSystem`, `IsIntHeffterSpace`, `IsShiftableHeffterSpace`, `IsShiftableHeffterSystem`, modulo-$(2v+1)$ reduction `IsIntHeffterSpace.isHeffterSpace_zmod`, parameter bounds ($3 \le k$, $4 \le k$, $4 \mid v$), and `not_isPrimePow_two_mul_sixteen_sq_add_one`. |
| `Papers/arxiv_2412_15685/DegreeTwo.lean` | Intersection correspondence between $(nk, k; 2)$ Heffter spaces and $H(n; k)$ arrays, Proposition 1.5 (`exists_isIntHeffterSpace_two_iff_of_bounds`, `exists_isShiftableHeffterSpace_two_iff_of_bounds`, `exists_isIntHeffterSpace_two_iff`, `exists_isShiftableHeffterSpace_two_iff`), and Proposition 1.5 boundary counterexamples. |
| `Papers/arxiv_2412_15685/RecursiveConstruction.lean` | Operation `starOp` ($a \star b$), `starBlock`, `starClass`, Cases $r = 1$, $r = 2$, and general $r \ge 1$ of Theorem 2.1 (`IsShiftableHeffterSpace.star`, `exists_isShiftableHeffterSpace_mul`). |
| `Papers/arxiv_2412_15685/PandiagonalMagic.lean` | Right, left, and good diagonals of $n \times n$ arrays, Proposition 3.1 (`isResolvableSpace_odd_diagonals`, `isResolvableSpace_even_diagonals`, `not_isResolvableSpace_even_four_diagonals`), magic/normal/pandiagonal/Margossian squares, and Lemma 3.2 (`isMargossianMagicSquare_margossianSquare`, `exists_isMargossianMagicSquare`). |
| `Papers/arxiv_2412_15685/MainConstruction.lean` | Theorem 3.5 (`isShiftableHeffterSpace_shiftedSquare_of_eight_dvd`, `isShiftableHeffterSpace_shiftedSquare_of_mod_eight_eq_four`, `exists_isShiftableHeffterSpace_sq_of_four_dvd`), Examples 3.6–3.7 ($M'(4)$, $M'(8)$), Remark 3.8 (`isShiftableHeffterArray_shiftedMargossianSquare`), $(mn, n; 3)$ spaces (`exists_isResolvableSpace_mul_three`), Theorem 3.9 (`exists_isShiftableHeffterSpace_sixteen_mul`), and infinite non-prime-power families (`infinite_not_isPrimePow_exists_isHeffterSpace_three`). |
| `Papers/arxiv_2412_15685/SmallExamples.lean` | Explicit verification of Examples 1.3 ($(20, 4; 3)$), 1.4 ($(24, 4; 3)$), 2.2 ($(40, 4; 3)$), 2.3 ($(80, 8; 3)$ and $K_4$ one-factorization), 3.3 ($M(4)$), and 3.4 ($M(8)$). |
