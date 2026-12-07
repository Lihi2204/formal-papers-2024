# Admissible Sets Do Not Exist for All Parameters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luke Pebody, *Admissible sets do not exist for all parameters* (`arXiv:2403.00478`, compiled from `admissable.tex`).

## Formalization Notes

The notes below record statement and proof-step discrepancies found while formalizing Luke Pebody, *Admissible sets do not exist for all parameters* (`admissable.tex`, `arXiv:2403.00478`). Each entry cites the exact compiled TeX location, gives a compiling Lean counterexample satisfying all standing assumptions of the preprint, and identifies the repaired Lean statement.

---

### 1. Proof of Lemma 7: Colour `112` triple clash choice

- **Source location**: `admissable.tex:231-234` (`arXiv:2403.00478`).
- **Source statement**: In the proof of Lemma 7, it is stated that if $m \ge 4$ and every triple in $\binom{[m]}{3}$ has colour `111` or `112`, then the vectors $v(1, 4)$, $v(2, 4)$, and $v(3, 4)$ are $0110\ldots$, $1010\ldots$, and $1100\ldots$, respectively, and form a clash.
- **Note**: For a constant colour-`112` triple colouring $c_S(i, j, k) = (v(i, j)_k, v(i, k)_j, v(j, k)_i) = (1, 1, 2)$ ($i < j < k$), the triples $\{1, 2, 4\}$, $\{1, 3, 4\}$, and $\{2, 3, 4\}$ impose $v(2, 4)_1 = 2$, $v(3, 4)_1 = 2$, and $v(3, 4)_2 = 2$. Consequently, the prefix of $v(1, 4)$ is $0110\ldots$, while $v(2, 4)$ starts $2010\ldots$ and $v(3, 4)$ starts $2200\ldots$. At coordinate $2$ (zero-indexed coordinate `1`), these three vectors take values $(1, 0, 2)$—two distinct nonzero entries—so $\{v(1, 4), v(2, 4), v(3, 4)\}$ does not form a three-element clash.
- **Lean counterexample**: `Papers/arxiv_2403_00478/UpperBound.lean` defines the explicit $I(4, 2)$ set `exI42Color112` (`isI_exI42Color112`), verifies that every $3$-subset of `Fin 4` receives colour `1` (`112`) in `tripleColoring_exI42Color112`, and proves that the right-anchored triple `(v(0, 3), v(1, 3), v(2, 3))` does not clash in `not_isThreeClash_exI42Color112_right_anchor`.
- **Formalized statement**: Lemma 7 itself remains completely valid. For any colour `c = (p, q, r)` with $p = q$ (including `111`, `112`, `221`, and `222`), the left-anchored triple `{v(1, 2), v(1, 3), v(1, 4)}` always forms a three-element clash (`isThreeClash_left_anchor` and `isThreeClash_exI42Color112_left_anchor`), while the right-anchored triple `{v(1, 4), v(2, 4), v(3, 4)}` clashes whenever $q = r$ (`111`, `122`, `211`, `222`; `isThreeClash_right_anchor`). Together these yield `card_le_three_of_isUniformMono` and `le_three_of_const_tripleColoring` in `Papers/arxiv_2403_00478/UpperBound.lean`.

---

### 2. Proof of Theorem 1: Arithmetic sign in the $S_2$ parameter reduction

- **Source location**: `admissable.tex:270-271` (`arXiv:2403.00478`).
- **Source statement**: Applying repeated $S_2$ step-downs to an $I(m, w)$ admissible set with $4 \le w \le m - 2$, the proof writes that "an $I((m - w) - 4, 4)$ admissible set exists and so $m - w < C_1 + 4$."
- **Note**: Each $S_2$ step decreases both $m$ and $w$ by $1$, so reducing the second parameter from $w$ to $4$ takes $w - 4$ steps and shifts the first parameter from $m$ to $m - (w - 4) = m - w + 4$, producing an $I(m - w + 4, 4)$ admissible set and the sharper bound $m - w + 4 < C_1$ (i.e., $m - w < C_1 - 4$), rather than $I((m - w) - 4, 4)$. On $(m, w) = (6, 4)$—which lies in the range $4 \le w \le m - 2$ and admits an $I(6, 4)$ admissible set—the expression $(m - w) - 4$ equals $-2 < 0$, whereas $m - (w - 4) = 6$.
- **Lean counterexample**: `Papers/arxiv_2403_00478/Examples.lean` constructs the explicit $15$-element $I(6, 4)$ admissible set `exI64` (`isIAdmissible_exI64`) and proves `exI64_sub_four_lt_zero`, confirming `4 ≤ 4`, `4 + 2 ≤ 6`, existence of an $I(6, 4)$ admissible set, and `(6 : ℤ) - 4 - 4 < 0`.
- **Formalized statement**: `sub_add_four_lt_ramseyFourTypeBound` in `Papers/arxiv_2403_00478/Summary.lean` establishes `m - w + 4 < ramseyFourTypeBound` whenever `4 ≤ w ≤ m` and an $I(m, w)$ admissible set exists, yielding Theorem 1 (`finite_isIAdmissible_between_four_and_sub_two`).

---

### 3. Section 4: Weight-`3` boundary construction (`type 123` vs. `type 121`)

- **Source location**: `admissable.tex:285-286` (`arXiv:2403.00478`).
- **Source statement**: Section 4 states that "the vectors of weight 3 and type 123 form an $I(m, 3)$ admissible set."
- **Note**: Admissible sets lie in $\{0, 1, 2\}^m$, so nonzero coordinates take values in $\{1, 2\}$ and no vector has nonzero prefix `123`. For any $m \ge 3$, the collection of weight-$3$ vectors of type `123` in $\{0, 1, 2\}^m$ is empty and therefore cannot be an $I(m, 3)$ set. As stated earlier in the Abstract (`admissable.tex:63-64`), the intended weight-$3$ construction is type `121`.
- **Lean counterexample**: `not_isIAdmissible_natType123` in `Papers/arxiv_2403_00478/Summary.lean` proves that for every $m \ge 3$, any finset `A : Finset (Fin m → Fin 3)` consisting of weight-$3$ vectors of natural-valued type `![1, 2, 3]` fails `IsIAdmissible m 3 A`.
- **Formalized statement**: `isIAdmissible_type121` in `Papers/arxiv_2403_00478/Summary.lean` proves that for every $m : \mathbb{N}$, the set of weight-$3$ vectors of type `121` (`monotypeSet 3 type121`) forms an $I(m, 3)$ admissible set, completing `exists_isIAdmissible_of_not_between`.

## Source & Attribution

- **Title**: *Admissable sets do not exist for all parameters*
- **Author(s)**: Luke Pebody
- **Copyright**: Copyright © 2024 Luke Pebody (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00478 (`arXiv:2403.00478v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, claims, lemmas, theorems, corollaries, and explicit parameter constructions in Sections 1–4 of the preprint (`admissable.tex`, lines 76–309). Every declaration is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external pillar axioms. The finite multicolor hypergraph Ramsey numbers $R^{(4)}(5, 5, 5, 5, 5, 5, 6, 6)$ and $R^{(3)}(4, 4, 4, 4, 4, 4, 6, 6)$ are instantiated from the proved Erdős–Rado hypergraph Ramsey theorem in `PaperLib.Combinatorics.Ramsey.HypergraphRamsey`.

The following parts of the preprint are narrative context or external results and are **not** formalized:

1. **Cap-set lifting consequences (Abstract and Section 4, `admissable.tex:47-52, 299-308, 320-323`)**: the cited Edel and Tyrrell constructions relating admissible sets to lower bounds for cap sets in $\mathbb{F}_3^n$ (such as $(2.218)^n$, $(124^{1/6} - \epsilon)^n$, and the asymptotic $f(m, w)$ bound). Note that the direct combinatorial refutation showing $I(31k, 28k)$ admissible sets do not exist for sufficiently large $k$ (`admissable.tex:302-303`) *is* formalized in `eventually_not_isIAdmissible_31_28`.
2. **Computational search and open questions (Section 4, `admissable.tex:310-318`)**: the `clingo` answer-set-programming construction of an $I(12, 4)$ admissible set and the two open questions (Question 9).

## Module Overview

- `Papers/arxiv_2403_00478.lean`: umbrella export module.
- `Papers/arxiv_2403_00478/Basic.lean`: supports, fibers $V_S$, $I(m, w)$ sets, two- and three-element clashes, admissible sets, coordinate involution $v \mapsto v^*$, coordinate restrictions, and small $I(3, 2)$ non-vacuity checks.
- `Papers/arxiv_2403_00478/Types.lean`: prefix types, typed clashes, star invariance, nonexistence of monotype $I(5, 4)$ and $I(6, 4)$ admissible sets, exhaustive classification of weight-$\ge 4$ vectors, and $I(N, 4)$ nonexistence for $N \ge R^{(4)}(5, 5, 5, 5, 5, 5, 6, 6)$.
- `Papers/arxiv_2403_00478/UpperBound.lean`: missing-pair vectors $v(i, j)$, the induced $8$-coloring on $3$-subsets, monochromatic bounds (`m ≤ 3` and `m ≤ 5`), $I(m, m - 2)$ nonexistence for $m \ge R^{(3)}(4, 4, 4, 4, 4, 4, 6, 6)$, sharpness witness `exI31`, and constant-`112` `I(4, 2)` counterexample `exI42Color112`.
- `Papers/arxiv_2403_00478/Summary.lean`: step-down reductions $S_1$ and $S_2$, main finiteness theorem, $I(31k, 28k)$ refutation, explicit constructions for $I(m, 1)$, $I(m, 2)$, $I(m, 3)$, $I(m, m - 1)$, and $I(m, m)$, and `type 123` counterexample.
- `Papers/arxiv_2403_00478/Examples.lean`: explicit $15$-element $I(6, 4)$ admissible set `exI64`, proving intended-domain non-vacuity of the $4 \le w \le m - 2$ range and witnessing the Section 4 arithmetic discrepancy $(6 - 4) - 4 < 0$.

## Source-to-Formalization Mapping

| Preprint item (`admissable.tex`) | Lean declaration(s) (`Papers.arxiv_2403_00478.*`) |
|:--- |:--- |
| Section 1: support, $V_S$, $\|V_S\| = 2^{\|S\|}$ (`76-79`) | `vecSupp`, `vecsWithSupp`, `card_vecsWithSupp` (`Basic.lean`) |
| Section 1: $I(m, w)$ sets, $\|A\| = \binom{m}{w}$ (`79-82`) | `IsI`, `isI_iff_card_inter_eq_one`, `card_of_isI`, `vecOfSupp` (`Basic.lean`) |
| Section 1: 2-clash, 3-clash, admissible (`83-93`) | `IsTwoClash`, `IsClashCoord`, `isClashCoord_iff_abstract`, `isClashCoord_iff_cases`, `IsThreeClash`, `IsAdmissible`, `IsIAdmissible`, `isIAdmissible_iff_no_threeClash` (`Basic.lean`) |
| Theorem 1 (`\label{T:main}`, `98-100`) | `finite_isIAdmissible_between_four_and_sub_two` (`Summary.lean`) |
| Section 2: prefix type (`107-110`) | `HasType`, `hasType_starVec_iff`, `hasType_restrictVec_iff` (`Types.lean`) |
| Section 2: type-$t$ clash (`112-116`) | `IsTypeClash` (`Types.lean`) |
| Claim 2 (`\label{C:clashes matter}`, `118-126`) | `no_isIAdmissible_of_isTypeClash` (`Types.lean`) |
| Theorem 3 (`\label{T:clashes exist}`, `130-151`) | `clashes_exist_11`, `clashes_exist_211`, `clashes_exist_1211`, `clashes_exist_1212` (`Types.lean`) |
| Section 2: involution $v \mapsto v^*$ (`153-158`) | `starFin3`, `starVec`, `isThreeClash_starVec_iff` (`Basic.lean`) |
| Lemma 4 (`\label{L:clashes can be starred}`, `160-172`) | `IsTypeClash.star` (`Types.lean`) |
| Corollary 5 (`\label{C:no monotype sets}`, `176-193`) | `no_monotype_five_four`, `no_monotype_six_four` (`Types.lean`) |
| Corollary 6 (`\label{C:boom}`, `200-217`) | `exists_prefix_type_of_four_le_card_supp`, `ramseyFourTypeBound`, `no_isIAdmissible_four_of_le_hypergraphRamsey` (`Types.lean`) |
| Section 3: $v(i, j)$ and 8-coloring $c_S$ (`220-223`) | `complPair`, `missingPairVec`, `tripleColorEncode`, `tripleColoring` (`UpperBound.lean`) |
| Lemma 7 (`\label{L:triples}`, `225-241`) | `card_le_three_of_isUniformMono`, `card_le_five_of_isUniformMono`, `le_three_of_const_tripleColoring`, `le_five_of_const_tripleColoring` (`UpperBound.lean`) |
| Corollary 8 (`\label{C:mic}`, `245-254`) | `ramseyThreeTripleBound`, `no_isIAdmissible_sub_two_of_le_hypergraphRamsey` (`UpperBound.lean`) |
| Section 4: step-downs $S_1, S_2$ (`259-266`) | `dropLastVec`, `stepDownZero`, `stepDownNonzero`, `isIAdmissible_stepDownZero`, `isIAdmissible_stepDownNonzero`, `exists_isIAdmissible_sub_left`, `exists_isIAdmissible_sub_both` (`Summary.lean`) |
| Section 4: proof bounds for Theorem 1 (`268-281`) | `sub_add_four_lt_ramseyFourTypeBound`, `add_two_lt_ramseyThreeTripleBound`, `finite_isIAdmissible_between_four_and_sub_two` (`Summary.lean`) |
| Section 4: $I(m, 1), I(m, 2), I(m, 3), I(m, m-1), I(m, m)$ (`283-295`) | `monotypeSet`, `isIAdmissible_type1`, `isIAdmissible_type12`, `isIAdmissible_type121`, `subOneVec`, `isIAdmissible_sub_one`, `isIAdmissible_self`, `exists_isIAdmissible_of_not_between` (`Summary.lean`) |
| Section 4: $I(31k, 28k)$ nonexistence (`299-303`) | `eventually_not_isIAdmissible_31_28` (`Summary.lean`) |
| Non-vacuity and formalization notes witnesses | `exI32`, `exNonAdmI32`, `hasType_separation`, `exI31`, `exI42Color112`, `exI64`, `nonempty_isIAdmissible_between_four_and_sub_two`, `exI64_sub_four_lt_zero`, `not_isIAdmissible_natType123` (`Basic.lean`, `Types.lean`, `UpperBound.lean`, `Summary.lean`, `Examples.lean`) |

## Source Notes and Discrepancies

Three minor discrepancies between the prose/proof steps in `admissable.tex` (`arXiv:2403.00478`) and their formalization are documented with explicit Lean counterexamples and repaired proofs in `## Formalization Notes`. None of the main theorems of the preprint are affected.
