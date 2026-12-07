# Computing the Unit Group of a Commutative Finite $\mathbb{Z}$-Algebra (`arXiv:2405.07002`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Kreuzer and Florian Walsh, *Computing the Unit Group of a
Commutative Finite $\mathbb{Z}$-Algebra* (`arXiv:2405.07002`, Journal of Groups, Complexity,
Cryptology, Vol. 16(1), 2024).

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing Martin
Kreuzer and Florian Walsh, *Computing the unit group of a commutative finite
$\mathbb{Z}$-algebra* (`arXiv:2405.07002`, DOI `10.46298/jgcc.2024.16.1.13875`, compiled source
`unit_group_paper.tex`). Every substantive discrepancy below is
accompanied by a formally verified counterexample on genuine carriers satisfying all standing and
local hypotheses of the paper in `Papers/arxiv-2405.07002/Counterexamples.lean`, together with a
proved refined statement.

### 1. Strong Gröbner Basis LCM Splitting (Proposition 3.4, Algorithm 3.8)

- **Source location**: `unit_group_paper.tex`, Proposition 3.4
  (lines 350–361) and Algorithm 3.8 (lines 469–476).
- **Note**: For a minimal strong Gröbner basis $G = \{g_1, \dots, g_s\}$ of
  $I \subseteq \mathbb{Z}[x_1, \dots, x_n]$ with $N = \mathrm{lcm}(\mathrm{LC}(g_i))$, the single
  power $N$ need not stabilize the saturation $(I : N^\infty)$. Consequently, both
  $I = (I : \langle N \rangle) \cap (I + \langle N \rangle)$ and
  $I\mathbb{Q}[x_1, \dots, x_n] \cap P = I : \langle N \rangle$ (when $I \cap \mathbb{Z} = \{0\}$),
  as well as the resulting exponent-lattice intersection in lines 469–476, can fail.
- **Counterexample (`Counterexamples.lean`)**: For
  $I = \langle x^2, xy, 2x + y, 2y, y^2 \rangle \subseteq \mathbb{Z}[x, y]$ under `lex`,
  $\mathbb{Z}[x, y]/I$ is a finite $\mathbb{Z}$-algebra with $I \cap \mathbb{Z} = \{0\}$, the five
  generators form a minimal strong `lex`-Gröbner basis, and $N = 2$. Yet
  $2x \in (I : \langle 2 \rangle) \cap (I + \langle 2 \rangle) \setminus I$,
  $x \in (I\mathbb{Q}[x, y] \cap \mathbb{Z}[x, y]) \setminus (I : \langle 2 \rangle)$, and for
  the unit $u = 1 + 2\bar{x} \in (\mathbb{Z}[x, y]/I)^\times$, the vector $(1)$ lies in both the
  $\mathbb{Q}$-base-change exponent lattice and the exponent lattice modulo $I + \langle 2 \rangle$
  without lying in the exponent lattice of $u$ in $\mathbb{Z}[x, y]/I$.
  Verified in `gbLcmCounterexample_finite`, `gbLcmCounterexample_inter_int`,
  `gbLcmCounterexample_minimalStrongGroebnerBasis`, `gbLcmCounterexample_leadingCoeffLcm`,
  `gbLcmCounterexample_not_colon_inf_sup`, `gbLcmCounterexample_not_rat_eq_colon`, and
  `gbLcmCounterexample_expLattice_split_fails`.
- **Refined statement (`ExponentLattice.lean`)**: Replacing $N$ by a stabilizing power $N^m$ with
  $(I : N^\infty) = (I : N^m)$ (whose existence follows from Noetherianity of $P$, or using the
  torsion exponent $\tau$ for finite $\mathbb{Z}$-algebras as in Remark 3.9(b))
  restores both equalities and the exponent-lattice splitting:
  `ideal_rat_extension_comap_eq_elemSaturation`, `strong_groebner_lcm_splitting`,
  `exponentLattice_split_zero`, and `exponentLattice_split_torsionExponent`.

### 2. Hensel Lifting in the Presence of $p$-Torsion (Proposition 3.6, Algorithm 3.8)

- **Source location**: `unit_group_paper.tex`, Proposition 3.6
  (lines 393–415) and Algorithm 3.8 (lines 484–493).
- **Note**: The condition $I \cap \mathbb{Z} = \{0\}$ does not preclude additive $p$-torsion
  in $R = P/I$. When $P/I$ has $p$-torsion, an element $g_i$ satisfying
  $f^{b_i} = 1 + p^e g_i$ in $R$ is not uniquely determined (nor is its residue class modulo
  $\langle I, p \rangle$), and the lifting congruence $p^e \sum_i a_i g_i \in I + \langle p^{e+1} \rangle$
  is weaker than $\sum_i a_i g_i \in I + \langle p \rangle$.
- **Counterexample (`Counterexamples.lean`)**: For
  $I = \langle 2x - 2y, x^2, y^2, xy \rangle \subseteq \mathbb{Z}[x, y]$, $R = \mathbb{Z}[x, y]/I$
  is a finite $\mathbb{Z}$-algebra with $I \cap \mathbb{Z} = \{0\}$. Take $p = 2$, $e = 1$, and
  units $f_1 = 1 + 2\bar{x}$, $f_2 = 1 + 2\bar{y}$ with exponent lattice $\Lambda = \mathbb{Z}^2$
  modulo $\langle I, 2 \rangle$. Both $\bar{x}$ and $\bar{y}$ satisfy $f_1 = 1 + 2 g$ in $R$ with
  distinct residue classes modulo $\langle I, 2 \rangle$, and for the choices $g_1 = \bar{x}$,
  $g_2 = \bar{y}$ the combination $(1, -1)$ lies in the exponent lattice modulo $\langle I, 4 \rangle$
  (since $f_1 f_2^{-1} = 1$ in $R$) even though $\bar{x} - \bar{y} \neq 0$ in $P/\langle I, 2 \rangle$.
  Verified in `henselCounterexample_finite`, `henselCounterexample_inter_int`,
  `henselCounterexample_witness_not_unique`, and `henselCounterexample_lifting_fails`.
- **Refined statement (`ExponentLattice.lean`)**: The equivalence holds unconditionally modulo the
  ideal $(I : p^e) + \langle p \rangle$ (independent of the choice of witnesses $g_i$), and reduces
  to $I + \langle p \rangle$ whenever $(I : p^e) \subseteq I + \langle p \rangle$ (in particular
  when $I : p = I$): `hensel_lifting_exponentLattice_general`, `hensel_lifting_exponentLattice`,
  and `exponentLattice_prime_power_step_eq`.

### 3. Gluing Ideal Ambient Ring in Order Unit-Group Algorithm (Algorithm 4.5)

- **Source location**: `unit_group_paper.tex`, Algorithm 4.5,
  Step 5 (lines 697–707).
- **Note**: For $m \ge 3$ primitive idempotents $e_1, \dots, e_m$ and an intermediate index
  $2 \le j < m$ with $f = e_1 + \cdots + e_{j-1}$, Step 5 forms the gluing ideal
  $J = (f\mathcal{O} \cap \mathcal{O}) + (e_j\mathcal{O} \cap \mathcal{O})$ inside the full order
  $\mathcal{O}$ rather than inside the partial corner order $\mathcal{O}_j = (f + e_j)\mathcal{O}$.
  Because $f + e_j \neq 1$, every element of $J$ vanishes on the remaining components
  $e_{j+1}, \dots, e_m$, so the map $f r \mapsto r + J$ is not well-defined on $f\mathcal{O}$ and
  the exponent lattice in $\mathcal{O}/J$ imposes extraneous relations from the remaining
  components.
- **Counterexample (`Counterexamples.lean`)**: Let $A = \mathbb{Q}^3$ with primitive idempotents
  $e_1 = (1, 0, 0)$, $e_2 = (0, 1, 0)$, $e_3 = (0, 0, 1)$ and order
  $\mathcal{O} = \{(a, b, c) \in \mathbb{Z}^3 \mid a \equiv b \equiv c \pmod{2}\}$. At $j = 2$
  ($f = e_1$, $e_j = e_2$), every $a \in J = (e_1\mathcal{O} \cap \mathcal{O}) +
  (e_2\mathcal{O} \cap \mathcal{O})$ has third coordinate $0$, so $r = (0, 0, 2) \in \mathcal{O}$
  satisfies $e_1 r = 0$ yet $r \notin J$. With $g_1 = (-1, -1, -1)$ and $h_1 = (1, -1, 1)$ in
  $\mathcal{O}^\times$, every $(b_1, b_2)$ in the exponent lattice of $(\bar{g}_1, \bar{h}_1^{-1})$
  in $\mathcal{O}/J$ has $b_1$ even, so $e_1 g_1^{b_1} + e_2 h_1^{b_2}$ always has first coordinate
  $1$ and misses $(-1, 1, 0) \in ((e_1 + e_2)\mathcal{O})^\times$.
  Verified in `orderAlgoCounterexample_isOrder`, `orderAlgoCounterexample_idempotents`, and
  `orderAlgoCounterexample_glue_fails`.
- **Refined statement (`OrderDecomp.lean`)**: Forming the gluing ideal inside the partial corner
  order $\mathcal{O}_j = (f + e_j)\mathcal{O}$ (so that $f$ and $e_j$ are complementary orthogonal
  idempotents summing to $1$ in $(f + e_j)A$) makes Lemma 4.4 directly applicable
  at every step: `order_units_partial_step_exponentLattice` and `order_units_algorithm_correct`.

### 4. Minimal Primes vs. All Maximal Ideals (Lemma 4.9)

- **Source location**: `unit_group_paper.tex`, Lemma 4.9
  (lines 888–893).
- **Note**: The statement lets $\mathfrak{m}_1, \dots, \mathfrak{m}_s$ be "the maximal
  ideals of $R$" rather than "the maximal minimal prime ideals of $R$". A reduced finite
  $\mathbb{Z}$-algebra with nonzero torsion-free part has infinitely many maximal ideals (lying
  over non-maximal minimal primes), and $J$ is contained in every maximal ideal that is not minimal.
- **Counterexample (`Counterexamples.lean`)**: For $R = \mathbb{Z}$, the unique minimal prime is
  $(0)$ (which is not maximal), so $J = (0)$ is contained in every maximal ideal $(p)$, and
  $\mathbb{Z} \not\cong \mathbb{Z}/(0) \times \mathbb{Z}/(2)$.
  Verified in `reductionToTorsionFree_counterexample`.
- **Refined statement (`ReducedUnits.lean`)**: Partitioning `minimalPrimes R` into
  `nonMaxMinimalPrimes R` and `maxMinimalPrimes R` yields the exact CRT decomposition and
  torsion-free quotient: `reduced_finite_int_algebra_decomp` and `reduced_poly_quotient_decomp`.
- **Minor typographical note**: In Lemma 4.6(c) (line 748), the index
  inside the intersection is printed as $\bigcap_{j \neq i} \mathfrak{p}_i / I$ for
  $\bigcap_{j \neq i} \mathfrak{p}_j / I$; the paper's proof on line 762 already uses
  $\mathfrak{p}_j / I$ (formalized in `TorsionFreeUnits.lean` as `torsion_free_cornerIdeal_eq`).

### 5. Macaulay-Basis Generators of $1 + \mathrm{Rad}(0)$ (Lemma 5.4)

- **Source location**: `unit_group_paper.tex`, Lemma 5.4
  (lines 1087–1103).
- **Note**: The set $\mathcal{H} = \{1 + \bar{t}\bar{f}_i \mid 1 \le i \le k,\, t \in \mathcal{G}\}$
  (with $\mathcal{G}$ a Macaulay basis of $R^+$ and $\bar{f}_1, \dots, \bar{f}_k$ generating
  $\mathrm{Rad}(0)$ as an ideal) generates $1 + \mathrm{Rad}(0)$ when $\mathrm{Rad}(0)^2 = 0$,
  but need not generate $1 + \mathrm{Rad}(0)$ when $\mathrm{Rad}(0)^2 \neq 0$: in the proof on
  lines 1098–1101, writing elements of $\mathrm{Rad}(0)^{i-2}$ as $\mathbb{Z}$-linear combinations
  of $\mathcal{G}$ only produces elements of $\mathcal{H}$ in $1 + \mathrm{Rad}(0)$, not inside
  $1 + \mathrm{Rad}(0)^{i-1}$.
- **Counterexample (`Counterexamples.lean`)**: For $R = \mathbb{Z}[x] / \langle (x - 2)^3 \rangle$,
  the `lex` Macaulay order ideal is $\mathcal{G} = \{1, x, x^2\}$ and
  $\mathrm{Rad}(0) = \langle \bar{x} - 2 \rangle$. Setting $u = \bar{x} - 2$, the three
  generators in $\mathcal{H}$ are $1 + u$, $1 + 2u + u^2$, and $1 + 4u + 4u^2$, all of whose
  products $1 + a u + b u^2$ satisfy $b \equiv \binom{a}{2} \pmod{2}$. Hence
  $1 + (\bar{x} - 2)^2 \in 1 + \mathrm{Rad}(0)$ does not lie in $\langle \mathcal{H} \rangle$.
  Verified in `radMacaulayCounterexample_finite`, `radMacaulayCounterexample_macaulayOrderIdeal`,
  `radMacaulayCounterexample_nilradical`, and `radMacaulayCounterexample_not_generated`.
- **Refined statement (`NilradicalUnits.lean`)**: The original generating set $\mathcal{H}$
  generates $1 + \mathrm{Rad}(0)$ whenever $\mathrm{Rad}(0)^2 = 0$
  (`one_add_nilradical_generated_of_sq_eq_bot`). For arbitrary nilpotency index $s$ with
  $\mathrm{Rad}(0)^s = 0$, taking products of $1 \le r < s$ nilradical generators
  $\{1 + \bar{t} \bar{f}_{i_1} \cdots \bar{f}_{i_r} \mid 1 \le r < s,\, t \in \mathcal{G}\}$
  generates $1 + \mathrm{Rad}(0)$ (`one_add_nilradical_generated_by_macaulay_powers`,
  `macaulayNilradicalPowerGenerators_finite`, `unitGroup_generated_by_reduced_and_macaulay_powers`).

### 6. Torsion-Free Rank from Rectangular Smith Normal Form (Corollary 5.6)

- **Source location**: `unit_group_paper.tex`, Corollary 5.6, Step 4
  (lines 1139–1152).
- **Note**: For $k$ unit generators $g_1, \dots, g_k$ and $m$ relation vectors
  $v_1, \dots, v_m \in \mathbb{Z}^k$, the $m \times k$ Smith normal form $S$ has $\min(m, k)$
  diagonal entries. Counting diagonal entries of $S$ equal to zero gives $\min(m, k) - r$ (where
  $r$ is the number of nonzero diagonal entries), which is strictly smaller than the torsion-free
  rank $k - r$ of $R^\times \cong \mathbb{Z}^k / \mathrm{rowSpan}(A)$ whenever $m < k$. In
  addition, nonzero diagonal entries equal to $1$ correspond to trivial factors $\mathbb{Z}/1\mathbb{Z}$
  and are dropped to obtain the canonical invariant-factor chain $1 < k_1 \mid \cdots \mid k_u$.
- **Counterexample (`Counterexamples.lean`)**: For $R = \mathbb{Z}[x]/\langle x^2 \rangle$, the
  two units $g_1 = -1$ and $g_2 = 1 + \bar{x}$ generate $R^\times \cong \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$,
  and their exponent lattice is generated by the single row vector $v_1 = (2, 0)$ ($k = 2, m = 1$).
  The $1 \times 2$ Smith normal form $S = \begin{pmatrix} 2 & 0 \end{pmatrix}$ has $0$ zero
  diagonal entries, whereas $R^\times$ has torsion-free rank $1 = 2 - 1$ and invariant factor
  chain $[2]$.
  Verified in `typeCorollaryCounterexample_finite` and
  `typeCorollaryCounterexample_rank_discrepancy`.
- **Refined statement (`UnitStructure.lean`)**: With $r$ the number of positive diagonal entries
  of the $m \times k$ Smith normal form $S = \mathrm{rectDiagonal}(m, k, d)$, the torsion-free rank
  of $R^\times$ is $k - r$ and the canonical invariant-factor chain is `smithInvariantFactors d`
  (retaining $|d_i| > 1$): `quotient_rowSpan_smithNormalForm_equiv`,
  `unitGroup_mulEquiv_of_smithNormalForm`,
  `unitGroup_rank_and_invariantFactors_of_smithNormalForm`, and
  `exists_unitGroup_smithNormalForm_presentation`.

## Source & Attribution

- **Title**: *Computing the unit group of a commutative finite $\mathbb{Z}$-algebra*
- **Author(s)**: Martin Kreuzer, Florian Walsh
- **Copyright**: Copyright © 2024 Martin Kreuzer, Florian Walsh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07002v3 (`arXiv:2405.07002v3`); DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875; Journal of Groups, Complexity, Cryptology, Vol. 16(1), 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, structural theorems, and algorithm-correctness theorems, together with four worked
examples and six counterexamples, are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms. Six statements in the
paper require refined hypotheses or constructions; each is documented with a compiling
counterexample on genuine carriers and a proved repair in `## Formalization Notes`.

As an algebraic correctness formalization, this development proves the mathematical correctness,
existence, and structural theorems underlying every definition, lemma, proposition, corollary, and
algorithm in Sections 2–5 of `unit_group_paper.tex`, together with
Samuel's finite-generation theorem (`Group.FG Rˣ`) for every commutative finite $\mathbb{Z}$-algebra
`R` and four worked examples from Sections 3–5. Asymptotic bit-complexity remarks (such as Remark
2.5 and the probabilistic polynomial-time discussion), the three unnumbered
multi-step algorithmic-trace examples (`unit_group_paper.tex`, lines 559–591, 816–881, and 949–992),
and the external SageMath software package are outside the algebraic scope.

## Module Map

Root umbrella: [`Papers/arxiv-2405.07002.lean`](Papers/arxiv_2405_07002/)
(namespace `Papers.arxiv_2405_07002`).

| Module | Paper section | Main results |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2405_07002/Preliminaries.lean) | Section 2 | `ExplicitFiniteZAlgebra` & `quotientEquiv` (Remark 2.1), `IsStrongGroebnerBasis` & `IsMinimalStrongGroebnerBasis`, `macaulay_basis_theorem` & `macaulayOrderIdeal_finite` (Proposition 2.3), `additive_invariant_factors`, `torsionExponent`. |
| [`ExponentLattice.lean`](Papers/arxiv_2405_07002/ExponentLattice.lean) | Section 3 | `exponentLattice`, `ideal_eq_colon_inf_sup` (Lemma 3.3), repaired `strong_groebner_lcm_splitting` (Proposition 3.4), repaired `hensel_lifting_exponentLattice_general` & `hensel_lifting_exponentLattice` (Proposition 3.6), `exponentLattice_split_zero`, `exponentLattice_split_prime_powers`, `exponentLattice_prime_power_step_eq` (Algorithm 3.8), `ideal_inter_int_eq_bot_iff_rank_pos`, `torsionExponent_splitting` (Remark 3.9). |
| [`IntegralOrders.lean`](Papers/arxiv_2405_07002/IntegralOrders.lean) | Section 4 | `prime_isMaximal_iff_comap_int_ne_bot`, `integral_finite_int_algebra_char_zero`, `integral_poly_quotient_char_zero`, `integral_finite_int_algebra_char_prime`, `integral_poly_quotient_char_prime`, `integral_finite_int_algebra_units_fg` (Remark 4.1), `isOrder_iff_exists_basis`, `rat_baseChange_reduced_artinian_and_order`. |
| [`OrderDecomp.lean`](Papers/arxiv_2405_07002/OrderDecomp.lean) | Section 4 | `cornerOrder`, `cornerIdeal`, `primitive_corner_isField`, `primitive_cornerOrder_units_fg`, `glueIdeal`, `order_eq_fiber_product` & `order_units_fiber_product` (Lemma 4.4), `order_units_step_exponentLattice`, repaired `order_units_partial_step_exponentLattice` & `order_units_algorithm_correct` (Algorithm 4.5), `order_units_fg`. |
| [`TorsionFreeUnits.lean`](Papers/arxiv_2405_07002/TorsionFreeUnits.lean) | Section 4 | `torsion_free_rat_quotient_props`, `torsion_free_rat_maximal_ideals`, `torsion_free_exists_idempotent_lifts`, `torsion_free_idempotents_complete_primitive`, `torsion_free_cornerOrder_equiv`, `torsion_free_cornerIdeal_eq`, `torsion_free_complement_cornerIdeal_eq` (Lemma 4.6), `torsion_free_gluing_step_correct`, `torsion_free_unit_group_algorithm_correct` (Corollary 4.7). |
| [`ReducedUnits.lean`](Papers/arxiv_2405_07002/ReducedUnits.lean) | Sections 4–5 | Repaired `reduced_finite_int_algebra_decomp` & `reduced_poly_quotient_decomp` (Lemma 4.9), `units_reduced_algorithm_correct` (Algorithm 4.10), `reduced_finite_int_algebra_units_fg`, Samuel's theorem `finite_int_algebra_units_fg`. |
| [`NilradicalUnits.lean`](Papers/arxiv_2405_07002/NilradicalUnits.lean) | Section 5 | `oneAddIdealSubgroup`, `units_quotient_nilradical_surjective` & `units_quotient_nilradical_ker` (Lemma 5.1), `submodule_span_of_quotient`, `subgroup_closure_of_quotient`, `oneAddMultiplicativeEquiv`, `unitGroup_generators_nilradical_filtration` (Algorithm 5.3), repaired `one_add_nilradical_generated_of_sq_eq_bot` & `one_add_nilradical_generated_by_macaulay_powers` (Lemma 5.4). |
| [`UnitStructure.lean`](Papers/arxiv_2405_07002/UnitStructure.lean) | Section 5 | `exponentHom`, `smithInvariantFactors`, `quotient_rowSpan_smithNormalForm_equiv`, `unitGroup_mulEquiv_of_smithNormalForm`, repaired `unitGroup_rank_and_invariantFactors_of_smithNormalForm`, `exists_unitGroup_smithNormalForm_presentation` (Corollary 5.6). |
| [`Counterexamples.lean`](Papers/arxiv_2405_07002/Counterexamples.lean) | Sections 3–5 | Compiling counterexamples for all six discrepancies in `## Formalization Notes`. |
| [`Examples.lean`](Papers/arxiv_2405_07002/Examples.lean) | Sections 2–5 | Worked examples (Example 3.5, Example 3.7, Example 4.2, Example 5.5) and an `ExplicitFiniteZAlgebra` presentation witness. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2405_07002'
lake exe axioms --module 'Papers.arxiv_2405_07002'
```
