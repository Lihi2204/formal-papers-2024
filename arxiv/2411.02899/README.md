# Codes with Restricted Overlaps: Expandability, Constructions, and Bounds

Lean 4 formalization of the definitions, constructions, characterizations, and upper and lower
bounds from Lidija Stanovnik's paper *"Codes with restricted overlaps: expandability,
constructions, and bounds"* (`arXiv:2411.02899v1`).

> **Note on refuted printed result**: Proposition 4 (the shift-window upper bound in Section 3,
> `main.tex:145–165`, echoed in the asymptotic factor at `main.tex:592`) is **false as printed**
> under the paper's standing and local hypotheses. It has a counterexample formalized in
> [`Papers.arxiv_2411_02899.proposition_upper_bound_literal_false`](Papers/arxiv_2411_02899/UpperBounds.lean)
> under standard Lean axioms with zero external megatheorems, alongside concrete counterexamples, a
> joint non-vacuity theorem, and the sharp repaired upper bound
> (`maxOverlapFreeSize_lt_div_repaired`). See [Refuted Key Results](#refuted-key-results) and
> [Formalization Notes](#formalization-notes).

## Formalization Notes

The notes below record statement discrepancies and typographical notes identified while formalizing
Lidija Stanovnik, *"Codes with restricted overlaps: expandability, constructions, and bounds"*,
`arXiv:2411.02899v1` (`main.tex`).

---

### 1. Shift-Count Denominator in the General Upper Bound (Section 3, Proposition 4, `main.tex:145–165`, echoed at `main.tex:592`)

#### Source location

- **Version**: `arXiv:2411.02899v1`
- **File**: `main.tex`, Section 3 (*Upper bounds*), lines 145–165 (page 3), and echoed in the asymptotic factor at Section 5, line 592.

#### Printed statement

For $(t_1, t_2)$-overlap-free codes of length $n$ over a $q$-letter alphabet with $t_2 \ge n / 2$:
$$S_{t_1}^{t_2}(q, n) < \frac{q^n}{\Bigl\lfloor \frac{2n - t_1}{n - t_2} \Bigr\rfloor}.$$

#### Discrepancy explanation

In the proof (`main.tex:151–155`), the author constructs the set $X \subseteq \Sigma^{2n - t_1}$
of words $x_1 \cdots x_{2n - t_1}$ of length $2n - t_1$ for which there exists a non-negative
integer $k \ge 0$ such that the length-$n$ subword
$$x_{k(n - t_2) + 1} \cdots x_{k(n - t_2) + n}$$
belongs to $C$. For this length-$n$ subword to lie inside a word of length $2n - t_1$, its last
index must satisfy
$$k(n - t_2) + n \le 2n - t_1 \iff k(n - t_2) \le n - t_1 \iff 0 \le k \le \left\lfloor \frac{n - t_1}{n - t_2} \right\rfloor.$$
The number of such non-negative integers $k$ is therefore
$$\left\lfloor \frac{n - t_1}{n - t_2} \right\rfloor + 1 = \left\lfloor \frac{2n - t_1 - t_2}{n - t_2} \right\rfloor,$$
rather than $\bigl\lfloor \frac{2n - t_1}{n - t_2} \bigr\rfloor$. When $t_2$ is close to $n - 1$,
the printed denominator $\bigl\lfloor \frac{2n - t_1}{n - t_2} \bigr\rfloor$ exceeds the actual
number of valid shift positions by $\bigl\lfloor \frac{t_2}{n - t_2} \bigr\rfloor$, causing the
printed upper bound to fall below the sizes of explicit $(t_1, t_2)$-overlap-free codes constructed
in Section 4. The asymptotic comparison remark at `main.tex:592` echoes the same unadjusted factor
$\lfloor (2n - t_1) / (n - t_2) \rfloor \cdot ((t_2 + 1) e)^{-1}$.

#### Compiling disproof, counterexamples, non-vacuity witness, and amended statement in Lean

In `Papers/arxiv_2411_02899/UpperBounds.lean` (verified under standard Lean axioms with zero external megatheorems):

1. **Formal disproof and hypothesis non-vacuity**:
   - `Papers.arxiv_2411_02899.proposition_upper_bound_literal_false`: disproves the universally
     quantified literal statement under all standing and local hypotheses
     ($2 \le q$, $2 \le n$, $1 \le t_1 \le t_2 < n$, $n \le 2 t_2$).
   - `Papers.arxiv_2411_02899.proposition_upper_bound_hypotheses_nonempty`: joint non-vacuity
     witness proving these hypotheses hold simultaneously at $(q, n, t_1, t_2) = (3, 5, 3, 4)$.

2. **`counterexample_upper_bound_q2_n4`**:
   For $q = 2$, $n = 4$, $t_1 = 3$, $t_2 = 3$ (satisfying $q \ge 2$, $n \ge 2$,
   $1 \le t_1 \le t_2 \le n - 1$, and $t_2 = 3 \ge 2 = n / 2$), the explicit code
   $$C = \{0100, 0101, 0110, 0111\} \subseteq \{0, 1\}^4$$
   (`counterexampleCodeQ2N4`) is $(3, 3)$-overlap-free (`isOverlapFreeCode_counterexampleCodeQ2N4`)
   of cardinality $4$ (`card_counterexampleCodeQ2N4`), so $S_3^3(2, 4) \ge 4$
   (`four_le_maxOverlapFreeSize_3_3_2_4`), whereas the printed right-hand side evaluates to
   $$\frac{2^4}{\bigl\lfloor \frac{2 \cdot 4 - 3}{4 - 3} \bigr\rfloor} = \frac{16}{5} = 3.2 < 4.$$

3. **`counterexample_upper_bound_q3_n5_strict`**:
   For $q = 3$, $n = 5$, $t_1 = 3$, $t_2 = 4$ (with strict inequalities $1 < t_1 < t_2 < n$ and
   $n < 2 t_2$), the code
   $$C = \{011, 012, 021, 022\} \cdot \{0, 1, 2\}^2 \subseteq \{0, 1, 2\}^5$$
   (`counterexampleCodeQ3N5`, obtained via Construction 4) is $(3, 4)$-overlap-free
   (`isOverlapFreeCode_counterexampleCodeQ3N5`) of cardinality $36$ (`card_counterexampleCodeQ3N5`),
   so $S_3^4(3, 5) \ge 36$ (`thirtySix_le_maxOverlapFreeSize_3_4_3_5`), whereas the printed
   right-hand side evaluates to
   $$\frac{3^5}{\bigl\lfloor \frac{2 \cdot 5 - 3}{5 - 4} \bigr\rfloor} = \frac{243}{7} \approx 34.71 < 36.$$

4. **Amended upper bound (`card_mul_shifts_le_pow_sub`, `maxOverlapFreeSize_lt_div_repaired`)**:
   Replacing the shift count by the exact number of valid positions
   $\bigl\lfloor \frac{n - t_1}{n - t_2} \bigr\rfloor + 1 = \bigl\lfloor \frac{2n - t_1 - t_2}{n - t_2} \bigr\rfloor$,
   the window-packing proof establishes
   $$|C| \left\lfloor \frac{2n - t_1 - t_2}{n - t_2} \right\rfloor q^{n - t_1} \le q^{2n - t_1} - q < q^{2n - t_1}$$
   and hence
   $$S_{t_1}^{t_2}(q, n) < \frac{q^n}{\Bigl\lfloor \frac{2n - t_1 - t_2}{n - t_2} \Bigr\rfloor}.$$

---

### 2. Remark Comparing Proposition 9 at $k = 2$ with Eq. (5) (Section 5, `main.tex:427` vs `main.tex:73`)

#### Source location

- **File**: `main.tex`, Section 5, line 427, referencing Eq. (5) at Section 1, line 73.

#### Printed remark and discrepancy

Line 427 states: *"for $k=2$ the bound in Proposition 9 is the same as the exact value given in
Eq. (5)."* Proposition 9 at $k = 2$ sets $x = \lfloor \frac{2}{3} q \rfloor$ and evaluates
$(q - \lfloor \frac{2}{3} q \rfloor)\lfloor \frac{2}{3} q \rfloor^2 q^{n-3}$, whereas Eq. (5)
(`main.tex:73`, citing Cai et al.) uses nearest-integer rounding $\lfloor \frac{q}{3} \rceil$ and
gives $\lfloor \frac{q}{3} \rceil (q - \lfloor \frac{q}{3} \rceil)^2 q^{n-3}$.

- When $q \equiv 0 \text{ or } 2 \pmod{3}$, $\lfloor \frac{q}{3} \rceil = q - \lfloor \frac{2}{3} q \rfloor$
  and both expressions match (`proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one` and
  literal `round ((q : ℝ) / 3)` version `proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one_round`).
- When $q \equiv 1 \pmod{3}$ (e.g., $q = 4$, $n = 4$), Proposition 9 yields
  $(4 - 2) \cdot 2^2 \cdot 4 = 32$, whereas Eq. (5) yields $1 \cdot 3^2 \cdot 4 = 36$
  (`counterexample_lower_bound_k_two_eq_five` and `counterexample_lower_bound_k_two_eq_five_round`).
  The Eq. (5) expression itself remains a valid lower bound on $S_1^2(q, n)$ for all $q \ge 2$ and
  $n \ge 3$ by choosing split parameter $x = q - \lfloor q/3 \rceil = \lfloor (2q + 1)/3 \rfloor$
  (`round_natCast_div_three`, `lower_bound_one_k_two_eq_five`, `lower_bound_one_k_two_eq_five_round`).

---

### 3. Typographical Note on Corollary 2 (Section 5, `main.tex:556–586`)

In Corollary 2 (`main.tex:556–567`), the statement defines the piecewise parameter
$$k = \begin{cases} t_2 & \text{if } t_1 + t_2 \le n, \\ n - t_1 & \text{otherwise}, \end{cases}$$
and the proof (`main.tex:583`) derives
$$S_{t_1}^{t_2}(q, n) \ge q^{n - k - 1} \left(q - \left\lfloor \frac{k}{k + 1} q \right\rfloor\right) \left\lfloor \frac{k}{k + 1} q \right\rfloor^k,$$
whereas the displayed formula in the statement (`main.tex:558`) writes $t_2$ in place of $k$.
Because every $(1, t_2)$-overlap-free code of length $n$ is also $(t_1, t_2)$-overlap-free, both the
statement with $k$ and the statement literally written with $t_2$ hold mathematically for all
$1 \le t_1 \le t_2 < n$; both are formalized in `Papers/arxiv_2411_02899/LowerBounds.lean` as
`corollary_lower_bound_t1_t2` and `corollary_lower_bound_t1_t2_literal`.

---

### 4. Minor Printed Typographical Slips in `main.tex`

1. **Section 2, `main.tex:99, 120`**: writes $(L_i, R_i)_{i < k}$ and $L \coloneqq \bigcup_{i < k} L_i$,
   $R \coloneqq \bigcup_{i < k} R_i$, while line 99 simultaneously specifies $i \in [2, k]$. The
   formalization uses the intended range $1 \le i \le k$ (`LRFamily`).
2. **Section 2, Proposition 1, `main.tex:111`**: writes $X \coloneqq \bigcup_{i \in [2n + 1]} X_i$
   with $X_{2i - 1} = L_i$, $X_{2i} = R_i$, and $X_{2n + 1} = C$ for $i \in [n - 1]$ (where the
   intended upper index before $C$ is $2n - 1$, omitting empty gaps `X_{2n-1}`, `X_{2n}`). The
   formalization uses `fimmelExtendedSet` = $\bigcup_{i \in [n-1]} (L_i \cup R_i) \cup C$.
3. **Section 2, Example 1, `main.tex:129`**: prints $p_1(02122) = \mathrm{lrrr}$ instead of the
   actual three-block sequence $p_1(02122) = \mathrm{lrr}$ corresponding to $(02)(12)(2)$ after
   merging $02 \in L_2$ and $12 \in R_2$ (`pSeq_exampleLRFamily_one` and refutation
   `pSeq_exampleLRFamily_one_ne_printed`).
4. **Section 4, Proposition 8, `main.tex:302, 310`**: line 302 writes $\lvert L_{n/2} \cup R_{n/2} \rvert = \{u\}$
   (taking cardinality bars around a set claimed equal to $\{u\}$) instead of
   $L_{n/2} \cup R_{n/2} = \{u\}$ (`hu : F.L (n / 2) ∪ F.R (n / 2) = {u}`), and line 310 writes
   $C \cup L_{n/2} L_j L_{n/2}$ (length $n + j$) instead of $C \cup L_{n/2 - j} L_j L_{n/2}$
   (`isPrefixIn_wordSetMul_half_of_le_sub`).
5. **Section 5, Proof of Proposition 11, `main.tex:549`**: omits exponents on $\lvert L_1 \rvert$
   and $\lvert R_1 \rvert$ in the intermediate display $(\lvert L_1 \rvert + 2\lvert L_1 \rvert \lvert R_1 \rvert + \lvert R_1 \rvert)\lvert C \rvert$ before correctly simplifying to $q^2 \lvert C \rvert$ on line 550 (`card_oneKCode_add_three`).

## Source & Attribution

- **Title**: *Codes with restricted overlaps: expandability, constructions, and bounds*
- **Author(s)**: Lidija Stanovnik
- **Copyright**: Copyright © 2024 Lidija Stanovnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02899 (`arXiv:2411.02899v1`); DOI: https://doi.org/10.1007/s12190-025-02441-z; arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every sound definition, construction, proposition, corollary, and example in `arXiv:2411.02899v1` is
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero external megatheorems. All paper-specific definitions, lemmas, and theorems
reside in `namespace Papers.arxiv_2411_02899` and connect to canonical carriers in
`PaperLib.Combinatorics.Words.Bifix`, `PaperLib.Combinatorics.Words.Primitivity`,
`PaperLib.Combinatorics.Words.NonOverlapping`, and
`PaperLib.Combinatorics.Words.PrimitiveCount`.

## Refuted Key Results

- **Proposition 4 (`main.tex:145`)** (`arXiv:2411.02899v1`, Section 3, lines 145–165; asymptotic factor echoed at `main.tex:592`) — disproved in `Papers.arxiv_2411_02899.proposition_upper_bound_literal_false`:
  The printed bound $S_{t_1}^{t_2}(q, n) < q^n / \lfloor (2n - t_1)/(n - t_2) \rfloor$ for
  $t_2 \ge n/2$ overcounts valid shift positions inside a length-$(2n - t_1)$ word by ignoring the
  codeword length $n$ at the right endpoint. `Papers.arxiv_2411_02899.proposition_upper_bound_literal_false`
  disproves the universally quantified literal bound under all standing and local hypotheses
  ($2 \le q$, $2 \le n$, $1 \le t_1 \le t_2 < n$, $n \le 2 t_2$), backed by the joint non-vacuity
  witness `Papers.arxiv_2411_02899.proposition_upper_bound_hypotheses_nonempty`, explicit
  counterexamples `Papers.arxiv_2411_02899.counterexample_upper_bound_q2_n4`
  ($(q, n, t_1, t_2) = (2, 4, 3, 3)$, $|C| = 4 > 16/5$) and
  `Papers.arxiv_2411_02899.counterexample_upper_bound_q3_n5_strict`
  ($(q, n, t_1, t_2) = (3, 5, 3, 4)$, $|C| = 36 > 243/7$), and the sharp repaired upper bound
  (`Papers.arxiv_2411_02899.card_mul_shifts_le_pow_sub`,
  `Papers.arxiv_2411_02899.maxOverlapFreeSize_lt_div_repaired`).
  Downstream results not formalized (depend on refuted Proposition 4): none (all
  downstream theorems are independent or use valid bounds; the asymptotic remark at `main.tex:592`
  echoes the same unadjusted denominator).

See [Formalization Notes](#formalization-notes) for full details, together with the Section 5 remark discrepancy at
$k = 2$ (`main.tex:427` vs Eq. (5) at `main.tex:73`, disproved at $q = 4$ in
`Papers.arxiv_2411_02899.counterexample_lower_bound_k_two_eq_five` and
`Papers.arxiv_2411_02899.counterexample_lower_bound_k_two_eq_five_round`) and the Example 1
misprint (`main.tex:129`, `Papers.arxiv_2411_02899.pSeq_exampleLRFamily_one_ne_printed`).

## Module Structure

| Module | Source Section (`main.tex`) | Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_02899/Defs.lean` | Sections 1 & 2 (lines 49–105) | Core overlap predicates (`HasDirectedOverlap`, `HasTOverlap`), `(t₁, t₂)`-overlap-free codes (`IsOverlapFreeCode`), non-overlapping codes (`IsNonOverlappingCode`) and canonical bridge to `List.IsNonOverlappingSet` (`isNonOverlappingCode_iff_isNonOverlappingSet`), $\kappa$-weakly mutually uncorrelated codes (`IsWeaklyMutuallyUncorrelated`), simultaneous overlap-free codes (`IsSimultaneousOverlapFreeCode`), maximal and expandable codes (`IsMaximalOverlapFreeCode`, `IsExpandableOverlapFreeCode`), maximum sizes $S_{t_1}^{t_2}(q, n)$ (`maxOverlapFreeSize`, `maxSimultaneousOverlapFreeSize`), word-set operations (`wordSetMul`, `wordSetPow`, `wordListProd`, `IsPrefixIn`, `IsSuffixIn`, `IsProperPrefixIn`, `IsProperSuffixIn`), and Fimmel–Stanovnik partition families (`LRFamily`). |
| `Papers/arxiv_2411_02899/Preliminaries.lean` | Section 2 (lines 98–132) | Structural overlap exclusion on extended word sets (Proposition 1, `proposition_z`), Construction 1 (`fimmelCode`, `isNonOverlappingCode_fimmelCode`), unique-index decomposition (Proposition 2, `proposition_unique_index`, `LRFamily.unique_split`), iterative word decompositions $(p_m(w))_{m \ge 0}$ (`initDecomp`, `decompStep`, `decompIter`, `pSeq`, `terminalDecomp`), and Example 1 (`exampleLRFamily`, `pSeq_exampleLRFamily_zero`, `pSeq_exampleLRFamily_one`, `pSeq_exampleLRFamily_one_ne_printed`, `decompStep_decompIter_exampleLRFamily_one`). |
| `Papers/arxiv_2411_02899/UpperBounds.lean` | Section 3 (lines 133–193) | Middle-symbol extension and projection (`extendMiddleCode`, `punctureMiddleCode`), Proposition 3 (`proposition_generalise_cai`), Proposition 4 disproof, non-vacuity witness, counterexamples, and repaired shift-window upper bound (`proposition_upper_bound_literal_false`, `proposition_upper_bound_hypotheses_nonempty`, `counterexample_upper_bound_q2_n4`, `counterexample_upper_bound_q3_n5_strict`, `card_mul_shifts_le_pow_sub`, `maxOverlapFreeSize_lt_div_repaired`), and Proposition 5 (primitive cyclic-orbit upper bound for $(1, k)$-overlap-free codes with $k \ge n / 2$ using `PaperLib.Combinatorics.Words.PrimitiveCount`: `List.card_primitiveWords_eq_primCount`, `List.primCount_def`, `proposition_upper_bound_one_k_int`, `proposition_upper_bound_one_k`). |
| `Papers/arxiv_2411_02899/OneKConstructions.lean` | Section 4 (lines 194–257) | Canonical fixed-point characterization of terminal Fimmel–Stanovnik decompositions (`NoMergeDecomp`, `terminalDecomp_of_isValidDecomp_of_noMergeDecomp`), Construction 2 (`oneKCode`, `isOverlapFreeCode_oneKCode`), and Corollary 1 (`card_oneKCode`). |
| `Papers/arxiv_2411_02899/OneKMaximality.lean` | Section 4 (lines 259–313) | Exhaustiveness of Construction 2 for maximal $(1, k)$-overlap-free codes with $k \ge n / 2$ (Proposition 6: `inducedLRFamily`, `exists_lrFamily_oneKCode_of_isMaximalOverlapFreeCode`), Proposition 7 (`isMaximalOverlapFreeCode_oneKCode_of_forall_prefix_suffix`, `forall_prefix_suffix_of_isMaximalOverlapFreeCode_oneKCode`, `isMaximalOverlapFreeCode_oneKCode_iff`, `isMaximalOverlapFreeCode_oneKCode_iff_of_odd_or_card`), Proposition 8 (`maximal_oneKCode_prefix_suffix_of_ne_half`, `isPrefixIn_wordSetMul_half_of_le_sub`, `maximal_oneKCode_singleton_half_left`, `isSuffixIn_wordSetMul_half_of_le_sub`, `maximal_oneKCode_singleton_half_right`), and concrete non-vacuity (`singletonHalfLRFamily`, `maximal_oneKCode_singleton_half_left_nonempty`). |
| `Papers/arxiv_2411_02899/GeneralConstructions.lean` | Section 4 (lines 315–373) | Construction 3 (`kWMUCode`, `isWeaklyMutuallyUncorrelated_kWMUCode`, `disjoint_kWMUTerm`, `card_kWMUCode`), Construction 4 (`t1t2Code`, `isOverlapFreeCode_t1t2Code`, `isOverlapFreeCode_t1t2Code_of_lt`, `isOverlapFreeCode_t1t2Code_of_le`, `card_t1t2Code`), Construction 5 (`expandedT1T2Code`, `isOverlapFreeCode_expandedT1T2Code`), Construction 6 (`simultaneousCode`, `isSimultaneousOverlapFreeCode_simultaneousCode`, `disjoint_simultaneousTerm`, `card_simultaneousCode`), and concrete non-vacuity witnesses (`nonempty_kWMUCode_example`, `nonempty_expandedT1T2Code_example`, `nonempty_simultaneousCode_example`). |
| `Papers/arxiv_2411_02899/LowerBounds.lean` | Section 5 (lines 374–635) | Right-empty partition families (`rightEmptyLRFamily`, `card_oneKCode_rightEmptyLRFamily`), Proposition 9 (`proposition_lower_bound`, `proposition_lower_bound_real`), $k = 2$ comparison with Eq. (5) (`round_natCast_div_three`, `counterexample_lower_bound_k_two_eq_five`, `counterexample_lower_bound_k_two_eq_five_round`, `proposition_lower_bound_k_two_eq_five_of_mod_three_ne_one_round`, `lower_bound_one_k_two_eq_five`, `lower_bound_one_k_two_eq_five_round`), small-$q$ lower bound (`lower_bound_one_k_small_q`, `lower_bound_one_k_small_q_real`), Proposition 10 divisibility and general large-$q$ lower bounds (`proposition_lower_bound_of_dvd`, `proposition_lower_bound_exp_of_dvd`, `proposition_lower_bound_exp_general_sharp`, `proposition_lower_bound_exp_general`), Proposition 11 (`proposition_lower_combinatorial_sub_two`, `proposition_lower_combinatorial_sub_three`, `proposition_lower_combinatorial`, `strict_ineq_table1_q2_n5`), Corollary 2 (`corollary_lower_bound_t1_t2`, `corollary_lower_bound_t1_t2_literal`, `lower_bound_t1_t2_exp_of_dvd`, `lower_bound_t1_t2_exp_general`, `lower_bound_t1_t2_small_q`), left-empty partition families (`leftEmptyLRFamily`), and Proposition 12 simultaneous overlap-free lower bounds (`proposition_lower_bound_simultaneous`, `proposition_lower_bound_simultaneous_real`, `lower_bound_simultaneous_one`). |
| `Papers/arxiv_2411_02899.lean` | Full paper (`arXiv:2411.02899v1`) | Top-level umbrella re-exporting all modules of the formalization. |
