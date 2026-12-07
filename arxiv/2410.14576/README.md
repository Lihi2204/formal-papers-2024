# Formalization of *Idempotents of $\mathbb{Z}_n$* (`arXiv:2410.14576`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below refer to the active compiled TeX source
`main__6_.tex` (lines 1–531, stopping at `\end{document}` and
excluding commented-out draft passages; staged under `CC BY 4.0` per
`SOURCE_LICENSE.txt`, with no explicit `vN` revision tag in local
source metadata). All Lean declarations referenced below live in
`namespace Papers.arxiv_2410_14576`. Every counterexample satisfies the paper's standing
assumption $n \ge 6$ (`main__6_.tex`, line 90) and is verified in Lean under standard Lean axioms
alongside its amended statement.

1. **Sibley uniqueness and $q p + 1$ form for composite $p$ (Section 3 opening, line 177)**
   - **Note**: Citing Sibley (*Idempotents à la mod*, College Math. J. 43 (2012),
     401–404), the opening paragraph of Section 3 states for arbitrary $n = p m$ with $p, m > 1$
     and $\gcd(p, m) = 1$ that there is a unique nonzero multiple of $m$ in $\mathbb{Z}_n$ that
     is idempotent, and hence that every nontrivial idempotent multiple $a$ of $m$ has the form
     $a = q p + 1$ for some $q \in \mathbb{N}$. That uniqueness holds when $p$ is a prime power;
     when $p$ has $k \ge 2$ distinct prime factors, $\mathbb{Z}_{p m}$ contains $2^k - 1$ nonzero
     idempotent multiples of $m$.
   - **Counterexample (`SibleyUniqueness.lean`)**: `counterexample_sibley_mul_composite_six_five`
     exhibits $p = 6$, $m = 5$, $n = 30 \ge 6$ ($\gcd(6, 5) = 1$), where $\overline{10}$,
     $\overline{15}$, and $\overline{25}$ are three pairwise distinct nontrivial idempotent
     multiples of $5$, and neither $10$ nor $15$ equals $q \cdot 6 + 1$.
   - **Amended statement (`SibleyUniqueness.lean`)**: `existsUnique_idempotent_mul_of_coprime`
     adds the prime-power hypothesis `IsPrimePow p` (while `existsUnique_idempotentCoeff` and
     `natCast_sub_idempotentCoeff_mul_eq_exactDivisorIdempotent` remain valid for every $p \ge 2$
     coprime to $m$).

2. **Converse and uniqueness of $r$ in the divisibility criterion for $k \ge 2$ (Theorem 3.1,
   lines 178–180)**
   - **Note**: Theorem 3.1 states for $p = p_1^{\alpha_1} \cdots p_k^{\alpha_k}$
     ($k \ge 1$), $m = p s + t \ge 2$, $1 \le t \le p - 1$, and $1 \le r \le p - 1$ that
     $\overline{r m + 1}$ and $\overline{(p - r) m}$ are nontrivial idempotents of $\mathbb{Z}_n$
     if and only if $p \mid r t + 1$, and that such an $r$ is unique. The sufficiency direction
     ($p \mid r t + 1 \implies$ nontrivial idempotent pair) and the uniqueness of $r \in [1, p - 1]$
     solving $p \mid r t + 1$ hold for every $k \ge 1$, whereas the converse and uniqueness of $r$
     producing nontrivial idempotents invoke the Section 3 opening claim and hold only when
     $k = 1$ (prime-power $p$).
   - **Counterexample (`MainMethodExamples.lean`)**: `counterexample_theorem_3_1_converse` exhibits
     $k = 2$, $p = 2 \cdot 3 = 6$, $m = 5$, $s = 0$, $t = 5$, $n = 30 \ge 6$, where both $r = 1$
     ($\overline{6}, \overline{25}$) and $r = 3$ ($\overline{16}, \overline{15}$) produce distinct
     nontrivial idempotents in $\mathbb{Z}_{30}$ while $6 \nmid 3 \cdot 5 + 1$.
   - **Amended statements (`MainMethod.lean`)**: `isNontrivialIdempotent_pair_of_dvd` and
     `existsUnique_idempotentCoeff_rem` establish the unrestricted parts for all $k \ge 1$;
     `isNontrivialIdempotent_pair_iff_of_k_eq_one` and `existsUnique_idempotent_pair_of_k_eq_one`
     prove the equivalence and uniqueness of $r$ under `k = 1`.

3. **Boundary cases $m = 1$ and $m_1 = 1$ in the reflection theorems (Theorem 3.1 "Further" clause,
   lines 179–180; Theorem 3.2, lines 216–218)**
   - **Note**: Under the stated hypotheses $m = p s + t$ with $s \ge 0$ and
     $1 \le t \le p - 1$, taking $s = 0$ and $t = p - 1$ yields $m_1 = p s + (p - t) = 1$. Then
     $\overline{(p - r) m_1 + 1} = \overline{0}$ and $\overline{r m_1} = \overline{1}$ are
     idempotents of $\mathbb{Z}_{p m_1} = \mathbb{Z}_p$ (`isIdempotentElem_reflect_of_isIdempotentElem`),
     but they are trivial even when $p \ge 6$. Similarly, Theorem 3.2 allows $m = p s + t = 1$
     ($s = 0, t = 1$) or $m_1 = p s + (p - t) = 1$ ($s = 0, t = p - 1$), breaking nontriviality in
     each direction of the equivalence.
   - **Counterexamples (`MainMethodExamples.lean`)**:
     - `counterexample_theorem_3_1_further`: $p = 7$, $m = 6$, $s = 0$, $t = 6$, $r = 1$,
       $n = 42 \ge 6$, $m_1 = 1$, $p m_1 = 7 \ge 6$.
     - `counterexample_theorem_3_2_forward`: $p = 7$, $s = 0$, $t = 6$, $r = 1$ (moduli $42$ and
       $7$).
     - `counterexample_theorem_3_2_backward`: $p = 7$, $s = 0$, $t = 1$, $r = 6$ (moduli $7$ and
       $42$).
   - **Amended statements (`MainMethod.lean`)**:
     `isNontrivialIdempotent_reflect_of_isNontrivialIdempotent` adds `2 ≤ m₁` and
     `isNontrivialIdempotent_reflect_iff` adds `2 ≤ p * s + t` and `2 ≤ p * s + (p - t)`, holding
     for all $k \ge 1$.

4. **Quotient bounds and coprimality for $k \ge 2$ (Theorem 3.3, lines 233–235)**
   - **Note**: The proof deduces $p \mid r t + 1$ from the converse of
     Theorem 3.1, which requires $k = 1$ (or assuming $p \mid r t + 1$ directly). When $k \ge 2$,
     $\overline{r m + 1}$ and $\overline{(p - r) m}$ can be nontrivial idempotents without
     $\gcd(p, r) = 1$, $\gcd(p, r m) = 1$, or $p \mid r t + 1$.
   - **Counterexample (`MainMethodExamples.lean`)**: `counterexample_theorem_3_3` takes $k = 2$,
     $p = 2 \cdot 3 = 6$, $m = 5$, $s = 0$, $t = 5$, $r = 3$, $n = 30 \ge 6$: $\overline{16}$ and
     $\overline{15}$ are nontrivial idempotents in $\mathbb{Z}_{30}$, yet $\gcd(6, 3) \ne 1$,
     $\gcd(6, 15) \ne 1$, and $6 \nmid 3 \cdot 5 + 1$.
   - **Amended statements (`MainMethod.lean`)**: `idempotentCoeff_quot_bounds_and_coprime`
     (assuming `p ∣ r * t + 1` for arbitrary $k \ge 1$) and
     `idempotentCoeff_quot_bounds_of_k_eq_one` (for `k = 1` from nontrivial idempotency).

5. **Missing $m \ge 2$ condition in distinct-pair existence (Lemma 4.2, lines 287–289)**
   - **Note**: Unlike Theorem 3.1, Lemma 4.2 omits the hypothesis $m \ge 2$. When
     $m = 1$ and $k = 1$, $n = p$ can satisfy $n \ge 6$ while $\mathbb{Z}_n$ is a field with no
     nontrivial idempotents.
   - **Counterexample (`FamilyCardinality.lean`)**: `counterexample_lemma_4_2` exhibits $k = 1$,
     $p = 7$, $m = 1$, $n = 7 \ge 6$, where no $1 \le r \le 6$ makes $\overline{r + 1}$ and
     $\overline{7 - r}$ nontrivial idempotents of $\mathbb{Z}_7$.
   - **Amended statement (`FamilyCardinality.lean`)**: `exists_idempotent_pair_distinct` adds
     `2 ≤ m` and holds for all $k \ge 1$.

6. **Typographical index slip $1 \le r, s \le p - 1$ in single-form decompositions (proof of
   Proposition 5.2, line 470; statement of Proposition 5.3, line 474)**
   - **Note**: Whereas the statement of Proposition 5.2 (line 456) writes
     $1 \le r, t \le p - 1$, line 470 of its proof and the statement of Proposition 5.3 (line 474)
     write $1 \le r, s \le p - 1$, constraining the Euclidean quotient $s$ rather than the remainder
     $t$ in $m = p s + t$.
   - **Counterexample (`Decompositions.lean`)**: `counterexample_proposition_5_3` exhibits
     $n = 10 = 2 \cdot 5 \ge 6$ ($k = 2$), whose splits $(p, m) = (2, 5)$ and $(5, 2)$ have
     quotients $s = 2 > 2 - 1$ and $s = 0 < 1$, leaving zero splits satisfying $1 \le s \le p - 1$
     despite $\overline{5}, \overline{6}$ being nontrivial idempotents of $\mathbb{Z}_{10}$.
   - **Amended statements (`OneSidedFamilies.lean`, `Decompositions.lean`)**:
     `idempotent_decomp_subMul` (together with `mem_subMulIdempotentFamily_iff_exists_inj`) uses
     $1 \le r, t \le p - 1$ and holds for all $k \ge 2$.

7. **Arithmetic remainder notes in worked examples (Section 3, line 214; Tables 5.2 and 5.3 Row 1,
   lines 440 and 489)**
   - **Discrepancies**:
     - For $n = 2025 = 5^2 \cdot 9^2$ (line 214), the text writes $9^2 = 5^2 \cdot 2 + 31$ with
       $t = 31 > p - 1 = 24$; Euclidean division gives $81 = 25 \cdot 3 + 6$ ($s = 3, t = 6$),
       which still yields $r = 4$ ($25 \mid 4 \cdot 6 + 1$) and the full idempotent set
       $\{\overline{0}, \overline{1}, \overline{325}, \overline{1701}\}$ (`idempotents_2025` in
       `MainMethodExamples.lean`).
     - In Row 1 ($p = 2^2 = 4$, $m = 3 \cdot 5 \cdot 7 = 105$) of Tables 5.2 and 5.3 (lines 440
       and 489), the tables print $t = 5$ instead of the Euclidean remainder $t = 1$ ($105 = 4 \cdot
       26 + 1$, $1 \le t \le 3$). Because $5 \equiv 1 \pmod{4}$, the multiplier $r = 3$ and the
       resulting idempotent pair $\overline{316}, \overline{105}$ in $\mathbb{Z}_{420}$ remain valid
       (`table_5_2_row1_remainder_note`, `idempotents_420` in `WorkedTables.lean`).

## Source & Attribution

- **Title**: *Idempotents of $\mathbb{Z}_n$*
- **Author(s)**: Suman Mondal, Dhiren Kumar Basnet
- **Copyright**: Copyright © 2024 Suman Mondal, Dhiren Kumar Basnet (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2410.14576> (`arXiv:2410.14576v1`, arXiv math.NT, 2024; staged
  locally in the source archive with publication date 2024-10-18 and no explicit `vN`
  revision suffix in local source metadata).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2410_14576.lean`,
  `Papers/arxiv_2410_14576/*.lean`) and companion `README.md` is an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every theorem, proposition, lemma, corollary, and worked numerical example in the active compiled
source `main__6_.tex` (lines 1–531, stopping at `\end{document}`
and excluding commented-out draft passages) is formalized inside `namespace Papers.arxiv_2410_14576`
and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, zero external axiomatic pillars, and zero open-conjecture assumptions.

The exact-divisor bijection between idempotents of `ZMod n` and exact divisors `Q ∥ n` builds on
`TauCeti.Data.ZMod.ExactDivisor` (`TauCeti.Nat.ExactDivisor` and `TauCeti.exactDivisorIdempotent`)
and `Mathlib`. Formalization notes and sharp hypothesis boundaries—each backed by compiling
counterexamples satisfying the paper's standing assumption $n \ge 6$ alongside repaired
unconditional statements—are documented in `## Formalization Notes`.

## Module Structure & Source Mapping

Root export: [`Papers/arxiv_2410_14576.lean`](Papers/arxiv_2410_14576/) (all declarations in
`namespace Papers.arxiv_2410_14576`).

| Paper section (`main__6_.tex` lines) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1 (Introduction, 80–91) | [`ExactDivisorEquiv.lean`](Papers/arxiv_2410_14576/ExactDivisorEquiv.lean) | `IsNontrivialIdempotent`, congruence/divisibility iff lemmas, `isIdempotentElemEquivExactDivisor`, `card_idempotent_zmod`, `card_idempotent_zmod_of_factorization`, `idempotents_thirty` |
| Section 2 (Preliminaries, 93–173) | [`SmallModuli.lean`](Papers/arxiv_2410_14576/SmallModuli.lean) | Theorems 2.1–2.3 (`isNontrivialIdempotent_two_mul`, `isNontrivialIdempotent_three_mul_{a,b}`, `isNontrivialIdempotent_five_mul_{a,b,c,d}`), Corollary 2.1.1 (`idempotents_two_mul_prime_pow`), Examples 2.1–2.5 (`338`, `165`, `60`, `405`, `30`) |
| Section 3 opening (Sibley uniqueness, 177) | [`SibleyUniqueness.lean`](Papers/arxiv_2410_14576/SibleyUniqueness.lean) | `idempotentCoeff`, `existsUnique_idempotentCoeff`, `existsUnique_idempotent_mul_of_coprime` (`IsPrimePow p`), and `ZMod 30` composite-factor counterexamples |
| Section 3 (The Main Result, 175–242) | [`MainMethod.lean`](Papers/arxiv_2410_14576/MainMethod.lean) | Theorems 3.1–3.3 (`isNontrivialIdempotent_pair_of_dvd`, `isNontrivialIdempotent_pair_iff_of_k_eq_one`, `existsUnique_idempotent_pair_of_k_eq_one`, `isNontrivialIdempotent_reflect_iff`, `idempotentCoeff_quot_bounds_and_coprime`) |
| Section 3 examples & scope (178–247) | [`MainMethodExamples.lean`](Papers/arxiv_2410_14576/MainMethodExamples.lean) | Worked examples (`idempotents_2025`, `idempotents_680_765_witness`, `idempotents_1020_witness`) and Section 3 counterexamples |
| Section 4 setup (254–266) | [`PrimeSplits.lean`](Papers/arxiv_2410_14576/PrimeSplits.lean) | `splitProd`, `splitComp`, `splitIdemAddOne`, `splitIdemMul`, `idempotentFamily` ($h_+$), `mem_idempotentFamily_iff_exists_inj`, `card_idempotentFamily_le` |
| Section 4 theorems (274–369) | [`FamilyCardinality.lean`](Papers/arxiv_2410_14576/FamilyCardinality.lean) | Lemma 4.1 (`idempotent_pair_swap_eq`, `splitIdemPair_compl_eq`), Lemma 4.2 (`exists_idempotent_pair_distinct`, `counterexample_lemma_4_2`), Theorem 4.1 (`card_idempotentFamily_ne_half`, `card_idempotentFamily_eq_half`), Corollary 4.3.1 (`idempotentFamily_eq_of_add_eq`, `disjoint_idempotentFamily`, `inter_idempotentFamily_eq_empty`) |
| Section 5 family helpers (372–478) | [`OneSidedFamilies.lean`](Papers/arxiv_2410_14576/OneSidedFamilies.lean) | `addOneIdempotentFamily`, `subMulIdempotentFamily`, `halfIdempotentFamily`, `canonicalHalfTransversal`, `canonicalHalfTransversal_spec`, `card_halfIdempotentFamily`, `card_addOneIdempotentFamily`, `card_subMulIdempotentFamily` |
| Section 5 main results (374–522) | [`Decompositions.lean`](Papers/arxiv_2410_14576/Decompositions.lean) | Proposition 5.1 (`idempotent_decomp_odd`, `idempotent_decomp_even`, `idempotent_decomp_even_canonical`), Propositions 5.2–5.3 (`idempotent_decomp_addOne`, `idempotent_decomp_subMul`, `counterexample_proposition_5_3`), Theorem 5.1 (`exists_idempotent_repr_of_isNontrivialIdempotent`) |
| Section 5 tables (399–513) | [`WorkedTables.lean`](Papers/arxiv_2410_14576/WorkedTables.lean) | Working methods (1)(a)–(b), (2), (3), and Tables 5.1–5.3 (`idempotents_13860`, `idempotents_420`, `idempotents_420_table_5_2_witness`, `table_5_2_row1_remainder_note`, `idempotents_420_table_5_3_witness`, `idempotents_420_method_3_witness`) |
