# On the Partial Sum of Subword-Counting Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pranjal Jain and Shuo Li,
*"On the Partial Sum of Subword-Counting Sequences"*,
[`arXiv:2411.09819`](https://arxiv.org/abs/2411.09819) (`arXiv:2411.09819v1`).

## Source & Attribution

- **Title**: *On the Partial Sum of Subword-Counting Sequences*
- **Author(s)**: Pranjal Jain, Shuo Li
- **Copyright**: Copyright © 2024 Pranjal Jain, Shuo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09819 (`arXiv:2411.09819v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every compiled definition, lemma, proposition, theorem, corollary, and worked example in
`subwords-counting.tex` (`arXiv:2411.09819v1`) is formalized in
`namespace Papers.arxiv_2411_09819` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Three statement-level discrepancies and one proof-step discrepancy in the source
preprint are documented with compiling counterexample theorems and proved in repaired form under
`## Formalization Notes` below.

## Formalization Notes

1. **Missing hypothesis `b = w_1` in Theorem 5.6 (`subwords-counting.tex:808-810`, `arXiv:2411.09819v1`)**:
   - *Compiled statement*: Assumes `a, b ∈ {0, 1}` with `S_a(w)(u) = u`, `T_a(w)(u) = 0`, and some
     cycle of `S_b(w)|_{\mathcal{O}_w(u)}` having an odd number of words with first letter `1`, and
     concludes that `(w, u)` satisfies *Property Q* (and similarly for *Property P* when
     `u = 0^{\ell-1}1`).
   - *Mathematical note*: As established in the preceding paragraph (`subwords-counting.tex:801-805`),
     the number of `-1` entries in a cycle of `M_b(w, u)` equals the number of words in the cycle
     starting with `1` only when `b = w_1` (the first letter of `w`); when `b ≠ w_1`, `M_b(w, u)`
     has zero `-1` entries regardless of how many words in the cycle start with `1`.
   - *Counterexample and repair*: Verified in
     `Papers.arxiv_2411_09819.errata_imp_suff_cond_counterexample` (`w = 000`, `u = 001`, `a = 1`,
     `b = 1`, where the 1-cycle `{111}` of `S_1(000)` has 1 word starting with `1`, yet `000` fails
     *Property P* by Theorem 7.2 and `(000, 001)` fails *Property Q*). The sharp repaired
     statements adding `b = w_1` are formalized in
     `Papers.arxiv_2411_09819.imp_suff_cond_propertyQ` and
     `Papers.arxiv_2411_09819.imp_suff_cond_propertyP`, under which all downstream Section 7
     theorems hold and are proved.

2. **Typographical target in Theorem 7.3 (`subwords-counting.tex:1019-1022`, `arXiv:2411.09819v1`)**:
   - *Compiled statement*: States that for `k` a power of `2` such that `a^k` is not a factor of
     `w`, `(a^k \overline{a} w, 0^{k+|w|} 1)` satisfies *Property Q*, and then writes `"In
     particular, w satisfies Property P"`.
   - *Mathematical note*: By equation (15) (defining *Property Q* in Section 4,
     `subwords-counting.tex:674-678`), `(a^k \overline{a} w, 0^{k+|w|} 1)` satisfying *Property Q*
     implies *Property P* for the extended word `a^k \overline{a} w`, whereas `w` itself need not
     satisfy *Property P*.
   - *Counterexample and repair*: Verified in
     `Papers.arxiv_2411_09819.errata_long_prefix_counterexample` (`w = 000`, `a = 0`, `k = 4`, where
     `0^4` is not a factor of `000` and `0^4 1 0^3` satisfies *Property P*, while `w = 000` fails
     *Property P*). The repaired theorems are formalized in
     `Papers.arxiv_2411_09819.long_prefix_unitLast_propertyQ`,
     `Papers.arxiv_2411_09819.long_prefix_propertyP`, and
     `Papers.arxiv_2411_09819.long_prefix_propertyQ`.

3. **Omitted `r > 1` restriction in Remark 7.4 following Theorem 7.3 (`subwords-counting.tex:1024-1026`, `arXiv:2411.09819v1`)**:
   - *Compiled statement*: States that `S_b(w)(u) = u` is equivalent to `w_r = \overline{b}` for
     all `1 ≤ r ≤ |u|` with `u_r = 1`.
   - *Mathematical note*: By equation (9), `(S_b(w)(u))_r` depends only on `u_r`, `u_{r+1}`, and
     `w_{r+1}` for `1 ≤ r < |u|`, while `w_1` and `u_1` affect only `T_b(w)(u)`. Hence
     `S_b(w)(u) = u` holds iff `w_r = \overline{b}` for all `2 ≤ r ≤ |u|` with `u_r = 1`, whereas
     the `1 ≤ r ≤ |u|` condition characterizes the conjunction
     `S_b(w)(u) = u ∧ T_b(w)(u) = 0`.
   - *Counterexample and repair*: Verified in
     `Papers.arxiv_2411_09819.errata_S_eq_self_remark_counterexample` (`w = 01`, `u = 10`, `b = 0`,
     where `S_0(01)(10) = 10` even though `u_1 = 1` and `w_1 = 0 ≠ \overline{0}`), with sharp
     characterizations formalized in `Papers.arxiv_2411_09819.S_eq_self_iff`,
     `Papers.arxiv_2411_09819.S_eq_self_and_T_eq_false_iff`, and
     `Papers.arxiv_2411_09819.T_eq_false_iff`.

4. **Proof-step and notation notes (`arXiv:2411.09819v1`)**:
   - In the proof of Theorem 7.8 (`subwords-counting.tex:1191`), condition (iii) writes
     `S_{\overline{a}}(w)(u') = u'` instead of `S_a(w)(u') = u'` (verified in
     `Papers.arxiv_2411_09819.errata_two_runs_step_iii_counterexample` for `a = 0, j = 1, k = 2`,
     where no `u' ∈ \mathcal{O}_{011}(001)` is fixed by `S_1(011)`). Using `b = a = w_1` and
     `S_a(w)(u') = u'` yields a singleton cycle `{u'}` containing one word starting with `1`,
     completing the proof of `Papers.arxiv_2411_09819.two_runs_propertyQ` and
     `Papers.arxiv_2411_09819.two_runs_propertyP`.
   - In Section 4 (`subwords-counting.tex:363-364`), the displayed bracket formula writes
     `s_{u_1 \dots u_i}(n)` instead of `s_{w_1 \dots w_i}(n)`, resolved by Example 4.1 (line 372)
     and formalized in `Papers.arxiv_2411_09819.bracket`.
   - In Example 4.11 (the `4×4` example following Corollary 4.10, `subwords-counting.tex:572`),
     the vector is written `v(011, 011)(n)` for `v(011, 001)(n)` (lines 564, 578), formalized in
     `Papers.arxiv_2411_09819.partialSumVec_011_eq_vec011`.
   - In the proofs of Lemma 4.4 (`subwords-counting.tex:449`) and Remark 5.2 (line 693), the word
     length is written `k` for `ℓ = |w|`; in Lemma 4.6 (line 483) and Lemma 6.4 (lines 879, 882),
     the sub-item citations `(a)` and `(b)` of Lemma 4.4 are swapped; and in the proof of
     Lemma 7.10 (line 1180), the final displayed equation writes `\overline{a}^{j-1} 1` for
     `0^{j-1} 1` and omits the exponent `^{q_n}` on `S_{\overline{a}}(\overline{a}^k)`. All
     corresponding statements hold and are proved directly in Lean.

## Module Map

| Module | Source sections | Main contents |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2411_09819/Basic.lean) | Sec. 1, 2 & 4 | Ordinary binary expansion [`binWord`](Papers/arxiv_2411_09819/Basic.lean), scattered subword multiplicity [`s`](Papers/arxiv_2411_09819/Basic.lean) (bridged to [`SubwordEmbedding`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/SubwordPoset.lean)), binary recurrences, *Property P*, *Property Q*, `S`, `T`, orbits, matrices `M₀`/`M₁`/`M`, and partial-sum vectors. |
| [`Examples.lean`](Papers/arxiv_2411_09819/Examples.lean) | Sec. 3 & 4 | Worked examples for `01`, `011`, bracket notation (Example 4.1), and the explicit 4×4 associated matrix for `011` (Example 4.11). |
| [`AssociatedMatrix.lean`](Papers/arxiv_2411_09819/AssociatedMatrix.lean) | Sec. 4 | Complement symmetry, bracket binary recurrences (Lemma 4.3), XOR/suffix identities (Lemma 4.4), permutation structure (Lemma 4.5), orbit size bounds `ℓ ≤ |O_w| ≤ 2^{ℓ-1}` (Corollaries 4.7 and 4.9), unitarity of `M₀`/`M₁` (Corollary 4.10), vector recurrence (Theorem 4.12), and the spectral criterion `|λ| < 2` for *Property Q* and *Property P* (Theorem 4.13). |
| [`Eigenvalues.lean`](Papers/arxiv_2411_09819/Eigenvalues.lean) | Sec. 5 | Boundary eigenvalue structure (`|λ| ≥ 2`, Theorem 5.1), cyclic and general signed permutation matrix spectra (Lemma 5.3, Theorem 5.4), and odd-`1`s cycle sufficiency theorems (Corollary 5.5, Theorem 5.6). |
| [`Cycles.lean`](Papers/arxiv_2411_09819/Cycles.lean) | Sec. 6 | Suffix cycle divisibility (Lemma 6.1), power-of-two cycle lengths (Theorem 6.2), and exact cycle lengths/parities for constant words `a^ℓ` (Lemma 6.4, Corollary 6.5, Lemma 6.6). |
| [`SufficientConditions.lean`](Papers/arxiv_2411_09819/SufficientConditions.lean) | Sec. 7 (Part 1) | Theorems 7.1 and 7.2 (iff `ℓ` is a power of `2`), alternating-run cycle bounds (Lemmas 7.5–7.6, Corollary 7.7), Theorem 7.3, Remark 7.4 characterization, and compiling counterexamples. |
| [`TwoRuns.lean`](Papers/arxiv_2411_09819/TwoRuns.lean) | Sec. 7 (Part 2) | Binary subset-sum XOR identity (Lemma 7.9), two-run orbit prefix lemma (Lemma 7.10), *Property Q* / *Property P* for all two-run words `a^j \overline{a}^k` (`j, k ≥ 1`, Theorem 7.8), and step-(iii) counterexample. |
