# More Heffter Spaces via finite fields (`arXiv:2408.12412v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Buratti and Anita Pasotti, *More Heffter Spaces via finite fields* (`arXiv:2408.12412v1`), proving all definitions, structural equivalences, finite-field constructions, concrete examples, finite-range prime verifications, Weil character-sum bounds, asymptotic existence theorems, and orthogonal cycle-system applications under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture assumptions.

All declarations live strictly inside `namespace Papers.arxiv_2408_12412` and are exported via [`Papers/arxiv_2408_12412.lean`](Papers/arxiv_2408_12412/).

## Scope

- **Formalization notes**: Five mathematical discrepancies in `main.tex` (`arXiv:2408.12412v1`) — including two typographical slips in Section 2 (`-C^{10}_1 = C^{10}_2` on line 416 and entry `132` at `(4, 5)` for `q = 181` on line 471), the shifted coset index `C^{2k}_{k-1}` vs. `C^{2k}_{2k-1}` on line 536, the `r = 1` reversal of `Q(k, r) < 8 k^4 r` on line 564 (while Corollary 3.2 itself holds unconditionally for all `r ≥ 0`), and the factor-of-4 slip in the proof of Section 4's cycle-system bound on line 610 (where `⌊n / (4k³)⌋` holds unconditionally and the full `⌊n / k³⌋` bound is proved for `n < 2k³` or `n ≥ 33k³`) — are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.
- **Cited external facts**: Background literature citations in Section 1 prose (general existence of Heffter arrays for `n ≥ k ≥ 3` and general `|B| ≤ 10` strong sequenceability) are not needed for the paper's proofs; the `|B| = 6` simplicity lemma needed for `q = 277` is proved directly in [`SmallExamples.lean`](Papers/arxiv_2408_12412/SmallExamples.lean).

## Module Map

| Module | Source section | Key contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2408_12412/Defs.lean) | Section 1 (lines 88–162) | Partial linear spaces (bridged to `Configuration.PartialLinear`), `(v_r, b_k)` configurations (`Configuration.IsTactical`), resolutions, resolvable automorphisms, point-semiregular actions, half-sets, simple blocks, Heffter spaces, Heffter systems, mutual orthogonality, density `δ`, and a `(3, 3; 1)` witness over `ZMod 7`. |
| [`HeffterArrays.lean`](Papers/arxiv_2408_12412/HeffterArrays.lean) | Section 1 (lines 124–143) | Heffter arrays `H(n; k)`, equivalence with `(kn, k; 2)` Heffter spaces, and the Steiner `2`-design characterization of density `δ = 1`. |
| [`CyclotomicHalfSets.lean`](Papers/arxiv_2408_12412/CyclotomicHalfSets.lean) | Section 2 (lines 163–287) | Cyclotomic subgroups `C^m`, cyclotomic classes `C^m_i`, cyclotomic half-sets of order `2k`, Heffter difference matrices (Definition 2.1), normalization, Theorem 2.2, and the point-semiregular `C^{2k}` automorphism subgroup fixing every parallel class. |
| [`SmallExamples.lean`](Papers/arxiv_2408_12412/SmallExamples.lean) | Section 2 (lines 288–495) | Example 2.3 (`q = 73`, `(W, 4, 4)` matrix, discrete-log checks, and exhaustive non-existence of `(V, 4, 3)`), Example 2.4 (`q = 71`, `(V, 5, 3)`, `(W, 5, 5)`, `W = C^2_0`, line 416 disproof/repair), Example 2.5 (`q = 109`, `(V, 6, 5)`, `(W, 6, 6)`), and the displayed `(V, 6, 6)` matrices for `q = 157, 181, 229, 277` (with line 471 disproof/repair and `|B| = 6` simplicity). |
| [`PrimeRangeSix.lean`](Papers/arxiv_2408_12412/PrimeRangeSix.lean) | Section 2 (lines 454–500, 622–624) | Proposition 2.6: verified normalized simple `(6, 6)` Heffter difference matrices, simple `((q - 1)/2, 6; 6)` Heffter spaces, and `6` mutually orthogonal `6`-cycle systems for every prime `q ≡ 13 (mod 24)` in `[109, 8000]`. |
| [`CharacterBound.lean`](Papers/arxiv_2408_12412/CharacterBound.lean) | Sections 3–4 (lines 508–570, 604–613) | Threshold functions `paperN`, `paperQ`, polynomial comparison bounds (`paperQ_lt_eight_mul`, `eight_mul_lt_paperQ_one`, `paperQ_lt_two_mul_add_one`), and Weil Jacobi-sum bounds on shifted cyclotomic coset intersections with sharpness at `ZMod 5` and intended-domain witness at `ZMod 727`. |
| [`CycleSystems.lean`](Papers/arxiv_2408_12412/CycleSystems.lean) | Section 4 (lines 593–602) | `k`-cycles (`IsKCycle`), `k`-cycle systems (`IsCycleSystem`, bridged to `HasCycleDecomposition`), orthogonality (`OrthogonalCycleSystems`), the Buratti–Pasotti construction from simple `(v, k; r)` Heffter spaces to `r` mutually orthogonal `k`-cycle systems of `K_{2v+1}`, and a `K_7` Steiner triple system benchmark. |
| [`AsymptoticExistence.lean`](Papers/arxiv_2408_12412/AsymptoticExistence.lean) | Sections 1, 3, 4 (lines 156–158, 508–578, 604–613) | Inductive row extension and Theorem 3.1 (`exists_simple_heffterSpace_of_paperQ_lt`), unconditional Corollary 3.2 (`exists_simple_heffterSpace_of_eight_mul_lt`), Theorem 1.2 (`infinite_heffterSpace_orders` via Dirichlet's theorem), and Section 4 mutually orthogonal cycle-system theorems (`existsMutuallyOrthogonalCycleSystems_of_primePow_div_four` and `existsMutuallyOrthogonalCycleSystems_of_primePow`). |

## Formalization Notes

The notes below record mathematical discrepancies encountered in the compiled LaTeX source `main.tex` of Marco Buratti and Anita Pasotti, *More Heffter Spaces via finite fields* (`arXiv:2408.12412v1`), together with the corresponding Lean 4 counterexamples and repairs inside `namespace Papers.arxiv_2408_12412`.

### 1. Coset negation identity in Example 2.4 (line 416)

- **Source location**: Section 2, Example 2.4, `main.tex` line 416 (`arXiv:2408.12412v1`).
- **Note**: For $q = 71$, $k = 5$, and primitive element $g = 7$, the text states that $-C^{10}_1 = C^{10}_2$ (and $-C^{10}_3 = C^{10}_8$). Because $71 \equiv 11 \pmod{20}$, one has $-1 \in C^{10}_5$, so $-C^{10}_1 = C^{10}_6$, which is disjoint from $C^{10}_2$. The subsequent conclusion $W = C^{10}_0 \cup -C^{10}_1 \cup C^{10}_2 \cup -C^{10}_3 \cup C^{10}_4 = C^2_0$ still holds because $W = C^{10}_0 \cup C^{10}_6 \cup C^{10}_2 \cup C^{10}_8 \cup C^{10}_4$.
- **Counterexample**: `Papers.arxiv_2408_12412.neg_cyclotomicClass_zmod71_one_ne_two` in [`SmallExamples.lean`](Papers/arxiv_2408_12412/SmallExamples.lean) proves `(cyclotomicClass zmod71Gen 10 1).image Neg.neg ≠ cyclotomicClass zmod71Gen 10 2`.
- **Formalization**: `Papers.arxiv_2408_12412.neg_cyclotomicClass_zmod71_one` proves `-C^{10}_1 = C^{10}_6`, and `Papers.arxiv_2408_12412.cyclotomicHalfSet_zmod71_eq_squares` proves `W = C^2_0`.

### 2. Entry `(4, 5)` of the displayed `q = 181` matrix (line 471)

- **Source location**: Section 2, displayed $6 \times 6$ matrix for $q = 181$, `main.tex` line 471 (`arXiv:2408.12412v1`).
- **Note**: Row 5 (0-indexed row `4`) is printed as `(1, 58, 138, 31, 102, 132)`. In $\mathbb{F}_{181}$, the sum of these entries is $1 + 58 + 138 + 31 + 102 + 132 = 462 \equiv 100 \neq 0 \pmod{181}$, so the printed matrix fails property $(i)$ of Definition 2.1.
- **Counterexample**: `Papers.arxiv_2408_12412.not_isHeffterDiffMatrix_matrix181Printed` in [`SmallExamples.lean`](Papers/arxiv_2408_12412/SmallExamples.lean) proves `∑ i : Fin 6, matrix181Printed 4 i = (100 : ZMod 181)` and `¬ IsHeffterDiffMatrix zmod181Gen 6 6 (fun _ ↦ false) matrix181Printed`.
- **Formalization**: Replacing entry `(4, 5)` by `32` (`matrix181Repaired`) yields a normalized simple `(V, 6, 6)` Heffter difference matrix over $\mathbb{F}_{181}$ (`isSimple_matrix181Repaired`) and a simple `(90, 6; 6)` Heffter space (`exists_simple_heffterSpace_zmod181`).

### 3. Shifted coset index in the proof of Theorem 3.1 (line 536)

- **Source location**: Section 3, proof of Theorem 3.1, `main.tex` lines 536 and 551 (`arXiv:2408.12412v1`).
- **Note**: The proof defines $X = \{x \in C^{2k}_{k-2} : x + s \in C^{2k}_{k-1}\}$ and then appends $-x - s$ as the $(k-1)$-th coordinate of the new row, which must lie in $V_{k-1} = C^{2k}_{k-1}$. Since $q \equiv 2k + 1 \pmod{4k}$ implies $-1 \in C^{2k}_k$, any $x$ with $x + s \in C^{2k}_{k-1}$ has $-x - s = -(x + s) \in C^{2k}_{2k-1}$, which is disjoint from $C^{2k}_{k-1}$.
- **Counterexample**: `Papers.arxiv_2408_12412.neg_add_notMem_cyclotomicClass_sub_one` in [`AsymptoticExistence.lean`](Papers/arxiv_2408_12412/AsymptoticExistence.lean) proves that for every finite field `F` with `Fintype.card F ≡ 2 * k + 1 [MOD 4 * k]` (`3 ≤ k`), generator `g` of `Fˣ`, and `x, s : F`, if `x + s ∈ cyclotomicClass g (2 * k) (k - 1)` then `-x - s ∉ cyclotomicClass g (2 * k) (k - 1)`.
- **Formalization**: Taking $X = \{x \in C^{2k}_{k-2} : x + s \in C^{2k}_{2k-1}\}$ gives $-x - s \in C^{2k}_{k-1}$ while preserving the same Jacobi-sum lower bound, proving Theorem 3.1 verbatim (`exists_simpleHeffterDiffMatrix_of_paperQ_lt`, `exists_simple_heffterSpace_of_paperQ_lt`).

### 4. Comparison of `8 k^4 r` and `Q(k, r)` at `r ≤ 1` (line 564)

- **Source location**: Section 3, prose preceding Corollary 3.2, `main.tex` lines 564–565 (`arXiv:2408.12412v1`).
- **Note**: The text describes $8k^4 r$ as an "approximation by excess" of $Q(k, r)$. While $Q(k, r) < 8k^4 r$ holds for all $k \ge 3$ and $r \ge 2$ (`paperQ_lt_eight_mul`), the inequality reverses at $r = 1$ (where $8k^4 < Q(k, 1)$ for every $k \ge 3$, e.g. $8 \cdot 3^4 = 648 < Q(3, 1) \approx 717.79$) and at $r = 0$ (where $0 < Q(k, 0)$).
- **Counterexample**: `Papers.arxiv_2408_12412.eight_mul_lt_paperQ_one` in [`CharacterBound.lean`](Papers/arxiv_2408_12412/CharacterBound.lean) proves `8 * (k : ℝ) ^ 4 < paperQ k 1` for every `k ≥ 3` (and `paperQ_pos` proves `0 < paperQ k 0`).
- **Formalization**: Corollary 3.2 itself remains true unconditionally for all `k ≥ 3` and `r : ℕ`. For `r = 0` it follows from the empty matrix; for `r = 1` it is proved directly for all prime powers `q > 2k^4` via an order-$k$ shifted coset intersection and signed cyclotomic half-set (`exists_simple_heffterSpace_one_of_two_mul_pow_four_lt`); and for `r ≥ 2` it follows from `paperQ_lt_eight_mul` (`exists_simple_heffterSpace_of_eight_mul_lt`).

### 5. Factor-of-4 discrepancy in the proof of Theorem 4.1 (line 610)

- **Source location**: Section 4, Theorem 4.1 and its proof, `main.tex` lines 604–613 (`arXiv:2408.12412v1`).
- **Note**: The proof writes
  $$q = 2kn + 1 = 2k \cdot 4k^3 \cdot \frac{n}{4k^3} + 1 > 8k^4 \left\lfloor \frac{n}{k^3} \right\rfloor$$
  and invokes Corollary 3.2 with $r = \lfloor n / k^3 \rfloor$. Because $2k \cdot 4k^3 \cdot \frac{n}{4k^3} + 1 = 8k^4 \cdot \frac{n}{4k^3} + 1$, this guarantees $q > 8k^4 \lfloor n / (4k^3) \rfloor$ rather than $q > 8k^4 \lfloor n / k^3 \rfloor$. Even the sharper threshold $Q(k, r) < q$ of Theorem 3.1 can fail for $r = \lfloor n / k^3 \rfloor$ in the range $2k^3 \le n < 33k^3$.
- **Counterexample**: `Papers.arxiv_2408_12412.counterexample_line610_q331` in [`AsymptoticExistence.lean`](Papers/arxiv_2408_12412/AsymptoticExistence.lean) exhibits the prime $q = 331 = 2 \cdot 3 \cdot 55 + 1$ ($k = 3$, $n = 55$ odd, $\lfloor n / k^3 \rfloor = 2$), which satisfies all hypotheses of Theorem 4.1 while violating both `8 * 3 ^ 4 * (55 / 3 ^ 3) < 331` and `paperQ 3 (55 / 3 ^ 3) < 331`. In addition, `two_mul_add_one_lt_paperQ_three_thirtyTwo` in [`CharacterBound.lean`](Papers/arxiv_2408_12412/CharacterBound.lean) shows `2 * 3^4 * 32 + 1 < paperQ 3 32`.
- **Formalization**: Two adjusted formulations are proved in [`AsymptoticExistence.lean`](Papers/arxiv_2408_12412/AsymptoticExistence.lean):
  1. `existsMutuallyOrthogonalCycleSystems_of_primePow_div_four` proves unconditionally that for every prime power $q = 2kn + 1$ with $k \ge 3$ and $n$ odd, there exist at least $\lfloor n / (4k^3) \rfloor$ mutually orthogonal $k$-cycle systems of order $q$ (matching the corrected line 610 inequality).
  2. `existsMutuallyOrthogonalCycleSystems_of_primePow` proves the full $\lfloor n / k^3 \rfloor$ lower bound for every prime power $q = 2kn + 1$ with $k \ge 3$, $n$ odd, and either $n < 2k^3$ (using the `r = 0` and `r = 1` constructions) or $33k^3 \le n$ (using `paperQ_lt_two_mul_add_one`, which is sharp at $r = 32, k = 3$).

## Source & Attribution

- **Title**: *More Heffter Spaces via finite fields*
- **Author(s)**: Marco Buratti, Anita Pasotti
- **Copyright**: Copyright © 2024 Marco Buratti, Anita Pasotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12412 (`arXiv:2408.12412v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
