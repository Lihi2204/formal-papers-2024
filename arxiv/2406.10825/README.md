# `arXiv:2406.10825` — Formalization in Lean 4

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Hao Chen, *Griesmer and Optimal Linear Codes from the Affine Solomon–Stiffler
Construction* (`arXiv:2406.10825`, `main.tex`, IEEE Transactions on
Information Theory, Sep 2025, DOI `10.1109/tit.2025.3588778`).

## Formalization Notes

The notes below record every statement discrepancy or typographical parameter error in
`main.tex` (`arXiv:2406.10825`, Hao Chen, *Griesmer and Optimal
Linear Codes from the Affine Solomon-Stiffler Construction*, IEEE Transactions on Information Theory,
2025), noting for each item its source location, counterexample explanation, compiling Lean disproof,
and sharp amended theorem.

---

### 1. Theorem 2(3) (`main.tex:181`) — missing block multiplicity bound `s_r ≤ q`

1. **Source location**: `main.tex`, line 181 (`Theorem 2`, part 3).
2. **Counterexample**: The statement bounds the Griesmer defect of `C` by
   `g = (s_1 - 1) + ... + (s_t - 1)` assuming only block gaps `v_r + 2 ≤ v_{r+1}`, without the
   multiplicity cap `s_r ≤ q`. Over `F_2` with `k = 5`, `h = 5`, and pairwise disjoint subspaces of
   dimensions `u = (1, 1, 1, 1, 3)` (`v = (1, 3)`, `s = (4, 1)`), Condition 2 holds
   (`4 * 1 + 7 = 11 < 16`) and the gap `1 + 2 ≤ 3` holds, giving `g = (4 - 1) + (1 - 1) = 3`.
   However `n = 20`, `d = 8`, and `g_2(5, 8) = 8 + 4 + 2 + 1 + 1 = 16`, so the Griesmer defect is
   `20 - 16 = 4 > 3` because `floor((q - 1) * 4 / q) = 2 > 1` at `q = 2` propagates a carry.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.theorem_two_part3_counterexample` in
   `Papers/arxiv_2406_10825/AffineSS.lean`.
4. **Sharp amended theorem**: `Papers.arxiv_2406_10825.theorem_two_part3_repaired` in
   `Papers/arxiv_2406_10825/AffineSS.lean` (backed by
   `Papers.arxiv_2406_10825.griesmerDefect_ss_le_of_blocks` in `Papers/arxiv_2406_10825/Defs.lean`),
   adding `s_r ≤ q`.

---

### 2. Corollary 2 (`main.tex:215`) — gap inequality constrains pre-block gap rather than post-block gap

1. **Source location**: `main.tex`, line 215 (`Corollary 2`).
2. **Counterexample**: The literal inequality `u_{s_1+...+s_{j-2}} ≤ u_{s_1+...+s_{j-1}} - 2 ≤
   u_{s_1+...+s_{j-1}+1} - 4` compares earlier block endpoints before the repeated level and does
   not force a gap of `2` *immediately after* the repeated block `s_j = 2`. Over `F_3` with
   `k = 25`, `h = 5`, and `u = (2, 4, 6, 6, 7)` (realized as a direct sum of subspaces of
   dimensions `2 + 4 + 6 + 6 + 7 = 25`), `2 ≤ u_1`, `2 ≤ 4 - 2 ≤ 6 - 4`, and only level `6`
   repeats, yet deleting `(8, 6, 4, 2, 1)` with multiplicities `(1, 1, 2, 1, 2)` from `2 * χ_⊤`
   constructs a `[n, 25, d + 1]_3` code (`n = 847288605712`, `d = 564859070472`), so `[n, 25, d]_3`
   is not optimal.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.corollary_two_counterexample` in
   `Papers/arxiv_2406_10825/AffineSS.lean`.
4. **Sharp amended theorem**: `Papers.arxiv_2406_10825.corollary_two_repaired` in
   `Papers/arxiv_2406_10825/AffineSS.lean` (backed by
   `Papers.arxiv_2406_10825.griesmerDefect_ss_le_one_of_unique_two` in
   `Papers/arxiv_2406_10825/Defs.lean`), requiring a gap of `≥ 2` above the repeated dimension.

---

### 3. Example 1, second family (`main.tex:208`) — lacks post-`m` gap and fails optimality for small `m`, `q ≥ 3`

1. **Source location**: `main.tex`, line 208 (`Example 1`).
2. **Counterexample**: The family `(k, u) = (4m + 3, m, m, m + 1, m + 2)` has Griesmer defect `3`
   (the repeated `m` level carries into `m + 1` and `m + 2`). At `q = 3, m = 2`, `(11, 2, 2, 3, 4)`
   yields `[177024, 11, 118014]_3`, whereas deleting `(1, 1, 5)` from `2 * χ_⊤` constructs a
   `[177023, 11, 118015]_3` code (padded to `[177024, 11, 118015]_3`), so `[177024, 11, 118014]_3`
   is not optimal.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.example_one_part2_counterexample` in
   `Papers/arxiv_2406_10825/AffineSS.lean`.
4. **Sharp amended theorem**: `Papers.arxiv_2406_10825.example_one_part2_repaired` in
   `Papers/arxiv_2406_10825/AffineSS.lean` proves `griesmerDefect ≤ 3` for all `m ≥ 2` and proves
   `IsOptimalCodeParams` when `q = 2 ∨ 4 ≤ m`.

---

### 4. Section 2 double-dimension family (`main.tex:230`) — length typo `q^{2s-2} - q^{s-1}` vs `q^{2s-2} - q^s`

1. **Source location**: `main.tex`, line 230.
2. **Counterexample**: The prose states that `(2s - 2, s)` gives a
   `[q^{2s-2} - q^{s-1}, 2(s - 1), (q - 1)(q^{2s-3} - q^{s-2})]_q` code and its `q`-copy repetition
   gives `[q^{2s-1} - q^s, 2(s - 1), (q - 1)(q^{2s-2} - q^{s-1})]_q` when `s ≥ q`. In fact `(2s - 2, s)`
   has length `q^{2s-2} - q^s` (for `q = 2, s = 3`, length `8 ≠ 12`), while `(2s - 2, s - 1)` has
   length `q^{2s-2} - q^{s-1}` whose `q`-copy repetition matches the second parameter tuple.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.section_two_double_dim_counterexample` in
   `Papers/arxiv_2406_10825/AffineSS.lean`.
4. **Sharp amended theorem**: `Papers.arxiv_2406_10825.section_two_double_dim_repaired` in
   `Papers/arxiv_2406_10825/AffineSS.lean`.

---

### 5. Table 1 Rows 10, 28, 29 (`main.tex:251, 269, 270`) — parameter and tuple typos

1. **Source location**: `main.tex`, lines 251, 269, and 270 (`Table 1`).
2. **Counterexample**:
   - Line 251 prints `[226, 5, 5, 150]_3` with a duplicated `5` (intended `[226, 5, 150]_3`).
   - Line 269 prints `q = 5, [96, 3, 72]_5, (3, 1, 2), optimal`. Evaluating `(3, 1, 2)` at `q = 5`
     gives `d = 4 * (25 - 1 - 5) = 76`, so `[96, 3, 76]_5` exists and `[96, 3, 72]_5` is not
     optimal.
   - Line 270 prints `(3, 1, 2)` for `[116, 3, 92]_5`; `(3, 1, 2)` has length `96`, whereas
     `(3, 1, 1)` gives `[116, 3, 92]_5`.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.table1_row28_not_optimal_of_card` and
   `Papers.arxiv_2406_10825.table1_row28_not_optimal` in `Papers/arxiv_2406_10825/Table1.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2406_10825.table1_row10`,
   `Papers.arxiv_2406_10825.table1_row28`, and `Papers.arxiv_2406_10825.table1_row29` in
   `Papers/arxiv_2406_10825/Table1.lean`.

---

### 6. Theorem 3 (`main.tex:292`) — missing `m ≥ 2` for optimality

1. **Source location**: `main.tex`, line 292 (`Theorem 3`).
2. **Counterexample**: At `q = 3, m = 1`, `(2, 1, 1)` yields a `[4, 2, 2]_3` code, which is not
   optimal because the `[4, 2, 3]_3` Reed–Solomon / punctured simplex code exists.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.theorem_three_m_one_counterexample` in
   `Papers/arxiv_2406_10825/FewWeightAffine.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2406_10825.theorem_three_weightDistribution` (`1 ≤ m`)
   and `Papers.arxiv_2406_10825.theorem_three_repaired` (`2 ≤ m`, optimal) in
   `Papers/arxiv_2406_10825/FewWeightAffine.lean`.

---

### 7. Corollary 3 proof (`main.tex:324`) — defect is `0`, not `1`

1. **Source location**: `main.tex`, line 324 (`Corollary 3` proof).
2. **Explanation**: The proof states "The Griesmer defect is one", contradicting `Theorem 2(1)` and
   `Example 6` (`main.tex:327`, which correctly states `[208, 5, 138]_3` is Griesmer). Because
   `(m, m + 1)` is strictly increasing, the Griesmer defect is `0`.
3. **Formalized theorem**: `Papers.arxiv_2406_10825.corollary_three` (`griesmerDefect = 0`) and
   `Papers.arxiv_2406_10825.example_six` in `Papers/arxiv_2406_10825/FewWeightAffine.lean`.

---

### 8. Theorem 4 and Example 7 (`main.tex:331–348`) — optimality at `m = 2, q ≥ 4`, binary defect `1`, and weight counts

1. **Source location**: `main.tex`, lines 331–348 (`Theorem 4`, table,
   and `Example 7`).
2. **Counterexamples**:
   - Optimality fails at `q = 4, m = 2` (`[4050, 6, 3036]_4` is beaten by `[4050, 6, 3037]_4`
     from `3 * χ_⊤ - 2 * χ_{S_1} - χ_{S_2}` with `dim S_1 = 3, dim S_2 = 1`).
   - For `q = 2, m = 2`, `(6, 2, 2, 2)` yields `[54, 6, 26]_2`, whose Griesmer defect is
     `54 - g_2(6, 26) = 1 ≠ 2`.
   - The weight distribution table prints `3(q^{2m} - 1)` and `q^{3m} - 3q^{2m} - 3q^m + 5` instead of
     `3(q^m - 1)^2` and `(q^m - 1)^3`; in `Example 7` (`q = 5, m = 1`), the true counts are
     `A_88 = 64 ≠ 40` and `A_92 = 48 ≠ 72`.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.theorem_four_not_optimal_four_two`,
   `Papers.arxiv_2406_10825.theorem_four_defect_ne_two_binary`, and
   `Papers.arxiv_2406_10825.example_seven_weight_counterexample` in
   `Papers/arxiv_2406_10825/FewWeightAffine.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2406_10825.theorem_four_weightDistribution`,
   `Papers.arxiv_2406_10825.theorem_four_repaired` (defect `if q = 2 then 1 else 2`, optimal when
   `3 ≤ m ∨ q ≤ 3`, repaired weight counts), and `Papers.arxiv_2406_10825.example_seven` in
   `Papers/arxiv_2406_10825/FewWeightAffine.lean`.

---

### 9. Theorem 5 and Example 8 (`main.tex:353–369`) — optimality for `q ≥ 3, m ≤ 2` and weight counts

1. **Source location**: `main.tex`, lines 353–369 (`Theorem 5`, table,
   and `Example 8`).
2. **Counterexamples**:
   - At `q = 3, m = 1`, `[68, 4, 44]_3` is beaten by `[68, 4, 45]_3` (`2 * χ_⊤` minus 3 disjoint
     planes). At `q = 3, m = 2`, `[2144, 7, 1428]_3` is beaten by `[2144, 7, 1429]_3` (`2 * χ_⊤`
     minus a `4`-space and two lines).
   - The weight table misprints `(q^m - 1)^2`, `2(q^m - 1)(q^{m+1} - 1)`, and
     `(q^m - 1)^2 (q^{m+1} - 1)` as `q^{2m} - 1`, `2(q^{m+1} - q^m)`, and
     `q^{3m+1} - q^{2m} - 3q^{m+1} + 3`; in `Example 8` (`q = 2, m = 2`), the true counts are
     `A_56 = 63 ≠ 91`, `A_58 = 42 ≠ 8`, `A_60 = 16 ≠ 22`.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.theorem_five_not_optimal_three_one`,
   `Papers.arxiv_2406_10825.theorem_five_not_optimal_three_two`, and
   `Papers.arxiv_2406_10825.example_eight_weight_counterexample` in
   `Papers/arxiv_2406_10825/FewWeightAffine.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2406_10825.theorem_five_part1_repaired` (optimal
   when `3 ≤ m`, repaired 5-weight counts), `Papers.arxiv_2406_10825.theorem_five_part2`, and
   `Papers.arxiv_2406_10825.example_eight` in `Papers/arxiv_2406_10825/FewWeightAffine.lean`.

---

### 10. Theorem 6, Examples 9–10, Two-Copy `(2m, m)`, and Table 6 Row 6 (`main.tex:381–415`)

1. **Source location**: `main.tex`, lines 381, 394, 398, 403, and 415.
2. **Counterexamples**:
   - Line 381 inherits the missing `s_r ≤ q` bound from `Theorem 2(3)`; at `q = 2, k = 5, H = ⊤`,
     `(1, 1, 1, 1, 3)` has defect `4 > 3`.
   - Line 394 writes `[140, 3, 122]_7` (typo for `_8`) and says `e = 2` at `q = 8`, whereas
     `2 ∤ 8 - 1 = 7`; `[140, 3, 122]_8` comes from the 2-copy multiset `2 • M`, not a subgroup of
     `F_8ˣ`.
   - Line 398 claims the two-copy repetition of the `(2m, m)` modified code is Griesmer; at
     `q = 2, e = 1, m = 2`, the 2-copy repetition is `[24, 4, 12]_2` with Griesmer defect `1 ≠ 0`.
   - Line 403 compares `[50, 3, 40]_5` to projective (`e = 1`) Solomon–Stiffler `(3, 2)`, whereas
     `(3, 2)` at `e = 1` has length `25 ≠ 50` and `e = 2` gives length `50`.
   - Line 415 (Table 6, Row 6) prints `(4, 1, 1, 1, 1)` for `[83, 4, 62]_4`, whereas `(4, 1, 1, 1, 1)`
     over `F_4` has length `81 ≠ 83` (while `(4, 1, 1)` gives `[83, 4, 62]_4`).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.theorem_six_defect_blocks_counterexample`,
   `Papers.arxiv_2406_10825.example_nine_q_eight`,
   `Papers.arxiv_2406_10825.modifiedSS_two_m_m_two_copy_counterexample`,
   `Papers.arxiv_2406_10825.example_ten`, and `Papers.arxiv_2406_10825.table_six_row6_disproof` in
   `Papers/arxiv_2406_10825/ModifiedSS.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2406_10825.theorem_six_defect_blocks_repaired`,
   `Papers.arxiv_2406_10825.example_nine_q_eight`,
   `Papers.arxiv_2406_10825.modifiedSS_two_m_m_two_copy_repaired` (under `2 * e < q`),
   `Papers.arxiv_2406_10825.example_ten`, and `Papers.arxiv_2406_10825.table_six_row6_repaired`
   in `Papers/arxiv_2406_10825/ModifiedSS.lean`.

---

### 11. Theorem 7, Corollaries 4–5, and Example 11 (`main.tex:428–468`) — `e(h - 1) < q` vs `e * h < q` and weight counts

1. **Source location**: `main.tex`, lines 428–468.
2. **Counterexamples**:
   - `Theorem 7` assumes `e(h - 1) < q` (and omits `2 ≤ h`, since `h = 1` gives `n = 0`). At
     `q = 3, h = 2, m = 2, e = 2`, `2 * (2 - 1) = 2 < 3`, yet `[64, 4, 42]_3` has Griesmer defect
     `1 ≠ 0` (also refuting `Corollary 4`, which omits `2 * e < q`).
   - `Corollary 5` assumes `2 * e < q`; at `q = 5, e = 2, m = 1`, `2 * 2 = 4 < 5`, yet `[56, 3, 44]_5`
     has Griesmer defect `1 ≠ 0`. Its table and `Example 11` also inherit the wrong counts from
     `Theorem 4` (`A_78 = 512 ≠ 464`, `A_79 = 192 ≠ 240` for `[88, 3, 78]_9`).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.theorem_seven_counterexample`,
   `Papers.arxiv_2406_10825.theorem_seven_h_one_impossible`,
   `Papers.arxiv_2406_10825.corollary_four_counterexample`,
   `Papers.arxiv_2406_10825.corollary_five_counterexample`, and
   `Papers.arxiv_2406_10825.example_eleven` in `Papers/arxiv_2406_10825/FewWeightModifiedSS.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2406_10825.theorem_seven_repaired` (`2 ≤ h, e * h < q`),
   `Papers.arxiv_2406_10825.corollary_four_repaired` (`2 * e < q`),
   `Papers.arxiv_2406_10825.corollary_five_repaired` (`3 * e < q`), and
   `Papers.arxiv_2406_10825.example_eleven` in
   `Papers/arxiv_2406_10825/FewWeightModifiedSS.lean`.

---

### 12. Example 12 defect formula (`main.tex:494`) — `(q - 1) * floor(h / q)` vs `floor((q - 1) * h / q)`

1. **Source location**: `main.tex`, line 494 (`Example 12`).
2. **Counterexample**: For `k = 3, q = 7, h = 3 + 3 = 6`, `q > 2k` holds, giving a `[306, 3, 258]_7`
   code of Griesmer defect `306 - g_7(3, 258) = 5 ≠ 0 = (7 - 1) * floor(6 / 7)`.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.example_twelve_defect_counterexample` in
   `Papers/arxiv_2406_10825/LargeLines.lean`.
4. **Sharp verified theorem**: `Papers.arxiv_2406_10825.example_twelve` and
   `Papers.arxiv_2406_10825.example_twelve_galoisField_nine` (where `q = 9, k = 4, h = 10` does give
   defect `8`) in `Papers/arxiv_2406_10825/LargeLines.lean`.

---

### 13. Theorem 10, Corollary 9, and Theorem 11(2) (`main.tex:539–556`) — fail at `k = 4`, require `k ≥ 5`

1. **Source location**: `main.tex`, lines 539–556 (`Theorem 10`,
   `Corollary 9`, `Theorem 11(2)`).
2. **Counterexample**: At `k = 4, d = 1` (`q = 2`), the extended binary Hamming code `[8, 4, 4]_2`
   (also the binary Solomon–Stiffler code `(4, 3)`) is Griesmer, yet every `2`-dimensional subcode
   has parameters `[8, 2, 4]_2` which is not optimal because a `[8, 2, 5]_2` code exists
   (`g_2(2, 5) = 8`). Furthermore `Corollary 9` prints `[..., k - 1, ...]_2` as a typo for dimension
   `k - 2`.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.theorem_ten_counterexample`,
   `Papers.arxiv_2406_10825.corollary_nine_counterexample`, and
   `Papers.arxiv_2406_10825.theorem_eleven_part2_counterexample` in
   `Papers/arxiv_2406_10825/SubcodesAndPuncturing.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2406_10825.theorem_ten_repaired`,
   `Papers.arxiv_2406_10825.corollary_nine_repaired`, and
   `Papers.arxiv_2406_10825.theorem_eleven_part2_repaired` (requiring `5 ≤ k`) in
   `Papers/arxiv_2406_10825/SubcodesAndPuncturing.lean`.

---

### 14. Theorem 12(2) and Corollary 10 (`main.tex:570–583`) — `d'' = 0` and length/defect of punctured binary SS codes

1. **Source location**: `main.tex`, lines 570–583 (`Theorem 12(2)` and
   `Corollary 10`).
2. **Counterexamples**:
   - `Theorem 12(2)` states `d' ≡ d'' (mod q)` with `d'' < q - 1` (omitting `1 ≤ d''`, which is
     impossible for `q = 2`). When `q = 2, k = 3, d' = 2` (`d'' = 0`), puncturing the Griesmer
     `[10, 3, 5]_2` code at a weight-`5` word yields a `[9, 3, 4]_2` code of Griesmer defect `2 ≠ 1`.
   - `Corollary 10` prints length `2^k - 1 - ∑ (2^{u_i} - 1)` instead of `n - 1`, and claims the
     punctured code has Griesmer defect `1`; since `u_1 = 1, u_2 = 2, u_i ≥ 3` (`i ≥ 3`) forces
     `d_C ≡ 1 (mod 4)`, puncturing a `[n, k, d_C]_2` code gives `[n - 1, k, d_C - 1]_2` with
     `4 ∣ (d_C - 1)` and Griesmer defect `≥ 2` (for `k = 4, u = (1, 2)`, `[11, 4, 5]_2` punctures
     to `[10, 4, 4]_2` of length `10 ≠ 11` and defect `2 ≠ 1`). Moreover `d_C ≥ 2` is needed so
     puncturing preserves dimension `k` (at `d_C = 1`, `[4, 4, 1]_2` at `k = 4, u = (1, 2, 3)`
     punctures to `[3, 3, 1]_2` of dimension `3 ≠ 4`, and constructively at `k = 3, u = (1, 2)`
     a `subspaceComplementCode` `[3, 3, 1]_2` punctures to `[2, 2, 1]_2` of dimension `2 ≠ 3`).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.theorem_twelve_part2_counterexample`,
   `Papers.arxiv_2406_10825.corollary_ten_counterexample`, and
   `Papers.arxiv_2406_10825.corollary_ten_d_one_counterexample` in
   `Papers/arxiv_2406_10825/SubcodesAndPuncturing.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2406_10825.theorem_twelve_part2_optimal_of_griesmer`,
   `Papers.arxiv_2406_10825.theorem_twelve_part2_repaired`, and
   `Papers.arxiv_2406_10825.corollary_ten_repaired` in
   `Papers/arxiv_2406_10825/SubcodesAndPuncturing.lean`.

---

### 15. Theorem 8 (`main.tex:482`) — global non-existence vs. fixed-family non-avoidance

1. **Source location**: `main.tex`, line 482 (`Theorem 8`, second
   branch).
2. **Counterexample**: The statement phrases the second branch existentially across all codes ("If
   there exists no such a linear `[h, k]_q` code with the maximum weight `h`"). However, whenever
   `1 ≤ h` and `k ≤ h < q^{k-1}`, necessarily `2 ≤ k`, and the affine hyperplane
   `{v ∈ F_q^k : v_0 = 1}` has cardinality `q^{k-1} > h`, contains the `k` linearly independent
   vectors `e_0` and `e_0 + e_j` (`j ≠ 0`), and contains no two distinct collinear vectors. Any
   `h`-element subset containing those `k` vectors forms the columns of a projective `[h, k]_q`
   code containing the all-ones codeword `(1, ..., 1)` of Hamming weight `h`. Thus the literal
   global non-existence condition is never satisfied; the proof (`main.tex:484`) instead treats a
   fixed spanning family `L` of `h` pairwise disjoint lines for which no nonzero vector `a` avoids
   all `h` lines (equivalently, the projective `[h, k]_q` code generated by nonzero representatives
   of `L` has no weight-`h` codeword).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_10825.theorem_eight_global_none_impossible`
   in `Papers/arxiv_2406_10825/LargeLines.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2406_10825.not_exists_avoid_iff_no_weight_h_of_lines`,
   `Papers.arxiv_2406_10825.theorem_eight_none`, and
   `Papers.arxiv_2406_10825.corollary_six_none` (jointly witnessed at `q = 3, k = 3, h = 5` by
   `Papers.arxiv_2406_10825.theorem_eight_none_witness_zmod3`) in
   `Papers/arxiv_2406_10825/LargeLines.lean`.

## Source & Attribution

- **Title**: *Griesmer and Optimal Linear Codes From the Affine Solomon–Stiffler Construction*
- **Author(s)**: Hao Chen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2406.10825 (`arXiv:2406.10825v3`); DOI:
  https://doi.org/10.1109/tit.2025.3588778; IEEE Transactions on Information Theory (Sep 2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

* **Supporting Coding Theory (`PaperLib.InformationTheory.Coding.SubspaceComplement`,
  `namespace CodingTheory`)**:
  reusable coordinate types `SubspaceComplementCoord` and `SubgroupComplementCoord`, evaluation maps
  and codes `subspaceComplementCode` and `subgroupComplementCode`, exact permutation/monomial
  equivalences to `(e • solomonStifflerMultiset 1 S).toLinearCode`, exact hyperplane weight formulas,
  `2 ^ h` distinct-weight bound, direct-sum (`iSupIndep`) weight enumeration, projectivity of
  multiplicity-at-most-one point multisets, subspace realizations, cyclic unit subgroups, Griesmer
  defect bounds, and puncturing reductions.
* **Paper Formalization (`Papers/arxiv_2406_10825/`, `namespace Papers.arxiv_2406_10825`)**:
  * `Defs.lean`: `IsOptimalCodeParams`, `IsAlmostOptimalCodeParams`, `IsNearOptimalCodeParams`,
    `nonzeroWeightCount`, Condition 2 guards, and exact Griesmer defect identities.
  * `Engines.lean`: parameter, weight-distribution, projectivity, dimension-2, and geometric subspace
    realization engines.
  * `AffineSS.lean`: Section 2 (Lemma 1, Theorem 1, Lemma 2, Theorem 2, Corollaries 1–2,
    Examples 1–4, double-dimension family, and joint intended-domain witness).
  * `Table1.lean`: all 31 rows of Table 1 proved constructively over arbitrary finite fields of the
    prescribed cardinality plus concrete `ZMod 3`, `GaloisField 2 2`, `ZMod 5`, `GaloisField 2 3`,
    and `GaloisField 3 2` witnesses.
  * `FewWeightAffine.lean`: Section 3 (Theorems 3–5, Corollary 3, Examples 5–8, exact weight
    distributions).
  * `ModifiedSS.lean`: Section 4 and Table 6 (Theorem 6, Examples 9–10, `(2m, m)` family + 2-copy
    repetition, and all 8 rows of Table 6).
  * `FewWeightModifiedSS.lean`: Section 5 (Theorem 7, Corollaries 4–5, Example 11, exact
    weight distributions).
  * `LargeLines.lean`: Section 6 (Theorem 8, Example 12, Corollaries 6–7, concrete witnesses).
  * `SubcodesAndPuncturing.lean`: Sections 7–8 (Theorems 9–12, Corollaries 8–10, punctured
    Griesmer witnesses).
  * `## Formalization Notes`: 15 documented formalization notes groups with compiling Lean counterexamples and sharp
    amended theorems.
