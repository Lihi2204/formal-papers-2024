# PackIt! Gamified Rectangle Packing (`arXiv:2403.12195v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *PackIt! Gamified Rectangle Packing* (`arXiv:2403.12195v2`).

## Source & Attribution

- **Title**: *PackIt! Gamified Rectangle Packing*
- **Author(s)**: Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux
- **Copyright**: Copyright © 2024 Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12195 (`arXiv:2403.12195v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Proof Notes & Open Conjecture

- **Alternative Dusart proof in `Dusart.lean`**:
  Alongside the direct proof of Theorem 4 (`Arithmetic.finite_admitsPerfectPacking_of_gamma_eq`),
  `Dusart.dusart_exists_prime_gt_of_gt_3275`, `Dusart.card_primes_Ioc_ge_of_dusart`, and
  `Dusart.finite_admitsPerfectPacking_of_gamma_eq_via_dusart` formalize the paper's alternative
  route (`results.tex:305-413`, `prop:dusar` at `results.tex:392-398`) by combining a
  machine-checked 1,246-prime chain (`3299..397763`, `primorial631` GCD primality, and 7 real
  logarithm bands proved from `Real.log_two_lt_d9`) for `3275 < n < 396738` with Dusart's prime
  interval theorem (`Nat.dusart_exists_prime_Icc` via `Nat.dusart_exists_prime_Ioc`) for
  `n ≥ 396738`.
- **Open conjecture predicate (`Conjecture 1`)**:
  `Arithmetic.MainConjecture` (`results.tex:176-183`) is formalized as a named `Prop` definition
  rather than assumed.

## Canonical Shared Carriers & Upstream Reuse

| Mathematical Concept | Canonical Upstream Carrier / Theorem | Where Used |
| --- | --- | --- |
| Grid rectangles `[a₀, b₀] × [a₁, b₁]` | `Combinatorics.Grid.GenIntRect 2` (`PaperLib.Combinatorics.Grid.IntRect`) | `Defs`, `TwoRowPacking`, `Witnesses`, `Complexity*` |
| Initial grid state | `Matrix (Fin m) (Fin n) Bool` (`Mathlib.Data.Matrix.Basic`) | `Defs`, `ComplexityNP`, `Complexity*` |
| Prime counting / gap bounds | `Nat.tendsto_primeCounting_floor_div_div_log`, `Nat.card_primes_Ioc_eq_primeCounting_sub`, `Nat.exists_prime_gt_and_le_two_div_sqrt_three`, `Nat.dusart_exists_prime_Ioc` (`PaperLib.NumberTheory.*`) | `Arithmetic`, `Dusart` |
| Pell solutions `t² - 8n² = 1` | `Pell.Solution₁ 8` (`Mathlib.NumberTheory.Pell`) | `Arithmetic` |
| CNF formulas & satisfiability | `Computability.CNFFormula`, `Computability.Satisfiable` (`PaperLib.Computability.Complexity.ThreeSAT`) | `SatEncoding` |
| NP / NP-completeness / Karp reductions | `Computability.{InNP,IsNPHard,IsNPComplete,PolyTimeManyOneReducible}` (`PaperLib.Computability.Complexity.*`) | `ComplexityNP`, `Complexity` |
| `4-Restricted-3-Partition` | `Computability.fourRestrictedThreePartitionLanguage`, `polyTimeManyOneReducible_threeSAT_fourRestrictedThreePartition` (`PaperLib.Computability.Complexity.ThreePartition*`) | `ComplexityNP`, `ComplexityBackward`, `Complexity` |

## Statement Fidelity Summary

All compiled formal theorems, lemmas, propositions, claims, definitions, Conjecture 1, and
explicit board witnesses (`fig:example-game`, `fig-24.tex`, `fig-36.tex`, `fig-50.tex`) in
`arXiv:2403.12195v2` are formalized. Unformalized empirical/open-question scope: the
36 non-excluded Kissat SAT-solver runs for `n ∈ {7..17, 19..22, 25..29, 31..34, 37..46, 48, 49}`
in `tab:sat-results` / `conclusion.tex:1 (iii)` (for which no packing witnesses appear in the
compiled source), schematic illustration figures (`fig:large-gap`, `fig:case-1-proof`,
`fig:gadgets`, `fig:np-completeness`, `fig:encoding-illustration`), the reachable-board remark
(`complexity.tex:7`), and Open Questions 2–3 (`conclusion.tex:10-12`).

| Paper Item (`.tex` Ref) | Written Formulation | Exact Hypothesis / Scope Diff | Repaired / Final Lean Decl | Faithfulness & Why Exact or Divergent | Modules / Dependencies | Verified Status |
| --- | --- | --- | --- | --- | --- | --- |
| Definition of *Solitaire PackIt!* & *Two-Player PackIt!* (`intro.tex:4-11`) | Sequential placement of `h×w` rectangles of area `t` or `t+1` partitioning `m×n` (or alternating players until no legal move) | Exact `Finset (Fin 2 → ℤ)` partition on `GenIntRect 2`; `FirstPlayerWinsFrom` captures optimal alternating strategy | `Defs.{IsValidSequenceFrom,IsPerfectPacking,AdmitsPerfectPacking,FirstPlayerWinsFrom,TwoPlayerFirstWins}` | Exact; captures both `m×n` solitaire (`IsPerfectPackingFrom` for partially filled boards `G`) and two-player game | `Defs` | Verified |
| Figure 1 (`intro.tex:12-79`, `fig:example-game`) | `5×5` grid imperfect prefix (`6` turns) vs `6`-turn perfect packing | Exact 6-move prefix (leaving `(0, 2)` uncovered, stuck at turn 7) + complete 6-turn packing | `Witnesses.{imperfectExample5x5_valid,imperfectExample5x5_not_perfect,imperfectExample5x5_no_extension,admitsPerfectPacking_five}` | Exact; proves the 6-move Figure 1 prefix cannot extend on turn 7 while `5×5` admits a perfect 6-turn packing | `Witnesses` | Verified |
| Small-grid & Two-player witnesses (`intro.tex`, `sat.tex:214`) | `0×0..4×4` packings and trivial two-player outcomes on `1×1`, `0×0` | Exact | `Witnesses.{admitsPerfectPacking_zero..four,twoPlayerFirstWins_one,not_twoPlayerFirstWins_zero}` | Exact | `Witnesses` | Verified |
| Lemma 1 (`results.tex:25-28`, `lemma:K-def`) | Unique turn count `K(m,n)` where `K(K+1)/2 ≤ mn < (K+1)(K+2)/2` | Exact (`K m n = tau (m * n)`) | `Arithmetic.K_eq_of_isPerfectPacking` | Exact | `Defs`, `Arithmetic` | Verified |
| Definition of `γ(m,n)` & Lemma 2 (`results.tex:58-68`, `lemma:gap-def`) | `γ(m,n) = mn - K(K+1)/2`; number of `t+1`-area turns equals `γ(m,n)` | Exact | `Defs.gamma`, `Arithmetic.expansionTurnCount_eq_gamma` | Exact | `Defs`, `Arithmetic` | Verified |
| Theorem 1 (`results.tex:90-93`, `thm:small-gap`) + Fig. 2 (`fig_small_gap.tex`, `n=6,23,35`) | If `m ≤ n` and `γ(m,n) < |P(m,n)|` then `m×n` has no perfect packing; `n=6,23,35` | Exact (plus non-square sharpness counterexample `7×1` in `admitsPerfectPacking_seven_one`) | `Arithmetic.{not_admitsPerfectPacking_of_small_gap,not_admitsPerfectPacking_six,not_admitsPerfectPacking_twentyThree,not_admitsPerfectPacking_thirtyFive}` | Exact; formalizes the prime-area bottleneck `prime_turn_must_expand` on `Finset.Ioc n (K m n)` | `Arithmetic` | Verified |
| Theorem 2 (`results.tex:120-133`, `thm:large-gap`) + `n=18,30,47` | If `m ≤ n` and `γ(m,n) > K(m,n) - |P(m,n)| - 1_{Kp}` then impossible; `n=18,30,47` | Repaired theorem keeps indicator `if (K m n + 1).Prime then 1 else 0` and adds guard `(hK : (K m n + 1).Prime → n ≤ K m n)` (written version fails on `(1,2)` and `(3,9)` — Erratum 1) | `Arithmetic.{not_admitsPerfectPacking_of_large_gap,not_admitsPerfectPacking_of_large_gap_sq,large_gap_written_counterexample_*,not_admitsPerfectPacking_eighteen,not_admitsPerfectPacking_thirty,not_admitsPerfectPacking_fortySeven}` | Faithful repair preserving verbatim square bound (`n ≤ K n n`) and counterexamples to unguarded `(1,2)` and `(3,9)` | `Arithmetic` | Verified |
| Conjecture 1 (`results.tex:176-183`, `conjecture:main`) | For `0 < m ≤ n`, `|P(m,n)| ≤ γ(m,n) ≤ K(m,n) - |P(m,n)| - 1_{Kp}` suffices for `AdmitsPerfectPacking m n` | Exact `Prop` predicate matching `results.tex:176-183` verbatim (`if (K m n + 1).Prime then 1 else 0`) | `Arithmetic.MainConjecture` | Exact named conjecture predicate with zero axioms | `Arithmetic` | Verified |
| Theorem 3 & Claims `1.4`, `infinite-solutions`, `back-to-original` (`results.tex:201-296`) | Infinitely many `n` with `¬ AdmitsPerfectPacking n n` via `t² - 8n² = -7` (`(n₀,t₀)=(11,31)`); `K(n,n) ≥ 1.4n` for `n ≥ 100`; Pell recurrence | Repairs coordinate swap `(n_i,t_i)` and missing `-7` term in proof step `results.tex:283` (Erratum 2); also gives direct `Nat.exists_prime_gt_and_le_two_div_sqrt_three` proof | `Arithmetic.{seven_mul_add_four_div_five_le_K,real_claim_one_four,pell_nonhom_step,infinite_pell_solutions,K_and_gamma_of_pell_sol,written_pell_recurrence_counterexample,infinite_not_admitsPerfectPacking}` | Exact with explicit Pell counterexample `(181,64)` showing the coordinate swap in the text | `Arithmetic` | Verified |
| Theorem 4 & Proposition `prop:dusar` (`results.tex:305-413`) | For every `c ≥ 0`, finitely many `n` have `γ(n,n) = c` and admit a perfect `n×n` packing | Exact: `Arithmetic` proves Theorem 4 unconditionally under standard Lean axioms; `Dusart` verifies `prop:dusar` (`3275 < n`) via `3276..397763` prime chain + `Nat.dusart_exists_prime_Ioc` (`396738 ≤ n`) | `Arithmetic.finite_admitsPerfectPacking_of_gamma_eq`, `Dusart.{dusart_exists_prime_gt_of_gt_3275,finite_admitsPerfectPacking_of_gamma_eq_via_dusart}` | `Arithmetic` uses `Nat.tendsto_primeCounting_floor_div_div_log` under standard Lean axioms; `Dusart` follows the paper's `prop:dusar` route | `Arithmetic`, `Dusart` | Verified |
| Theorem `thm:2xn2` (`results.tex:436-439`, `proof_2xn2.tex:18-157`) | For every even `n ≥ 2`, `2 × (n²/2)` admits a perfect packing | Exact (`n` even via `Even n` and `2 ∣ n`) | `TwoRowPacking.{admitsPerfectPacking_two_mul_half_sq,admitsPerfectPacking_two_mul_half_sq_of_dvd}` | Exact; formalizes the parity-split vertical/horizontal `3`-row gap construction | `TwoRowPacking` | Verified |
| Theorem 5, Lemma 1, `ProperTurn`, Claim 1 (`complexity.tex:11-361`) | `SolitairePackIt!` is NP-complete via gadget reduction from `4-Restricted-3-Partition` | Repairs `T'` column omission (`3*(n/3 + M/2)`, Erratum 4) and `T/2 < α_t < T/4` typo (`T/4 < a < T/2`, Erratum 5) | `ComplexityNP.{solitairePackItLanguage_inNP,computableInPolyTime_packItReduction}`, `ComplexityBackward.packItReduction_of_mem_fourRestricted`, `Complexity.{ProperTurn,proper_turn_of_perfectPacking,packItReduction_mem_iff,solitairePackItLanguage_isNPComplete}` | Exact unconditional Karp reduction (`ThreeSAT ≤_p 4-Restricted-3-Partition ≤_p SolitairePackIt!`) + NP membership | `ComplexityNP`, `ComplexityBackward`, `Complexity`, `ThreePartition*` | Verified |
| Dynamic Programming & SAT Encoding (`sat.tex:47-198`) | `O(n³)` DP rectangle-selection table and `O(n³)` CNF encoding of PackIt! | Adds missing reverse/boundary link clauses in `sat.tex:112-145` (Erratum 3) | `SatEncoding.{rectDP_eq_true_iff,rectDP_table_size_le,repairedPackingCNF_satisfiable_iff,length_repairedPackingCNF_le,admitsPerfectPacking_iff_exists_rectDP_and_sat,writtenHorizCNF_*_counterexample}` | Exact DP correctness + equisatisfiable CNF encoding + explicit counterexamples to the written clause omissions | `SatEncoding` | Verified |
| Appendix perfect packings (`fig-24.tex`, `fig-36.tex`, `fig-50.tex`) | Constructive perfect games for `24×24`, `36×36`, `50×50` | Exact | `Witnesses.{admitsPerfectPacking_twentyFour,admitsPerfectPacking_thirtySix,admitsPerfectPacking_fifty}` | Exact; machine-checked against extracted coordinates from TikZ figures | `Witnesses` | Verified |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for full details and Lean counterexample declarations covering the five discrepancies identified in `arXiv:2403.12195v2`.

All findings below concern compiled LaTeX source files in `arXiv:2403.12195` (evaluated strictly within `arXiv:2403.12195v2`).

### 1. Theorem 2 (`thm:large-gap`) omits the hypothesis $(K(m, n) + 1 \text{ prime}) \implies n \le K(m, n)$ (`results.tex:120-133, 152`)

- **Written source**: `results.tex` states for any $m \le n$ grid that if $\gamma(m, n) > K(m, n) - |P(m, n)| - \mathbf{1}_{K_p}$ (with $\mathbf{1}_{K_p} = 1$ iff $K(m, n) + 1$ is prime), then the grid does not admit a perfect packing. On `results.tex:152`, the proof assumes all turns $t \in \{n + 1, \dots, K(m, n) + 1\}$ can be bounded inside $\{1, \dots, n\}$.
- **Counterexamples**:
  - $(m, n) = (1, 2)$: $K(1, 2) = 1$, $K(1, 2) + 1 = 2$ is prime ($\mathbf{1}_{K_p} = 1$), $|P(1, 2)| = 0$, so $K - |P| - \mathbf{1}_{K_p} = 0 < 1 = \gamma(1, 2)$, yet the $1 \times 2$ grid admits a perfect $2 \times 1$ move on turn $1$ (`Arithmetic.large_gap_written_counterexample_one_two`).
  - $(m, n) = (3, 9)$: $K(3, 9) = 6$, $K(3, 9) + 1 = 7$ is prime ($\mathbf{1}_{K_p} = 1$), $|P(3, 9)| = 0$, so $K - |P| - \mathbf{1}_{K_p} = 5 < 6 = \gamma(3, 9)$, yet $3 \times 9$ admits a perfect 6-turn packing (`Arithmetic.large_gap_written_counterexample_three_nine`).
- **Repaired formalization**: `Arithmetic.not_admitsPerfectPacking_of_large_gap` preserves the indicator `if (K m n + 1).Prime then 1 else 0` and adds the minimal guard `(hK : (K m n + 1).Prime → n ≤ K m n)`, which is vacuous for all square grids $m = n \ge 1$ (`Arithmetic.not_admitsPerfectPacking_of_large_gap_sq`).

### 2. Claims `claim:infinite-solutions` and `claim:back-to-original` swap $(n_i, t_i)$ and omit $-7$ in intermediate proof step (`results.tex:253, 270, 283`)

- **Written source**:
  1. `results.tex:253` defines $(n_i, t_i) \coloneqq (t_0 t^{(h)}_i + 8 n_0 n^{(h)}_i,\, n_0 t^{(h)}_i + t_0 n^{(h)}_i)$ where $(n^{(h)}_i, t^{(h)}_i)$ solves $t^2 - 8 n^2 = 1$. Substituting $(n_0, t_0) = (11, 31)$ (the smallest $n_0 > 1$ solution of $t^2 - 8 n^2 = -7$) and $(n^{(h)}_1, t^{(h)}_1) = (1, 3)$ yields $(n_1, t_1) = (181, 64)$, which fails $64^2 - 8 \cdot 181^2 = -7$ (`Arithmetic.written_pell_recurrence_counterexample`). The swapped coordinates $(t_0 n^{(h)}_i + n_0 t^{(h)}_i,\, t_0 t^{(h)}_i + 8 n_0 n^{(h)}_i)$ yield $(64, 181)$ and satisfy $181^2 - 8 \cdot 64^2 = -7$.
  2. `results.tex:270` writes $n_i^2 - 8 t_i^2 = -7$ instead of $t_i^2 - 8 n_i^2 = -7$.
  3. While `claim:back-to-original` itself assumes $n_i > 3 \cdot 10^6$ (`results.tex:279`), the proof step on `results.tex:283` writes $t_i^2 = 1 + 8 n_i^2$ (missing $-7$: $t_i^2 + 7 = 8 n_i^2$) and does not invoke $n_i > 1$ when claiming $(t_i - 1)/2 > 0$ (needed if stated for arbitrary solutions, since $(n_i, t_i) = (1, 1)$ satisfies $t_i^2 - 8 n_i^2 = -7$ yet $K(1, 1) = 1 \ne (1 - 1)/2 = 0$ and $\gamma(1, 1) = 0 \ne 1$).
- **Repaired formalization**: `Arithmetic.pell_nonhom_step`, `Arithmetic.infinite_pell_solutions`, `Arithmetic.K_and_gamma_of_pell_sol` (`hn : 1 < n`), and `Arithmetic.written_pell_recurrence_counterexample`.

### 3. Written SAT interval-boundary clauses omit reverse implications and boundary units (`sat.tex:112-145`)

- **Written source**: In `sat.tex:112-145`, the displayed CNF clauses encode $m^x_{t,i} \to M^x_{t,i-1}$ (instead of $m^x_{t,i} \to m^x_{t,i-1}$) and omit reverse implications and boundary units $m^x_{t,h_t-1}, M^x_{t,n-h_t}$, which allow (a) non-monotone auxiliary boundary vectors, and (b) empty widths (`m` false everywhere / `M` false everywhere).
- **Counterexamples**: Verified explicitly in `SatEncoding.writtenHorizCNF_nonMonotone_counterexample` and `SatEncoding.writtenHorizCNF_emptyWidth_counterexample`.
- **Repaired formalization**: `SatEncoding.repairedPackingCNF` adds the missing monotonic/boundary link clauses and unit boundary constraints, and proves full bidirectional equisatisfiability in `SatEncoding.repairedPackingCNF_satisfiable_iff` and `SatEncoding.admitsPerfectPacking_iff_exists_rectDP_and_sat`.

### 4. Reduction grid padding equation omits the 3 columns of $S(1)$ (`complexity.tex:232`)

- **Written source**: `complexity.tex:232` omits the $3$ columns of the initial gadget $S(1)$ in the display expression for $T'$ (`n + 3 \cdot (\max(\mathcal{A})/2 - 1)` instead of `n + 3 \cdot (\max(\mathcal{A})/2)`, i.e., `3 * (n/3 + M/2)`). The strict padding bound $T' < T + n$ (`3 * (n/3 + M/2) < T + n`) still holds because $3 \cdot (M / 2) < 2 M < T$.
- **Repaired formalization**: `ComplexityNP.packItGadget_bounds` and `ComplexityBackward.emptyCells_card_eq` use the exact column count `3 * (n / 3 + M / 2)` and verify `3 * (n / 3 + M / 2) < T + n`.

### 5. Typographical inequality reversal $T/2 < \alpha_t < T/4$ (`complexity.tex:352`)

- **Written source**: `complexity.tex:352` prints `$T/2 < \alpha_t < T/4$`, reversing the `<` comparisons for elements of `4-Restricted-3-Partition`.
- **Repaired formalization**: `RestrictedThreePartition.IsWellFormed` (`T < 4 * a ∧ 2 * a < T`) formalizes the intended $T/4 < a < T/2$ bounds used throughout `ComplexityBackward` and `Complexity`.
