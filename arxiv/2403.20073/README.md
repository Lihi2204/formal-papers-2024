# A Binary Version of the Mahler–Popken Complexity Function (`arXiv:2403.20073`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of John M. Campbell, *"A binary version of the Mahler–Popken complexity function"* (`arXiv:2403.20073v2`, *INTEGERS* **24** (2024)). All definitions, propositions, theorems, concrete examples, and tabular evaluations in Sections 1–4 of the compiled source (`BinaryComplexityV152.tex`) are proved without custom axioms or open-conjecture hypotheses; Conjecture 1 is formally disproved at $(r, s, n) = (2, 2, 59)$ in [`Computations.lean`](Papers/arxiv_2403_20073/Computations.lean), alongside three typographical/statement discrepancies documented with Lean proofs in `## Formalization Notes`.

## Formalization Notes

The notes below record statement discrepancies and typographical notes identified while formalizing John M. Campbell, *"A binary version of the Mahler–Popken complexity function"*, `arXiv:2403.20073v2` (`BinaryComplexityV152.tex`, *INTEGERS* **24** (2024)).

### 1. Conjecture 1 (Section 3.1, `BinaryComplexityV152.tex:353-356`)

#### Source statement (`arXiv:2403.20073v2`)

Conjecture 1 (`BinaryComplexityV152.tex`, lines 353–356) states:

> Let $r$ be a positive integer and let $s$ be a nonnegative integer, and let $r$ and $s$ be such that it is not the case that both $r = 1$ and $s = 0$. Then
> $$ \|n\|_2 \le (r+1)s + 2^r - 2 $$
> for $2^{rs} \le n < 2^{r(s+1)}$.

Additionally, `BinaryComplexityV152.tex` (lines 348–351) remarks that $\|n\|_2 \sim \log_2(n)$ (Equation (13)) would follow directly if Conjecture 1 holds.

#### Mathematical discussion and verified disproof

Although the base regimes $r = 1, s \ge 1$ (`brauerAnalogue_of_r_eq_one`) and $s = 0, r \ge 2$ (`brauerAnalogue_of_s_eq_zero`) hold unconditionally, Conjecture 1 fails as stated at $(r, s, n) = (2, 2, 59)$:
- The hypotheses $1 \le r$, $(r, s) \ne (1, 0)$, and $2^{2 \cdot 2} = 16 \le 59 < 64 = 2^{2 \cdot (2 + 1)}$ are all satisfied.
- The conjectured upper bound evaluates to $(2 + 1) \cdot 2 + 2^2 - 2 = 8$.
- Exact evaluation of the dynamic-programming recursion shows $\|59\|_2 = 9 > 8$.

#### Verified declarations in Lean

- **Formal disproof (standard Lean axioms only)**: `Papers.arxiv_2403_20073.not_brauerAnalogueConjecture` (`¬ BrauerAnalogueConjecture`) and `Papers.arxiv_2403_20073.brauer_analogue_counterexample_59` in [`Computations.lean`](Papers/arxiv_2403_20073/Computations.lean), using `Papers.arxiv_2403_20073.binaryComplexity_59`.
- **Verified base regimes and asymptotic replacement**: `Papers.arxiv_2403_20073.brauerAnalogue_of_r_eq_one` and `Papers.arxiv_2403_20073.brauerAnalogue_of_s_eq_zero` in [`Bounds.lean`](Papers/arxiv_2403_20073/Bounds.lean) confirm the joint non-vacuity and truth of the boundary cases. Because `BrauerAnalogueConjecture` is false, we do not state a vacuous implication `BrauerAnalogueConjecture → ...` for Equation (13); instead, `Papers.arxiv_2403_20073.tendsto_div_logb_two_of_asymptotic_brauer_bound` ([`AdditionChainBounds.lean`](Papers/arxiv_2403_20073/AdditionChainBounds.lean)) and `Papers.arxiv_2403_20073.tendsto_binaryComplexity_div_logb_two_of_asymptotic_brauer` ([`Bounds.lean`](Papers/arxiv_2403_20073/Bounds.lean)) formalize the unrefuted eventual base-$2^r$ Brauer asymptotic reduction (which is unconditionally realized on `additionChainLength` in `tendsto_additionChainLength_div_logb_two`).

### 2. Arias de Reyna Lower-Bound Counterexample Locus (`BinaryComplexityV152.tex:280-282`)

#### Source statement (`arXiv:2403.20073v2`)

At lines 280–282 of `BinaryComplexityV152.tex`, the paper notes that $\log_2(n + 1) \le \|n\|$ holds for all $n \ge 1$ (`Nat.logb_two_add_one_le_integerComplexity`), and writes:

> We find that it is not, in general, the case that $\log_2(n+1) \le \|n\|_2$, with counterexamples appearing for integers of the form $n = 2^m - 1$.

#### Mathematical discussion and verified resolution

In fact, for every $m \ge 1$, the integer $n = 2^m - 1$ satisfies $\log_2((2^m - 1) + 1) = m \le \|2^m - 1\|_2$ (since $2^m - 1$ is odd for $m \ge 1$ and cannot be a positive power of $2$, while $2^m - 1 \le 2^{\|2^m - 1\|_2}$ forces $2^m \le 2^{\|2^m - 1\|_2}$). Instead, the exact counterexample locus is the set of positive powers of two $n = 2^m$ ($m \ge 1$), for which $\|2^m\|_2 = m < \log_2(2^m + 1)$.

#### Verified declarations in Lean

In [`Bounds.lean`](Papers/arxiv_2403_20073/Bounds.lean):
- `Papers.arxiv_2403_20073.logb_two_succ_le_binaryComplexity_iff`: for all $n \ge 1$, $\log_2(n + 1) \le \|n\|_2 \iff \neg \exists m \ge 1,\; n = 2^m$.
- `Papers.arxiv_2403_20073.not_logb_two_succ_le_binaryComplexity_two_pow`: $\neg (\log_2(2^m + 1) \le \|2^m\|_2)$ for every $m \ge 1$.
- `Papers.arxiv_2403_20073.logb_two_succ_le_binaryComplexity_two_pow_sub_one`: $\log_2((2^m - 1) + 1) \le \|2^m - 1\|_2$ for every $m \ge 1$.

### 3. Omitted Subscript in Example 6 at `n = 47` (`BinaryComplexityV152.tex:252-257`)

#### Source statement (`arXiv:2403.20073v2`)

Line 253 of `BinaryComplexityV152.tex` states:

> We may verify that $\|47\| = 8$, by verifying that $(2 \times 2 + 1) \times (2 + 1) \times (2 + 1) + 2 = 47$ and $(2 + 2 + 1) \times (2 + 1) \times (2 + 1) + 2 = 47$ provide minimal combinations of ones and twos to express $47$...

#### Mathematical discussion and verified resolution

The printed left-hand side $\|47\| = 8$ omits the subscript $2$ for binary complexity $\|47\|_2 = 8$. By the Mahler–Popken lower bound $n^3 \le 3^{\|n\|}$, $47^3 = 103823 > 59049 = 3^{10}$ implies $11 \le \|47\|$, so $\|47\| \ne 8$.

#### Verified declarations in Lean

In [`Computations.lean`](Papers/arxiv_2403_20073/Computations.lean):
- `Papers.arxiv_2403_20073.binaryComplexity_47`: $\|47\|_2 = 8$ (with explicit 8-leaf witnesses `tree47_1`, `tree47_2`).
- `Papers.arxiv_2403_20073.eleven_le_integerComplexity_47` and `Papers.arxiv_2403_20073.integerComplexity_47_ne_eight`: $11 \le \|47\|$ and $\|47\| \ne 8$.

### 4. Base-Case Index Typo in Section 3.1 (`BinaryComplexityV152.tex:365-366`)

#### Source statement (`arXiv:2403.20073v2`)

Lines 365–366 of `BinaryComplexityV152.tex` state:

> For the $r = 0$ base case, the desired inequality $\|n\|_2 \le 2s$ holding for $2^s \le n < 2^{s+1}$ follows from Theorem 2.

#### Mathematical discussion and verified resolution

Here "$r = 0$" is a typographical index shift for $r = 1$ ($s \ge 1$). At $r = 0$, the interval $2^{0 \cdot s} \le n < 2^{0 \cdot (s+1)}$ collapses to $1 \le n < 1$ (empty) and the formula $(0 + 1)s + 2^0 - 2 = s - 1$ disagrees with $2s$ for $s \ge 1$. At $r = 1$ ($s \ge 1$), Conjecture 1 reduces to $\|n\|_2 \le 2s$ on $2^s \le n < 2^{s+1}$, which holds unconditionally by Theorem 2 (`binaryComplexity_le_natLog_add_popcount_sub_one`) since $\lfloor \log_2 n \rfloor = s$ and $\nu_2(n) \le s + 1$.

#### Verified declarations in Lean

In [`Bounds.lean`](Papers/arxiv_2403_20073/Bounds.lean):
- `Papers.arxiv_2403_20073.brauerAnalogue_of_r_eq_one`: $\|n\|_2 \le 2s$ for $s \ge 1$ and $2^s \le n < 2^{s+1}$.
- `Papers.arxiv_2403_20073.brauerAnalogue_r_zero_vacuous` and `Papers.arxiv_2403_20073.not_brauerAnalogue_r_zero_formula`: confirm emptiness of the $r = 0$ interval and the formula mismatch at $r = 0$.

## Source & Attribution

- **Title**: *A binary version of the Mahler-Popken complexity function*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2024 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.20073 (`arXiv:2403.20073v2`, revised 2024-09-18); arXiv math.NT (*INTEGERS* **24** (2024))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (with the formal disproof and statement clarifications recorded in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

- **Verification**: `0` errors, `0` warnings, `0` `sorry`s; every declaration depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture assumptions.
- **Reused general foundations**: Built on `Mathlib` (`Nat.log`, `Real.logb`, `Nat.floor`, `ENat`, `Filter.Tendsto`), `PaperLib.Data.Nat.Popcount` (`Nat.popcount` for $\nu_2$), and `PaperLib.NumberTheory.IntegerComplexity.{Basic,Bounds}` (`Nat.AddMulExpr`, `Nat.integerComplexity`, Selfridge–Mahler–Popken bounds, Arias de Reyna lower bound, Altman–Zelinsky integer defect `Nat.integerDefect`).
- **Standing positive-integer convention**: The source uses $\mathbb{N} = \{1, 2, \dots\}$; every general theorem in Lean explicitly guards positive integers with `1 ≤ n` and `1 ≤ m`, while cleanly characterizing the totalized boundary values (`0` in `ℕ`, `⊤` in `ℕ∞`) at `n = 0` or `m = 0`.
- **Conjecture 1 and Section 3.1**: Conjecture 1 is formally disproved under standard Lean axioms (`Papers.arxiv_2403_20073.not_brauerAnalogueConjecture`, `(r, s, n) = (2, 2, 59)` with `‖59‖₂ = 9 > 8`), while its two boundary regimes `r = 1, s ≥ 1` and `s = 0, r ≥ 2` are proved unconditionally. Because Conjecture 1 is false, the conditional asymptotic deduction (Equation (13)) is formalized via the unrefuted eventual base-$2^r$ Brauer reduction `tendsto_div_logb_two_of_asymptotic_brauer_bound` / `tendsto_binaryComplexity_div_logb_two_of_asymptotic_brauer` (non-vacuously instantiated on `additionChainLength` via Brauer's 1939 theorem).
- **Empirical / OEIS remarks**: Prose remarks referencing external OEIS database matches (`A003313`, `A117497`, `A117498`), the experimental range check `‖n‖₂ - ℓ(n) ∈ {0,1,2,3}` up to `10000`, and Section 4 open research questions are not external-database claims; the exact finite tables `n = 2..23` and `n = 5..47`, the disagreement sequence `23, 43, 46, 59, 77, 83`, Figure 1 separation (`n = 6`, `n = 128`, and `‖n‖₂ < ‖n‖` for all `n ≥ 2`), `binaryDefect`, and the small base cases `n = 1..4` of the Scholz–Brauer inequality are all proved mechanically.

## Section-to-Module Mapping

| Compiled Source (`BinaryComplexityV152.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Mahler–Popken complexity, Ex. 1 (`n = 6`), Eqs. (1), (2) (lines 94–110) | `PaperLib.NumberTheory.IntegerComplexity.{Basic,Bounds}`, [`Defs.lean`](Papers/arxiv_2403_20073/Defs.lean) | `Nat.AddMulExpr`, `Nat.integerComplexity`, `Nat.integerComplexity_add_le`, `Nat.integerComplexity_mul_le`, `example_six_tree`, `example_six_complexity`, `integerComplexity_bounds` |
| Sec. 1, Def. 1 & Ex. 2 (`m = 1`) (lines 117–126) | [`Defs.lean`](Papers/arxiv_2403_20073/Defs.lean) | `IsMAry`, `mAryComplexity`, `mAryComplexityENat`, `mAryComplexity_one`, `mAryComplexity_one_eq`, `binaryComplexity` |
| Sec. 2, Addition chains, Defs. 2–3, Eq. (11) (lines 138–160, 304–309) | [`AdditionChains.lean`](Papers/arxiv_2403_20073/AdditionChains.lean) | `IsAdditionChain`, `IsStrictAdditionChain`, `additionChainLength`, `additionChainLengthENat`, `binaryMethodChain`, `logb_two_le_additionChainLength`, `additionChainLength_le_floor_logb_add_popcount_sub_one` |
| Sec. 2–3, Scholz–Knuth bounds & Brauer 1939 theorem (lines 167–200, 341–346) | [`AdditionChainBounds.lean`](Papers/arxiv_2403_20073/AdditionChainBounds.lean) | `natLog_two_add_one_le_additionChainLength_of_two_le_popcount`, `natLog_two_add_two_le_additionChainLength_of_three_le_popcount`, `additionChainLength_le_brauer`, `tendsto_div_logb_two_of_asymptotic_brauer_bound`, `tendsto_additionChainLength_div_logb_two` |
| Sec. 2, Exs. 3–4 (`n = 20`, Eqs. (3)–(4)), Table `n = 2..23`, Ex. 5 (`n = 23`, Eqs. (5)–(6)), Eq. (7) (lines 144–199) | [`Computations.lean`](Papers/arxiv_2403_20073/Computations.lean) | `binaryComplexityDP_eq`, `chain20`, `tree20`, `binaryComplexity_20_eq_additionChainLength_20`, `binaryComplexity_range_2_23`, `additionChainLength_range_2_23`, `first_disagreement_23`, `tree23_1`–`tree23_4`, `binaryComplexity_ne_additionChainLength_seq` |
| Sec. 2, Prop. 1 (Eq. (9)), Eq. (10) (lines 204–234) | [`Defs.lean`](Papers/arxiv_2403_20073/Defs.lean) | `binaryComplexity_add_le`, `binaryComplexity_mul_le`, `mAryComplexity_eq_sInf_proper`, `mAryComplexity_eq_sInf`, `mAryComplexity_recursion_eventually`, `mAryComplexity_recursion_proper_eventually`, `binaryComplexity_eq_sInf_proper`, `mAryComplexity_recursion_sharp` |
| Sec. 2, Table `n = 5..47` & Ex. 6 (`n = 47`) (lines 238–257) | [`Computations.lean`](Papers/arxiv_2403_20073/Computations.lean) | `binaryComplexity_range_5_47`, `tree47_1`, `tree47_2`, `binaryComplexity_47`, `eleven_le_integerComplexity_47`, `integerComplexity_47_ne_eight` |
| Sec. 2.1, Fig. 1 & Arias de Reyna comparison (lines 266–282) | [`Bounds.lean`](Papers/arxiv_2403_20073/Bounds.lean), [`Computations.lean`](Papers/arxiv_2403_20073/Computations.lean) | `binaryComplexity_lt_integerComplexity`, `not_three_mul_logb_three_le_binaryComplexity_two`, `logb_two_succ_le_binaryComplexity_iff`, `not_logb_two_succ_le_binaryComplexity_two_pow`, `logb_two_succ_le_binaryComplexity_two_pow_sub_one`, `figure1_separation_6`, `figure1_separation_128` |
| Sec. 2.1, Thm. 1 & Thm. 2 (lines 284–337) | [`Bounds.lean`](Papers/arxiv_2403_20073/Bounds.lean) | `le_two_pow_binaryComplexity`, `logb_two_le_binaryComplexity`, `natLog_two_le_binaryComplexity`, `binaryComplexity_two_pow`, `binaryComplexity_le_natLog_add_popcount_sub_one`, `binaryComplexity_le_floor_logb_add_popcount_sub_one`, `binaryComplexity_le_logb_add_popcount_sub_one` |
| Sec. 3.1, Conj. 1, Eq. (13), counterexample `n = 59`, asymptotic reduction (lines 343–437) | [`Bounds.lean`](Papers/arxiv_2403_20073/Bounds.lean), [`Computations.lean`](Papers/arxiv_2403_20073/Computations.lean) | `BrauerAnalogueConjecture`, `brauer_analogue_counterexample_59`, `not_brauerAnalogueConjecture`, `brauerAnalogue_of_r_eq_one`, `brauerAnalogue_of_s_eq_zero`, `not_brauerAnalogue_at_r_one_s_zero`, `tendsto_binaryComplexity_div_logb_two_of_asymptotic_brauer` |
| Sec. 4, Binary defect & Scholz–Brauer cases (lines 470–477) | [`Bounds.lean`](Papers/arxiv_2403_20073/Bounds.lean), [`AdditionChainBounds.lean`](Papers/arxiv_2403_20073/AdditionChainBounds.lean) | `binaryDefect`, `binaryDefect_nonneg`, `binaryDefect_mul_le`, `binaryDefect_two_pow`, `binaryDefect_eq_zero_iff`, `scholzBrauerInequality`, `scholzBrauer_one`–`scholzBrauer_four` |
