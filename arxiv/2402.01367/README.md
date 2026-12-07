# Periodicity and Pure Periodicity in Alternate Base Systems (`arxiv-2402.01367`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

*Periodicity and pure periodicity in alternate base systems* by Zuzana Masáková and Edita Pelantová (`arXiv:2402.01367`, `DOI: 10.1007/s40993-024-00542-5`, `main.tex`).

Two boundary omissions in a preliminary definition/theorem and a concluding remark of `arXiv:2402.01367` are documented below, each verified with compiling Lean 4 counterexamples on genuine carriers satisfying all standing assumptions and paired with the sharp amended statement. None of the paper's main alternate-base results (`Theorem A`, `Theorem B`, `Theorem C`, `Theorem 1`, `Proposition 14`, or the upper bound $\gamma(\mathcal{B}^{(2)}) \le \tfrac{1}{2}$ in `Remark 16`) require any additional hypothesis.

---

### Note 1: Omitted Divergent-Product Condition in Cantor Real Base Admissibility (Theorem 3)

1. **Exact source location**: `main.tex` (`arXiv:2402.01367`), Section 2 (*Preliminaries*), lines 197–215 (Theorem 3, citing Charlier and Cisternino `[CC21]`).
   - Lines 197–198 define a Cantor real base solely by the condition $\beta_k > 1$ for all $k \ge 1$, omitting the condition $\prod_{k=1}^{+\infty} \beta_k = +\infty$ included in `[CC21]`.
   - Lines 210–215 state that for any Cantor real base $\mathcal{B} = (\beta_k)_{k \ge 1}$, an integer sequence $(x_k)_{k \ge 1}$ is the greedy $\mathcal{B}$-expansion $d_{\mathcal{B}}(x)$ of some $x \in [0, 1)$ if and only if $0^\omega \preceq x_i x_{i+1}\cdots \prec d_{\mathcal{B}^{(i)}}^*(1)$ for every $i \ge 1$, where $d_{\mathcal{B}}^*(1)$ is defined on line 206 as the lexicographically greatest $\mathcal{B}$-representation of $1$ with infinitely many non-zero digits.

2. **Mathematical counterexample**:
   Define $\beta_k = 1 + 2^{-(k+2)}$ for $k \ge 0$ (`β k = 1 + (1 / 2 : ℝ) ^ (k + 2)`). Then $\beta_k > 1$ for every $k$, satisfying the definition on lines 197–198, while the infinite product converges:
   $$\prod_{k=0}^{\infty} \left(1 + 2^{-(k+2)}\right) \le \exp\!\left(\sum_{k=0}^{\infty} 2^{-(k+2)}\right) = e^{1/2} < 2.$$
   Consequently:
   - At $x = \tfrac{1}{2} \in [0, 1)$, induction shows $\beta_k r_k \le \tfrac{1}{2} \prod_{j=0}^{k} \beta_j < \tfrac{1}{2} e^{1/2} < 1$ for all $k$, so every greedy digit vanishes: $d_{\mathcal{B}}(1/2) = 0^\omega = d_{\mathcal{B}}(0)$. Thus $d_{\mathcal{B}}(1/2)$ does not represent $1/2$ ($\sum_{k=0}^\infty 0 / \prod_{i=0}^k \beta_i = 0 \ne 1/2$), and $x \mapsto d_{\mathcal{B}}(x)$ is not injective on $[0, 1)$.
   - For $x = 1$, every non-negative integer sequence $(d_k)$ with infinitely many non-zero digits has infinitely many terms $\ge \prod_{i=0}^k \beta_i^{-1} > e^{-1/2} > 0$, so $\sum_{k=0}^\infty d_k / \prod_{i=0}^k \beta_i = +\infty$; hence $1$ admits no $\mathcal{B}$-representation with infinitely many non-zero digits.
   - Using the standard algorithmic quasi-greedy sequence `Numeration.quasiGreedyOne β` ($10^\omega$ on this base), at $x = 4/5 \in [0, 1)$ we have $\beta_0 \cdot (4/5) = (5/4)(4/5) = 1$, giving $d_{\mathcal{B}}(4/5) = 10^\omega = d_{\mathcal{B}}^*(1)$, which violates $d_{\mathcal{B}}(x) \prec_{\mathrm{lex}} d_{\mathcal{B}}^*(1)$ at $i = 0$.

3. **Compiling Lean 4 counterexamples** (`Papers/arxiv-2402.01367/CantorBase.lean`):
   - `Papers.arxiv_2402_01367.counterexample_thm_admis_without_divergent_prod`: proves on `β k = 1 + (1 / 2 : ℝ) ^ (k + 2)` that `Numeration.IsCantorBase β` holds, `¬ Numeration.HasDivergentProd β`, `Numeration.greedyDigit β (1 / 2) = 0`, `¬ Numeration.IsCantorRep β (1 / 2) (Numeration.greedyDigit β (1 / 2))`, and `¬ ∃ d : ℕ → ℕ, (Set.Infinite {k : ℕ | d k ≠ 0}) ∧ Numeration.IsCantorRep β 1 d`.
   - `Papers.arxiv_2402_01367.not_lt_quasiGreedyOne_counterexample`: proves on the same `β` that `Numeration.IsCantorBase β` and `(4 / 5 : ℝ) ∈ Set.Ico 0 1`, yet `Numeration.greedyDigit β (4 / 5) = Numeration.quasiGreedyOne β` and `¬ (toLex (Numeration.greedyDigit β (4 / 5)) < toLex (Numeration.quasiGreedyOne β))`.

4. **Sharp amended statement** (`PaperLib/Dynamics/IntervalMap/CantorAdmissibility.lean`):
   - `Numeration.exists_mem_Ico_greedyDigit_eq_iff` and `Numeration.exists_mem_Ico_greedyDigit_intCast_eq_iff`: prove the characterization under `(hβ : Numeration.IsCantorBase β)` and `(hdiv : Numeration.HasDivergentProd β)`.
   - Every $p$-periodic alternate base `B` automatically satisfies `Numeration.HasDivergentProd (altSeq B)` (`Papers.arxiv_2402_01367.IsAlternateBase.hasDivergentProd_altSeq` in `Papers/arxiv-2402.01367/AlternateBase.lean`), so no alternate-base theorem in Sections 1–6 acquires an extra hypothesis.

---

### Note 2: Boundary Case $k = 0$ ($m = 1$) in the Odd-Case Formula of Remark 16

1. **Exact source location**: `main.tex` (`arXiv:2402.01367`), Section 6 (*A class of alternate bases*), lines 950–954 (Remark 16).
   - For $\delta > 1$ the positive root of $x^2 - (m + 1) x - 1$ ($m \ge 1$), $\mathcal{B} = (\beta_1, \beta_2) = \bigl(\frac{\delta}{\delta - 1}, \delta - 1\bigr)$, and shifted base $\mathcal{B}^{(2)} = (\beta_2, \beta_1) = \bigl(\delta - 1, \frac{\delta}{\delta - 1}\bigr)$, lines 950–954 state:
     > *"If $m$ is odd, i.e. $m = 2k + 1$, for $k \ge 0$, then $d_{\mathcal{B}^{(2)}}(\tfrac{1}{2}) = k\bigl(0(k+1)\bigr)^\omega$. In both cases, $\tfrac{1}{2}$ does not have a purely periodic $\mathcal{B}^{(2)}$-expansion. Thus $\gamma(\mathcal{B}^{(2)}) \le \tfrac{1}{2}$."*

2. **Mathematical counterexample at $k = 0$ ($m = 1$)**:
   Set $k = 0$, so $m = 2k + 1 = 1$. Then $\delta = 1 + \sqrt{2}$, $\beta_2 = \delta - 1 = \sqrt{2}$, and $\beta_1 = \frac{\delta}{\delta - 1} = 1 + \frac{\sqrt{2}}{2}$, with $\mathcal{B}^{(2)} = (\beta_2, \beta_1)$.
   - By Eq. (22) (`Papers.arxiv_2402_01367.greedyDigit_altShift_quadAltBase_one` and `Papers.arxiv_2402_01367.quasiGreedyOne_altShift_quadAltBase`), $d_{\mathcal{B}^{(2)}}(1) = 1010^\omega$ and $d_{\mathcal{B}^{(2)}}^*(1) = 10(01)^\omega$.
   - Evaluating $k(0(k+1))^\omega$ at $k = 0$ gives $0(01)^\omega = 0, 0, 1, 0, 1, 0, 1, \dots$, whose shift by $2$ positions is $(10)^\omega = 1, 0, 1, 0, \dots \succ_{\mathrm{lex}} 1, 0, 0, 1, 0, 1, \dots = d_{\mathcal{B}^{(2)}}^*(1)$, so $0(01)^\omega$ is not $\mathcal{B}^{(2)}$-admissible.
   - Computing the greedy $\mathcal{B}^{(2)}$-expansion of $1/2$ at $m = 1$:
     - $r_0 = \tfrac{1}{2}$; $\beta_2 r_0 = \tfrac{\sqrt{2}}{2} \in (0, 1) \implies a_1 = 0,\; r_1 = \tfrac{\sqrt{2}}{2}$;
     - $\beta_1 r_1 = \bigl(1 + \tfrac{\sqrt{2}}{2}\bigr) \tfrac{\sqrt{2}}{2} = \tfrac{\sqrt{2} + 1}{2} \in (1, 2) \implies a_2 = 1,\; r_2 = \tfrac{\sqrt{2} - 1}{2}$;
     - $\beta_2 r_2 = \sqrt{2} \cdot \tfrac{\sqrt{2} - 1}{2} = \tfrac{2 - \sqrt{2}}{2} \in (0, 1) \implies a_3 = 0,\; r_3 = \tfrac{2 - \sqrt{2}}{2}$;
     - $\beta_1 r_3 = \tfrac{2 + \sqrt{2}}{2} \cdot \tfrac{2 - \sqrt{2}}{2} = \tfrac{1}{2} = r_0 \in (0, 1) \implies a_4 = 0,\; r_4 = r_0$.
   - Hence $d_{\mathcal{B}^{(2)}}(1/2) = (0100)^\omega$, which is purely periodic of period $4$. Nevertheless, at $m = 1$ no rational $q \in (1/2, 1)$ has a purely periodic $\mathcal{B}^{(2)}$-expansion (by applying Galois conjugation $\delta \mapsto -\delta^{-1}$ to the periodic value equation), so the concluding inequality $\gamma(\mathcal{B}^{(2)}) \le \tfrac{1}{2}$ holds unconditionally for every $m \ge 1$.

3. **Compiling Lean 4 counterexamples** (`Papers/arxiv-2402.01367/ShiftedQuadratic.lean`):
   - `Papers.arxiv_2402_01367.greedyDigit_altShift_quadAltBase_one_one_half`: proves that at $m = 1$, `Numeration.greedyDigit (altSeq (altShift (quadAltBase 1) 1)) (1 / 2)` equals `(0 1 0 0)^ω`.
   - `Papers.arxiv_2402_01367.counterexample_rem_comments_odd_zero`: proves that at $k = 0$ ($m = 1$), `Numeration.IsPurelyPeriodicSeq (Numeration.greedyDigit (altSeq (altShift (quadAltBase 1) 1)) (1 / 2))` holds and the digit sequence differs from `0 (0 1)^ω`.

4. **Sharp amended statements** (`Papers/arxiv-2402.01367/ShiftedQuadratic.lean`):
   - `Papers.arxiv_2402_01367.greedyDigit_altShift_quadAltBase_odd_one_half` and `Papers.arxiv_2402_01367.not_isPurelyPeriodicSeq_altShift_quadAltBase_odd_one_half`: prove $d_{\mathcal{B}^{(2)}}(1/2) = k(0(k+1))^\omega$ and non-pure-periodicity of $1/2$ for all $k \ge 1$ ($m = 2k + 1 \ge 3$).
   - `Papers.arxiv_2402_01367.greedyDigit_altShift_quadAltBase_even_one_half` and `Papers.arxiv_2402_01367.not_isPurelyPeriodicSeq_altShift_quadAltBase_even_one_half`: prove $d_{\mathcal{B}^{(2)}}(1/2) = k(000k0(k+1))^\omega$ and non-pure-periodicity of $1/2$ for all $k \ge 1$ ($m = 2k \ge 2$).
   - `Papers.arxiv_2402_01367.purePeriodicitySup_altShift_quadAltBase_le_one_half`: proves $\gamma(\mathcal{B}^{(2)}) \le \tfrac{1}{2}$ unconditionally for all $m \ge 1$.

## Source & Attribution

- **Title**: *Periodicity and pure periodicity in alternate base systems*
- **Author(s)**: Zuzana Masáková, Edita Pelantová
- **Copyright**: Copyright © 2024 Zuzana Masáková, Edita Pelantová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01367v1 (`arXiv:2402.01367v1`); DOI: https://doi.org/10.1007/s40993-024-00542-5; *Research in Number Theory* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2402.01367` (`main.tex`, exported via `Papers/arxiv-2402.01367.lean`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported `megatheorem` axioms and zero assumed open-conjecture hypotheses.

All cited prerequisites invoked in the paper — Charlier–Cisternino Cantor-real-base admissibility (`[CC21]`), Charlier–Cisternino–Kreczman eventual periodicity (`[CCK23]`), Masáková–Pelantová–Studeničová shift-invariance and algebraic consequences of Property `(F)` (`[MPS23-LNCS]`), Schmidt's pure periodicity theorem for the quadratic Pisot unit family (`[S80]`), Frougny–Solomyak finiteness (`[FS92]`), Akiyama's `p = 1` Pisot-unit necessity and sufficiency (`[A98]`), and prime existence in short multiplicative intervals (`[HW75]`) — are proved under standard Lean axioms on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.IsPisot`, `Real.IsSalem`, `Real.IsAlgebraicUnit`, `Real.IsPisotUnit`, `Real.IsSalemUnit`, `Numeration.IsCantorBase`, `Numeration.HasDivergentProd`, `Numeration.greedyDigit`, `Numeration.quasiGreedyOne`, `IntermediateField`, `Algebra.adjoin`, `Polynomial`, `Matrix`).

## Indexing Convention (0-Indexed Lean vs 1-Indexed Paper)

The paper indexes tuples and sequences starting at $1$: $\boldsymbol{\mathcal{B}} = (\beta_1, \dots, \beta_p)$, cyclic shifts $\boldsymbol{\mathcal{B}}^{(i)}$ ($i \ge 1$, with $\boldsymbol{\mathcal{B}}^{(1)} = \boldsymbol{\mathcal{B}}$ and $\boldsymbol{\mathcal{B}}^{(2)} = (\beta_2, \dots, \beta_p, \beta_1)$), and digit sequences $a_1 a_2 a_3 \cdots$. In Lean 4, tuples have type `Fin p → ℝ` (`0, …, p - 1`), sequences have type `ℕ → ℕ` (`0, 1, 2, …`), and `Papers.arxiv_2402_01367.altShift B i` shifts by `i` steps (`altShift B 0 = B`, while `altShift B 1` corresponds to $\boldsymbol{\mathcal{B}}^{(2)}$).

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2402.01367/AlgebraicUnits.lean` | Complex embeddings of `ℚ⟮δ⟯`, denominator clearing, bounded-conjugate `ℤ[δ]` lattice finiteness, unit-exponent periodicity modulo `m * ℤ[δ]`, and Proposition 8 |
| `Papers/arxiv-2402.01367/CantorBase.lean` | Divergent-product necessity counterexamples for Theorem 3 on top of `PaperLib.Dynamics.IntervalMap.CantorAdmissibility` |
| `Papers/arxiv-2402.01367/AlternateBase.lean` | `p`-periodic alternate bases, cyclic shifts, grouped block digits, `Fin(B)`, Property `(F)`, `Per(B)`, pure periodicity `(PP)` and `γ(B)` (Definition 4), `fin(B)`, and `ℕ_B` |
| `Papers/arxiv-2402.01367/PolynomialMatrix.lean` | Preperiod/period polynomials, eventually periodic value formulas (Eqs. (6)–(7)), and Lemma 5 |
| `Papers/arxiv-2402.01367/PeriodicNecessity.lean` | Section 3 polynomial matrix construction, Lemma 6, and Lemma 7 |
| `Papers/arxiv-2402.01367/PisotPeriodicity.lean` | Lemma 9, Theorem A, Theorem 1, Lemma 10, and Theorem B |
| `Papers/arxiv-2402.01367/FinitenessProperty.lean` | Shift-invariance of `(F)`, closure of `twoWayFinSet B`, `B j ∈ ℚ⟮altProd B⟯` from `(F)`, and Remark 13 |
| `Papers/arxiv-2402.01367/FinitenessSufficiency.lean` | Lemma 11, Lemma 12, and Theorem C |
| `Papers/arxiv-2402.01367/QuadraticPisot.lean` | Quadratic Pisot units `δ_m` (`X^2 - (m + 1) X - 1`), Galois conjugation, natural-extension domain `Ω_m`, and final-digit vanishing (Eq. (23)) |
| `Papers/arxiv-2402.01367/QuadraticRewriting.lean` | Alternate base pair `quadAltBase m = ![δ_m / (δ_m - 1), δ_m - 1]`, algebraic identities (25)–(27), `m = 2` radical formulas, and Step (i)+(ii) block rewriting |
| `Papers/arxiv-2402.01367/QuadraticRenyi.lean` | Greedy and quasi-greedy expansions of `1` (Eq. (22)), Schmidt `p = 1` pure periodicity, and Frougny–Solomyak `(F)` for `![δ_m]` |
| `Papers/arxiv-2402.01367/QuadraticClass.lean` | Proposition 14, Property `(F)` for `quadAltBase m`, and Example 15 (`r = 3 / 4`, `m = 2`) |
| `Papers/arxiv-2402.01367/ShiftedQuadratic.lean` | Remark 16, `m = 1` boundary counterexample, and `purePeriodicitySup (altShift (quadAltBase m) 1) ≤ 1 / 2` |
| `Papers/arxiv-2402.01367/Corollaries.lean` | Theorem 2 (`[A98]`), shifted quadratic corollaries, and joint intended-domain witnesses |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Theorem 1 (`[CCK23]`) | `Papers.arxiv_2402_01367.isPisot_or_isSalem_and_mem_adjoin_of_rat_subset_iInter_altPerSet`, `Papers.arxiv_2402_01367.altPerSet_eq_adjoin_inter_Ico_of_isPisot` |
| Theorem A | `Papers.arxiv_2402_01367.isPisot_or_isSalem_and_mem_adjoin_of_rat_subset_altPerSet` |
| Theorem 2 (`[A98]`, Section 1) | `Papers.arxiv_2402_01367.isPisotUnit_of_hasPurePeriodicity_singleton`, `Papers.arxiv_2402_01367.hasPurePeriodicity_singleton_of_isPisotUnit` |
| Theorem B | `Papers.arxiv_2402_01367.isPisotUnit_or_isSalemUnit_and_mem_adjoin_of_hasPurePeriodicity` |
| Theorem C | `Papers.arxiv_2402_01367.hasPurePeriodicity_of_hasFinitenessProperty`, `Papers.arxiv_2402_01367.hasPurePeriodicity_altShift_of_hasFinitenessProperty` |
| Theorem 3 (`[CC21]`) | `Numeration.exists_mem_Ico_greedyDigit_eq_iff`, `Numeration.exists_mem_Ico_greedyDigit_intCast_eq_iff`, plus counterexamples `Papers.arxiv_2402_01367.counterexample_thm_admis_without_divergent_prod`, `Papers.arxiv_2402_01367.not_lt_quasiGreedyOne_counterexample` |
| Definition 4 & $\gamma(\boldsymbol{\mathcal{B}})$ | `Papers.arxiv_2402_01367.HasPurePeriodicity`, `Papers.arxiv_2402_01367.purePeriodicitySup` |
| Lemma 5 | `Papers.arxiv_2402_01367.isAlgebraic_altProd_of_poly_matrix`, `Papers.arxiv_2402_01367.mem_adjoin_altProd_of_poly_matrix_rank`, `Papers.arxiv_2402_01367.isAlgebraic_and_mem_adjoin_of_poly_matrix` |
| Lemma 6 | `Papers.arxiv_2402_01367.isAlgebraic_and_mem_adjoin_of_rat_eventuallyPeriodic` |
| Lemma 7 | `Papers.arxiv_2402_01367.isIntegral_altProd_of_rat_eventuallyPeriodic` |
| Proposition 8 | `Papers.arxiv_2402_01367.exists_nat_forall_gt_exists_prime_mem_Ioo` |
| Lemma 9 | `Papers.arxiv_2402_01367.isPisot_or_isSalem_of_rat_eventuallyPeriodic` |
| Lemma 10 | `Papers.arxiv_2402_01367.isAlgebraicUnit_and_not_forall_pos_of_rat_purelyPeriodic` |
| Lemma 11 | `Papers.arxiv_2402_01367.exists_len_exists_ne_canonical_norm_ge` |
| Lemma 12 | `Papers.arxiv_2402_01367.exists_pos_forall_altNatSet_sdiff_exists_norm_ge` |
| Remark 13 | `Papers.arxiv_2402_01367.exists_zero_pad_admissible_of_hasFinitenessProperty`, `Papers.arxiv_2402_01367.exists_periodic_zero_prefix_admissible_of_hasFinitenessProperty` |
| Proposition 14 | `Papers.arxiv_2402_01367.isPurelyPeriodicSeq_quadAltBase_of_rat`, `Papers.arxiv_2402_01367.hasPurePeriodicity_quadAltBase`, `Papers.arxiv_2402_01367.purePeriodicitySup_quadAltBase`, `Papers.arxiv_2402_01367.hasFinitenessProperty_quadAltBase` |
| Example 15 (`r = 3 / 4`, $m = 2$) | `Papers.arxiv_2402_01367.greedyDigit_singleton_quadPisotDelta_two_three_quarters`, `Papers.arxiv_2402_01367.greedyDigit_quadAltBase_two_three_quarters` |
| Remark 16 | `Papers.arxiv_2402_01367.hasPurePeriodicity_altShift_quadAltBase`, `Papers.arxiv_2402_01367.greedyDigit_altShift_quadAltBase_even_one_half`, `Papers.arxiv_2402_01367.not_isPurelyPeriodicSeq_altShift_quadAltBase_even_one_half`, `Papers.arxiv_2402_01367.greedyDigit_altShift_quadAltBase_odd_one_half`, `Papers.arxiv_2402_01367.not_isPurelyPeriodicSeq_altShift_quadAltBase_odd_one_half`, `Papers.arxiv_2402_01367.purePeriodicitySup_altShift_quadAltBase_le_one_half`, `Papers.arxiv_2402_01367.purePeriodicitySup_altShift_quadAltBase_ne`, plus counterexamples `Papers.arxiv_2402_01367.greedyDigit_altShift_quadAltBase_one_one_half`, `Papers.arxiv_2402_01367.counterexample_rem_comments_odd_zero` |
| Joint Intended-Domain Witnesses | `Papers.arxiv_2402_01367.quadAltBase_joint_main_theorems_witness`, `Papers.arxiv_2402_01367.quadAltBase_two_joint_witness` |
