# Democratic sequences (`arXiv:2401.03866`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anne Bertrand Mathis, *"Democratic sequences"*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Anne Bertrand Mathis, *Democratic sequences*, `arXiv:2401.03866` (`main.tex`, compiled text strictly before `\end{document}`).

Each item below records a mathematical discrepancy in the source preprint relative to its own standing hypotheses, together with the amended Lean statement and compiling counterexample.

### 1. Infinite alphabet ordering (`main.tex` lines 61–64, 250–251)

- **Source text**: The Method section (`main.tex` lines 61–64) and Section 1 (`main.tex` lines 250–251) index the alphabet $A = \{a_1, a_2, \dots\}$ so that $h < k \Rightarrow \lambda(a_h) \le \lambda(a_k)$, whereas the proof of Proposition 2 (`main.tex` line 275) assumes the reversed inequality $\lambda(a_1) \ge \lambda(a_2) \ge \dots$.
- **Note**: For an infinite alphabet with $\lambda(a) > 0$ and $\sum_{a \in A} \lambda(a) = 1$, no bijection $e : \mathbb{N} \simeq A$ can make $n \mapsto \lambda(e(n))$ nondecreasing, because $\{a \in A \mid \lambda(a) \ge \lambda(e(0))\}$ is finite.
- **Lean witness & repair**:
  - Disproof: `IsWeightFamily.not_monotone_enum` in `Papers/arxiv_2401_03866/Basic.lean` and the concrete witness `erratum_alphabet_ordering_infinite_witness` in `Papers/arxiv_2401_03866/Numeration.lean` (using $\lambda(i) = 2^{-(i+1)}$ on $\mathbb{N}$).
  - Repair: `IsWeightFamily.exists_antitone_enum` in `Papers/arxiv_2401_03866/Basic.lean` constructs a bijection $e : \mathbb{N} \simeq A$ with $\lambda \circ e$ antitone.

### 2. Lemma 1 and Remark when a Joker appears (`main.tex` lines 110–140, 156–157)

- **Source text**: Lemma 1 (`main.tex` lines 120–133) states $\sum_{a \in A} D_M(a) - \sum_{a \in A} E_M(a) = 0$ for any integer $M$, and the Remark (`main.tex` lines 156–157) suggests the assertions hold after a certain rank despite arbitrary initial terms.
- **Note**: When $r \ge 1$ Joker terms $J \notin A$ occur in the initial prefix (`main.tex` lines 110–114), the exact identity for every $M \ge k$ is
  $$\sum_{a \in A} D_M(a) - \sum_{a \in A} E_M(a) = \frac{r}{M} > 0,$$
  so equality with $0$ never holds at any finite rank $M$.
- **Lean witness & repair**:
  - Disproof: `erratum_lemma1_joker_positive` in `Papers/arxiv_2401_03866/Numeration.lean` shows that along `numerationCarrySeq 2` (which starts with one Joker and satisfies `IsStrictDemocraticRule` for `numerationWeight 2`), the difference equals $1/M > 0$ for every $M \ge 1$.
  - Repair: `tsum_deficit_sub_tsum_excess` gives the exact identity $\sum D_M - \sum E_M = r/M$, and `lemma1_a`, `lemma1_b`, `lemma1_c` in `Papers/arxiv_2401_03866/Basic.lean` recover the equality with $0$ when all terms belong to the alphabet.

### 3. Lemma 2 strict inequality (`main.tex` lines 253–255)

- **Source text**: Lemma 2 states that "The deficit at step $M$ of a letter $a$ is always strictly smaller than $\lambda(a)$", while the proof (`main.tex` line 260) concludes "less than or equal to $\lambda(a)$".
- **Note**: Whenever $a$ has not appeared among $u_1, \dots, u_M$, its $M$-frequency is $0$ and $D_M(a) = \lambda(a)$.
- **Lean witness & repair**:
  - Disproof: `erratum_lemma2_equality_witness` in `Papers/arxiv_2401_03866/Numeration.lean` exhibits a two-letter strict democratic sequence with weights $(1/2, 1/2)$ and $u_1 = 0$, giving $D_1(1) = \lambda(1)$.
  - Repair: `lemma2_deficit_le` ($D_M(a) \le \lambda(a)$) and `lemma2_deficit_lt_of_appeared` ($D_M(a) < \lambda(a)$ once $a$ has appeared) in `Papers/arxiv_2401_03866/Basic.lean`.

### 4. Missing term in the proof of Proposition 2 (`main.tex` lines 292–296)

- **Source text**: While assuming $a_i, a_{i+1}, \dots$ have never appeared, the proof of Proposition 2 applies Lemma 1a to equate the sum of excesses of $a_1, \dots, a_{i-1}$ to the sum of their deficits plus the deficits of $a_{i+1}, a_{i+2}, \dots$, omitting the deficit $D_M(a_i) = \lambda(a_i)$ of $a_i$ itself.
- **Note**: Because $D_M(a_i) = \lambda(a_i) > 0$, omitting it from the right-hand side makes the stated equality incorrect, although the intended upper bound on the remaining deficits only becomes stronger when $D_M(a_i)$ is kept.
- **Formalization**: `prop2_exists_occurrence_gt` in `Papers/arxiv_2401_03866/Convergence.lean` proves Proposition 2 unconditionally via `tsum_deficit_sub_tsum_excess`, splitting the sum over $\{b \mid \lambda(a)/2 \le \lambda(b)\}$ and its complement.

### 5. Lemma 4 step index and Proposition 3 proof details (`main.tex` lines 308–310, 339–362, 394)

- **Source text**: Lemma 4 states that when $a_i$ appears for the first time at stage $N_i$, all other letters have deficit at most $\lambda(a_i)$. In the proof of Proposition 3, `main.tex` line 340 writes $b = \max_{a \in P} \underline{\lambda}(a)$ (instead of $\lambda(a) - \underline{\lambda}(a)$), line 355 requires $\lambda(a_i) < b/2$ without addressing $P = \emptyset$ ($b = 0$), and line 394 states $\sum_{a \in R} \lambda(a) < 1$ (which can equal $1$ on a finite alphabet).
- **Note**: At step $N_i - 1$ (before $a_i$ is appended, for $N_i > k$), every letter has deficit $\le \lambda(a_i)$. After appending $u_{N_i} = a_i$, another letter's frequency drops from $c/(N_i - 1)$ to $c/N_i$, so its deficit at step $N_i$ can exceed $\lambda(a_i)$ by up to $1/N_i$.
- **Lean witness & repair**:
  - Disproof: `erratum_lemma4_post_step_exceeds_weight` in `Papers/arxiv_2401_03866/Numeration.lean` constructs a strict democratic sequence on $\mathrm{Fin}\ 2$ with weights $(4/5, 1/5)$ and $u_1 = 0$: letter $1$ first appears at $N_1 = 2 > 1$, where $D_2(0) = 3/10 > 1/5 = \lambda(1)$.
  - Repair: `lemma4_pre_step` ($D_{N_i - 1}(b) \le \lambda(a_i)$) and `lemma4_post_step` ($D_{N_i}(b) \le \lambda(a_i) + 1/N_i$) in `Papers/arxiv_2401_03866/Basic.lean`; `prop3_le_liminf_empFreq` in `Papers/arxiv_2401_03866/Convergence.lean` proves Proposition 3 unconditionally across finite and infinite alphabets.

### 6. Endpoint-mass equality in the proof of Theorem 2 (`main.tex` lines 486–490)

- **Source text**: The proof of Theorem 2 partitions the torus into closed intervals $I_1^k, \dots, I_{p_k}^k$ whose endpoints carry no $\mu$-atoms and asserts that an associated measure $\nu_k$ of $(\{\beta_k^n\})_{n \ge 1}$ satisfies $\nu_k(I_i^k) = \mu(I_i^k)$ for every $i$.
- **Note**: Since the intervals $I_i^k$ are closed and share endpoints, weak convergence along a subsequence can concentrate $\nu_k$-mass on a shared boundary point even when $\mu$ is atomless, causing $\nu_k(I_i^k) \ne \mu(I_i^k)$.
- **Lean witness & repair**:
  - Disproof: `erratum_thm2_proof_boundary_mass` in `Papers/arxiv_2401_03866/TorusMeasures.lean` takes $\mu$ to be normalized Haar measure on $\mathbb{R}/\mathbb{Z}$, $I_0 = [0, 1/2]$, $I_1 = [1/2, 1]$, and $\beta = 2 > 1$: every $2^n \equiv 0 \pmod 1$ lies in $I_0 \cap I_1$, the associated measure is $\nu = \delta_0$, and $\nu(I_0) = 1 \ne 1/2 = \mu(I_0)$.
  - Repair: `theorem2_tendsto_associatedMeasure` and `theorem2_dense_associatedMeasures` in `Papers/arxiv_2401_03866/TorusMeasures.lean` prove Theorem 2 unconditionally using uniform continuity of continuous test functions on intervals of length $1/(k+1)$.

### 7. Weight normalization in Section 2.2 Proposition 4 (`main.tex` lines 530–535)

- **Source text**: Proposition 4 (`main.tex` lines 531–532) writes the weight family $\frac{1}{k}(1-\frac{1}{k}), \frac{1}{k^2}(1-\frac{1}{k}), \dots, \frac{1}{k^n}(1-\frac{1}{k}), \dots$ and states that its sum is $1$.
- **Note**: For every integer $k \ge 2$,
  $$\sum_{n=1}^{\infty} \frac{1}{k^n}\left(1 - \frac{1}{k}\right) = \frac{1}{k} \ne 1,$$
  missing a factor of $k$ compared with the normalized weights $(k-1)/k^n$ (as used for $k = 10$ on `main.tex` lines 516–517).
- **Lean witness & repair**:
  - Disproof: `erratum_sec2_prop4_weight_sum` in `Papers/arxiv_2401_03866/Numeration.lean`.
  - Repair: `isWeightFamily_numerationWeight` in `Papers/arxiv_2401_03866/Numeration.lean` verifies $\sum_{i=0}^\infty (b-1)/b^{i+1} = 1$ for every $b \ge 2$.

### 8. Democratic rule vs. base-$b$ numeration sequence for $b \ge 3$ (`main.tex` lines 513–520, 530–535)

- **Source text**: Section 2.2 (`main.tex` lines 513–520) states that in base $10$, the democratic sequence starting with a Joker at step $1$ and weights $\frac{9}{10}\cdot 10^{-(n-1)}$ coincides with the carry sequence $(u_N)_{N \ge 1}$ of base-$10$ numeration; Proposition 4 (`main.tex` lines 530–536) asserts the corresponding identification for any integer base $k$.
- **Note**: The democratic selection rule (with the normalized weights $(b-1)/b^{i+1}$) reproduces the base-$b$ numeration carry sequence when $b = 2$, but fails to do so for every integer base $b \ge 3$ and every starting rank $k \ge 1$. For example, in base $10$, after $u_1 = J$ and $u_2 = \dots = u_6 = a_1$, at step $M = 6$ the deficits are $D_6(a_1) = 9/10 - 5/6 = 1/15$ and $D_6(a_2) = 9/100 > 1/15$, so the democratic rule selects $a_2$ at step $7$ whereas base-$10$ numeration gives $u_7 = a_1$. More generally, for any $b \ge 3$ and $k \ge 1$, choosing $r = k + 1$ and $M = b^r - 1 \ge k$ gives $D_M(a_1) = 1/(bM) < (b-1)/b^{r+1} = D_M(a_{r+1})$ while the numeration sequence picks $u_{M+1} = a_1$.
- **Lean witnesses**:
  - Base $b = 2$ equivalence: `numerationCarrySeq_two_isStrictDemocraticRule`, `numerationCarrySeq_two_eq_democraticSeq`, and `numerationCarrySeq_two_tendsto_empFreq` in `Papers/arxiv_2401_03866/Numeration.lean`.
  - Base $b \ge 3$ and $b = 10$ disproofs: `erratum_sec2_numeration_ne_democratic` and `erratum_sec2_base10_step7` in `Papers/arxiv_2401_03866/Numeration.lean`. (Note that `numerationCarrySeq b` still equals `none` followed by the substitution fixed point `numerationCarrySeq_eq_joker_cons_fixedPoint` and has asymptotic frequencies $(b-1)/b^{i+1}$ for all $b \ge 2$.)

## Source & Attribution

- **Title**: *Democratic sequences*
- **Author(s)**: Anne Bertrand Mathis
- **Copyright**: Copyright © 2024 Anne Bertrand Mathis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03866 (`arXiv:2401.03866v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, and theorems in Sections 1, 2.1, and 2.2 of `main.tex` (up to `\end{document}`) under standard Lean axioms, with full counterexamples and amended statements documented in `## Formalization Notes`.

The open conjectures and informal questions posed at the end of Section 2.2 (`main.tex` lines 536–547)—extending the numeration/democratic equivalence to non-integer bases $\beta > 1$, minimizing $n$-word complexity on $\beta$-shifts, and rates of frequency convergence—are open problems rather than theorems and are out of scope.

## Modules and Source Correspondence

- [Papers/arxiv_2401_03866.lean](Papers/arxiv_2401_03866/): Top-level umbrella module re-exporting all sections below.
- [Basic.lean](Papers/arxiv_2401_03866/Basic.lean) — **Section 1 (Method, Lemmas 1–5, Proposition 1)**:
  - `IsWeightFamily`, `not_monotone_enum`, `exists_antitone_enum`: positive weight families summing to $1$, finiteness of superlevel sets, countability, and antitone enumerations.
  - `occCount`, `jokerCount`, `empFreq`, `deficit`, `excess`, `IsDemocraticRule`, `IsStrictDemocraticRule`: empirical frequencies, deficits, excesses, Joker prefix counts, and democratic choice rules.
  - `tsum_deficit_sub_tsum_excess`, `lemma1_a`, `lemma1_b`, `lemma1_c`: general and Joker-free balance identities (`Lemma 1`).
  - `lemma2_deficit_le`, `lemma2_deficit_lt_of_appeared`, `lemma2_tsum_deficit_le_one`, `lemma3_no_pass_of_weight_lt`, `lemma4_pre_step`, `lemma4_post_step`, `lemma5_abs_deficit_succ_sub_le` (`Lemmas 2–5`).
  - `prop1_limsup_empFreq_le`, `tendsto_excess_zero`: upper frequency bound $\overline{\lambda}(b) \le \lambda(b)$ and vanishing of excesses (`Proposition 1`).
- [Convergence.lean](Papers/arxiv_2401_03866/Convergence.lean) — **Section 1 (Propositions 2–3, Theorem 1, Deterministic Construction)**:
  - `prop2_exists_occurrence_gt`, `prop2_exists_occurrence`, `prop2_frequently_occurrence`: every letter appears infinitely often (`Proposition 2`).
  - `prop3_le_liminf_empFreq`: lower frequency bound $\underline{\lambda}(a) \ge \lambda(a)$ (`Proposition 3`).
  - `theorem1_tendsto_empFreq`, `theorem1_tendsto_empFreq_noJoker`, `theorem1_tendsto_deficit_zero`: convergence $\lambda_N(a) \to \lambda(a)$ for every letter (`Theorem 1`).
  - `democraticStep`, `democraticSeq`, `democraticSeq_isStrictDemocraticRule`, `democraticSeq_tendsto`, `IsStrictDemocraticRule.eq_of_prefix_agree`, `democraticFinSeq`: deterministic lowest-index democratic construction, uniqueness from a prefix, and finite-alphabet specialization.
- [TorusMeasures.lean](Papers/arxiv_2401_03866/TorusMeasures.lean) — **Section 2.1 (Measures on $\mathbb{R}/\mathbb{Z}$, Proposition 4 [1], Theorem 2)**:
  - `torusEmpiricalMeasure`, `IsDistributedAccordingTo`, `IsAssociatedMeasure`, `exists_isAssociatedMeasure`: empirical and associated Borel probability measures on `UnitAddCircle` (`ℝ ⧸ ℤ`) and existence via compactness.
  - `torusClosedInterval`, `prop4_exists_pow_mem_torusClosedInterval`: existence of $\beta > 1$ with $\beta^m \bmod 1 \in I_m$ for closed intervals of uniformly positive length (`Proposition 4` [1]).
  - `exists_shift_grid_measure_zero`, `theorem2_tendsto_associatedMeasure`, `theorem2_dense_associatedMeasures`: weak approximation and density of associated measures of $(\{\beta^n\})_{n \ge 1}$ in `ProbabilityMeasure UnitAddCircle` (`Theorem 2`).
  - `erratum_thm2_proof_boundary_mass`: counterexample to the intermediate endpoint-mass equality in the proof of Theorem 2.
- [Numeration.lean](Papers/arxiv_2401_03866/Numeration.lean) — **Section 2.2 (Numeration, Morphism Fixed Point, and Formalization notes Witnesses)**:
  - `trailingZeroCount`, `numerationCarrySeq`, `digitAt`, `digitAt_succ_eq`, `numerationCarrySeq_eq_some_iff_digitAt`: base-$b$ carry sequence connected to `Nat.digits b`, with explicit base-$10$ prefix checks.
  - `numerationWord`, `applyMorphism`, `iterMorphism`, `morphismFixedPoint`, `numerationCarrySeq_eq_joker_cons_fixedPoint`: substitution fixed-point representation of the carry sequence for every base $b \ge 2$.
  - `numerationWeight`, `isWeightFamily_numerationWeight`, `numerationCarrySeq_two_isStrictDemocraticRule`, `numerationCarrySeq_two_eq_democraticSeq`, `numerationCarrySeq_two_tendsto_empFreq`: normalized weights and exact democratic equivalence for $b = 2$.
  - `erratum_sec2_prop4_weight_sum`, `erratum_sec2_numeration_ne_democratic`, `erratum_sec2_base10_step7`, `nonvacuity_infinite_democraticSeq`, `erratum_alphabet_ordering_infinite_witness`, `erratum_lemma1_joker_positive`, `erratum_lemma2_equality_witness`, `erratum_lemma4_post_step_exceeds_weight`: non-vacuity and formalization notes witnesses for Sections 1 and 2.2.
