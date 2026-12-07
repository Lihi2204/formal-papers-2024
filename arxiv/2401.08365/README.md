# Combinatorics of $q,r$-Analogues of Stirling Numbers of Type $B$ (`arXiv:2401.08365`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of Stirling numbers of type $B$* (`arXiv:2401.08365`, published in *Discrete Mathematics*, DOI `10.1016/j.disc.2025.114876`), formalized from the compiled LaTeX source `main.tex`.

## Source & Attribution

- **Title**: *Combinatorics of q,r-analogues of Stirling numbers of type B*
- **Author(s)**: Eli Bagno, David Garber
- **Copyright**: Copyright © 2026 Eli Bagno, David Garber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08365 (`arXiv:2401.08365v1`); DOI: https://doi.org/10.1016/j.disc.2025.114876; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Coverage**: Covers every compiled definition, construction, worked example, lemma, proposition, theorem, and corollary in Sections 1–6 of `main.tex` (up to `\end{document}`; the uncompiled `\begin{comment}` draft corollary block at `main.tex:1407–1419` is excluded as non-compiled). The staged source is `arXiv:2401.08365v1` (published in *Discrete Mathematics*, 2026).
- **Statement Discrepancies Repaired**: Several literal statements in `main.tex` contain minor index shifts, missing distinctness/zero-block hypotheses, or double-counted terms. In each case, the literal claim is refuted by a verified counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the sharp repaired statement and all downstream identities are proved in full; see [Formalization Notes](#formalization-notes). Key repaired items include:
  - Type $B$ Stirling boundary $s^B(n, 0) = (2n - 1)!!$ for $n \ge 2$ (`main.tex:292`, `Papers.arxiv_2401_08365.typeBStirlingFirst_two_zero_ne_one`).
  - $r$-distinguished signed set partitions `SignedSetPartition.IsRDistinguished` (`main.tex:315–317`, `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond_1_0_1`, `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond_2_1_2`, `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond_0_0_1`).
  - Absolute-value guard in second-kind type $B$ RG-words (`main.tex:347–350`, `Papers.arxiv_2401_08365.examNonRGWordSecond_literal`, `Papers.arxiv_2401_08365.literalTypeBRGWordsSecond_2_2_ne`).
  - Pairwise injectivity and $|j_t| - 1$ predecessor rule in first-kind type $A$ and type $B$ RG-words, plus opening element $t$ in the inverse cycle map (`main.tex:478–492, 643–658, 683`, `Papers.arxiv_2401_08365.literalTypeARGWordsFirst_3_1_ne`, `Papers.arxiv_2401_08365.literalTypeBRGWordsFirst_2_0_ne`, `Papers.arxiv_2401_08365.phiB_examRG1SplitPerm_sixth_fst_erratum`).
  - Boundary conflict $s_q(0, 0, r) = \delta_{00}$ vs $0$ when $r \ge 1$ (`main.tex:625, 930`, `Papers.arxiv_2401_08365.qrStirlingFirstA_zero_zero_conflict`, `Papers.arxiv_2401_08365.qrStirlingFirstB_zero_zero_conflict`).
  - Sagan–Swanson flag-statistic inversion formula repaired from $2(p_A + p_B) + (p_C + p_D)$ to $2(p_A + p_B) + p_D = 2(p_A + p_B) + p_C + |D \setminus C|$ (`main.tex:1217–1220`, `Papers.arxiv_2401_08365.saSwInv_eq_repaired`, `Papers.arxiv_2401_08365.literal_saSwInv_false_B9`, `Papers.arxiv_2401_08365.literal_saSwInv_false_B2`).
  - Section 6 $h_k$ specialization shifted to $S_q^B(n - 1 + k, n - 1)$ (`main.tex:1357–1359`, `Papers.arxiv_2401_08365.eval_hsymm_oddQInt_eq`, `Papers.arxiv_2401_08365.literal_specialization_in_h_false_at_one_one`, `Papers.arxiv_2401_08365.literal_specialization_in_h_false_poly`) and Section 6 orthogonality / power-sum theorem repaired with the $n - 1$ shift and $\min(m, n)$ truncation (`main.tex:1283–1296`, `Papers.arxiv_2401_08365.qr_orthogonality_part1_min`, `Papers.arxiv_2401_08365.qr_orthogonality_part2_min`, `Papers.arxiv_2401_08365.literal_orthogonality_part1_false_at_one_one`, `Papers.arxiv_2401_08365.literal_orthogonality_part2_false_at_two_two`).

## Canonical Shared Foundations

The formalization builds directly on canonical shared types and theorems:
- `SignedPerm n` (`PaperLib.Combinatorics.SignedPermutation.Basic`) for the hyperoctahedral group $B_n$.
- `Equiv.Perm (Fin n)` and `TauCeti.orbitCount` (`TauCeti.GroupTheory.Perm.OrbitCount.Basic`) for $S_n$ and its cycle count.
- `Finpartition` (`Mathlib.Order.Partition.Finpartition`, `PaperLib.Combinatorics.Enumerative.Twelvefold`) for set partitions and signed set partitions.
- `QAnalogue.qInt` (`PaperLib.RingTheory.HabiroRing.QAnalogue`) for $[k]_q$.
- `Nat.stirlingFirst`, `Nat.stirlingSecond`, `Nat.rStirlingFirst`, `Nat.stirlingFirstB`, `Nat.stirlingSecondB`, `descPochhammerB`, and `ascPochhammerB` (`Mathlib.Combinatorics.Enumerative.Stirling`, `PaperLib.Combinatorics.Enumerative.{Stirling,RStirling}`, `PaperLib.Combinatorics.RStirlingFirst.Basic`, `PaperLib.Combinatorics.TypeBStirling.Basic`).
- `MvPolynomial.{esymm, hsymm, psum}` (`Mathlib.RingTheory.MvPolynomial.Symmetric.Defs`), `PaperLib.RingTheory.CompleteSymmetric.Basic`, and symmetric-polynomial convolution identities (`TauCeti.RingTheory.MvPolynomial.Symmetric.{Complete.Elementary,Sum}`).

## Module Map

Root import module: [`Papers/arxiv_2401_08365.lean`](Papers/arxiv_2401_08365/) (`Papers.arxiv_2401_08365`).

| Module | Sections (`main.tex`) | Key Declarations (`Papers.arxiv_2401_08365.*`) |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2401_08365/Basic.lean) | Sec. 2.2, 2.3, 3.2, 4.1.2, 4.2.2 | `pmSet`, `pmNeg`, `IsOddPmPerm`, `signedPermMulEquivOddPmPerm`, `examCyclesPerm`, `absZeroLE`, `pairLexLE`, `absLexLE` |
| [`SignedPartitions.lean`](Papers/arxiv_2401_08365/SignedPartitions.lean) | Sec. 2.1, 2.2, 3.1, 3.2 | `IsTypeARGWordSecond`, `typeARGWordSecondEquivFinpartition`, `SignedSetPartition`, `typeBStirlingSecond`, `typeBRStirlingSecond`, `IsTypeBRGWordSecond`, `typeBRGWordSecondEquiv`, `typeBRRGWordSecondEquiv` |
| [`SignedPermCycles.lean`](Papers/arxiv_2401_08365/SignedPermCycles.lean) | Sec. 2.3 | `IsCycleMin`, `IsNonSplitAt`, `IsSplitAt`, `nonSplitCycleCount`, `repCycleCount`, `typeBStirlingFirst`, `typeBStirlingFirst_self`, `typeBStirlingFirst_two_zero` |
| [`QStirlingSecond.lean`](Papers/arxiv_2401_08365/QStirlingSecond.lean) | Sec. 1, 2.2, 3.1, 3.2 | `wtStepExp`, `wt`, `examQSecondWord`, `qStirlingSecondB`, `qrStirlingSecondB`, `qStirlingSecondB_succ_succ`, `qrStirlingSecondB_succ_succ_of_le`, `X_pow_eq_sum_typeBStirlingSecond_descPochhammerB` |
| [`TypeAFirstKind.lean`](Papers/arxiv_2401_08365/TypeAFirstKind.lean) | Sec. 1, 4.1.1 | `ascPochhammer_eq_sum_Icc_stirlingFirst`, `IsTypeARGWordFirst`, `phiA`, `phiAInv`, `phiAEquiv`, `card_typeARGWordsFirst`, `examRGA1Perm`, `examRGA1Word` |
| [`TypeAFirstQStirling.lean`](Papers/arxiv_2401_08365/TypeAFirstQStirling.lean) | Sec. 4.1.2, 4.1.3 | `invA`, `invA_examRGA1Word`, `invA_examPushWord`, `qStirlingFirstA`, `qStirlingFirstA_eq_rec`, `IsTypeARRGWordFirst`, `qrStirlingFirstA`, `qrStirlingFirstA_succ_succ_of_le` |
| [`TypeBFirstRGWords.lean`](Papers/arxiv_2401_08365/TypeBFirstRGWords.lean) | Sec. 4.2.1 | `IsTypeBRGWordFirst`, `typeBRGWordFirstNegLabels`, `phiB`, `phiBEquiv`, `card_typeBRGWordsFirst`, `IsTypeBRRGWordFirst`, `isTypeBRRGWordFirst_phiB_iff` |
| [`TypeBFirstStats.lean`](Papers/arxiv_2401_08365/TypeBFirstStats.lean) | Sec. 4.2.1, 4.2.2 | `invB`, `negStat`, `finv`, `tauOfSignedPerm`, `negStat_phiB_eq_card_isNegative_tau`, `invB_phiB_eq_inversionCount_tau`, `examRG1SplitPerm`, `examRG1NonSplitPerm`, `stats_examRG1NonSplitPerm` |
| [`TypeBFirstKind.lean`](Papers/arxiv_2401_08365/TypeBFirstKind.lean) | Sec. 1, 2.3, 4.2.2, 4.2.3, 4.2.4 | `qStirlingFirstB`, `qrStirlingFirstB`, `qStirlingFirstB_succ_succ`, `qStirlingFirstB_zero_right_eq`, `qrStirlingFirstB_succ_succ_of_le`, `typeBStirlingFirst_rec`, `ascPochhammerB_eq_sum_typeBStirlingFirst`, `prod_Ico_X_add_one_add_qInt_eq_sum_qrStirlingFirstB`, `prod_X_add_one_add_qInt_eq_sum_qStirlingFirstB`, `prod_one_add_qInt_eq_sum_qStirlingFirstA` |
| [`ShiftedFinv.lean`](Papers/arxiv_2401_08365/ShiftedFinv.lean) | Sec. 5.1 | `nl`, `sfinv`, `nl_phiB_eq_sub_repCycleCount`, `sfinv_examInsertions`, `qShiftedStirlingFirstB`, `qShiftedStirlingFirstB_succ_succ`, `qShiftedStirlingFirstB_zero_right`, `prod_X_add_C_qInt_eq_sum_qShiftedStirlingFirstB`, `qShiftedStirlingFirstB_one_eq_stirlingFirstB` |
| [`SaganSwanson.lean`](Papers/arxiv_2401_08365/SaganSwanson.lean) | Sec. 5.2 | `saSwStandardCycles`, `saSwWord`, `saSwInv`, `saSwShortWord`, `saSwA`, `saSwB`, `saSwC`, `saSwD`, `saSwC_subset_saSwD`, `saSwInv_eq_repaired`, `saSwInv_eq_disjoint`, `saSwInv_examRG1NonSplitPerm` |
| [`SymmetricPolyIdentities.lean`](Papers/arxiv_2401_08365/SymmetricPolyIdentities.lean) | Sec. 6 | `eval_esymm_fin_succ`, `eval_hsymm_fin_succ`, `sum_range_neg_one_pow_eval_esymm_mul_eval_hsymm_fin`, `eval_psum_eq_sum_Icc_neg_one_pow_mul_eval_esymm_eval_hsymm_fin`, `esymm_one_to_n_eq_stirlingFirst`, `hsymm_one_to_n_eq_stirlingSecond`, `egge_thm_3_16`, `egge_thm_3_17` |
| [`OrthogonalityPowerSums.lean`](Papers/arxiv_2401_08365/OrthogonalityPowerSums.lean) | Sec. 6 | `oddQInt`, `eval_esymm_oddQInt_eq`, `eval_hsymm_oddQInt_eq_succ`, `eval_hsymm_oddQInt_eq`, `qr_orthogonality_part1`, `qr_orthogonality_part1_min`, `qr_orthogonality_part2`, `qr_orthogonality_part2_min`, `orthogonality_part1_one`, `orthogonality_part2_one`, Section 6 errata counterexamples |
| [`ErrataWitnesses.lean`](Papers/arxiv_2401_08365/ErrataWitnesses.lean) | Sec. 2.3, 3, 4, 5.2 | Standalone literal definitions and counterexample theorems for all Section 2–5 statement discrepancies |

## Formalization Notes

This section documents statement discrepancies observed while formalizing Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of Stirling numbers of type $B$* (`arXiv:2401.08365v1`, published in *Discrete Mathematics*, DOI `10.1016/j.disc.2025.114876`; compiled source `main.tex`). Each item below is accompanied by a verified counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired statement proved in `Papers.arxiv_2401_08365`.

Note: The `\begin{comment}` corollary draft at `main.tex:1407–1419` is outside the compiled PDF/LaTeX output and is excluded from formalization.

---

### 1. Section 2.3 (`main.tex:292`): Boundary value $s^B(n, 0)$

- **Source statement**: Line 292 remarks that `"$s^B(n,n)=s^B(n,0)=1$ for each $n\geq 0$."`
- **Discrepancy**: While $s^B(n, n) = 1$ holds for all $n \ge 0$ (`Papers.arxiv_2401_08365.typeBStirlingFirst_self`), the $k = 0$ column counts signed permutations in $B_n$ with zero non-split cycles, whose cardinality is $s^B(n, 0) = (2n - 1)!! = \prod_{j=0}^{n-1} (2j + 1)$. This equals $1$ for $n = 0, 1$, but $s^B(2, 0) = 3 \neq 1$, and $s^B(n, 0) \neq 1$ for all $n \ge 2$.
- **Witnesses and repair**:
  - Counterexamples: `Papers.arxiv_2401_08365.typeBStirlingFirst_two_zero_ne_one` (`typeBStirlingFirst 2 0 ≠ 1`), `Papers.arxiv_2401_08365.typeBStirlingFirst_zero_right_ne_one` (`2 ≤ n → typeBStirlingFirst n 0 ≠ 1`).
  - Repaired formula: `Papers.arxiv_2401_08365.typeBStirlingFirst_zero_right` ($s^B(n, 0) = \prod_{j < n} (2j + 1)$).

---

### 2. Section 3.1 (Definition 3.1, `main.tex:315–317`): $r$-distinguished signed set partitions $S^B(n, k, r)$

- **Source statement**: Definition 3.1 (`main.tex:315–317`) defines $S^B(n, k, r)$ as `"the number of set partitions of $[n]$ of type $B$ into $k$ non-zero blocks such that no two elements of $\{1,\dots,r\}$ are located in the same block"`, whereas Section 3.2 (`main.tex:443`) states that `"no two elements of the set $\{1,2,\dots, r\}$ are in the same non-zero block, and none of them appear in the zero block"`, and Proposition 3.2 (`main.tex:328`) asserts $S^B(n, k, r) = 0$ for $n < r$ and $S^B(r, k, r) = \delta_{kr}$.
- **Discrepancy**: Under the literal wording at lines 315–317 (`Papers.arxiv_2401_08365.LiteralIsRDistinguished`):
  1. Elements of $\{1, \dots, r\}$ are not excluded from the zero block: at $(n, k, r) = (1, 0, 1)$, the zero-block partition $\{\{1, -1\}\}$ gives `1 ≠ 0` (`literalTypeBRStirlingSecond_1_0_1`).
  2. When $i, j \in \{1, \dots, r\}$ are distinct, $i$ and $-j$ can occupy the same non-zero block $B$ (with $-i$ and $j$ in $-B$), so $i$ and $j$ are in distinct blocks of the partition of $[\pm n]$ while sharing the same pair of non-zero blocks: at $(n, k, r) = (2, 1, 2)$, `{{1, -2}, {-1, 2}}` (`examZeroBlockFreeSignedPart2`) raises the literal count to `3 ≠ 0` (`literalTypeBRStirlingSecond_2_1_2`).
  3. No domain requirement $n \ge r$ is stated, so at $(n, k, r) = (0, 0, 1)$ the condition holds vacuously and gives `1 ≠ 0` (`literalTypeBRStirlingSecond_0_0_1`).
- **Witnesses and repair**:
  - Counterexamples: `Papers.arxiv_2401_08365.examZeroBlockFreeSignedPart2_erratum`, `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond_1_0_1`, `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond_2_1_2`, `Papers.arxiv_2401_08365.literalTypeBRStirlingSecond_0_0_1`.
  - Repaired definition and bijection: `Papers.arxiv_2401_08365.SignedSetPartition.IsRDistinguished` ($r \le n$, no $i \in \{1,\dots,r\}$ in the zero block, and distinct $i, j \in \{1,\dots,r\}$ lie in distinct representative block pairs), `Papers.arxiv_2401_08365.typeBRStirlingSecond`, and `Papers.arxiv_2401_08365.typeBRRGWordSecondEquiv`, recovering Proposition 3.2 in `Papers.arxiv_2401_08365.typeBRStirlingSecond_eq_zero` and `typeBRStirlingSecond_succ_succ_of_le`.

---

### 3. Section 3.2 (Definition 3.3, Equation (6), `main.tex:347–350`): Absolute value in type $B$ RG-words of the second kind

- **Source statement**: Condition (2) of Definition 3.3 requires positivity when $\omega_t = \max\{|\omega_1|, \dots, |\omega_{t-1}|\} + 1$.
- **Discrepancy**: Because $\max\{|\omega_1|, \dots, |\omega_{t-1}|\} + 1 > 0$, the equality $\omega_t = M + 1$ already implies $\omega_t > 0$ tautologically, failing to forbid $\omega_t = -(M + 1)$ (contradicting the accompanying prose at line 357 and the paper's non-example $\omega' = (1, 0, -2, 2, 0, -2, -1)$ at lines 364–365). The intended hypothesis is $|\omega_t| = \max\{|\omega_1|, \dots, |\omega_{t-1}|\} + 1 \implies \omega_t > 0$.
- **Witnesses and repair**:
  - Counterexamples: `Papers.arxiv_2401_08365.examNonRGWordSecond_literal` (showing $\omega'$ satisfies `LiteralIsTypeBRGWordSecond` but not the repaired predicate) and `Papers.arxiv_2401_08365.literalTypeBRGWordsSecond_2_2_ne` (`#(literalTypeBRGWordsSecond 2 2) = 2 ≠ 1` due to `![1, -2]`).
  - Repaired definition and bijection: `Papers.arxiv_2401_08365.IsTypeBRGWordSecond` and `Papers.arxiv_2401_08365.typeBRGWordSecondEquiv`.

---

### 4. Section 4.1 (Definition 4.1, `main.tex:478–492`): Pairwise distinctness in type $A$ RG-words of the first kind

- **Source statement**: Definition 4.1 lists conditions (1), (2), (3a), and (3b) on words $(i_1, j_1) \cdots (i_n, j_n)$ in $\Sigma_{(i)}^A$ without explicitly requiring the pairs $\omega_t$ to be pairwise distinct.
- **Discrepancy**: Conditions (1)–(3b) alone allow repeated pairs, such as `![(1, 1), (1, 2), (1, 2)]` at $(n, k) = (3, 1)$, inflating the count to `3 ≠ 2 = s(3, 1)` and breaking the bijection $\Phi^A$ with $S_n$.
- **Witnesses and repair**:
  - Counterexamples: `Papers.arxiv_2401_08365.exists_not_injective_literal_typeARGWordFirst`, `Papers.arxiv_2401_08365.literalTypeARGWordFirst_3_1_not_inj`, `Papers.arxiv_2401_08365.literalTypeARGWordsFirst_3_1_ne`.
  - Repaired definition and bijection: `Papers.arxiv_2401_08365.IsTypeARGWordFirst` (adding `Function.Injective ω`) and `Papers.arxiv_2401_08365.phiAEquiv`.

---

### 5. Section 4.2.1 (Definition 4.11, `main.tex:643–658, 683`): Type $B$ RG-words of the first kind and inverse cycle map

- **Source statement**:
  1. Condition (3b) (`main.tex:654–655`) asks for $(i_t, j_t - 1)$ or $(i_t, -(j_t - 1))$ in $\omega$, and the definition omits distinctness of $(|i_t|, |j_t|)$.
  2. In the inverse construction (`main.tex:683`), each $\omega_t = (i_t, j_t)$ with $j_t = 1$ is described as opening a cycle `"starting with the element $|i_t|$"`.
- **Discrepancies**:
  1. When $j_t < 0$ (as in the paper's own examples at lines 680 and 729, where pairs `(1, -2)`, `(2, -2)`, `(-2, -2)` occur), $j_t - 1 = -3$ and $-(j_t - 1) = 3$ rather than $\pm(|j_t| - 1) = \pm 1$. The intended condition is that $(i_t, |j_t| - 1)$ or $(i_t, -(|j_t| - 1))$ appears in $\omega$, together with injectivity of $t \mapsto (|i_t|, |j_t|)$. Additionally, $\#\{i_t \mid 1 \le t \le n, i_t < 0\} = k$ (`main.tex:657, 692`) denotes set cardinality (number of distinct negative cycle labels, i.e., non-split cycles) rather than index multiplicity.
  2. At `main.tex:683`, the opening element of the cycle opened at $\omega_t = (i_t, 1)$ is $t$, not the cycle rank $|i_t|$.
- **Witnesses and repair**:
  - Counterexamples: `Papers.arxiv_2401_08365.literalIsTypeBRGWordFirst_false_neg_small`, `literalIsTypeBRGWordFirst_false_neg_split`, `literalIsTypeBRGWordFirst_false_neg_nonSplit`, `literalIsTypeBRGWordFirst_false_pos_nonInj`, `literalTypeBRGWordsFirst_2_0_ne` (`2 ≠ 3`), and `phiB_examRG1SplitPerm_sixth_fst_erratum` (at $t = 6$, $|i_6| = 4 \neq 6$).
  - Repaired definition and bijection: `Papers.arxiv_2401_08365.IsTypeBRGWordFirst`, `Papers.arxiv_2401_08365.typeBRGWordFirstNegLabels`, and `Papers.arxiv_2401_08365.phiBEquiv`.

---

### 6. Sections 4.1.3 & 4.2.2 (`main.tex:625, 930`): Boundary conditions for $s_q^A(n, k, r)$ and $s_q^B(n, k, r)$

- **Source statement**: Propositions 4.10 (`main.tex:624–625`) and 4.24 (`main.tex:929–930`) both list the boundary conditions $s_q(r, r, r) = 1$, $s_q(n, k, r) = 0$ for $0 \le k < r$, and $s_q(0, k, r) = \delta_{0k}$.
- **Discrepancy**: At $n = 0$, $k = 0$, and $r \ge 1$, the condition $0 \le k < r$ yields $s_q(0, 0, r) = 0$, whereas $s_q(0, k, r) = \delta_{0k}$ yields $s_q(0, 0, r) = 1$. Combinatorially, $R_{(i)}^A(0, 0, r)$ and $R_{(i)}^B(0, 0, r)$ are empty whenever $r \ge 1$ and singleton for $r = 0$, so $s_q(0, k, r) = \delta_{0k}$ holds for $r = 0$ while $s_q(0, k, r) = 0$ for all $k$ when $r \ge 1$.
- **Witnesses and repair**:
  - Counterexamples: `Papers.arxiv_2401_08365.qrStirlingFirstA_zero_zero_conflict`, `Papers.arxiv_2401_08365.qrStirlingFirstB_zero_zero_conflict`.
  - Repaired boundary lemmas: `Papers.arxiv_2401_08365.qrStirlingFirstA_zero_left`, `qrStirlingFirstA_zero_left_ne`, `qrStirlingFirstB_zero_left`, and `qrStirlingFirstB_zero_left_ne`.

---

### 7. Section 5.2 (`main.tex:1195, 1217–1220`): Sagan–Swanson $|\sigma|$ misprint and flag-statistic decomposition

- **Source statements**:
  1. Line 1195 writes $|\sigma| = 7, 1, 5, 3, 9, 2, 8, 3, 6$ for the shortened form $\sigma = 7, -1, 5, -4, 9, 2, -8, 3, 6$.
  2. Proposition 5.8 (`main.tex:1217–1220`) states $\mathrm{inv}(\pi) = 2(p_A + p_B) + (p_C + p_D)$.
- **Discrepancies**:
  1. The fourth entry of $|\sigma|$ is $|-4| = 4$, not $3$.
  2. In Proposition 5.8, $C \subseteq D$ always holds (`Papers.arxiv_2401_08365.saSwC_subset_saSwD`): whenever $(i, j) \in C$, we have $\sigma(i) < 0$ and $|\sigma|(i) > |\sigma|(j)$ in the same cycle, so either $\sigma(j) > 0 > \sigma(i)$ or $\sigma(j) < 0$ with $-\sigma(j) < -\sigma(i)$, whence $\sigma(i) < \sigma(j)$ in both cases. Consequently $p_C + p_D$ double-counts $C$. On the paper's $B_9$ example (`main.tex:1176–1188`), $2(11 + 4) + (2 + 4) = 36 \neq 34 = \mathrm{inv}(\pi)$, and for $\pi = (1, 2)(-1, -2) \in B_2$, $2(0 + 0) + (1 + 1) = 2 \neq 1 = \mathrm{inv}(\pi)$. Moreover, the proof's case $\sigma(i) < 0$, $\sigma(j) > 0$, $|\sigma|(i) < |\sigma|(j)$ is actually $(i, j) \in D \setminus C$, while $(i, j) \in C$ corresponds to the two sub-cases with $|\sigma|(i) > |\sigma|(j)$.
- **Witnesses and repair**:
  - Counterexamples: `Papers.arxiv_2401_08365.saSwShortWord_abs_fourth_entry_erratum`, `Papers.arxiv_2401_08365.literal_saSwInv_false_B9` (`34 ≠ 36`), `Papers.arxiv_2401_08365.literal_saSwInv_false_B2` (`1 ≠ 2`), `Papers.arxiv_2401_08365.saSwInv_examRG1NonSplitPerm_erratum`, `Papers.arxiv_2401_08365.saSwInv_examSaSwErratumB2_erratum`.
  - Repaired identities: `Papers.arxiv_2401_08365.saSwInv_eq_repaired` ($\mathrm{inv}(\pi) = 2(p_A + p_B) + p_D$) and `Papers.arxiv_2401_08365.saSwInv_eq_disjoint` ($\mathrm{inv}(\pi) = 2(p_A + p_B) + p_C + |D \setminus C|$).

---

### 8. Section 6 (Lemma 6.4, `main.tex:1357–1396`, and Theorem 6.2, `main.tex:1283–1296`): Index shift in $S_q^B$ and truncation at $j \le n$

- **Source statements**:
  1. Lemma 6.4 (`main.tex:1357–1359`) asserts $h_k([1]_q, [3]_q, \dots, [2n - 1]_q) = S_q^B(n + k, n)$.
  2. Theorem 6.2 (`main.tex:1283–1296`) asserts for $m, n \ge 1$ that
     $$\sum_{j=0}^m (-1)^j ss_q^B(n, n - j) S_q^B(n + m - j, n) = 0$$
     and
     $$\sum_{j=1}^m (-1)^{j-1} j \cdot ss_q^B(n, n - j) S_q^B(n + m - j, n) = [1]_q^m + [3]_q^m + \cdots + [2n - 1]_q^m.$$
- **Discrepancies**:
  1. The specialization of $h_k([1]_q, [3]_q, \dots, [2n - 1]_q)$ satisfies the recurrence $h_k(x_1,\dots,x_n) = h_k(x_1,\dots,x_{n-1}) + [2n - 1]_q h_{k-1}(x_1,\dots,x_n)$ with $h_k([1]_q) = 1 = S_q^B(k, 0)$ (so already at $(n, k) = (1, 1)$, $h_1([1]_q) = 1$ whereas $S_q^B(2, 1) = 2 + q + q^2$). Notice that the inductive step in the paper's proof (`main.tex:1378, 1391`) actually uses $[2n + 1]_q$ for `Fin (n + 1)` and $[2n - 1]_q$ for `Fin n`, matching $S_q^B(n - 1 + k, n - 1)$ for $n \ge 1$ (equivalently $h_k([1]_q, \dots, [2n + 1]_q) = S_q^B(n + k, n)$ for $n \ge 0$).
  2. Theorem 6.2 inherits this same shift from $S_q^B(n + m - j, n)$ to $S_q^B(n - 1 + m - j, n - 1)$ (already failing at $m = n = 2$, where $10 \neq 30$, independently of summation bounds). Furthermore, when $m > n$, the terms for $j > n$ correspond to $e_j([1]_q, \dots, [2n - 1]_q) = 0$, so $ss_q^B(n, n - j)$ must be guarded by $j \le n$ (or equivalently the sums truncated at $\min(m, n)$) so that $n - j < 0$ contributes $0$ rather than $ss_q^B(n, 0)$ under natural-number subtraction.
- **Witnesses and repair**:
  - Counterexamples: `Papers.arxiv_2401_08365.literal_specialization_in_h_false_at_one_one` (`1 ≠ 4`), `Papers.arxiv_2401_08365.literal_specialization_in_h_false_poly` (`1 ≠ 2 + X + X^2`), `Papers.arxiv_2401_08365.literal_orthogonality_part1_false_at_one_one` (`3 ≠ 0`), `Papers.arxiv_2401_08365.literal_orthogonality_part2_false_at_two_two` (`10 ≠ 30`), and `Papers.arxiv_2401_08365.literal_orthogonality_part2_truncation_false_at_one_two` (`1 ≠ -1`).
  - Repaired theorems: `Papers.arxiv_2401_08365.eval_hsymm_oddQInt_eq_succ`, `eval_hsymm_oddQInt_eq`, `eval_hsymm_oddNat_eq`, `eval_hsymm_oddNat_eq_typeBStirlingSecond`, `qr_orthogonality_part1`, `qr_orthogonality_part1_min`, `qr_orthogonality_part2`, `qr_orthogonality_part2_min`, `orthogonality_part1_one`, and `orthogonality_part2_one`.
