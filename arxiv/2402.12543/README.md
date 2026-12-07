# An algorithm for counting number of all (normal) fuzzy subgroups in $U_{6n}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marek Hyčko, *"An algorithm for counting number of all (normal) fuzzy subgroups in $U_{6n}$"*, `arXiv:2402.12543v1` (2024-02-19).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Marek Hyčko, *"An algorithm for counting number of all (normal) fuzzy subgroups in $U_{6n}$"*, `arXiv:2402.12543v1` (`main.tex`).

### 1. Unrestricted Third Subgroup Non-Inclusion Criterion (Lemma 1.2(3))

- **Source location**: `arXiv:2402.12543v1`, Section 1, Lemma 1.2(3) (`\label{lem:subg}`, `main.tex`, lines 103 and 112).
- **Published claim**: In `main.tex:103` (modulo the typographical exponent names $u_1, v_1, u_2, v_2$ corrected to $t_1, s, t_2, s$ in the proof at `main.tex:112`), for divisors $t_1, t_2 \mid 2n$ with $t_1 \mid t_2$, $r := t_2 / t_1$, and $s \in \{0, 1, 2\}$, if $(a^{t_1} b^s)^r \neq a^{t_2} b^s$, then $\langle a^{t_2} b^s \rangle$ is not a subgroup of $\langle a^{t_1} b^s \rangle$. The proof (`main.tex:112`) asserts that $a^{t_2} b^s \in \langle a^{t_1} b^s \rangle$ holds if and only if $(a^{t_1} b^s)^{t_2 / t_1} = a^{t_2} b^s$.

#### Note

The "only if" direction in `main.tex:112` fails when $s \in \{1, 2\}$, $t_1$ is even, and $3 \nmid (2n / t_1)$. In that regime, as later noted in the proof of Theorem 1.3 (`main.tex:144`), we have $\langle a^{t_1} b^s \rangle = \langle a^{t_1}, b \rangle$, so the cyclic group $\langle a^{t_1} b^s \rangle$ has order $3 \cdot (2n / t_1)$ rather than $2n / t_1$. Consequently, for any divisor $t_2 \mid 2n$ with $t_1 \mid t_2$, every element $a^{t_2} b^s \in \langle a^{t_1}, b \rangle$ lies in $\langle a^{t_1} b^s \rangle$, giving $\langle a^{t_2} b^s \rangle \le \langle a^{t_1} b^s \rangle$ even when $(a^{t_1} b^s)^{t_2 / t_1} \neq a^{t_2} b^s$.

#### Formalized Counterexample on $U_{12}$

Take $n = 2$ (so $2n = 4$ and $G = U_{12}$), $t_1 = 2$, $t_2 = 4$, and $s = 1$, with $r = t_2 / t_1 = 2$:
1. The standing and local hypotheses $t_1 \mid 2n$, $t_2 \mid 2n$, $t_1 \mid t_2$, and $s \in \{0, 1, 2\}$ hold ($2 \mid 4$, $4 \mid 4$, $2 \mid 4$, $s = 1$).
2. Since $t_1 = 2$ is even, $(a^2 b)^2 = a^4 b^2 = b^2 \neq b = a^4 b$ in $U_{12}$.
3. However, $(a^2 b)^4 = a^8 b^4 = b = a^4 b \in \langle a^2 b \rangle$, so $\langle a^4 b \rangle = \langle b \rangle \le \langle a^2, b \rangle = \langle a^2 b \rangle$.

This counterexample is formalized and verified in [`Papers.arxiv_2402_12543.U6n.subgroupABPow_inclusion_counterexample`](Papers/arxiv_2402_12543/Subgroups.lean).

#### Sharp Amended Statements

In [`Subgroups`](Papers/arxiv_2402_12543/Subgroups.lean), we formalize both the exact equivalence and the repaired non-inclusion criterion:
- `Papers.arxiv_2402_12543.U6n.subgroupABPow_le_iff`: for all $t_1, t_2 \mid 2n$ ($n \ge 1$) and $s < 3$,
  $$\langle a^{t_2} b^s \rangle \le \langle a^{t_1} b^s \rangle \iff t_1 \mid t_2 \wedge \bigl((a^{t_1} b^s)^{t_2 / t_1} = a^{t_2} b^s \;\vee\; (s \neq 0 \wedge \mathrm{Even}(t_1) \wedge 3 \nmid (2n / t_1))\bigr).$$
- `Papers.arxiv_2402_12543.U6n.subgroupABPow_nonInclusion_repaired`: adding the condition $s = 0 \vee \mathrm{Odd}(t_1) \vee (2n / t_1) \equiv 0 \pmod 3$ restores the non-inclusion implication. In particular, Lemma 1.2(3) holds verbatim on all canonical generators listed in Theorem 1.3, where this condition is satisfied by definition.

## Source & Attribution

- **Title**: *An algorithm for counting number of all (normal) fuzzy subgroups in $U_{6n}$*
- **Author(s)**: Marek Hyčko
- **Copyright**: Copyright © 2024 Marek Hyčko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12543 (`arXiv:2402.12543v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, proofs, and algorithms of `arXiv:2402.12543v1` (`main.tex`), proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero custom axioms:

- **Section 1 (Preliminaries & Subgroup Structure of $U_{6n}$)**:
  - Realization of $U_{6n} = (\mathbb{Z}/3\mathbb{Z}) \rtimes_{\sigma_{-1}} (\mathbb{Z}/2n\mathbb{Z})$ for $n \ge 1$ and explicit presentation isomorphism $\langle a, b \mid a^{2n} = b^3 = 1,\, bab = a \rangle \simeq* U_{6n}$.
  - Canonical form $a^s b^t$ ($0 \le s < 2n$, $0 \le t < 3$), multiplication and inversion laws, and all four power formulas for $(a^s b^t)^k$.
  - Subgroup non-inclusion laws (Lemma 1.2), together with a formalized counterexample on $U_{12}$ to the unrestricted third non-inclusion clause and the sharp necessary-and-sufficient inclusion criterion (`## Formalization Notes`).
  - Complete mutually exclusive classification of all subgroups of $U_{6n}$ (Theorem 1.3).
  - Normality criteria and complete mutually exclusive classification of all normal subgroups of $U_{6n}$ (Theorem 1.4).
  - Extended canonical prime-power decomposition $n = 2^{p_2} 3^{p_3} \prod_{p \neq 2,3} p^{k_p}$ and exact subgroup/normal-subgroup cardinalities.
- **Section 2 & Algorithms (Dynamic Programming & Counting of (Normal) Fuzzy Subgroups)**:
  - Computable decidable partial orders on canonical subgroup tags `SubgroupTag n` and `NormalSubgroupTag n` matching subgroup inclusion (`leTag_iff`), with order-preserving bijections onto $SG^*(U_{6n})$ and $SG_n^*(U_{6n})$.
  - Dynamic programming recurrences $L(i, H)$ and $L_n(i, H)$, proper $k$-chain counts $L^{U_{6n}}_k$ and ${}^nL^{U_{6n}}_k$, Volf's counting formulas $N_F(U_{6n}) = 2 \sum_{k \ge 1} L^{U_{6n}}_k$ and $N_{NF}(U_{6n}) = 2 \sum_{k \ge 1} {}^nL^{U_{6n}}_k$, and the Murali–Makamba $2N - 1$ support-equivalence identities.
  - Halting computable Algorithms 1 and 2 with full correctness proofs and kernel-verified evaluations on $U_6$ and $U_{12}$.

## Module Overview

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [`Papers.arxiv-2402.12543`](Papers/arxiv_2402_12543/) | Entrypoint | Re-exports all four paper modules |
| [`GroupU6n`](Papers/arxiv_2402_12543/GroupU6n.lean) | Section 1 (`main.tex:68–88`) | `U6n`, `U6n.a`, `U6n.b`, `u6nPresentedEquiv`, `U6n.exists_unique_canonical`, `U6n.canonical_pow_of_b_zero`, `U6n.canonical_pow_of_even`, `U6n.canonical_pow_of_odd_even`, `U6n.canonical_pow_of_odd_odd` |
| [`Subgroups`](Papers/arxiv_2402_12543/Subgroups.lean) | Section 1 (`main.tex:89–146`) | `U6n.subgroupA`, `U6n.subgroupAB`, `U6n.subgroupAB1`, `U6n.subgroupAB2`, `U6n.subgroupNonInclusion_AB_A`, `U6n.subgroupNonInclusion_divisibility`, `U6n.subgroupABPow_inclusion_counterexample`, `U6n.subgroupABPow_nonInclusion_repaired`, `U6n.subgroupABPow_le_iff`, `U6n.SubgroupTag`, `U6n.allSubgroups_classification`, `U6n.subgroupEquiv` |
| [`NormalSubgroups`](Papers/arxiv_2402_12543/NormalSubgroups.lean) | Section 1 (`main.tex:148–239`) | `U6n.subgroupA_normal_iff`, `U6n.subgroupAB_normal`, `U6n.subgroupABPow_not_normal`, `U6n.NormalSubgroupTag`, `U6n.allNormalSubgroups_classification`, `U6n.normalSubgroupEquiv`, `U6n.ExtendedPrimeDecomp`, `U6n.subgroup_primePower_classification`, `U6n.normalSubgroup_primePower_classification`, `U6n.card_subgroups_eq`, `U6n.card_normalSubgroups_eq`, `U6n.u180_primePower_witness` |
| [`FuzzySubgroupCounting`](Papers/arxiv_2402_12543/FuzzySubgroupCounting.lean) | Section 2 & Algorithms (`main.tex:240–361`) | `U6n.leTag`, `U6n.leTag_iff`, `U6n.nontrivialSubgroupTags`, `U6n.nontrivialNormalSubgroupTags`, `U6n.chainDP_U6n_one`, `U6n.chainDP_U6n_succ`, `U6n.normalChainDP_U6n_one`, `U6n.normalChainDP_U6n_succ`, `U6n.algorithm1ChainList`, `U6n.algorithm1FuzzyCount`, `U6n.algorithm1_correct`, `U6n.algorithm1ChainList_spec`, `U6n.algorithm1_support_correct`, `U6n.algorithm2NormalChainList`, `U6n.algorithm2NormalFuzzyCount`, `U6n.algorithm2_correct`, `U6n.algorithm2NormalChainList_spec`, `U6n.algorithm2_support_correct`, `U6n.u6_counting_values`, `U6n.u12_counting_values` |

## Kernel-Verified Concrete Counts

Verified by kernel reduction (`u6_counting_values` and `u12_counting_values` in [`FuzzySubgroupCounting`](Papers/arxiv_2402_12543/FuzzySubgroupCounting.lean)):

- **$U_6$ ($n = 1$)**:
  - Subgroups: $|SG(U_6)| = 6$, $|SG^*(U_6)| = 5$, proper chain counts $[1, 4]$, $N_F(U_6) = 10$, Murali–Makamba count $= 19$.
  - Normal subgroups: $|SG_n(U_6)| = 3$, $|SG_n^*(U_6)| = 2$, proper normal chain counts $[1, 1]$, $N_{NF}(U_6) = 4$, Murali–Makamba normal count $= 7$.
- **$U_{12}$ ($n = 2$)**:
  - Subgroups: $|SG(U_{12})| = 8$, $|SG^*(U_{12})| = 7$, proper chain counts $[1, 6, 5]$, $N_F(U_{12}) = 24$, Murali–Makamba count $= 47$.
  - Normal subgroups: $|SG_n(U_{12})| = 5$, $|SG_n^*(U_{12})| = 4$, proper normal chain counts $[1, 3, 2]$, $N_{NF}(U_{12}) = 12$, Murali–Makamba normal count $= 23$.
