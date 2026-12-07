# Boolean Intervals in the Weak Bruhat Order of a Finite Coxeter Group

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper *Boolean intervals in the weak Bruhat order of a finite Coxeter group* (`arXiv:2403.07989v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s or custom axioms.

## Formalization Notes

All theorems, lemmas, and corollaries in *Boolean intervals in the weak Bruhat order of a finite Coxeter group* by Ben Adenbaum, Jennifer Elder, Pamela E. Harris, and J. Carlos Martínez Mori (`arXiv:2403.07989v1`, 2024-03-12) hold as stated. Below we record two display-formula notes in the background cover-relation descriptions for mirrored permutations in $\mathfrak{S}_{2n}$ (neither of which affects the proofs or statements of any theorem, lemma, corollary, or generating function in the paper).

---

### 1. Mirrored-Transposition Index in Equation (3) (`arXiv:2403.07989v1`, Section 3.2, `main.tex:444–450`)

- **Compiled source statement (`arXiv:2403.07989v1`, `main.tex:444–450`)**: For mirrored permutations $\sigma, \tau \in C_n \le \mathfrak{S}_{2n}$ satisfying $\pi_i = k \iff \pi_{2n - i + 1} = 2n - k + 1$, Equation (3) writes the second case of the right-weak cover relation $\sigma \lessdot \tau$ as
  $$\sigma s_i s_{2n - i + 1} = \tau \quad \text{when } i \in \mathrm{Des}(\tau) \cap [n - 1].$$
- **Mathematical note**: In 1-indexed notation on $[2n]$, the adjacent transposition $s_i = (i, i + 1)$ exchanges positions $i$ and $i + 1$, whose images under the mirror involution $x \mapsto 2n - x + 1$ are $2n - i + 1$ and $2n - i$, transposed by $s_{2n - i}$ rather than $s_{2n - i + 1}$. (At $i = 1$, $2n - i + 1 = 2n$ exceeds the range $[2n - 1]$ of adjacent transpositions in $\mathfrak{S}_{2n}$, and for $2 \le i \le n - 1$, multiplying a mirrored permutation by $s_i s_{2n - i + 1}$ breaks mirror symmetry; Examples 3.5 and 3.7 of the paper at `main.tex:493, 530` use the intended product $s_i s_{2n - i}$, such as $s_1 s_5$ for $n = 3, i = 1$ and $s_1 s_{17}, s_3 s_{15}, s_4 s_{14}$ for $n = 9$.)
- **Lean counterexample & amended statement (`Papers/arxiv_2403_07989/ClassicalAC.lean`)**:
  - Counterexample: `Papers.arxiv_2403_07989.not_isMirroredPerm_eqThree_counterexample` verifies on $C_3 \le \mathfrak{S}_6$ (`n = 3`, `1`-indexed $i = 2 \in [2]$) starting from the identity $\sigma = 1 \in \mathrm{mirroredSubgroup}\;3$ that `(1 : Equiv.Perm (Fin 6)) * Equiv.swap 1 2 * Equiv.swap 4 5` ($s_2 s_5$) is not a mirrored permutation, whereas `Equiv.swap 1 2 * Equiv.swap 3 4` ($s_2 s_4$) lies in `mirroredSubgroup 3` and covers `1` in `mirroredTypeCCoxeterSystem 3`.
  - Repaired characterization: `Papers.arxiv_2403_07989.covBy_mirroredTypeC_iff` proves the exact right-weak cover relation on `mirroredSubgroup (m + 1)` using `s_i s_{2n - i}`.

---

### 2. Mirrored-Transposition Index and Fork Descent Condition in Equation (5) (`arXiv:2403.07989v1`, Section 3.3, `main.tex:639–646`)

- **Compiled source statement (`arXiv:2403.07989v1`, `main.tex:639–646`)**: For even mirrored permutations $\sigma, \tau \in D_n \le \mathfrak{S}_{2n}$ ($n \ge 2$), Equation (5) writes the right-weak cover relation $\sigma \lessdot \tau$ as
  $$\sigma \lessdot \tau \iff \begin{cases} \sigma (s_n s_{n-1} s_{n+1} s_n) = \tau & \text{when } n \in \mathrm{Des}(\tau), \\ \sigma s_i s_{2n - i + 1} = \tau & \text{when } i \in \mathrm{Des}(\tau) \cap [n - 1]. \end{cases}$$
- **Mathematical note**:
  1. As in Equation (3), the mirrored transposition paired with $s_i$ ($i \in [n - 1]$) under $x \mapsto 2n - x + 1$ is $s_{2n - i}$ rather than $s_{2n - i + 1}$.
  2. In the first branch, the fork simple reflection $s_{n-1}' = s_n s_{n-1} s_{n+1} s_n = (n - 1, n + 1)(n, n + 2)$ exchanges positions $n - 1 \leftrightarrow n + 1$ and $n \leftrightarrow n + 2$ in one-line notation. When $\mathrm{Des}(\tau) \subseteq [2n - 1]$ denotes the symmetric-group one-line descent set $\{j \mid \tau_j > \tau_{j+1}\}$ (as in Section 3.2, `main.tex:485, 517`), the condition $n \in \mathrm{Des}(\tau)$ ($\tau_n > \tau_{n+1}$) does not characterize when $s_{n-1}'$ is a right descent of $\tau$ in $D_n$: instead, $\sigma = \tau s_{n-1}' \lessdot \tau$ holds if and only if $\tau_{n-1} > \tau_{n+1}$ (equivalently $\tau_n > \tau_{n+2}$ by mirror symmetry).
- **Lean counterexamples & amended statement (`Papers/arxiv_2403_07989/ClassicalD.lean`)**:
  - Counterexample to $s_i s_{2n - i + 1}$: `Papers.arxiv_2403_07989.not_mem_mirroredTypeDSubgroup_eqFive_counterexample` verifies on $D_4 \le \mathfrak{S}_8$ (`n = 4`, `1`-indexed $i = 2 \in [3]$) that `Equiv.swap 1 2 * Equiv.swap 6 7` ($s_2 s_7$) breaks mirror symmetry and does not belong to `mirroredTypeDSubgroup 4`, whereas `Equiv.swap 1 2 * Equiv.swap 5 6` ($s_2 s_6$) belongs to `mirroredTypeDSubgroup 4` and covers `1` in `mirroredTypeDCoxeterSystem 4`.
  - Counterexample to $\tau_n > \tau_{n+1}$ in the fork branch: `Papers.arxiv_2403_07989.not_covBy_mirroredTypeD_of_mid_descent_counterexample` exhibits $\tau = 415263 \in D_3 \le \mathfrak{S}_6$ and $\sigma = \tau (s_3 s_2 s_4 s_3) = 426153 \in D_3$, for which $\tau_3 = 5 > 2 = \tau_4$ ($3 \in \mathrm{Des}_{\mathfrak{S}_6}(\tau)$), yet $\tau \lessdot \sigma$ rather than $\sigma \lessdot \tau$ in the weak order of $D_3$ because $\tau_2 = 1 < 2 = \tau_4$.
  - Repaired characterization: `Papers.arxiv_2403_07989.covBy_mirroredTypeD_iff` proves the sharp right-weak cover equivalence on `mirroredTypeDSubgroup n` ($n \ge 2$) with $\tau_{n-1} > \tau_{n+1}$ in the fork branch and $s_i s_{2n - i}$ in the swap branch.

## Source & Attribution

- **Title**: *Boolean intervals in the weak Bruhat order of a finite Coxeter group*
- **Author(s)**: Ben Adenbaum, Jennifer Elder, Pamela E. Harris, J. Carlos Martínez Mori
- **Copyright**: Copyright © 2024 Ben Adenbaum, Jennifer Elder, Pamela E. Harris, J. Carlos Martínez Mori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07989 (`arXiv:2403.07989v1`, submitted 2024-03-12); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, and corollaries across Sections 1–4 of `arXiv:2403.07989v1` are formalized under standard Lean axioms inside `namespace Papers.arxiv_2403_07989`:

1. **General Coxeter groups (Sections 1 & 2)**:
   - Boolean intervals `[v, w]` in the right weak order `cs.RightWeak` of an arbitrary Coxeter system `(W, S)` (`IsBooleanRightWeakIntervalOfRank`, `IsBooleanRightWeakInterval`), together with Tenner's characterization of Boolean intervals as products of commuting simple reflections (`isBooleanRightWeakIntervalOfRank_iff_exists_indepProd`, `isBooleanRightWeakInterval_iff_exists_indepProd`).
   - Characterization of Boolean intervals via `supp(v⁻¹ w) ∩ Des(v) = ∅` (Theorem 1.1), the bijection between Boolean intervals above `v` and independent sets of the induced Coxeter subgraph `Γ_W[S \ Des(v)]` (Theorem 1.2), and the global enumeration `i_k(Γ_W) · |W| / 2^k` of rank-`k` Boolean intervals in finite Coxeter groups (Corollary 1.3).
2. **Classical Coxeter groups `A_n`, `C_n`, and `D_n` (Section 3)**:
   - Independent-set enumerations on path graphs `P_n`, cycle graphs `C_m`, and the forked Coxeter graph `Γ_{D_n}` (Lemmas 3.3, 3.12, and 3.14), together with component decompositions for arbitrary induced subgraphs.
   - Specializations of the local and global Boolean interval counts to `A_n` (`Equiv.Perm (Fin (n + 1))` via `TauCeti.permCoxeterSystem`, Theorem 3.2 and Corollary 3.4, plus Tenner's single-generator product of two Fibonacci numbers), `C_n` (on both `SignedPerm n` and the subgroup `mirroredSubgroup n` of mirrored permutations in `Equiv.Perm (Fin (2 * n))`, Theorems 3.6 & 3.8 and Corollary 3.9), and `D_n` (constructing the Coxeter system on `SignedPerm.typeDSubgroup n` via the strong exchange condition and transporting it to the even-mirrored subgroup `mirroredTypeDSubgroup n`, Theorems 3.13 & 3.15 and Corollary 3.16).
   - Closed-form rational expressions for the bivariate (`MvPowerSeries (Fin 2) ℚ`) and univariate (`PowerSeries ℚ`) exponential generating functions in types `C_n` (Corollaries 3.10 & 3.11) and `D_n` (Corollaries 3.17 & 3.18).
3. **Affine Coxeter groups `Ã_n`, `B̃_n`, `C̃_n`, and `D̃_n` (Section 4)**:
   - Local Boolean interval enumerations above any element `v` for all four infinite irreducible affine families defined via their Coxeter diagrams on `Fin (n + 1)` (Corollaries 4.1–4.4), involving products of Fibonacci numbers, companion Lucas numbers (`Nat.lucas`), and the type-`D` sequence `d_n` (`typeDSeq`).

Two minor index/descent notes in the display formulas describing right-weak covers on mirrored permutations (Equations (3) and (5), which do not affect any theorem, lemma, corollary, or generating function in the paper) are recorded in `## Formalization Notes`.

## Module Structure

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_07989/WeakBooleanInterval.lean` | Sections 1 & 2 | Definition 2.1 (`commute_simple_iff_not_adj`), Tenner's characterization, Theorem 1.1 (`support_inv_mul_inter_rightDescentSet_eq_empty`, `isBooleanRightWeakIntervalOfRank_mul_indepProd`), Theorem 1.2 (`booleanRightWeakAboveEquivIndepSet`), Corollary 1.3 (`natCard_booleanRightWeakIntervalOfRank`, `ratCast_natCard_booleanRightWeakIntervalOfRank`) |
| `Papers/arxiv_2403_07989/GraphIndepCount.lean` | Sections 3.1, 3.3 & 4 | `indepTotalCard`, `indepCardOfSize`, Lemma 3.3 (`card_indepSetFinset_pathGraph`), cycle-graph Lucas counts (`indepTotalCard_cycleGraph`), `typeDCoxeterMatrix`, `typeDSeq`, `combChoose`, Lemma 3.12 (`indepTotalCard_typeDCoxeterGraph`), Lemma 3.14 (`card_indepSetFinset_typeDCoxeterGraph`), `indepTotalCard_induce_typeDCoxeterGraph` |
| `Papers/arxiv_2403_07989/ClassicalAC.lean` | Sections 3.1 & 3.2 | Theorem 3.2 (`natCard_isBooleanRightWeakInterval_permCoxeterSystem`), Corollary 3.4 (`natCard_booleanRightWeakIntervalOfRank_permCoxeterSystem`), `mirroredSubgroup`, `mirroredTypeCCoxeterSystem`, `covBy_mirroredTypeC_iff`, Theorem 3.6 (`natCard_isBooleanRightWeakInterval_mirroredTypeC`), Theorem 3.8 (`natCard_booleanRightWeakIntervalOfRank_typeCSignedPerm`), Corollaries 3.9–3.11 (`typeCRankEGF_eq`, `typeCTotalEGF_eq`) |
| `Papers/arxiv_2403_07989/ClassicalDCoxeter.lean` | Section 3.3 | `typeDInvCount`, `typeDSimple`, `orderOf_typeDSimple_mul_typeDSimple`, `typeDCoxeterSystem`, `typeDCoxeterSystem_length`, right-descent characterizations on `SignedPerm.typeDSubgroup n` |
| `Papers/arxiv_2403_07989/ClassicalD.lean` | Section 3.3 | `mirroredTypeDSubgroup`, `mirroredTypeDCoxeterSystem`, `covBy_mirroredTypeD_iff`, Theorem 3.13 (`natCard_booleanIntervalsAbove_typeD`), Theorem 3.15 (`ratCast_typeDRankCount_eq`, `natCard_booleanRightWeakIntervalOfRank_typeD`), Corollaries 3.16–3.18 (`natCard_covBy_typeD`, `typeDRankEGF_eq`, `typeDTotalEGF_eq`) |
| `Papers/arxiv_2403_07989/Affine.lean` | Section 4 | `affineACoxeterMatrix`, `affineBCoxeterMatrix`, `affineCCoxeterMatrix`, `affineDCoxeterMatrix`, Corollaries 4.1–4.4 (`affineA_natCard_booleanAbove_of_ne_one`, `affineA_natCard_booleanAbove_one`, `affineB_natCard_booleanAbove`, `affineC_natCard_booleanAbove`, `affineD_natCard_booleanAbove_of_ne_one`, `affineD_natCard_booleanAbove_one`) |
| `Papers/arxiv_2403_07989.lean` | Umbrella | Re-exports all six modules above |
