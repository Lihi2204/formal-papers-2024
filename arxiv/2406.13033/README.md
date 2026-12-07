# Arrival of Information at a Target Set in a Network (`arxiv-2406.13033`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, **standard Lean axioms** Lean 4 (`v4.36.0`, `module` system) formalization of Karl Petersen and Ibrahim Salama, *"Arrival of information at a target set in a network"* (`arXiv:2406.13033` v3, `Arrival2025_03_14.tex`).

## Formalization Notes

Formalization notes identified while formalizing Karl Petersen and Ibrahim Salama,
*"Arrival of information at a target set in a network"*
(`Arrival2025_03_14.tex`).

### Note 1: Observation (2) Omits Row-and-Column Essentiality

1. **Source location**: `Arrival2025_03_14.tex`, Section 2, Observation (2): *"If $A \in P(k,n)$ for some $k \geq 1$, then $A^n > 0$, so that $A$ is primitive."*
2. **Counterexample explanation**: Let $A = \begin{bmatrix} 1 & 0 \\ 1 & 0 \end{bmatrix}$ (`Papers.arxiv_2406_13033.sinkColMatrix` on `Fin 2`). Every row has entry `1` in column `0`, so $A$ is row-essential and `treeShift k A` is nonempty (`lam := fun _ ↦ 0` is always valid). Every directed edge forces the child label to be `0`, so for every $k \ge 1$ and $n \ge 1$ and every starting symbol $i \in \{0, 1\}$, `arrivalSet A [] (treeLevel k n) i = {fun _ ↦ 0}`, giving `IsFair sinkColMatrix k n` ($A \in P(k, n)$). Yet column `1` of $A$ is zero, so `(A ^ n) 0 1 = 0` for all $n \ge 1$ and $A$ is not primitive (`¬ IsPrimitiveNat`). Even adding row-essentiality alone is insufficient; both row-essentiality and column-essentiality are required.
3. **Lean 4 counterexample and formalization**: [`Papers.arxiv_2406_13033.erratum_obs2_sinkColMatrix_counterexample`](Papers/arxiv_2406_13033/Basic.lean#L646-L686) (`Papers/arxiv_2406_13033/Basic.lean`).
4. **Amended Lean theorems**: [`Papers.arxiv_2406_13033.pow_pos_of_isFair_of_essential_ring`](Papers/arxiv_2406_13033/Basic.lean#L717-L724), [`Papers.arxiv_2406_13033.isPrimitive_of_isFair_of_essential_ring`](Papers/arxiv_2406_13033/Basic.lean#L728-L752), [`Papers.arxiv_2406_13033.natPow_pos_of_isFair_of_essential`](Papers/arxiv_2406_13033/Basic.lean#L757-L762), and [`Papers.arxiv_2406_13033.isPrimitiveNat_of_isFair_of_essential`](Papers/arxiv_2406_13033/Basic.lean#L766-L780) add row-and-column essentiality (`∀ i, ∃ j, 0 < A i j` and `∀ j, ∃ i, 0 < A i j`) and prove $A^n > 0$ and primitivity for both ordered rings and `ℕ`.

### Note 2: Finite-Tree Replacement vs. Infinite-Tree Arrival Sets Omits Row-Essentiality

1. **Source location**: `Arrival2025_03_14.tex`, Section 3, remark immediately following Definition 3.1: *"Thus $i \Rightarrow_n j$ means that $\mathcal{A}(i, \epsilon, L_n) \subseteq \mathcal{A}(j, \epsilon, L_n)$."*
2. **Counterexample explanation**: Definition 3.1 defines $i \Rightarrow_n j$ (`CanReplaceAt`) in terms of finite allowed labelings of $\Delta_n$, whereas Definition 2.1 defines $\mathcal{A}(i, \epsilon, L_n)$ (`arrivalSet`) via infinite allowed labelings $\lambda \in X_A$ of the full infinite tree $\tau$. When $A$ is not row-essential, a finite labeling on $\Delta_n$ may fail to extend to $X_A$. On $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ (`SymbolicDynamics.FullShift.sinkMarkovMatrix` on `Bool`, where `false` moves only to `true` and `true` is a sink), `X_A = ∅`, so `arrivalSet A [] (treeLevel 2 1) false ⊆ arrivalSet A [] (treeLevel 2 1) true` holds vacuously (`∅ ⊆ ∅`). On height `1`, however, labeling the root `false` and level `1` by `true` is valid on $\Delta_1$, while no valid $\Delta_1$-labeling has root `true`, giving a counterexample to `CanReplaceAt A 2 1 false true`.
3. **Lean 4 counterexample and formalization**: [`Papers.arxiv_2406_13033.erratum_eq246_sinkMarkovMatrix_counterexample`](Papers/arxiv_2406_13033/Relations.lean#L305-L329) (`Papers/arxiv_2406_13033/Relations.lean`).
4. **Amended Lean theorems**: [`Papers.arxiv_2406_13033.finiteFollowerSet_eq_arrivalSet_of_essential`](Papers/arxiv_2406_13033/Relations.lean#L269-L277), [`Papers.arxiv_2406_13033.canReplaceAt_iff_arrivalSet_subset_of_essential`](Papers/arxiv_2406_13033/Relations.lean#L282-L288), and [`Papers.arxiv_2406_13033.isFair_iff_forall_canReplaceAt_of_essential`](Papers/arxiv_2406_13033/Relations.lean#L291-L299) establish the equivalence unconditionally for `finiteFollowerSet` ($\mathcal{F}_n$) and under row-essentiality for `arrivalSet` and `IsFair`.

### Note 3: Piecewise Definition of $\hat{A}_i$ in Proposition 3.6 and Remark 3.7 Fail Under Source/Target Overlap

1. **Source location**: `Arrival2025_03_14.tex`, Section 3, Proposition 3.6 (including Equation (3.4) for $\hat{A}_i$ and the claim $\hat{A}_i(b_m) = 1$) and Remark 3.7 (sequential move-order independence).
2. **Counterexample explanation**:
   - **3a (Piecewise $\hat{A}_i$ overwrite)**: Equation (3.4) puts $\hat{A}_i(c) = 0$ if $c = a_m$ for some $m$ *before* $\hat{A}_i(c) = 1$ if $c = b_m$ for some $m$. Whenever $\{a_m\} \cap \{b_m\} \neq \emptyset$, the claim $\hat{A}_i(b_m) = 1$ in the proof of Proposition 3.6 fails (and a position can be cleared after being set to `1`). Let $A = \begin{bmatrix} 1 & 1 & 0 \\ 1 & 1 & 0 \\ 0 & 0 & 1 \end{bmatrix}$ (`erratumSeveralMatrix` on `Fin 3`), `i = 0`, `j = 2`, `a = ![0, 1]`, `b = ![1, 0]`, `k = 2`, `n = 1`. Every pair satisfies $a_m \neq b_m$, $a_m \Rightarrow_1 b_m$, $A_0(a_m) = 1$, $A_0(c) \le A_2(c)$ for $c \notin \{0, 1\}$, and `multiMoveRow A 0 a b = [0, 0, 0] ≤ [0, 0, 1] = A_2`. Yet no allowed labeling of $\Delta_2$ with root `2` matches a constant-`0` labeling on $L_2$, so `¬ CanReplaceAt erratumSeveralMatrix 2 2 0 2`.
   - **3b (Sequential single-move order dependence, Remark 3.7)**: On the same matrix `erratumSeveralMatrix` (`i = 0`, `a = ![0, 1]`, `b = ![1, 0]`), applying single elementary moves `(0, 1)` then `(1, 0)` from $A_0 = [1, 1, 0]$ yields `[1, 0, 0]`, whereas applying `(1, 0)` then `(0, 1)` yields `[0, 1, 0]`, and neither agrees with `multiMoveRow erratumSeveralMatrix 0 a b = [0, 0, 0]`.
3. **Lean 4 counterexample and formalization**: [`Papers.arxiv_2406_13033.erratum_prop_several_overlap_counterexample`](Papers/arxiv_2406_13033/Relations.lean#L584-L630) and [`Papers.arxiv_2406_13033.erratum_prop_several_sequential_order_counterexample`](Papers/arxiv_2406_13033/Relations.lean#L809-L855) (`Papers/arxiv_2406_13033/Relations.lean`).
4. **Amended Lean theorems**: [`Papers.arxiv_2406_13033.canReplaceAt_succ_of_multiMoveRow`](Papers/arxiv_2406_13033/Relations.lean#L636-L657), [`Papers.arxiv_2406_13033.foldSingleMoves_perm_of_disjoint`](Papers/arxiv_2406_13033/Relations.lean#L732-L741), [`Papers.arxiv_2406_13033.foldSingleMoves_eq_multiMoveRow_of_perm`](Papers/arxiv_2406_13033/Relations.lean#L746-L767), and [`Papers.arxiv_2406_13033.foldSingleMoves_ofFn_perm_eq_multiMoveRow`](Papers/arxiv_2406_13033/Relations.lean#L772-L802) repair Proposition 3.6 and Remark 3.7 under the disjointness hypothesis `∀ m₁ m₂, a m₁ ≠ b m₂`; alternatively, Proposition 3.8 ([`canReplaceAt_succ_of_multiFollower`](Papers/arxiv_2406_13033/Relations.lean#L860-L871) and [`finiteFollowerSet_succ_subset_of_multiFollower`](Papers/arxiv_2406_13033/Relations.lean#L876-L884)) directly assumes `A j (b m) = 1` without $\hat{A}_i$ and holds without disjointness or `a m ≠ b m`.

### Note 4: Lemma 5.2, Proposition 5.4 (1), Converse of Proposition 4.2, and Theorem 5.6 Omit Row-Essentiality

1. **Source location**: `Arrival2025_03_14.tex`, Section 4 (Proposition 4.2 converse) and Section 5 (Lemma 5.2, Proposition 5.4 (1), Theorem 5.6).
2. **Counterexample explanation**:
   - **4a (Lemma 5.2)**: If a symbol lacks an allowed follower, an allowed labeling $\Lambda$ of $\Delta_n^i$ can avoid the dead symbol on all interior levels while every full labeling $\Lambda^*$ of $\Delta_n^i$ is forced to place a child there with no valid completion. On `erratumSwitchMatrix = [[0, 1, 1], [0, 0, 0], [0, 0, 1]]` (`s_A = 2 ≤ k = 2`), `lam := fun x ↦ if x = [] then 0 else 2` is valid on $\Delta_2^0$, yet no full labeling of $\Delta_2^0$ exists because any such labeling must assign child `1` on level `1` where symbol `1` has no allowed follower.
   - **4b (Proposition 5.4 (1), Proposition 4.2 converse, Theorem 5.6)**: On `SymbolicDynamics.FullShift.sinkMarkovMatrix` with `k = 2 ≥ s_A = 1`, `n = 1`, `i = false`, `j = true`, no labeling of $\Delta_2^{\text{false}}$ is valid (`lam [0]` must be `true`, leaving no valid label at `[0, 0]`). Hence `CanReplaceAt sinkMarkovMatrix 2 2 false true` holds vacuously (and has degree `2`, since `false ⇒_1 true` fails), yet `true` has no allowed follower at all (`¬ ∃ b, 0 < A true b`), and `relMatrix sinkMarkovMatrix m false true = 0` for all `m : ℕ` (so Theorem 5.6 fails to discover `false ⇒_2 true`).
3. **Lean 4 counterexample and formalization**: [`Papers.arxiv_2406_13033.erratum_lem_switch_counterexample`](Papers/arxiv_2406_13033/SwitchReplace.lean#L1394-L1417) and [`Papers.arxiv_2406_13033.erratum_prop_n_and_thm_disc_counterexample`](Papers/arxiv_2406_13033/SwitchReplace.lean#L1423-L1477) (`Papers/arxiv_2406_13033/SwitchReplace.lean`).
4. **Amended Lean theorems**: [`Papers.arxiv_2406_13033.exists_isFullLabeling_of_isZeroOne`](Papers/arxiv_2406_13033/SwitchReplace.lean#L187-L201), [`Papers.arxiv_2406_13033.exists_full_applySwitches_applyReplaces`](Papers/arxiv_2406_13033/SwitchReplace.lean#L1147-L1165), [`Papers.arxiv_2406_13033.canReplaceAt_succ_imp_of_maxRowSum_le`](Papers/arxiv_2406_13033/SwitchReplace.lean#L1189-L1231), [`Papers.arxiv_2406_13033.canReplaceAt_iff_relMatrix_pos`](Papers/arxiv_2406_13033/SwitchReplace.lean#L1257-L1269), [`Papers.arxiv_2406_13033.hasDegree_eq_height_of_maxRowSum_le`](Papers/arxiv_2406_13033/SwitchReplace.lean#L1301-L1305), [`Papers.arxiv_2406_13033.knownRelations_eq_biUnion_degreeSet`](Papers/arxiv_2406_13033/SwitchReplace.lean#L1310-L1324), and [`Papers.arxiv_2406_13033.isEventuallyFair_iff_forall_stabilized_pos`](Papers/arxiv_2406_13033/SwitchReplace.lean#L1339-L1348) add row-essentiality (`∀ a, ∃ b, 0 < A a b`) and prove the full decomposition and completeness equivalences.

### Note 5: Section 6 Matrix-Product Level Indexing and Row-Essentiality

1. **Source location**: `Arrival2025_03_14.tex`, Section 6 (*Matrix products*, Equation (6.1) and following paragraphs).
2. **Counterexample explanation**:
   - **5a (Matrix naming and product upper index)**: Section 6 defines $A_n$ ($n \ge 0$) to be the $|\Lambda_n| \times |\Lambda_{n+1}|$ `{0, 1}` matrix of transitions from $\Lambda_n$ to $\Lambda_{n+1}$. Consequently, for the Golden Mean shift $A = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$ (`SymbolicDynamics.FullShift.goldenMeanMarkovMatrix`) on `k = 2`, $A_0$ is already the $2 \times 4$ matrix `[[1, 1, 1, 1], [1, 0, 0, 0]]` (printed as "$A_1$" in Equation (6.1)), $A_1$ is $4 \times 16$ (printed as "$A_2$"), and the equation "$A_0 = A$" fails because $4 \neq 2$. Correspondingly, the text states that entries of $A_0 \cdots A_n$ count paths to $L_n$; in fact $\prod_{m=0}^{n-1} A_m$ (`levelProd A k n`) counts valid $\Delta_n$-labelings to $L_n$, whereas $A_0 \cdots A_n$ (`levelProd A k (n + 1)`) maps into $\Lambda_{n+1}$ (on `goldenMeanMarkovMatrix`, `levelProd ... 2 2` reaches the 16 configurations on $L_2$, giving `4` from root `false` to `fun _ ↦ false` and `1` from root `true` to `fun _ ↦ false`).
   - **5b (Row-essentiality for "identical mod 0" equivalence)**: The implication from identical row supports of `levelProd A k n` to $A \in P(k, n)$ holds unconditionally, whereas the converse fails without row-essentiality: `sinkMarkovMatrix` is vacuously in $P(2, 1)$ (`treeShift 2 sinkMarkovMatrix = ∅`), yet row `false` of `levelProd sinkMarkovMatrix 2 1` is `1` at `fun _ ↦ true` while row `true` is `0`.
3. **Compiling Lean witnesses / disproofs**: [`Papers.arxiv_2406_13033.erratum_sec6_matrix_products_index_witness`](Papers/arxiv_2406_13033/Examples.lean#L900-L962) (`Papers/arxiv_2406_13033/Examples.lean`) and [`Papers.arxiv_2406_13033.erratum_matrix_products_essential_counterexample`](Papers/arxiv_2406_13033/MatrixProducts.lean#L632-L659) (`Papers/arxiv_2406_13033/MatrixProducts.lean`).
4. **Amended Lean theorems**: [`Papers.arxiv_2406_13033.levelProd_apply_eq_card`](Papers/arxiv_2406_13033/MatrixProducts.lean#L440-L473), [`Papers.arxiv_2406_13033.isFair_of_levelProd_same_support`](Papers/arxiv_2406_13033/MatrixProducts.lean#L538-L592), [`Papers.arxiv_2406_13033.isFair_iff_levelProd_same_support_of_essential`](Papers/arxiv_2406_13033/MatrixProducts.lean#L523-L533), and [`Papers.arxiv_2406_13033.isComplete_iff_forall_levelProd_pos`](Papers/arxiv_2406_13033/MatrixProducts.lean#L608-L625).

## Source & Attribution

- **Title**: *Arrival of information at a target set in a network*
- **Author(s)**: Karl Petersen, Ibrahim Salama
- **Copyright**: Copyright © 2025 Karl Petersen, Ibrahim Salama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13033 (`arXiv:2406.13033v3`); DOI: https://doi.org/10.1007/s00605-025-02066-1; Monats. f. Math., March 2025, https://rdcu.be/eduK4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For a finite alphabet $D$ and a nonnegative transition matrix $A : \text{Matrix } D\ D\ R$ (reduced without loss of generality to its $\{0, 1\}$-support matrix), valid nearest-neighbor labelings of the regular $k$-tree `List (Fin k)` form the tree shift `treeShift k A`. Placing symbol $i \in D$ at vertex $v_0$ determines the arrival set $\mathcal{A}(i, v_0, \mathcal{T})$ on any target set $\mathcal{T}$; $A$ is $(\epsilon, L_n)$-fair ($A \in P(k, n)$, `IsFair A k n`) when all initial symbols share the same arrival set on level $n$, and complete ($A \in P^*(k, n)$, `IsComplete A k n`) when every configuration on $L_n$ is achievable from every root symbol.

The paper introduces a height-indexed replacement relation $i \Rightarrow_n j$ (`CanReplaceAt A k n i j`) on finite trees $\Delta_n$, associates a degree `HasDegree A k n i j` and an iterative relation matrix $R_n = \text{relMatrix } A\ n$ starting from $R_0 = I$, and proves:
1. **Soundness**: every discovered relation in round $n$ gives $i \Rightarrow_n j$, so degree $\le$ height (`degree_le_height`).
2. **Decomposition via replacements and switches** (Lemma 5.2): under row-essentiality and $k \ge s_A = \max_i |A_i|$, every valid labeling of $\Delta_n^i$ is produced from a full labeling (`IsFullLabeling`) via sibling subtree replacements followed by sibling subtree switches.
3. **Completeness & stabilization** (Theorem 5.6 & Section 6): under row-essentiality and $k \ge s_A$, `CanReplaceAt A k n i j ↔ 0 < relMatrix A n i j`, height equals degree, and stabilization within $|D|^2$ rounds yields an exact finite decision procedure for $A \in P(k)$.
4. **Benchmarks and matrix products**: complete machine verification of Examples 4.4–4.6, Figure 1 (Example 5.5), sharpness of $k \ge s_A$ (`exSmallKMatrix`, Example 5.7), and exact path counting via exponentially sized level-transition matrix products `levelProd`.

## Modules

- `Papers/arxiv_2406_13033.lean`: umbrella module importing the seven components below.
- [`Basic.lean`](Papers/arxiv_2406_13033/Basic.lean): trees, shifts, arrival sets, fairness/completeness classes $P(k, n), P^*(k, n), P(k), P^*(k)$, Section 2 observations (1)–(5), and Propositions 2.4 & 2.6.
- [`Relations.lean`](Papers/arxiv_2406_13033/Relations.lean): finite-tree validity, replacement relations, follower sets $\mathcal{F}_n$, Proposition 3.3, row-move criteria (Proposition 3.4, Remark 3.5, Proposition 3.6, Remark 3.7, Proposition 3.8, Remark 3.9), and Formalization Notes 2 & 3.
- [`Algorithm.lean`](Papers/arxiv_2406_13033/Algorithm.lean): degree/height definitions (Definition 4.1), evolving `relMatrix`, soundness (`degree_le_height`, Remark 4.3), forward Proposition 4.2, and $d^2$-round stabilization (`relMatrix_stabilizes_card_sq`).
- [`SwitchReplace.lean`](Papers/arxiv_2406_13033/SwitchReplace.lean): full labelings (Definition 5.1), subtree replacement/switch, Lemmas 5.2 & 5.3, Proposition 5.4, full Theorem 5.6, and Note 4 disproofs & repairs.
- [`MatrixProducts.lean`](Papers/arxiv_2406_13033/MatrixProducts.lean): level cardinalities, `levelTransition` & `levelProd`, exact path counts, Section 6 support criteria, $1$-tree primitivity criterion, and Note 5 row-essentiality counterexample.
- [`Examples.lean`](Papers/arxiv_2406_13033/Examples.lean): Examples 4.4–4.6, joint intended-domain non-vacuity witness for Theorem 5.6, `goldenMeanMarkovMatrix` level transitions, and Formalization Note 5 witnesses.
- [`Benchmarks.lean`](Papers/arxiv_2406_13033/Benchmarks.lean): Figure 1 (Example 5.5) realizations and Examples 2.5 & 5.7 sharpness benchmarks.

## Source-to-Lean Correspondence

| Source item (`Arrival2025_03_14.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Sec. 2 (Eqs. (2.1)–(2.3)): $L_n, \Delta_n, X_A, S(i), \lvert A_i \rvert, s_A$ | `treeLevel`, `treeBall`, `treeShift`, `supportMatrix`, `followerFinset`, `rowSum`, `maxRowSum` | Faithful (`Basic.lean`) |
| Definition 2.1 (Eq. (2.4)) | `arrivalSet` | Faithful (`Basic.lean`) |
| Definition 2.2: $(v_0, \mathcal{T})$-fair | `IsFairAt`, `IsCompleteAt` | Faithful (`Basic.lean`) |
| Definition 2.3: $P(k, n), P^*(k, n), P(k), P^*(k)$ | `IsFair`, `IsComplete`, `IsEventuallyFair`, `IsEventuallyComplete` | Faithful (`Basic.lean`) |
| Sec. 2, Obs. (1): $P^*(k, n) \subseteq P(k, n)$ | `isFair_of_isComplete` | Faithful (`Basic.lean`) |
| Sec. 2, Obs. (2): $A \in P(k, n) \implies A^n > 0$ / primitive | `erratum_obs2_sinkColMatrix_counterexample`, `pow_pos_of_isFair_of_essential_ring`, `isPrimitive_of_isFair_of_essential_ring`, `natPow_pos_of_isFair_of_essential`, `isPrimitiveNat_of_isFair_of_essential` | Repaired (Note 1, `Basic.lean`) |
| Sec. 2, Obs. (3): $P(k+1,n) \subseteq P(k,n) \subseteq P(k,n+1)$ | `isFair_of_isFair_succ_dim`, `isFair_succ_level_of_isFair` | Faithful (`Basic.lean`) |
| Sec. 2, Obs. (4): $A^n > 0$ & positive row $\implies A \in P(k, n+1)$ | `isComplete_succ_of_pow_pos_of_pos_row`, `isFair_succ_of_pow_pos_of_pos_row`, `isComplete_succ_of_natPow_pos_of_pos_row`, `isFair_succ_of_natPow_pos_of_pos_row` | Faithful / Strengthened (`Basic.lean`) |
| Sec. 2, Obs. (5): `[011\|100\|010]` $\notin P(2, n)$ | `obs5Matrix`, `not_isFair_obs5Matrix` | Faithful (`Basic.lean`) |
| Proposition 2.4 | `isEventuallyComplete_iff_exists_pos_row` | Faithful (`Basic.lean`) |
| Example 2.5 | `no_pos_row_exSmallKMatrix`, `isComplete_exSmallKMatrix_two_two` | Faithful (`Benchmarks.lean`) |
| Proposition 2.6 | `isComplete_iff_isFair_and_forall_common_pred` | Faithful (`Basic.lean`) |
| Definition 3.1: $i \Rightarrow_n j, i \Rightarrow j$ | `IsAllowedSubtree`, `CanReplaceAt`, `CanReplace` | Faithful (`Relations.lean`) |
| Sec. 3 (remark after Def. 3.1): $\mathcal{A}(i) \subseteq \mathcal{A}(j)$ | `erratum_eq246_sinkMarkovMatrix_counterexample`, `canReplaceAt_iff_arrivalSet_subset_of_essential`, `isFair_iff_forall_canReplaceAt_of_essential` | Repaired (Note 2, `Relations.lean`) |
| Definition 3.2 & Eqs. (3.1)–(3.2) | `finiteFollowerSet`, `canReplaceAt_iff_finiteFollowerSet_subset` | Faithful (`Relations.lean`) |
| Proposition 3.3 | `canReplaceAt_le` | Faithful (`Relations.lean`) |
| Sec. 3: $A_i \le A_j \implies i \Rightarrow_1 j$ | `canReplaceAt_one_of_support_le`, `canReplaceAt_one_of_row_le` | Faithful (`Relations.lean`) |
| Proposition 3.4 & Remark 3.5 (Eq. (3.3)) | `singleMoveRow`, `canReplaceAt_succ_of_singleMoveRow` | Generalizes (`Relations.lean`) |
| Proposition 3.6 (Eq. (3.4)) | `multiMoveRow`, `erratum_prop_several_overlap_counterexample`, `canReplaceAt_succ_of_multiMoveRow` | Repaired (Note 3a, `Relations.lean`) |
| Remark 3.7 (sequential move-order) | `singleMoveVec`, `foldSingleMoves`, `foldSingleMoves_perm_of_disjoint`, `foldSingleMoves_eq_multiMoveRow_of_perm`, `foldSingleMoves_ofFn_perm_eq_multiMoveRow`, `erratum_prop_several_sequential_order_counterexample` | Repaired (Note 3b, `Relations.lean`) |
| Proposition 3.8 & Remark 3.9 | `canReplaceAt_succ_of_multiFollower`, `finiteFollowerSet_succ_subset_of_multiFollower`, `canReplaceAt_succ_of_row_le` | Faithful (`Relations.lean`) |
| Definition 4.1 | `HasDegree`, `degreeSet`, `hasDegree_zero_iff`, `hasDegree_one_iff_isZeroOne` | Faithful (`Algorithm.lean`) |
| Sec. 4 Alg.: $R_n, \mathcal{K}_n$, height | `relMatrix`, `knownRelations`, `HasHeight`, `relMatrix_one_pos_iff_isZeroOne` | Faithful (`Algorithm.lean`) |
| Proposition 4.2 (forward & converse) | `knownRelations_succ_of_forall_follower` (`Algorithm.lean`), `relMatrix_succ_pos_iff_canReplaceAt_succ`, `erratum_prop_n_and_thm_disc_counterexample` (`SwitchReplace.lean`) | Repaired (Note 4) |
| Remark 4.3: degree $\le$ height | `degree_le_height`, `canReplaceAt_of_relMatrix_pos` | Faithful (`Algorithm.lean`) |
| Example 4.4 | `ex1Matrix`, `ex1R4Matrix`, `relMatrix_ex1Matrix_four`, `relMatrix_ex1Matrix_of_ge_four`, `ex1Matrix_hasHeight_of_ne`, `ex1Matrix_hasDegree_of_ne`, `ex1Matrix_isFair`, `ex1Matrix_not_isFair`, `thm_disc_intended_domain_nonvacuity` | Faithful (`Examples.lean`) |
| Example 4.5 (Eq. (4.1)) | `ex2Matrix`, `ex2R5Matrix`, `ex2R6Matrix`, `relMatrix_ex2Matrix_five`, `relMatrix_ex2Matrix_six`, `ex2Matrix_hasDegree_of_ne`, `ex2Matrix_isFair`, `ex2Matrix_not_isFair` | Faithful (`Examples.lean`) |
| Example 4.6 | `ex3Matrix`, `ex3R2Matrix`, `relMatrix_ex3Matrix_two`, `relMatrix_ex3Matrix_of_ge_two`, `ex3Matrix_not_isEventuallyFair`, `ex3Matrix_pow_seven_pos`, `ex3Matrix_isComplete_one_seven` | Faithful (`Examples.lean`) + `isComplete_one_of_pow_pos` (`MatrixProducts.lean`) |
| Definition 5.1 (Eq. (5.2)) | `IsFullLabeling`, `isFullLabeling_iff_image_eq_followerFinset`, `exists_isFullLabeling_of_isZeroOne` | Faithful (`SwitchReplace.lean`) |
| Sec. 5 ops: $R(x, y), S(x, y)$ | `subtreeReplace`, `subtreeSwitch`, `applyReplaces`, `applySwitches` | Faithful (`SwitchReplace.lean`) |
| Lemma 5.2 | `erratum_lem_switch_counterexample`, `applySwitches_applyReplaces_of_isFullLabeling`, `exists_full_applySwitches_applyReplaces` | Repaired (Note 4a, `SwitchReplace.lean`) |
| Lemma 5.3 | `agree_on_level_subtreeReplace`, `agree_on_level_subtreeSwitch`, `agree_on_level_applyReplaces`, `agree_on_level_applySwitches` | Faithful (`SwitchReplace.lean`) |
| Proposition 5.4 (Eq. (5.3)) | `canReplaceAt_succ_imp_of_maxRowSum_le`, `canReplaceAt_succ_of_forall_pos`, `canReplaceAt_succ_iff_followerFinset`, `erratum_prop_n_and_thm_disc_counterexample` | Repaired (Note 4b, `SwitchReplace.lean`) |
| Figure 1 & Example 5.5 | `figLamStar`, `figLamOne`, `figLam`, `figSwitches`, `isFullLabeling_figLamStar`, `applySwitches_figSwitches_figLamStar`, `applySwitches_figSwitches_figLamOne` | Faithful (`Benchmarks.lean`) |
| Theorem 5.6 | `erratum_prop_n_and_thm_disc_counterexample`, `canReplaceAt_iff_relMatrix_pos`, `relMatrix_pos_of_canReplaceAt`, `hasDegree_iff_hasHeight_of_maxRowSum_le`, `hasDegree_eq_height_of_maxRowSum_le`, `knownRelations_eq_biUnion_degreeSet`, `isFair_iff_forall_relMatrix_pos` | Repaired (Note 4b, `SwitchReplace.lean`) |
| Example 5.7 (Eq. (5.4)) | `exSmallKMatrix`, `exSmallKMatrix_not_hasDegree_one`, `isComplete_exSmallKMatrix_two_two`, `canReplaceAt_exSmallKMatrix_two_two`, `exSmallKMatrix_round_skip_witness`, `exSmallKMatrix_not_isEventuallyFair` | Faithful (`Benchmarks.lean`) |
| Sec. 6 Computing time | `relMatrix_eq_of_succ_eq`, `relMatrix_stabilizes_card_sq` (`Algorithm.lean`), `isEventuallyFair_iff_forall_stabilized_pos` (`SwitchReplace.lean`) | Repaired (via Note 4b) |
| Sec. 6 Matrix products (Eq. (6.1)) | `card_treeLevel_fun`, `levelTransition`, `levelProd`, `levelProd_apply_eq_card`, `isFair_of_levelProd_same_support`, `isFair_iff_levelProd_same_support_of_essential`, `isComplete_iff_forall_levelProd_pos`, `erratum_matrix_products_essential_counterexample` (`MatrixProducts.lean`), `levelTransition_goldenMean_zero`, `erratum_sec6_matrix_products_index_witness` (`Examples.lean`) | Repaired (Note 5) |
