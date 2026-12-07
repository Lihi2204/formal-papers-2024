# Products of Idempotents in Banach Algebras of Operators (`arXiv:2411.10118v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Products of Idempotents in Banach Algebras of
Operators* by Surender K. Jain, André Leroy, and Ajit Iqbal Singh (`arXiv:2411.10118v1`, `math.FA`,
15 November 2024). All definitions, intermediate lemmas, examples, and theorems live inside
`namespace Papers.arxiv_2411_10118` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms, external megatheorems, or conditional
conjecture hypotheses.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of Surender K.
Jain, André Leroy, and Ajit Iqbal Singh, *Products of Idempotents in Banach Algebras of Operators*
(`arXiv:2411.10118v1`, `main.tex`). For each item below, the
formalization in `namespace Papers.arxiv_2411_10118` includes both a machine-checked
counterexample on canonical Banach or Hilbert spaces satisfying all standing assumptions of the
paper and the corresponding amended statement.

---

### 1. Theorem 2.7 (`\label{rem:4}`, "Theorem D", `main.tex:481–484`) and Banach-Space Applications

- **Compiled statement**: For Banach spaces $X_1, X_2, X_3$ and bounded operators
  $U \in \mathcal{B}(X_1, X_3)$, $V \in \mathcal{B}(X_2, X_3)$, $\mathcal{R}(U) \subseteq \mathcal{R}(V)$
  if and only if $U = V W$ for some $W \in \mathcal{B}(X_1, X_2)$; in this case, there exists a
  unique $W_0 \in \mathcal{B}(X_1, X_2)$ satisfying $U = V W_0$ and $\mathcal{N}(U) = \mathcal{N}(W_0)$.
- **Mathematical note**:
  1. **Existence on general Banach spaces**: Douglas's range-inclusion theorem holds unconditionally
     on Hilbert spaces (R. G. Douglas, *Proc. Amer. Math. Soc.* **17** (1966), 413–415), where
     $\mathcal{N}(V)$ is automatically complemented by $\mathcal{N}(V)^\perp$. On general Banach
     spaces, bounded factorization $U = V W$ for every $U$ with $\mathcal{R}(U) \subseteq \mathcal{R}(V)$
     requires $\mathcal{N}(V)$ to be topologically complemented in $X_2$: taking $X_2 = \ell^\infty(\mathbb{N} \times \mathbb{Z})$,
     $Y = c_0(\mathbb{N} \times \mathbb{Z})$ (uncomplemented in $X_2$ by Phillips' theorem),
     $X_1 = X_3 = X_2 / Y$, $U = I_{X_2 / Y}$, and $V : X_2 \to X_2 / Y$ the quotient map gives
     $\mathcal{R}(U) = X_3 = \mathcal{R}(V)$, while any bounded $W$ with $V W = I_{X_2 / Y}$ would
     yield a continuous linear projection $I_{X_2} - W V$ onto $Y$. The same complemented-kernel
     hypothesis is needed where Theorem D is invoked on general Banach spaces in Theorem 4.2(i)(a),
     (ii)(a) (`\label{cor:1}`, `main.tex:1089–1112`), Theorem 4.3 (`\label{tm:3}`, `main.tex:1163`),
     and Theorem 4.8(i) (`\label{tm:9}`, `main.tex:1434`, including when $\mathcal{N}(T_1) \ne \{0\}$
     on $((\ell^\infty / c_0) \times \mathbb{C}) \times \ell^\infty$).
  2. **Uniqueness condition**: Even on Hilbert spaces (e.g. $X_1 = X_2 = X_3 = \mathbb{C}^2$), the
     conditions $U = V W_0$ and $\mathcal{N}(U) = \mathcal{N}(W_0)$ alone do not determine $W_0$
     uniquely unless $\mathcal{R}(W_0)$ is constrained to lie in a fixed topological complement $M$
     of $\mathcal{N}(V)$ (such as $\mathcal{N}(V)^\perp$ in the Hilbert setting): for
     $U = V = \mathrm{diag}(1, 0)$ on $\mathbb{C}^2$, both $W_0 = \mathrm{diag}(1, 0)$ and
     $W_0' = \begin{bmatrix} 1 & 0 \\ 1 & 0 \end{bmatrix}$ satisfy $U = V W$ and
     $\mathcal{N}(W) = \mathcal{N}(U)$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2411_10118.not_closedComplemented_c0TreeSub` and
    `Papers.arxiv_2411_10118.douglas_banach_existence_counterexample` (`DouglasFactorization.lean`)
  - `Papers.arxiv_2411_10118.douglas_uniqueness_without_range_compl_counterexample`
    (`DouglasFactorization.lean`)
  - `Papers.arxiv_2411_10118.banach_counterexample_upper_inspection_factorization` and
    `Papers.arxiv_2411_10118.banach_counterexample_uncomplemented_ker_block11`
    (`ProductsByInspection.lean`)
  - `Papers.arxiv_2411_10118.banach_counterexample_uncomplemented_ker_block12_with_ker_block11_ne_bot`
    (`ConsistencyConditions.lean`)
- **Amended statements in Lean**:
  - Banach case: `Papers.arxiv_2411_10118.range_le_iff_exists_comp_eq_of_closedComplemented_ker`,
    `Papers.arxiv_2411_10118.existsUnique_comp_eq_and_range_le_compl` (`DouglasFactorization.lean`),
    `Papers.arxiv_2411_10118.banach_upper_blockOp_factorization_of_range_le`,
    `Papers.arxiv_2411_10118.banach_lower_blockOp_factorization_of_range_le`,
    `Papers.arxiv_2411_10118.banach_localBlockRep_factorizations_of_range_le`
    (`ProductsByInspection.lean`), and
    `Papers.arxiv_2411_10118.uncountable_factorizations_of_range_le_of_closedComplemented_ker`
    (`ConsistencyConditions.lean`).
  - Hilbert case (unconditional): `Papers.arxiv_2411_10118.hilbert_range_le_iff_exists_comp_eq`,
    `Papers.arxiv_2411_10118.hilbert_existsUnique_comp_eq_and_range_le_orthogonal_ker`
    (`DouglasFactorization.lean`),
    `Papers.arxiv_2411_10118.hilbert_upper_blockOp_factorization_of_range_le`,
    `Papers.arxiv_2411_10118.hilbert_lower_blockOp_factorization_of_range_le`,
    `Papers.arxiv_2411_10118.hilbert_localBlockRep_factorizations_of_topDim_le`
    (`ProductsByInspection.lean`), and
    `Papers.arxiv_2411_10118.hilbert_uncountable_factorizations_of_range_le`
    (`ConsistencyConditions.lean`).

---

### 2. Section 3.1 Union Identity Over $\widehat{\mathcal{K}}$ (`main.tex:677`)

- **Compiled statement**: Following Theorem 3.3, line 677 notes that
  $\{\widetilde{\mathcal{E}_{\mathcal{K}}} : \mathcal{K} \in \widehat{\mathcal{K}}\}$ has union
  $\mathcal{E}$.
- **Mathematical note**: By Section 2.1(ii)(b) (`main.tex:222`), $\widehat{\mathcal{K}}$ consists of
  closed complemented subspaces $\mathcal{K}$ with $\{0\} \ne \mathcal{K} \ne X$. Since every
  $Q \in \widetilde{\mathcal{E}_{\mathcal{K}}}$ satisfies $\mathcal{R}(Q) \subseteq \mathcal{K} \subsetneq X$,
  the identity operator $I_X$ (which has $\mathcal{R}(I_X) = X$) cannot belong to
  $\bigcup_{\mathcal{K} \in \widehat{\mathcal{K}}} \widetilde{\mathcal{E}_{\mathcal{K}}}$. When
  $\dim X \ge 2$, the union over $\mathcal{K} \in \widehat{\mathcal{K}}$ equals
  $\mathcal{E} \setminus \{I_X\}$, while the union over all closed complemented subspaces equals
  $\mathcal{E}$.
- **Counterexample in Lean**:
  `Papers.arxiv_2411_10118.one_notMem_biUnion_properComplementedSubspaces_idempotentsRangeLe`
  (`RangeIndexedIdempotents.lean`).
- **Amended statements in Lean**:
  `Papers.arxiv_2411_10118.biUnion_properComplementedSubspaces_idempotentsRangeLe` and
  `Papers.arxiv_2411_10118.biUnion_closedComplemented_idempotentsRangeLe`
  (`RangeIndexedIdempotents.lean`).

---

### 3. Remarks 3.5(vi) (`main.tex:722–723`)

- **Compiled statement**: For a ring $R$ with $1$, $0 \ne a \in R$, and an idempotent $q \ne 1$ with
  $q' = 1 - q$, if $q a = 0$ (equivalently $a = q' a$) and $a = q' b$, then $c = b - a$ is a right
  annihilator of $q'$ and line 723 concludes: *"Indeed, we also get that $ii(a) \le 1 + ii(c)$."*
- **Mathematical note**: Since $a = q' b$ with $q' \in \mathcal{E}$, submultiplicativity of the
  idempotent index gives $ii(a) \le 1 + ii(b)$ (matching the operator application in Remark 3.13(i),
  `main.tex:985`), whereas the printed $ii(a) \le 1 + ii(c)$ for $c = b - a$ need not hold. Setting
  $b = a + q$ gives $c = b - a = q \ne 0$ with $(1 - q) c = 0$ and $ii(c) = 1$, while for a rank-$2$
  nilpotent Jordan operator $a \in \mathcal{F}$ on $\mathbb{C}^3$ annihilated on the left by a
  rank-$1$ projection $q$ one has $ii(a) = 3 > 2 = 1 + ii(c)$, and for the unilateral right shift
  $a$ on $\ell^2(\mathbb{N}, \mathbb{C})$ with $q = P_{\mathbb{C} e_0}$ one has
  $ii(a) = \infty > 2 = 1 + ii(c)$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2411_10118.exists_counterexample_remark_complement_annihilator_index`
    (`IdempotentIndexBounds.lean`)
  - `Papers.arxiv_2411_10118.exists_l2_counterexample_remark_complement_annihilator_index`
    (`IdempotentIndexBounds.lean`)
- **Amended statement in Lean**:
  `Papers.arxiv_2411_10118.ring_idempotent_complement_annihilator` (`IdempotentIndexBounds.lean`).

---

### 4. Remark 3.9(i) (`\label{rem:5}`, `main.tex:824–827`)

- **Compiled statement**: Idempotents $Q \in \mathcal{A}$ with $\mathcal{R}(Q) \supseteq \mathcal{L}$
  are given by $Q = \begin{bmatrix} T_1 & T_2 \\ T_3 & I_{\mathcal{L}} \end{bmatrix}$ satisfying
  $T_2 T_3 = T_1 (I_{\mathcal{K}} - T_1) = (I_{\mathcal{K}} - T_1) T_1$, $T_1 T_2 = 0$,
  $T_3 T_1 = 0$, and $T_3 T_2 = 0$.
- **Mathematical note**: Interchanging the roles of $\mathcal{K}$ and $\mathcal{L}$ from Lemma 3.2(i)
  also requires $T_2 = 0$: on $X = \mathcal{K} \oplus \mathcal{L}$, the inclusion
  $\mathcal{L} \subseteq \mathcal{R}(Q)$ together with $Q^2 = Q$ forces $Q|_L = I_{\mathcal{L}}$,
  so $T_2 = 0$ (and hence $T_1^2 = T_1$ and $T_3 T_1 = 0$). Without $T_2 = 0$, on $X = \mathbb{C}^2 =
  (\mathbb{C} \times \{0\}) \oplus (\{0\} \times \mathbb{C})$, the matrix
  $Q = \begin{bmatrix} 0 & 1 \\ 0 & 1 \end{bmatrix}$ satisfies all printed algebraic equations in
  Remark 3.9(i) and $Q^2 = Q$, yet $\mathcal{R}(Q) = \mathbb{C}(1, 1) \nsupseteq \{0\} \times \mathbb{C}$.
- **Counterexample in Lean**:
  `Papers.arxiv_2411_10118.exists_counterexample_remark_lower_range_eqns`
  (`IdempotentIndexBounds.lean`).
- **Amended statement in Lean**:
  `Papers.arxiv_2411_10118.isIdempotentElem_and_right_le_range_iff`
  (`IdempotentIndexBounds.lean`).

---

### 5. Theorem 3.12 (`\label{rem:17}`, `main.tex:905`) and Remark 3.13(i), (iii) (`main.tex:979–982, 998`)

- **Compiled statements**:
  1. Theorem 3.12 (`main.tex:905`) writes: *"Let $\mathcal{K} = \mathcal{R}(E_1)$, $\mathcal{L}$, a
     complement of $\mathcal{K}$, for instance $\mathcal{L} = \mathcal{N}(E_t)$, in $X$."*
  2. Remark 3.13(i) (`main.tex:979–982`) writes that right annihilators of
     $Q_B = \begin{bmatrix} I_{\mathcal{K}} & B \\ 0 & 0 \end{bmatrix}$ are given by
     $\begin{bmatrix} 0 & 0 \\ C & D \end{bmatrix}$.
  3. Remark 3.13(iii) (`main.tex:998`) writes, for $\mathcal{K}' \supseteq \mathcal{K}_1' =
     \overline{\mathcal{R}(T_{B,C,D})}$: *"For $\mathcal{K} \setminus \mathcal{K}' \ne \emptyset$
     we must have $(\mathcal{R}(T_1 - B C) + \mathcal{R}(T_2 - B D)) \ne \mathcal{K}$."*
- **Mathematical notes**:
  1. For a minimal factorization $T = E_1 \cdots E_t$ ($t \ge 2$), $\mathcal{N}(E_t)$ need not be a
     topological complement of $\mathcal{K} = \mathcal{R}(E_1)$ (whereas $\mathcal{N}(E_1)$ always
     complements $\mathcal{R}(E_1)$, and Theorem 3.12(i)–(iv) hold for *any* proper complement
     $\mathcal{L}$ of $\mathcal{K}$): on $\mathbb{C}^3$, taking $E_1 = \mathrm{diag}(1, 1, 0)$ and
     $E_2 = \begin{bmatrix} 1 & 0 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 1 \end{bmatrix}$ gives a minimal
     factorization $T = E_1 E_2 \in \mathcal{S}_2$ with
     $\mathcal{R}(E_1) \cap \mathcal{N}(E_2) = \{0\} \times \mathbb{C} \times \{0\} \ne \{0\}$ and
     $\mathcal{R}(E_1) + \mathcal{N}(E_2) = \mathbb{C}^2 \times \{0\} \ne \mathbb{C}^3$.
  2. Expanding $Q_B R = 0$ for $R = \begin{bmatrix} R_1 & R_2 \\ C & D \end{bmatrix}$ yields
     $R_1 + B C = 0$ and $R_2 + B D = 0$, so the right annihilators of $Q_B$ are precisely
     $\begin{bmatrix} -B C & -B D \\ C & D \end{bmatrix}$ (matching $T_{B,C,D}$ in line 983); when
     $(B C, B D) \ne (0, 0)$, $\begin{bmatrix} 0 & 0 \\ C & D \end{bmatrix}$ does not annihilate
     $Q_B$ on the right.
  3. The condition $\overline{\mathcal{R}(T_1 - B C) + \mathcal{R}(T_2 - B D)} \ne \mathcal{K}$ is
     *sufficient* for $\mathcal{K} \setminus \overline{\mathcal{R}(T_{B,C,D})} \ne \emptyset$ (since
     $p_{\mathcal{K}}(\mathcal{R}(T_{B,C,D})) = \mathcal{R}(T_1 - B C) + \mathcal{R}(T_2 - B D)$),
     but $\mathcal{R}(T_1 - B C) + \mathcal{R}(T_2 - B D) \ne \mathcal{K}$ is not *necessary*
     because $\mathcal{K} \cap \mathcal{R}(T_{B,C,D}) = \{ (T_1 - B C) k + (T_2 - B D) l:
     C k + D l = 0 \}$ imposes the lower-block constraint $C k + D l = 0$: on $\mathbb{C}^2 =
     \mathbb{C} e_0 \oplus \mathbb{C} e_1$ with $T = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$,
     $B = 0$, $C = 0$, and $D = 1$, $T_{B,C,D} = \begin{bmatrix} 0 & 1 \\ 0 & 1 \end{bmatrix}$ has
     closed complemented range $\mathcal{K}' = \mathbb{C}(e_0 + e_1)$ satisfying both
     $\mathcal{K}' \setminus \mathcal{K} \ne \emptyset$ and
     $\mathcal{K} \setminus \mathcal{K}' \ne \emptyset$, while
     $\mathcal{R}(T_1 - B C) + \mathcal{R}(T_2 - B D) = \mathcal{K}$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2411_10118.exists_minimal_factorization_not_isCompl_range_first_ker_last`
    (`LocalBlockTheory.lean`)
  - `Papers.arxiv_2411_10118.exists_localBlockIdemp_mul_lower_ne_zero` (`LocalBlockTheory.lean`)
  - `Papers.arxiv_2411_10118.exists_counterexample_remark_residual_range_diff_necessity`
    (`LocalBlockTheory.lean`)
- **Amended statements in Lean**:
  - `Papers.arxiv_2411_10118.minimal_factorization_isLocalBlockRep_and_idemp` and
    `Papers.arxiv_2411_10118.minimal_factorization_localBlockResidual` (`LocalBlockTheory.lean`)
  - `Papers.arxiv_2411_10118.localBlockIdemp_mul_eq_zero_iff` and
    `Papers.arxiv_2411_10118.localBlockIdemp_mul_eq_upper_iff_exists_localBlockResidual`
    (`LocalBlockTheory.lean`)
  - `Papers.arxiv_2411_10118.mem_inf_left_range_localBlockResidual_iff`,
    `Papers.arxiv_2411_10118.nonempty_left_diff_range_localBlockResidual_of_sup_ne_top`, and
    `Papers.arxiv_2411_10118.nonempty_left_diff_closure_range_localBlockResidual_of_closure_sup_ne_top`
    (`LocalBlockTheory.lean`)

---

### 6. Theorem 4.3(b) (`\label{tm:3}`, `main.tex:1151`)

- **Compiled statement**: Hypothesis (b) reads *"$\mathcal{K} \subset_e X$ so that there exists an
  injective $J \in \mathcal{B}(\mathcal{K}, \mathcal{L})$ with a closed range
  $\mathcal{L}_1 \in \widehat{\mathcal{K}}$ and a corresponding $J^* \in \mathcal{B}(\mathcal{L}, \mathcal{K})$
  with $J^* J = I_{\mathcal{K}}$."*
- **Mathematical note**: Since $\mathcal{K}$ is already a complemented subspace of $X = \mathcal{K} \oplus \mathcal{L}$,
  $\mathcal{K} \subset_e X$ holds automatically and does not imply the existence of an injective map
  $J : \mathcal{K} \to \mathcal{L}$. As indicated by the remainder of clause (b) (and the proof),
  the intended hypothesis is essential containment $\mathcal{K} \subset_e \mathcal{L}$ (in Hilbert
  spaces, $\dim \mathcal{K} \le \dim \mathcal{L}$). On $X = \mathbb{C}^3 = \mathcal{K} \oplus \mathcal{L}$
  with $\dim \mathcal{K} = 2$ and $\dim \mathcal{L} = 1$, $\mathcal{K} \subset_e X$ and
  $\mathcal{R}(T_2) \subseteq \mathcal{R}(T_1)$ hold, yet no injective $J \in \mathcal{B}(\mathcal{K}, \mathcal{L})$
  exists.
- **Counterexample in Lean**:
  `Papers.arxiv_2411_10118.hilbert_counterexample_essential_containment_in_ambient`
  (`ProductsByInspection.lean`).
- **Amended statements in Lean**:
  `Papers.arxiv_2411_10118.banach_localBlockRep_factorizations_of_range_le` and
  `Papers.arxiv_2411_10118.hilbert_localBlockRep_factorizations_of_topDim_le`
  (`ProductsByInspection.lean`).

---

### 7. Theorem 4.5($\beta$) (`\label{tm:MC}`, `main.tex:1365`)

- **Compiled statement**: For $0 \ne T \in \mathcal{A}$ with a nonzero left annihilator, part
  ($\beta$) states the converse to ($\alpha$): if $T \in \mathcal{E}^2$, then there exists a
  topological decomposition $X = \mathcal{K} \oplus \mathcal{L}$ with
  $\mathcal{K} \supseteq \mathcal{R}(T)$ satisfying the conditions of ($\alpha$), which assume
  $T_1 \ne I_{\mathcal{K}}$ (`main.tex:1302`).
- **Mathematical note**: Every nontrivial idempotent $T \in \mathcal{E}$ also belongs to
  $\mathcal{E}^2$ via $T = T \cdot T$. For $T = \mathrm{diag}(1, 0)$ on $\mathbb{C}^2$, any proper
  complemented subspace $\mathcal{K} \supseteq \mathcal{R}(T)$ in $\mathbb{C}^2$ must have
  $\dim \mathcal{K} = 1$ and hence $\mathcal{K} = \mathcal{R}(T)$, forcing $T_1 = I_{\mathcal{K}}$.
  The converse ($\beta$) holds with $T_1 \ne I_{\mathcal{K}}$ and $(C, D) \ne (0, 0)$ when
  $T \notin \mathcal{E}$ (i.e. $T \in \mathcal{S}_2$), and holds for all
  $T \in \mathcal{E}^2 \setminus \{0, I_X\}$ with a nonzero left annihilator upon omitting
  $T_1 \ne I_{\mathcal{K}}$ and $(C, D) \ne (0, 0)$.
- **Counterexample in Lean**:
  `Papers.arxiv_2411_10118.coordZeroProj_counterexample_localBlockRep_block11_ne_id`
  (`ConsistencyConditions.lean`).
- **Amended statements in Lean**:
  `Papers.arxiv_2411_10118.exists_isLocalBlockRep_localBlockResidual_of_mem_idempotentPow_two` and
  `Papers.arxiv_2411_10118.mem_idempotentIndexStratum_two_iff_exists_localBlockResidual` (requiring
  $T \notin \mathcal{E}$, i.e. $T \in \mathcal{S}_2$, and proving $T_1 \ne I_{\mathcal{K}}$ and
  $(C, D) \ne (0, 0)$), together with
  `Papers.arxiv_2411_10118.exists_isLocalBlockRep_localBlockResidual_of_mem_idempotentPow_two_any`
  (covering all $T \in \mathcal{E}^2 \setminus \{0, I_X\}$ with a nonzero left annihilator without
  requiring $T_1 \ne I_{\mathcal{K}}$) (`ConsistencyConditions.lean`).

---

### 8. Theorem 4.10(ii) (`\label{tm:12}`, `main.tex:1568–1570`)

- **Compiled statement**: Theorem 4.10(ii) prints the second factor as
  $E_2 = \begin{bmatrix} T_1 & T_2 (I_{\mathcal{L}} - D) \\ 0 & 0 \end{bmatrix}$ and states in (iv)
  that distinct idempotents $D$ from (i) produce distinct operators $E_2$.
- **Mathematical note**: As derived explicitly in Remark 4.11(iv)–(v) immediately below
  (`main.tex:1627, 1649, 1657`), the $(2, 2)$ block entry of $E_2$ is $D$ rather than $0$, i.e.
  $E_2 = \begin{bmatrix} T_1 & T_2 (I_{\mathcal{L}} - D) \\ 0 & D \end{bmatrix}$. With $(2, 2)$
  entry $0$, on $\mathbb{C}^3 = \mathbb{C} \oplus \mathbb{C}^2$ with $T_1 = 0$ and
  $T_2 (y_1, y_2) = y_1$, the matrix $\tilde{E}_2 = \begin{bmatrix} 0 & T_2 (I_{\mathcal{L}} - D) \\ 0 & 0 \end{bmatrix}$
  has $\tilde{E}_2^2 = 0 \ne \tilde{E}_2$ whenever $T_2 (I_{\mathcal{L}} - D) \ne 0$, and when
  $T_2 = 0$ all choices of $D$ collapse $\tilde{E}_2$ to $0$.
- **Counterexample in Lean**:
  `Papers.arxiv_2411_10118.exists_printed_zero_block22_counterexample`
  (`InvertibleAndIdempotentBlocks.lean`).
- **Amended statements in Lean**:
  `Papers.arxiv_2411_10118.idempotentSubker_factorizations`,
  `Papers.arxiv_2411_10118.uncountable_factorizations_of_idempotent_block`, and
  `Papers.arxiv_2411_10118.IsLocalBlockRep.uncountable_factorizations_of_idempotent_block`
  (`InvertibleAndIdempotentBlocks.lean`).

---

### 9. Example 4.12(i)(b) (`\label{eg:16}`, `main.tex:1759`)

- **Compiled statement**: In the setting where $C \in \mathcal{B}(\mathcal{K}, \mathcal{L})$ and
  $D \in \mathcal{B}(\mathcal{L})$ are invertible, Example 4.12(i)(b) states that if $\dim X = n$,
  then $n$ is even and $\mathrm{rank}(T) = n / 2$.
- **Mathematical note**: Invertibility of $C : \mathcal{K} \to \mathcal{L}$ forces
  $\dim \mathcal{K} = \dim \mathcal{L} = n / 2$ (so $n$ is even), and since
  $\mathcal{R}(T) \subseteq \mathcal{K}$, one always has $\mathrm{rank}(T) \le n / 2$, with equality
  when $T_1$ (equivalently $T_2 = T_1 C^{-1} D$) is invertible on $\mathcal{K}$. However,
  consistency condition `(C5)` ($T_1 C^{-1} = T_2 D^{-1}$) also holds for singular $T_1$: on
  $X = \mathbb{C}^4 = \mathbb{C}^2 \oplus \mathbb{C}^2$, taking $T_1 = \mathrm{diag}(2, 0) \ne I_{\mathcal{K}}$,
  $C$ the coordinate isomorphism, $D = 2 I_{\mathcal{L}} \ne I_{\mathcal{L}}$, and
  $T_2 = T_1 C^{-1} D$ satisfies all standing hypotheses of Example 4.12 while
  $\mathrm{rank}(T) = 1 < 2 = n / 2$.
- **Counterexample in Lean**:
  `Papers.arxiv_2411_10118.exists_invertible_blocks_rank_lt_half`
  (`InvertibleAndIdempotentBlocks.lean`).
- **Amended statement in Lean**:
  `Papers.arxiv_2411_10118.finrank_eq_and_even_and_rank_le_half_of_equiv`
  (`InvertibleAndIdempotentBlocks.lean`).

## Source & Attribution

- **Title**: *Products of Idempotents in Banach Algebras of Operators*
- **Author(s)**: Surender K. Jain, André Leroy, Ajit Iqbal Singh
- **Copyright**: Copyright © 2024 Surender K. Jain, André Leroy, Ajit Iqbal Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10118 (`arXiv:2411.10118v1`, formalized version `arXiv:2411.10118v1`, submitted 2024-11-15); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Carriers

The paper studies when a bounded linear operator $T \in \mathcal{A} = \mathcal{B}(X)$ on a Banach or
Hilbert space $X$ belongs to the semigroup $\mathcal{S}$ generated by the idempotents
$\mathcal{E} \subseteq \mathcal{B}(X)$, bounds its idempotent index $ii(T)$, and constructs explicit
(often uncountable) families of two-idempotent factorizations $T = E_1 E_2$ via local $2 \times 2$
block representations on topological direct sums $X = \mathcal{K} \oplus \mathcal{L}$.

Every statement is formulated on canonical upstream carriers from `Mathlib` and `PaperLib`:

- **Bounded linear operators and equivalences**: `X →L[ℂ] X` (`ContinuousLinearMap`),
  `X₁ →L[ℂ] X₂`, and `X ≃L[ℂ] Y` (`ContinuousLinearEquiv`), together with `IsIdempotentElem` and
  `Subsemigroup`.
- **Closed and complemented subspaces**: `Submodule ℂ X`, `IsClosed`, `Submodule.IsTopCompl`,
  `Submodule.ClosedComplemented`, `Submodule.projectionOntoL`, `Submodule.topologicalClosure`, and
  orthogonal complements `Kᗮ` on `InnerProductSpace ℂ H`.
- **Concrete operator-algebra models**: `EuclideanSpace ℂ (Fin n)`, `ℓ²(ℕ, ℂ)` (`lp`),
  `WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))`, `C(Set.Icc (0 : ℝ) 1, ℂ)` (`ContinuousMap`),
  `Matrix (Fin 2) (Fin 2) R`, and bounded/vanishing sequences on $\mathbb{N} \times \mathbb{Z}$.
- **Shared operator-theoretic prerequisites**: Hilbert-space Douglas factorization
  (`PaperLib.Analysis.InnerProductSpace.DouglasFactorization`), von Neumann regularity
  (`PaperLib.RingTheory.GeneralizedInverse.InnerInverse`), and complemented Banach subspace
  embeddings (`PaperLib.Analysis.BanachUniversality.Basic`).

Several statements in `arXiv:2411.10118v1` require refined hypotheses or block entries when stated
on general Banach spaces (most notably, Douglas range-inclusion factorization $U = V W$ in a Banach
space requires $\mathcal{N}(V)$ to be topologically complemented in $X_2$, whereas on Hilbert spaces
it holds unconditionally via $\mathcal{N}(V)^\perp$). In each such case, the formalization proves
both the refined Banach/Hilbert theorem and an explicit counterexample to the unrefined statement on
canonical spaces; see `## Formalization Notes` for a complete itemization.

## Module Map

| Module | Source Coverage (`arXiv:2411.10118v1`) | Summary |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2411_10118/Defs.lean) | Sections 2.1, 2.2, 3.1, 3.2 | Semigroups $\mathcal{E}, \mathcal{E}^t, \mathcal{S}, \mathcal{F}$, idempotent index $ii(T)$ and strata $\mathcal{S}_t$, left/right (idempotent) annihilators, topological dimension `topDim`, $\widehat{\mathcal{K}}$, $\mathcal{E}_{\mathcal{K}}, \widetilde{\mathcal{E}_{\mathcal{K}}}$, $2 \times 2$ block operators `blockOp`, and `IsLocalBlockRep`. |
| [`DouglasFactorization.lean`](Papers/arxiv_2411_10118/DouglasFactorization.lean) | Section 2.2, Theorem 2.7 | Complemented Banach Douglas factorization and uniqueness, unconditional Hilbert specialization, Whitley's proof of Phillips' theorem ($c_0 \subset \ell^\infty$ uncomplemented), and Banach existence/uniqueness counterexamples. |
| [`ComplementedSandwiches.lean`](Papers/arxiv_2411_10118/ComplementedSandwiches.lean) | Section 2.1, Prop. 2.1, Cor. 2.2; Section 2.2, Lemma 2.3 | Finite-dimensional and finite-codimensional complementedness, inner/outer complemented sandwiches, infinite towers, annihilator `TFAE` characterizations, and singular matrices on $\mathbb{C}^n$. |
| [`ShiftAndMatrixExamples.lean`](Papers/arxiv_2411_10118/ShiftAndMatrixExamples.lean) | Section 2.2, Remark 2.4, Examples 2.5 & 2.6 | Right/left shifts on $\ell^2(\mathbb{N}, \mathbb{C})$, harmonic diagonal non-regularity in $\mathcal{B}(\ell^2)$, closed subalgebra $M_2(C([0,1], \mathbb{C}))$ counterexample, and $2 \times 2$ matrix/block factorizations. |
| [`RangeIndexedIdempotents.lean`](Papers/arxiv_2411_10118/RangeIndexedIdempotents.lean) | Section 3.1, Lemmas 3.1–3.2, Theorem 3.3 | Complemented superspaces above $\overline{\mathcal{R}(T)}$, canonical idempotents $Q_B$ and residuals $T_{B,C,D}$, range/nullspace block classifications, right-zero semigroup $\mathcal{E}_{\mathcal{K}}$, bimodule $\widetilde{\mathcal{E}_{\mathcal{K}}}$, and union identities. |
| [`IdempotentIndexBounds.lean`](Papers/arxiv_2411_10118/IdempotentIndexBounds.lean) | Section 3.1, Def. 3.4, Remarks 3.5, Thm. 3.6, Lemma 3.7, Remarks 3.8–3.9 | Minimal idempotent factorizations, $\mathcal{S}_{s+t} \subseteq \mathcal{S}_s \mathcal{S}_t$, upper-triangular bound $ii(T) \le ii(T_1) + 1$ with strict-inequality witnesses, adjacent range incomparability, and transposed lower-range idempotents. |
| [`LocalBlockTheory.lean`](Papers/arxiv_2411_10118/LocalBlockTheory.lean) | Section 3.2, Def. 3.10, Remark 3.11, Thm. 3.12, Remark 3.13 | Right annihilators in local block representations, `topDim` closure/Hilbert-basis invariance, essential containment $\mathcal{K} \subset_e \mathcal{L}$, minimal residual operators $S = T_{B,C,D}$ with $ii(S) = t - 1$, and right annihilators of $Q_B$. |
| [`ProductsByInspection.lean`](Papers/arxiv_2411_10118/ProductsByInspection.lean) | Section 4.1, Lemma 4.1, Theorems 4.2–4.3, Remark 4.4 | Inspection factorizations of $\begin{bmatrix} BC & B \\ 0 & 0 \end{bmatrix}$ and $\begin{bmatrix} 0 & 0 \\ C & CB \end{bmatrix}$, Banach/Hilbert range-inclusion criteria, and uncountable factorizations via unit-circle rotations and kernel perturbations. |
| [`ConsistencyConditions.lean`](Papers/arxiv_2411_10118/ConsistencyConditions.lean) | Section 4.2, Theorem 4.5, Cor. 4.6, Remark 4.7, Thm. 4.8, Remark 4.9 | Six block equations `(4.1)`–`(4.6)` and `(4.1')`–`(4.6')`, equivalences of four-equation subsystems, consistency conditions `(C1)`–`(C2)` ($D = I_{\mathcal{L}}$), and uncountable perturbation families. |
| [`InvertibleAndIdempotentBlocks.lean`](Papers/arxiv_2411_10118/InvertibleAndIdempotentBlocks.lean) | Section 4.2, Theorem 4.10, Remark 4.11, Example 4.12, Thm. 4.13 | Consistency condition `(C3)` ($C = 0$, $D^2 = D$), consistency condition `(C5)` ($T_1 C^{-1} = T_2 D^{-1}$) for invertible blocks, rank bounds, uncountable factorization families, and infinite-dimensional $\ell^2 \oplus_2 \ell^2$ benchmarks. |

The top-level umbrella module [`Papers/arxiv_2411_10118.lean`](Papers/arxiv_2411_10118/) re-exports
all ten modules above.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2411_10118'
```
