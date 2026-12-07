# Reduce, Reuse, Recycle: Categories for Compositional Reinforcement Learning (`arXiv:2408.13376v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *Reduce, Reuse, Recycle: Categories for Compositional Reinforcement Learning* (`arXiv:2408.13376v3`), placing all declarations strictly inside `namespace Papers.arxiv_2408_13376`.

## Formalization Notes

All references below are to the compiled LaTeX source `manuscript.tex` of *Reduce, Reuse, Recycle: Categories for Compositional Reinforcement Learning* (`arXiv:2408.13376v3`, CC0 1.0). Every discrepancy below is formalized with both a compiling counterexample under the paper's standing definitions and a amended statement.

### 1. One-Point MDP and Terminality (Section 3, L253)

- **Source statement**: Line 253 of `manuscript.tex` states that the one-point MDP $\mathsf{pt}$ (with singleton state and action spaces) admits a unique morphism $\mathcal{M} \to \mathsf{pt}$ for every MDP $\mathcal{M}$ and is therefore the terminal object in $\mathsf{MDP}$.
- **Note**: Condition 3 in the preceding definition of MDP morphisms (L250–251) requires strict reward equality $R_1 = R_2 \circ g$. Because $\mathsf{pt}$ has a single action $*$, its reward function takes a single value $c = R_{\mathsf{pt}}(*) \in \mathbb{R}$. Consequently, no MDP $\mathcal{M}_1$ having an action $a \in A_1$ with $R_1(a) \neq c$ admits any morphism $\mathcal{M}_1 \to \mathsf{pt}$ in $\mathsf{MDP}$.
- **Counterexamples**:
  - `ptMDP_not_isTerminal` in [Category.lean](Papers/arxiv_2408_13376/Category.lean): proves $\mathsf{pt}(c)$ fails to be terminal for every $c \in \mathbb{R}$ via a one-state MDP with constant reward $c + 1$.
  - `twoStateNonConstMDP_to_ptMDP_isEmpty` in [ExamplesAndErrata.lean](Papers/arxiv_2408_13376/ExamplesAndErrata.lean): exhibits a finite two-state MDP (`twoStateNonConstMDP`, with surjective action projection $\psi$ and rewards $0$ and $1$) having no morphism to $\mathsf{pt}(c)$ for any $c \in \mathbb{R}$.
- **Resolutions**:
  - `ptMDP_unique_of_const_reward` in [Category.lean](Papers/arxiv_2408_13376/Category.lean): $\mathsf{pt}(c)$ is terminal in the full subcategory of MDPs whose reward function is constant equal to $c$.
  - `terminalMDP` and `isTerminal_terminalMDP` in [Category.lean](Papers/arxiv_2408_13376/Category.lean): under strict reward equality $R_1 = R_2 \circ g$, the terminal object in $\mathsf{MDP}$ has singleton state space $\{*\}$ and action space $\mathbb{R}$ with $R(r) = r$ (mapping $a \mapsto R_1(a)$ on actions).

### 2. Zig-Zag Monotonicity and Stitched Policy Optimality (Section 4.1, L355–356 and Theorem 3, L370–372)

- **Source statement**: Lines 353–358 define a zig-zag diagram to be *forward-moving* if each $\mathcal{N}_i$ is a full subprocess of $\mathcal{M}_i$, and say that the optimal value function is *monotonic* if for each stage $i$ and state $s \in S_i$, the two expressions
  $$\sum_{s' \in S_i} T_i(a)(s')\,(R_i(a) + \gamma\,v_\star^{\mathcal{C}_n}(s')), \qquad \sum_{s' \in S_i} T_i(a)(s')\,(R_i(a) + \gamma\,v_\star^{\mathcal{C}_{[i, n]}}(s'))$$
  are maximized by the same action $a \in (A_i)_s$, where $\mathcal{C}_{[i, n]}$ is the composite of the truncated diagram starting at $\mathcal{M}_i$. Theorem 3 (L370–372) asserts that under forward-movingness and this monotonicity condition, following individually optimal policies $\pi_i$ on each $\mathcal{M}_i$ yields an optimal policy on $\mathcal{C}_n$.
- **Discrepancies**:
  1. *Tautological collapse of L355–356*: For every forward-moving zig-zag diagram, the canonical map $\mathcal{C}_{[i, n]} \to \mathcal{C}_n$ is a full subprocess morphism (`isFullSubprocessMor_truncateInclusion` in [ZigZag.lean](Papers/arxiv_2408_13376/ZigZag.lean)), so optimal value functions agree strictly along state inclusion (`optValue_truncate_eq`): $v_\star^{\mathcal{C}_n} \circ f_{\mathcal{C}_{[i, n]}} = v_\star^{\mathcal{C}_{[i, n]}}$. Therefore the two expressions on lines 355–356 are identically equal for every forward-moving zig-zag diagram, every stage $i$, every state $s \in S_i$, and every action $a \in \psi_i^{-1}(s)$ (`paperMonotonicity_tautological` in [ZigZag.lean](Papers/arxiv_2408_13376/ZigZag.lean)). As written, the monotonicity hypothesis imposes no condition beyond forward-movingness.
  2. *Failure of compositional optimality as stated*: Without an actual hypothesis relating local optimality on $\mathcal{M}_i$ to global optimality on $\mathcal{C}_n$, optimal component policies $\pi_i$ need not stitch into an optimal policy on $\mathcal{C}_n$, even when all state and action spaces are finite, all $\psi_i$ are surjective, the diagram is forward-moving, and all right legs $\mathcal{N}_i \to \mathcal{M}_{i+1}$ are also subprocess morphisms.
- **Counterexample**:
  - `errDiagram` and `errDiagram_literal_refutes_theorem3` in [ExamplesAndErrata.lean](Papers/arxiv_2408_13376/ExamplesAndErrata.lean): a length-$1$ diagram ($n = 1$) at discount factor $\gamma = 1/2$ where $\mathcal{M}_0$ has states $\{0, 1\}$, actions $0 \colon 0 \to 0$ (reward $1$), $1 \colon 0 \to 1$ (reward $0$), and $2 \colon 1 \to 1$ (reward $0$); $\mathcal{N}_0$ is a one-state MDP mapping onto state $1$ of $\mathcal{M}_0$ (a full subprocess, `isForwardMoving_errDiagram`) and into the unique state of $\mathcal{M}_1$ (`errDiagram_right_sub`); and $\mathcal{M}_1$ has a second action at that state yielding reward $10$ (optimal value $20$). In isolation on $\mathcal{M}_0$, any optimal policy chooses action $0$ at state $0$ (value $2 > 0$). In $\mathcal{C}_1$, state $0 \notin \mathrm{im}(\mathcal{N}_0)$ is governed solely by $\pi_0$, whereas transitioning via action $1$ to the glued state yields value $0 + \frac{1}{2} \cdot 20 = 10 > 2$, so every stitched policy `composedPolicy errDiagram π` fails to be optimal on $\mathcal{C}_1$.
- **Amended formulation and non-vacuous witness**:
  - Comparing $v_\star^{\mathcal{M}_i}$ (in place of $v_\star^{\mathcal{C}_{[i, n]}}$) against $v_\star^{\mathcal{C}_n} \circ f_i$ at active states—that is, requiring every action locally optimal for $v_\star^{\mathcal{M}_i}$ at every active state $s \in S_i$ (`IsActiveState`) to remain optimal for $v_\star^{\mathcal{C}_n} \circ f_i$ (`IsComponentMonotonic`)—yields the repaired optimality theorem `theorem_zigZag_optimal` in [ZigZag.lean](Papers/arxiv_2408_13376/ZigZag.lean).
  - Non-vacuous joint satisfiability of `IsForwardMoving`, `IsComponentMonotonic`, surjective $\psi_i$, and global optimality of `composedPolicy` is established on an explicit three-stage ($n = 2$) diagram in `posDiagram_composedPolicy_optimal` ([ExamplesAndErrata.lean](Papers/arxiv_2408_13376/ExamplesAndErrata.lean)).

## Source & Attribution

- **Title**: *Reduce, Reuse, Recycle: Categories for Compositional Reinforcement Learning*
- **Author(s)**: Georgios Bakirtzis, Michail Savvas, Ruihan Zhao, Sandeep Chinchali, Ufuk Topcu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.13376 (`arXiv:2408.13376v3`); DOI: https://doi.org/10.3233/faia240797; arXiv cs.AI (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verification status**: Complete, `sorry`-free formalization of all definitions, categorical constructions, propositions, and theorems in Sections 2, 3, and 4.1 of `manuscript.tex` (`arXiv:2408.13376v3`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Statement discrepancies**: Two literal claims in `arXiv:2408.13376v3`—that the one-point MDP is terminal under strict reward equality, and that literal monotonicity in zig-zag diagrams suffices for compositional optimality—do not hold as stated. Both are shown not to hold as stated via counterexample and accompanied by exact qualified/amended theorems; see `## Formalization Notes`.
- **Experimental section**: Section 4.2 (`Experiments`) describes empirical `robosuite` simulation setups and learning curves without mathematical theorems and lies outside the scope of theorem formalization; a three-stage discrete zig-zag witness (`posDiagram`) verifies joint satisfiability of all hypotheses of the repaired compositional optimality theorem.

## Module Map

- [Category.lean](Papers/arxiv_2408_13376/Category.lean): Fibered measurable MDPs (`MDP`), morphisms (`MDP.Hom`), category structure (`MDP.instCategoryMDP`), terminal-object analysis (`ptMDP`, `ptMDP_not_isTerminal`, `ptMDP_unique_of_const_reward`, `terminalMDP`, `isTerminal_terminalMDP`), subprocesses and full subprocesses (`IsSubprocessMor`, `IsSubprocess`, `IsFullSubprocessMor`, `IsFullSubprocess`), transition support property (`subprocess_measure_disjoint_range_eq_zero`), and canonical maximal subprocess factorization (`canonicalSubprocess`, `canonicalSubprocessMor`, `canonicalSubprocess_unique_factor`).
- [Pushout.lean](Papers/arxiv_2408_13376/Pushout.lean): Explicit colimit pushouts (`pushoutMDP`, `pushoutMDP.inl`, `pushoutMDP.inr`, `pushoutMDP.isColimit`, `pushoutMDP.isPushout`, `instHasPushoutsMDP`), subprocess gluing (`isSubprocessMor_of_isPushout_left`, `isSubprocessMor_of_isPushout_right`, `isSubprocess_pushout_of_isSubprocess`), forward fullness preservation (`isFullSubprocessMor_pushoutMDP_inr`), finiteness/measurability transfer, and functorial pushout comparison (`pushoutMDP_map`, `isFullSubprocessMor_pushoutMDP_map`).
- [Bellman.lean](Papers/arxiv_2408_13376/Bellman.lean): Action fibers (`ActionAt`), stationary deterministic policies (`Policy`), discounted Bellman operators (`bellmanActionVal`, `policyBellmanOp`, `optBellmanOp`) for $0 \le \gamma < 1$, fixed-point value functions and verification (`policyValue`, `optValue`, `IsGreedyPolicy`, `greedyPolicy`, `IsMaximizingAction`), and invariance under morphisms and full subprocesses (`bellmanActionVal_map`, `optValue_comp_eq_of_isFullSubprocessMor`).
- [ZigZag.lean](Papers/arxiv_2408_13376/ZigZag.lean): Zig-zag diagrams (`ZigZagDiagram`), inductive composite MDP $\mathcal{C}_n$ (`composite`, `compInclusion`), forward-moving diagrams (`IsForwardMoving`, `maxStage`, `exists_compInclusion_g_eq_of_maxStage`), truncated zig-zag diagrams (`truncate`, `truncateInclusion`, `optValue_truncate_eq`), tautological collapse of literal monotonicity (`paperMonotonicity_tautological`), and repaired compositional optimality (`IsActiveState`, `IsComponentMonotonic`, `composedPolicy`, `theorem_zigZag_optimal`).
- [ExamplesAndErrata.lean](Papers/arxiv_2408_13376/ExamplesAndErrata.lean): Initial object and disjoint-union pushout (`emptyMDP`, `isInitial_emptyMDP`, `pushoutMDP_emptyMDP_equiv_S`), finite refutation of `ptMDP` terminality (`twoStateNonConstMDP_to_ptMDP_isEmpty`), nontrivial canonical subprocess filtering witnesses (`threeStateSubMDP`, `canonicalSubprocess_threeState_not_isFull`, `canonicalSubprocess_oneState_isFull`), compiling counterexample to literal compositional optimality (`errDiagram`, `errDiagram_literal_refutes_theorem3`), and three-stage joint satisfiability witness (`posDiagram`, `posDiagram_composedPolicy_optimal`).

## Source-to-Lean Correspondence

| Source item (`manuscript.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 2, Definitions (`def:category`, `def:commutative`, `def:pushout`) | Mathlib `CategoryTheory.{Category,CommSq,Limits.IsPushout}` | Reused directly from Mathlib |
| Section 2, L191 (Disjoint union pushout) | `emptyMDP`, `isInitial_emptyMDP`, `pushoutMDP_emptyMDP_equiv_S` | Disjoint union of state spaces |
| Section 3, Definition 4 (`def:mdp`, Definition of MDP) | `MDP` | Measurable state space $S$, fiber projection $\psi \colon A \to S$ |
| Section 3, Category of MDPs | `MDP.Hom`, `MDP.instCategoryMDP` | Strict reward compatibility $R_1 = R_2 \circ g$ |
| Section 3, L253 (One-point terminal object) | `ptMDP`, `ptMDP_not_isTerminal`, `ptMDP_unique_of_const_reward`, `terminalMDP`, `isTerminal_terminalMDP` | Refuted in full `MDP`; repaired (see `## Formalization Notes`) |
| Section 3, Definition 6 (`subprocess`, Subprocess & full subprocess) | `IsSubprocessMor`, `IsSubprocess`, `IsFullSubprocessMor`, `IsFullSubprocess` | Pullback square in `Types` |
| Section 3, L268 (Stay in $S_1$ property) | `subprocess_measure_disjoint_range_eq_zero` | Zero mass off `Set.range m.f` |
| Section 3, L270–280 (Canonical subprocess & Proposition 1) | `canonicalSubprocess`, `canonicalSubprocessMor`, `canonicalSubprocess_unique_factor` | Maximal subprocess factorization |
| Section 3, Theorem 1 (`theorem:pushout`) | `pushoutMDP`, `pushoutMDP.isColimit`, `pushoutMDP.isPushout`, `instHasPushoutsMDP` | Pushouts exist in `MDP` |
| Section 3, Proposition 2 (`prop:gluing`) | `isSubprocessMor_of_isPushout_{left,right}`, `isSubprocess_pushout_of_isSubprocess` | Gluing preserves subprocesses |
| Section 4.1, L325–339 (Zig-zag diagram & composite $\mathcal{C}_n$) | `ZigZagDiagram`, `composite`, `compInclusion` | Inductive pushout composite |
| Section 4.1, L353 (Forward-moving) & L358 ($\mathcal{C}_{[i, n]}$) | `IsForwardMoving`, `truncate`, `truncateInclusion`, `optValue_truncate_eq` | Truncation embeds as full subprocess |
| Section 4.1, L355–356 & Theorem 3 | `paperMonotonicity_tautological`, `errDiagram_literal_refutes_theorem3`, `IsComponentMonotonic`, `theorem_zigZag_optimal` | Literal claim refuted; repaired (see `## Formalization Notes`) |
