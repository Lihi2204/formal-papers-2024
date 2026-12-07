# Synchronization of High-Dimensional Linear Networks over Finite Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of:

> Siyu Zou, Ting Li, and Jiandong Zhu, *Synchronization of High-Dimensional Linear Networks over Finite Fields*, `arXiv:2405.07558` (2024).

## Formalization Notes

The notes below record three statement discrepancies in the compiled text of Siyu Zou, Ting Li, and Jiandong Zhu, *Synchronization of High-Dimensional Linear Networks over Finite Fields*, `arXiv:2405.07558` (2024), `ArXiv2024.tex`. In all three places, the unconditioned minimal-polynomial characterization of eventually constant trajectories or network consensus omits nilpotent matrices (and, in Section 3.2, Corollary 3.1, the zero-dimensional case $\dim(\mathbb{W}) = 0$).

---

### 1. Lemma 2.3 (Section 2, `ArXiv2024.tex`, lines 277–280): Nilpotent Matrices in Eventually Constant Trajectories

#### Compiled Source Statement
For the linear system $w(t+1) = M w(t)$ over a prime finite field $\mathbb{F}_p$ with $M \in \mathbb{F}_p^{r \times r}$, Lemma 2.3 states that for every initial condition $w(0) = w_0 \in \mathbb{F}_p^r$, $w(t)$ terminates at a constant vector $\alpha(w_0)$ if and only if the minimal polynomial of $M$ has the form
$$m_M(\lambda) = \lambda^s (\lambda - 1) \qquad \text{for some } 0 \le s \le r - 1.$$

#### Note
Without an explicit assumption that $M$ is not nilpotent, the "only if" direction does not hold when $M$ is nilpotent ($M^k = 0_{r \times r}$ for some $k \ge 1$). When $M$ is nilpotent, every trajectory $w(t) = M^t w_0$ terminates at $0_r$ for $t \ge k$, so the trajectory condition is satisfied; however, for $r \ge 1$, the minimal polynomial of $M$ is $m_M(\lambda) = \lambda^k$ ($1 \le k \le r$), which does not vanish at $\lambda = 1$ and therefore cannot be written as $\lambda^s(\lambda - 1)$ (and for $r = 0$, $m_M(\lambda) = 1$, while $0 \le s \le -1$ is empty).

#### Lean Counterexample
Verified in `Matrix.zero_fin_two_zmod_witness` (`PaperLib/Dynamics/LinearFiniteSystem.lean`): for $p = 2$, $r = 2$, and $M = 0_{2 \times 2} \in M_2(\mathbb{F}_2)$, every trajectory satisfies $M^t w_0 = 0$ for all $t \ge 1$, while $m_M(\lambda) = \lambda \ne \lambda^s(\lambda - 1)$ for all $s \in \mathbb{N}$.

#### Repaired Formalization
- **Unconditional equivalence** (`eventually_const_trajectory_iff_zmod` in `Papers/arxiv_2405_07558/Basic.lean`, backed by `Matrix.eventually_const_trajectory_iff_isNilpotent_or_minpoly_eq`):
  $$(\forall w_0 \in \mathbb{F}_p^r,\ \exists \alpha \in \mathbb{F}_p^r,\ \exists T \in \mathbb{N},\ \forall t \ge T,\ M^t w_0 = \alpha) \iff \mathrm{IsNilpotent}(M) \lor \exists s < r,\ \mu_{\mathbb{F}_p, M}(\lambda) = \lambda^s(\lambda - 1).$$
- **Conditional equivalence** (`eventually_const_trajectory_iff_of_not_isNilpotent_zmod` in `Papers/arxiv_2405_07558/Basic.lean`): under `¬ IsNilpotent M`, the source equivalence holds verbatim with $0 \le s \le r - 1$.

---

### 2. Corollary 3.2 (Section 3.1, `ArXiv2024.tex`, lines 457–462): Nilpotent Common Block Row Sum in $A$-Invariant Consensus

#### Compiled Source Statement
When the synchronization subspace $\mathbb{S} = \{\mathbf{1}_n \otimes \alpha \mid \alpha \in \mathbb{F}_p^m\}$ is $A$-invariant ($A \mathbb{S} \subseteq \mathbb{S}$), Corollary 3.2 states that the network achieves consensus if and only if $P_A(\lambda) = \lambda^{nm - m} P_{A_1}(\lambda)$ and the common block row sum $A_1 = \sum_{j=1}^n A_{1j}$ has minimal polynomial $\lambda^s(\lambda - 1)$ for some $0 \le s \le m - 1$.

#### Note
Because Corollary 3.2 applies Lemma 2.3 to $A_1 \in \mathbb{F}_p^{m \times m}$ without excluding nilpotent $A$ (or $m = 0$), the case where $A_1$ (and hence $A$) is nilpotent is omitted. Whenever $A_1$ is nilpotent and $P_A(\lambda) = \lambda^{nm - m} P_{A_1}(\lambda) = \lambda^{nm}$, $A$ itself is nilpotent, so every network trajectory terminates at $0_{nm} = \mathbf{1}_n \otimes 0_m$ and consensus is achieved, even though $A_1$ has minimal polynomial $\lambda^k$ ($k \ge 1$ for $m \ge 1$, or $1$ for $m = 0$) rather than $\lambda^s(\lambda - 1)$.

#### Lean Counterexample
Verified in `Papers.arxiv_2405_07558.consensus_nilpotent_counterexample` (`Papers/arxiv_2405_07558/InvariantSync.lean`): for $p = 2$, $n = 2$, $m = 2$, and $A = 0 \in M_{2 \times 2}(\mathbb{F}_2)$, the subspace $\mathbb{S}$ is $A$-invariant and the network achieves consensus at $0$ in $1$ step, while $A_1 = 0_{2 \times 2}$ has minimal polynomial $\lambda \ne \lambda^s(\lambda - 1)$ for all $s \le 1$.

#### Repaired Formalization
- **Unconditional equivalence** (`Papers.arxiv_2405_07558.consensus_iff_of_isSyncInvariant` in `Papers/arxiv_2405_07558/InvariantSync.lean`): when $n \ne 0$ and `IsSyncInvariant n m A`,
  $$\mathrm{AchievesConsensus}\ n\ m\ A \iff P_A(\lambda) = \lambda^{nm - m} P_{A_0}(\lambda) \land \bigl(\mathrm{IsNilpotent}(A_0) \lor \exists s < m,\ \mu_{\mathbb{F}_p, A_0}(\lambda) = \lambda^s(\lambda - 1)\bigr).$$
- **Conditional equivalence** (`Papers.arxiv_2405_07558.consensus_iff_of_isSyncInvariant_of_not_isNilpotent` in `Papers/arxiv_2405_07558/InvariantSync.lean`): under `¬ IsNilpotent A`, the characteristic polynomial identity forces `¬ IsNilpotent A_0` and $m \ge 1$, recovering the source equivalence.

---

### 3. Corollary 3.1 (Section 3.2, `ArXiv2024.tex`, lines 607–610): Nilpotent $Q$ and Zero-Dimensional Subspace $\mathbb{W} = \{0\}$ in General Consensus

#### Compiled Source Statement
For a general network $x(t+1) = A x(t)$ over $\mathbb{F}_p$, Corollary 3.1 (Section 3.2) states that consensus is achieved if and only if $P_A(\lambda) = \lambda^{nm - d} P_Q(\lambda)$ and $Q \in \mathbb{F}_p^{d \times d}$ has minimal polynomial $\lambda^s(\lambda - 1)$ for some $0 \le s \le d - 1$, where $d = \dim(\mathbb{W})$ and $Q$ represents $A_1|_{\mathbb{W}_1}$.

#### Note
Without an explicit hypothesis that $A$ is not nilpotent, two nilpotent regimes satisfy consensus while failing the second condition:
1. **$d \ge 1$ with $A$ (and hence $Q$) nilpotent**: every trajectory enters $\mathbb{W}$ and terminates at $0$, so consensus holds and $P_A(\lambda) = \lambda^{nm} = \lambda^{nm - d} P_Q(\lambda)$, whereas $\mu_{\mathbb{F}_p, Q}(\lambda) = \lambda^k$ ($1 \le k \le d$) is not of the form $\lambda^s(\lambda - 1)$.
2. **$d = 0$ ($\mathbb{W}_1 = \{0\}$ and $\mathbb{W} = \{0\}$)**: when $A$ is nilpotent and no nonzero synchronized trajectory exists (for instance, when $A_i - A_1$ is invertible on $\mathbb{F}_p^m$), $d = 0$, $Q$ is the empty $0 \times 0$ matrix with $P_Q(\lambda) = 1$ and $\mu_{\mathbb{F}_p, Q}(\lambda) = 1$, and $P_A(\lambda) = \lambda^{nm} = \lambda^{nm - 0} P_Q(\lambda)$. Every trajectory terminates at $0 \in \mathbb{W}$ (achieving consensus), yet the range $0 \le s \le d - 1 = -1$ is empty (and even over $\mathbb{N}$, where $0 - 1 = 0$, $\lambda^0(\lambda - 1) = \lambda - 1$ has degree $1 \ne \deg(1) = 0$).

#### Lean Counterexamples
- **$d = 1$, $Q = 0$**: `Papers.arxiv_2405_07558.generalConsensus_nilpotent_counterexample` (`Papers/arxiv_2405_07558/Examples.lean`), with $p = 2$, $n = 2$, $m = 1$, and $A = 0$, where $d = 1$, consensus holds, $P_A(\lambda) = \lambda^2 = \lambda^{2 - 1} P_Q(\lambda)$, and $\mu_{\mathbb{F}_2, Q}(\lambda) = \lambda \ne \lambda^s(\lambda - 1)$ for $s \le 0$.
- **$d = 0$, $\mathbb{W}_1 = \{0\}$**: `Papers.arxiv_2405_07558.generalConsensus_dim_zero_counterexample` (`Papers/arxiv_2405_07558/Examples.lean`), with $p = 2$, $n = 2$, $m = 1$, and $A = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$, where $\mathbb{W}_1 = \{0\}$ ($d = 0$), consensus holds in $2$ steps, $P_A(\lambda) = \lambda^2 = \lambda^{2 - 0} P_Q(\lambda)$, and no $s \le d - 1$ satisfies $\mu_{\mathbb{F}_2, Q}(\lambda) = \lambda^s(\lambda - 1)$.

#### Repaired Formalization
- **Unconditional equivalence** (`Papers.arxiv_2405_07558.consensus_iff` in `Papers/arxiv_2405_07558/GeneralSync.lean`):
  $$\mathrm{AchievesConsensus}\ n\ m\ A \iff P_A(\lambda) = \lambda^{nm - d} P_Q(\lambda) \land \bigl(\mathrm{IsNilpotent}(Q) \lor \exists s < d,\ \mu_{\mathbb{F}_p, Q}(\lambda) = \lambda^s(\lambda - 1)\bigr).$$
- **Conditional equivalence** (`Papers.arxiv_2405_07558.consensus_iff_of_not_isNilpotent` in `Papers/arxiv_2405_07558/GeneralSync.lean`): under `¬ IsNilpotent A`, the identity $P_A(\lambda) = \lambda^{nm - d} P_Q(\lambda)$ forces `¬ IsNilpotent Q` and $d \ge 1$, recovering the exact source equivalence.

## Source & Attribution

- **Title**: *Synchronization of High-Dimensional Linear Networks over Finite Fields*
- **Author(s)**: Siyu Zou, Ting Li, Jiandong Zhu
- **Copyright**: Copyright © 2024 Siyu Zou, Ting Li, Jiandong Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07558 (`arXiv:2405.07558v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, corollaries, and numerical examples from Sections 2–4 of `ArXiv2024.tex` (`arXiv:2405.07558`) under standard Lean axioms (zero custom axioms).

For a prime finite field $\mathbb{F}_p = \mathrm{ZMod}\ p$ and $n \ge 1$ agents with $m$-dimensional states $x_i(t) \in \mathbb{F}_p^m$, the discrete-time linear network evolves via
$$x_i(t+1) = \sum_{j=1}^n A_{ij} x_j(t), \qquad x(t+1) = A x(t),$$
where $A_{ij} \in M_m(\mathbb{F}_p)$ are the $m \times m$ coupling blocks and $A_i = \sum_{j=1}^n A_{ij}$ are the block row sums (indexed $0 \le i < n$ in Lean):

1. **Cycle-subspace foundations** (`PaperLib.Dynamics.LinearFiniteSystem` and `Papers.arxiv_2405_07558.Basic`): Formalizes transition digraphs $\mathcal{G}_A$, directed cycles, Fitting range stabilization at $\dim(\mathbb{C}_A)$, Toledo's cycle-subspace dimension formula $\dim(\mathbb{C}_A) = \deg(f_A)$, nilpotent and eventually constant trajectory characterizations, and the cycle-subspace criteria $\mathbb{C}_A \le \mathbb{S}$ for synchronization and $\mathbb{C}_A = \{\beta \mid A \beta = \beta\} \le \mathbb{S}$ for consensus.
2. **$A$-invariant synchronization subspace** (`Papers.arxiv_2405_07558.InvariantSync`): Proves that $\mathbb{S} = \{\mathbf{1}_n \otimes \alpha \mid \alpha \in \mathbb{F}_p^m\}$ is $A$-invariant if and only if $A_0 = A_1 = \cdots = A_{n-1}$, establishes the characteristic-polynomial criterion $P_A(\lambda) = \lambda^{nm - m} P_{A_0}(\lambda)$ via explicit block-triangular similarity, specializes to $m = 1$, and characterizes consensus via the reduced dynamics $x_i(t+1) = A_0 x_0(t)$ for $t \ge (n - 1) m$.
3. **General invariant-subspace method** (`Papers.arxiv_2405_07558.GeneralSync`): Defines $\mathbb{W}_1 = \{\alpha \in \mathbb{F}_p^m \mid (A_i - A_0) A_0^t \alpha = 0 \text{ for all } i \text{ and } 0 \le t < m\}$ and $\mathbb{W} = \mathbf{1}_n \otimes \mathbb{W}_1$, proves $A_0$-invariance of $\mathbb{W}_1$ and $A$-invariance of $\mathbb{W}$, shows that synchronization holds if and only if every trajectory enters $\mathbb{W}$ in finitely many steps, and derives the general criterion $P_A(\lambda) = \lambda^{nm - d} P_Q(\lambda)$ (where $d = \dim(\mathbb{W}_1)$ and $Q$ is the matrix of $A_0|_{\mathbb{W}_1}$) as well as the consensus criterion.
4. **Numerical examples & consensus counterexamples** (`Papers.arxiv_2405_07558.Examples`): Verifies all three numerical examples in Section 4 (an $A$-invariant $\mathbb{F}_5$ network, a non-invariant $\mathbb{F}_3$ network entering a $4$-cycle at $t = 7$, and a non-invariant $\mathbb{F}_5$ network reaching consensus at $t = 6$) along with concrete $\mathbb{F}_2$ counterexamples documenting the nilpotent and zero-dimensional cases omitted in the unconditioned consensus statements.

## Module & Section Mapping

| Source Location (`ArXiv2024.tex`) | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 2, (1)–(2) | Agent blocks $x_i$, coupling blocks $A_{ij}$, row sums $A_i$, Kronecker vectors $\mathbf{1}_n \otimes \alpha$ | `Papers.arxiv_2405_07558.Basic`: `agentState`, `onesKronVec`, `onesKronLinearMap`, `couplingBlock`, `rowBlockSum`, `agentState_mulVec`, `mulVec_onesKronVec`, `flatMatrixEquiv` |
| Section 2, Definitions 2.1–2.2 | Synchronization and consensus definitions | `Papers.arxiv_2405_07558.Basic`: `AchievesSynchronization`, `AchievesConsensus` |
| Section 2, Lemma 2.1 | Cycle-subspace dimension $\dim(\mathbb{C}_A) = \deg(f_A)$ | `PaperLib.Dynamics.LinearFiniteSystem`: `Module.End.finrank_cycleSubmodule_eq_natDegree`, `Matrix.finrank_cycleSubmodule_eq_natDegree`; `Basic`: `finrank_cycleSubmodule_eq_natDegree_zmod` |
| Section 2, Lemma 2.2, (3) | Nilpotent termination equivalence | `PaperLib.Dynamics.LinearFiniteSystem`: `Module.End.nilpotent_tfae`, `Matrix.nilpotent_tfae`; `Basic`: `nilpotent_tfae_zmod` |
| Section 2, Lemma 2.3 | Eventually constant trajectory criterion (repaired + conditional) | `Basic`: `eventually_const_trajectory_iff_zmod`, `eventually_const_trajectory_iff_of_not_isNilpotent_zmod` |
| Section 3, (4), Lemma 3.1 | Synchronization subspace $\mathbb{S}$ and cycle characterizations | `Basic`: `syncSubmodule`, `achievesSynchronization_iff_cycleSubmodule_le`, `achievesConsensus_iff_cycleSubmodule_le_and_eq_fixed` |
| Section 3.1, Lemma 3.2 | $A$-invariance of $\mathbb{S}$ iff $A_0 = \cdots = A_{n-1}$ | `Papers.arxiv_2405_07558.InvariantSync`: `IsSyncInvariant`, `isSyncInvariant_iff_rowBlockSum_eq`, `isSyncInvariant_iff_rowBlockSum_eq_zero` |
| Section 3.1, Theorem 3.1 | Synchronization iff $P_A(\lambda) = \lambda^{nm-m} P_{A_0}(\lambda)$ when $\mathbb{S}$ is $A$-invariant | `InvariantSync`: `synchronization_iff_charpoly_of_isSyncInvariant` |
| Section 3.1, Corollary 3.1 | One-dimensional ($m = 1$) specialization when $A \mathbf{1}_n = \alpha \mathbf{1}_n$ | `InvariantSync`: `synchronization_iff_charpoly_oneDim_of_mulVec_ones`, `synchronization_iff_charpoly_of_mulVec_ones` |
| Section 3.1, Corollary 3.2 | Asymptotic dynamics & consensus when $\mathbb{S}$ is $A$-invariant (repaired + conditional + witness) | `InvariantSync`: `asymptotic_agentState_eq_of_isSyncInvariant`, `consensus_iff_of_isSyncInvariant`, `consensus_iff_of_isSyncInvariant_of_not_isNilpotent`, `consensus_nilpotent_counterexample` |
| Section 3.2, (9)–(11), Lemma 3.3 | Subspaces $\mathbb{W}_1$, $\mathbb{W}$, and power-agreement characterization | `Papers.arxiv_2405_07558.GeneralSync`: `w1Submodule`, `wSubmodule`, `wSubmodule_le_syncSubmodule`, `finrank_wSubmodule_eq`, `mem_w1Submodule_iff_rowBlockSum_pow_eq` |
| Section 3.2, Lemma 3.4 | $A_0$-invariance of $\mathbb{W}_1$ and $A$-invariance of $\mathbb{W}$ | `GeneralSync`: `w1Submodule_invariant`, `mulVec_onesKronVec_eq_of_mem_w1Submodule`, `wSubmodule_invariant` |
| Section 3.2, Lemma 3.5 | Synchronization iff every trajectory enters $\mathbb{W}$ | `GeneralSync`: `achievesSynchronization_iff_exists_pow_mem_wSubmodule` |
| Section 3.2, (13)–(14), Theorem 3.2 | Restricted map $Q$ and synchronization iff $P_A(\lambda) = \lambda^{nm-d} P_Q(\lambda)$ | `GeneralSync`: `restrictedBlockMap`, `qMatrix`, `rowBlockSum_mulVec_basis`, `mulVec_onesKron_basis`, `synchronization_iff_charpoly` |
| Section 3.2, Corollary 3.1 | General consensus criterion (repaired + conditional) | `GeneralSync`: `consensus_iff`, `consensus_iff_of_not_isNilpotent` |
| Section 4, Examples 4.1–4.3 | Numerical examples 1–3 and $d \in \{0, 1\}$ nilpotent consensus counterexamples | `Papers.arxiv_2405_07558.Examples`: `ex1_synchronization`, `ex2_not_isSyncInvariant`, `ex2_synchronization`, `ex2_trajectory_cycle`, `ex3_consensus`, `ex3_trajectory_consensus`, `generalConsensus_nilpotent_counterexample`, `generalConsensus_dim_zero_counterexample` |
