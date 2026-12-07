# On the Hardness of the $L_1 - L_2$ Regularization Problem (`arXiv:2411.03216`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Yuyuan Ouyang and Kyle Yates, *On the Hardness of the $L_1 - L_2$ Regularization Problem* (`arXiv:2411.03216`, arXiv math.OC, 2025), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Rational parameters in `IsNPHard` theorems (`Hardness.lean`)**: In `main.tex`, Theorems 2.1, 2.2, 3.1, and 3.2 (cited below and in the module docs as Theorems 1–4) and Subsection 3.3 state $\mathrm{NP}$-hardness for real regularization parameters $\tau > 0$, $\tau \in (0, \sqrt{2})$, $\lambda \in (0, 2)$, and $\lambda > 0$. In the formalized Turing-machine complexity model (`Computability.IsNPHard encodeLinearOpt`), decision instances `LinearOptInstance` have rational data `(mat, rhs, bound)` over `ℚ` encoded as finite bit strings (`encodeLinearOpt`), so `thm_NCP_isNPHard`, `thm_CP_isNPHard`, `thm_NP_hard_NUP_isNPHard`, `thm_NP_hard_up_isNPHard`, `thm_NP_hard_up_sq_isNPHard`, `thm_NP_hard_NUP_sq_isNPHard`, `thm_NP_hard_up_pos_isNPHard`, and `thm_NP_hard_NUP_pos_isNPHard` specialize $\tau$ and $\lambda$ to `ℚ` in those exact intervals (arbitrary uncomputable real thresholds cannot be computed by a polynomial-time Turing-machine reduction). Meanwhile, all underlying variational equivalences and reductions (`nonnegConstrained_reduction_iff`, `constrained_reduction_iff`, `nonnegUnconstrained_reduction_iff`, `unconstrained_reduction_iff`, `unconstrained_scaling_reduction_iff`, `nonnegUnconstrained_scaling_reduction_iff`) in `Constrained.lean` and `Unconstrained.lean` hold over arbitrary real parameters $\tau, \lambda \in \mathbb{R}$.
- **Zero-padding and rational scaling (`Complexity.lean`, `Hardness.lean`)**: To keep the optimal-value threshold rational in `partitionToLinearOpt`, valid positive partition instances of length $n \ge 2$ are zero-padded to dimension $m' = (n + 1)^2$ so that $\sqrt{m'} = n + 1 \in \mathbb{N}$ (`pad_partitionLanguage_iff`). In Subsection 3.3 ($\lambda \ge 2$), `main.tex` scales $(A, b)$ by $\sqrt{\lambda}$; alongside `thm_NP_hard_up_sq_isNPHard` and `thm_NP_hard_NUP_sq_isNPHard` (for $\lambda = s^2$, $s \in \mathbb{Q}_{>0}$), `thm_NP_hard_up_pos_isNPHard` and `thm_NP_hard_NUP_pos_isNPHard` scale $(A, b)$ by $s = 1$ when $\lambda < 2$ and $s = \lambda$ when $\lambda \ge 2$ (`s : ℚ := if lam < 2 then 1 else lam`) so that $\lambda' = \lambda / s^2 \in (0, 2) \cap \mathbb{Q}$ and the reduction produces rational matrices for every rational $\lambda > 0$.
- **Nonempty multiset guard ($m \ge 1$) in Section 3 (`Unconstrained.lean`)**: Because $c(\lambda) = \frac{1}{2}(\lambda/\sqrt{m} - \lambda + 2)$ divides by $\sqrt{m}$, Lemmas 2–3, Propositions 3–4, Theorems 3–4, and the Subsection 3.3 scaling equivalences carry an explicit `1 ≤ m` hypothesis matching nonempty multisets $S = \{a_1, \dots, a_m\}$ in `main.tex`.

## Source & Attribution

- **Title**: *On the Hardness of the $L_1-L_2$ Regularization Problem*
- **Author(s)**: Yuyuan Ouyang, Kyle Yates
- **Copyright**: Copyright © 2025 Yuyuan Ouyang, Kyle Yates (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03216 (`arXiv:2411.03216v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every proposition, lemma, theorem, corollary, and reduction in Sections 2 and 3 of `arXiv:2411.03216`:

- **Constrained $L_1 - \tau L_2$ Minimization (Section 2)**:
  - Quadratic optimization characterization of the multiset partition problem (`partition_opt_characterization`, Proposition 1).
  - Variational reduction equivalence (`nonnegConstrained_reduction_iff`) and unconditional $\mathrm{NP}$-hardness (`thm_NCP_isNPHard`, `thm_NCP_one_isNPHard`, Theorem 2.1 / Theorem 1) for the nonnegative constrained $L_1 - \tau L_2$ problem (`NCP`) for all $\tau > 0$ ($\tau \in \mathbb{R}$ for the reduction equivalence, $\tau \in \mathbb{Q}$ for `IsNPHard`).
  - Coercivity, coordinate stationarity, and exact characterization of the optimal solution set $X^*$ for the relaxed constrained problem (`cp_relaxed_optimal_set_eq`, Lemma 1) when $\tau \in (0, \sqrt{2})$.
  - Variational reduction equivalence (`constrained_reduction_iff`) and unconditional $\mathrm{NP}$-hardness (`thm_CP_isNPHard`, `thm_CP_one_isNPHard`, Theorem 2.2 / Theorem 2) for the constrained $L_1 - \tau L_2$ problem (`CP`) for all $\tau \in (0, \sqrt{2})$ ($\tau \in \mathbb{R}$ for the reduction equivalence, $\tau \in \mathbb{Q}$ for `IsNPHard`).
- **Unconstrained $L_1 - L_2$ Minimization (Section 3)**:
  - Existence of global minimizers via $\ell_\infty$-box compactness and Weierstrass's theorem (`exists_minimizer_unconstrained_partition`, Proposition 2; `exists_minimizer_nonneg_unconstrained_partition`, Corollary 1).
  - Exact optimal value $g^*(\lambda)$ and optimal solution set $Y^*$ for both the nonnegative relaxed problem (`nonneg_unconstrained_relaxed_optimal_set_eq`, Lemma 2) and the general unconstrained relaxed problem (`unconstrained_relaxed_optimal_set_eq`, Lemma 3) when $\lambda \in (0, 2)$.
  - Variational reduction equivalences (`nonneg_unconstrained_partition_iff`, `nonnegUnconstrained_reduction_iff`, Proposition 3 & Theorem 3.1 / Theorem 3; `unconstrained_partition_iff`, `unconstrained_reduction_iff`, Proposition 4 & Theorem 3.2 / Theorem 4) and unconditional $\mathrm{NP}$-hardness (`thm_NP_hard_NUP_isNPHard`, `thm_NP_hard_up_isNPHard`) for $\lambda \in (0, 2)$ ($\lambda \in \mathbb{R}$ for the reduction equivalences, $\lambda \in \mathbb{Q}$ for `IsNPHard`).
  - Scaling reduction (`upObjective_smul_matrix_rhs`, `unconstrained_scaling_reduction_iff`, `nonnegUnconstrained_scaling_reduction_iff`, `thm_NP_hard_up_sq_isNPHard`, `thm_NP_hard_NUP_sq_isNPHard`, `thm_NP_hard_up_pos_isNPHard`, `thm_NP_hard_NUP_pos_isNPHard`, Subsection 3.3) extending $\mathrm{NP}$-hardness to $\lambda \ge 2$ and every rational $\lambda > 0$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_03216/Defs.lean` | $L_1$/$L_2$ norms, `cpObjective`, `upObjective`, pair decomposition, partition block matrix, optimal sets $X^*$ and $Y^*$, rational decision encodings |
| `Papers/arxiv_2411_03216/Constrained.lean` | Section 2: Proposition 1, Theorem 2.1 (Theorem 1), Lemma 1, Theorem 2.2 (Theorem 2) variational reductions |
| `Papers/arxiv_2411_03216/Unconstrained.lean` | Section 3: Proposition 2, Corollary 1, Lemmas 2 & 3, Propositions 3 & 4, Theorems 3.1 & 3.2 (Theorems 3 & 4), Subsection 3.3 scaling |
| `Papers/arxiv_2411_03216/Complexity.lean` | Constructive deterministic polynomial-time computability of `partitionToLinearOpt` and Karp reduction transfer |
| `Papers/arxiv_2411_03216/Hardness.lean` | Unconditional $\mathrm{NP}$-hardness theorems (`IsNPHard` over rational parameters) and concrete YES/NO separation witnesses |
