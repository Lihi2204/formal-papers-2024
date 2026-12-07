# Formalization of `arXiv:2408.16858v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Mathematical discrepancies identified in `main.tex` (`arXiv:2408.16858v1`, Wojciech Paupa and Piotr M. Sołtan, *Invariants of the quantum graph of the partial trace*) and resolved in the Lean 4 formalization under standard Lean axioms. All headline statements in the paper (Proposition 2.1, Corollary 2.2, Lemma 2.3, Theorem 2.4, and Corollary 2.5) are true and formalized unconditionally.

1. **False intermediate operator inequality in proof of Lemma 2.3 (`main.tex:242`, `arXiv:2408.16858v1`)**
   - *Printed statement*: For every positive $X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$,
     $$\mathds{1}_n \otimes \bigl((\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)\bigr) \ge (\mathrm{id}_n \otimes \mathsf{T}_k)(X).$$
   - *Counterexample*: For all $n \ge 1$ and $k \ge 2$, taking
     $X_0 = |e_0^n \otimes (e_0^k + i e_1^k)\rangle\langle e_0^n \otimes (e_0^k + i e_1^k)| \ge 0$
     and testing against $w = e_0^n \otimes (e_0^k - i e_1^k)$ gives
     $$\bigl\langle w, \bigl(\mathds{1}_n \otimes (\mathrm{Tr}_n \otimes \mathrm{id}_k)(X_0) - (\mathrm{id}_n \otimes \mathsf{T}_k)(X_0)\bigr) w \bigr\rangle = -4 < 0.$$
     Formalized in [`not_partialTransposeRight_le_one_mapL_partialTraceLeft_fin_two`](Papers/arxiv_2408_16858/PartialTransposeBound.lean) and [`exists_nonneg_not_partialTransposeRight_le_one_mapL_partialTraceLeft`](Papers/arxiv_2408_16858/PartialTransposeBound.lean). Moreover, $(\mathrm{id}_n \otimes \mathsf{T}_k)(X)$ is self-adjoint when $X \ge 0$ ([`isSelfAdjoint_partialTransposeRight_of_nonneg`](Papers/arxiv_2408_16858/PartialTransposeBound.lean)) but need not be positive, so an upper order bound alone does not imply the norm estimate at `main.tex:246`.
   - *Adjusted formulation*: Applying $\mathsf{T}_k$ to the partial trace on the left and bounding both signs yields the true two-sided operator inequality
     $$-\Bigl(\mathds{1}_n \otimes \mathsf{T}_k\bigl((\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)\bigr)\Bigr) \le (\mathrm{id}_n \otimes \mathsf{T}_k)(X) \le \mathds{1}_n \otimes \mathsf{T}_k\bigl((\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)\bigr),$$
     formalized in [`neg_one_mapL_opTranspose_partialTraceLeft_le_partialTransposeRight`](Papers/arxiv_2408_16858/PartialTransposeBound.lean) and [`partialTransposeRight_le_one_mapL_opTranspose_partialTraceLeft`](Papers/arxiv_2408_16858/PartialTransposeBound.lean). Since $\|\mathsf{T}_k\| = 1$ ([`norm_opTranspose`](Papers/arxiv_2408_16858/PartialTransposeBound.lean)), this implies $\|(\mathrm{id}_n \otimes \mathsf{T}_k)(X)\| \le \|(\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)\|$ ([`norm_partialTransposeRight_le_norm_partialTraceLeft`](Papers/arxiv_2408_16858/PartialTransposeBound.lean)), and combining with Tomiyama's bound (`norm_partialTransposeRight_le`) proves Lemma 2.3 ([`norm_le_card_mul_norm_partialTraceLeft`](Papers/arxiv_2408_16858/PartialTransposeBound.lean)).

2. **Swapped partial-trace invocation in proof of Theorem 2.4 (`main.tex:270`, `arXiv:2408.16858v1`)**
   - *Printed justification*: Applies Lemma 2.3 (which concerns $\mathrm{Tr}_n \otimes \mathrm{id}_k$) to $(\mathrm{id}_n \otimes \mathrm{Tr}_k)(\mathds{1} + T)$ to obtain $\|\mathds{1} + T\| \le k \|(\mathrm{id}_n \otimes \mathrm{Tr}_k)(\mathds{1} + T)\|$. Applying Lemma 2.3 to the swapped tensor factor would give factor $n$ rather than $k$, and for $n \ge 2, k \ge 1$ the positive operator $X = \mathds{1}_n \otimes |e_0^k\rangle\langle e_0^k|$ already satisfies $\|(\mathrm{id}_n \otimes \mathrm{Tr}_k)(X)\| = 1 < n = \|(\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)\|$ ([`exists_nonneg_norm_partialTraceRight_lt_partialTraceLeft`](Papers/arxiv_2408_16858/PartialTransposeBound.lean)).
   - *Adjusted formulation*: For every positive $X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$, $X \le k \bigl((\mathrm{id}_n \otimes \mathrm{Tr}_k)(X) \otimes \mathds{1}_k\bigr)$ ([`le_card_smul_partialTraceRight_mapL_one`](Papers/arxiv_2408_16858/PartialTransposeBound.lean)) and therefore $\|X\| \le k \|(\mathrm{id}_n \otimes \mathrm{Tr}_k)(X)\|$ ([`norm_le_card_mul_norm_partialTraceRight`](Papers/arxiv_2408_16858/PartialTransposeBound.lean)), establishing `main.tex:270` and Theorem 2.4 ([`lovaszTheta_partialTraceSystem`](Papers/arxiv_2408_16858/LovaszTheta.lean)) directly.

3. **Overclaimed block-vector orthogonality and $k \le n$ witness assumption in proof of Proposition 2.1 (`main.tex:206, 211–216`, `arXiv:2408.16858v1`)**
   - *Printed argument*: Line 206 writes that $\{P_i \eta_p\}_{p=1,\dots,N;\, i=1,\dots,n}$ are pairwise orthogonal, whereas orthogonality holds across distinct $p \neq q$ ([`krausProj_inner_eq_zero_of_isIndependentSet`](Papers/arxiv_2408_16858/IndependenceAndCapacity.lean)) and not necessarily between $P_i \eta_p$ and $P_j \eta_p$ for the same $p$. For all $n \ge 2$ and $k \ge 1$, the independent set $\eta_p = \frac{1}{\sqrt{2}}(e_0^n + e_1^n) \otimes e_p^k$ has cardinality $k$ while $\langle P_0 \eta_0 \mid P_1 \eta_0 \rangle = \frac{1}{2} \neq 0$ ([`exists_isIndependentSet_not_pairwise_orthogonal_krausProj`](Papers/arxiv_2408_16858/IndependenceAndCapacity.lean)).
   - *Adjusted formulation*: Choosing one index $i(p)$ per $p$ with $P_{i(p)} \eta_p \neq 0$ still produces $N$ pairwise orthogonal nonzero vectors in $\mathbb{C}^k$ ([`card_le_of_isIndependentSet_partialTraceSystem`](Papers/arxiv_2408_16858/IndependenceAndCapacity.lean)). In addition, lines 211–216 place $e_p^k$ in the $p$-th block ($e_p^n \otimes e_p^k$), which requires $k \le n$; taking $\eta_p = e_0^n \otimes e_p^k$ works for all $n > 0$. Both constructions are formalized ([`isIndependentSet_partialTraceSystem_zero_witness`](Papers/arxiv_2408_16858/IndependenceAndCapacity.lean), [`isIndependentSet_partialTraceSystem_diag_witness`](Papers/arxiv_2408_16858/IndependenceAndCapacity.lean)).

## Source & Attribution

- **Title**: *Invariants of the quantum graph of the partial trace*
- **Author(s)**: Wojciech Paupa, Piotr M. Sołtan
- **Copyright**: Copyright © 2024 Wojciech Paupa, Piotr M. Sołtan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16858 (`arXiv:2408.16858v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of *Invariants of the quantum graph of the partial trace* (`arXiv:2408.16858v1`) by Wojciech Paupa and Piotr M. Sołtan, built exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and `PaperLib` carriers (`OperatorSubsystem`, `CStarMatrix`, `CStarMatrix.transposeCBMap`, `QuantumInformation.QuantumChannel.partialTraceLeft`/`partialTraceRight`, `Subadditive.PosSubadditive`, `TauCeti.traceCLM`).

All compiled invariants for the quantum confusability graph $S = B(\mathbb{C}^n) \otimes \mathds{1}_k$ of the partial trace channel $\mathrm{Tr}_n \otimes \mathrm{id}_k : B(\mathbb{C}^n \otimes \mathbb{C}^k) \to B(\mathbb{C}^k)$ are proved:
- **Proposition 2.1**: $\alpha(S) = k$ for $n, k > 0$ (and more generally all $n > 0, k \ge 0$; `independenceNumber_partialTraceSystem`).
- **Corollary 2.2**: $\alpha(S^{\otimes m}) = k^m$ (`independenceNumber_strongPowerPos_partialTraceSystem`) and zero-error capacity $C_0(S) = \log k$ (`zeroErrorCapacity_partialTraceSystem`).
- **Lemma 2.3**: $\|X\| \le k \|(\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)\|$ for all positive $X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$ (`norm_le_card_mul_norm_partialTraceLeft`), proved via Tomiyama's bound `‖id_n ⊗ T_k‖ ≤ k` (`norm_partialTransposeRight_le`) and a repaired two-sided Choi inequality (`norm_partialTransposeRight_le_norm_partialTraceLeft`), together with a formal counterexample to the literal intermediate inequality printed at `main.tex:242` (`not_partialTransposeRight_le_one_mapL_partialTraceLeft_fin_two`) and a direct proof of the complementary right-trace bound $\|X\| \le k \|(\mathrm{id}_n \otimes \mathrm{Tr}_k)(X)\|$ (`norm_le_card_mul_norm_partialTraceRight`). See `## Formalization Notes`.
- **Theorem 2.4**: $\vartheta(S) = k^2$ when $k < n$, and $\vartheta(S) = n k$ when $n \le k$ (`lovaszTheta_partialTraceSystem`), along with the concrete $4 \times 3$ and $3 \times 4$ block-matrix formulas matching `main.tex:290–305` and `main.tex:331–347`.
- **Corollary 2.5**: $\tilde{\vartheta}(S) = k^2$ for all $n, k > 0$ (`quantumLovaszTheta_partialTraceSystem`).

## Module Map

- [`Papers/arxiv_2408_16858.lean`](Papers/arxiv_2408_16858/): Root module re-exporting all seven submodules.
- [`KetBraAndTrace.lean`](Papers/arxiv_2408_16858/KetBraAndTrace.lean): Dirac rank-one operators (`ketBra`), operator trace (`opTrace`), positive trace-norm inequality (`norm_le_re_opTrace_of_nonneg`), Hilbert–Schmidt inner product (`hilbertSchmidtInner`), and orthogonal complement (`hsOrthogonal`).
- [`OperatorSystemGraph.lean`](Papers/arxiv_2408_16858/OperatorSystemGraph.lean): Kraus operator systems (`krausOperatorSystem`), Kraus-choice independence (`krausOperatorSystem_eq_of_channel_eq`), classical-channel specialization (`classicalChannelKraus`), strong products (`strongProduct`), and unitary transport (`mapOperatorSubsystem`).
- [`PartialTraceSystem.lean`](Papers/arxiv_2408_16858/PartialTraceSystem.lean): Standard Hilbert spaces `Cn`/`Ck`, Kraus projections `krausProj`/`krausProjRight`, partial trace channels `partialTraceLeft`/`partialTraceRight`, `CStarMatrix` bridge, $S = B(\mathbb{C}^n) \otimes \mathds{1}_k$ (`partialTraceSystem`), and Eq. (2.1) (`mem_hsOrthogonal_partialTraceSystem_iff`).
- [`QuantumGraphInvariants.lean`](Papers/arxiv_2408_16858/QuantumGraphInvariants.lean): Iterated tensor/strong powers (`iterTensorPos`, `strongPowerPos`) and the four quantum graph invariants from Definition 1.1 (`independenceNumber`, `zeroErrorCapacity`, `lovaszTheta`, `quantumLovaszTheta`) with Fekete convergence (`tendsto_zeroErrorCapacity`) and Lovász attainment (`isGreatest_lovaszTheta`).
- [`IndependenceAndCapacity.lean`](Papers/arxiv_2408_16858/IndependenceAndCapacity.lean): Section 2.1 (Proposition 2.1) and Section 2.2 (strong power identification and Corollary 2.2).
- [`PartialTransposeBound.lean`](Papers/arxiv_2408_16858/PartialTransposeBound.lean): Standard-basis transposition (`opTranspose`), partial transposition (`partialTransposeRight`), Tomiyama's bound and sharpness, repaired Choi inequalities, counterexamples to `main.tex:242`, Lemma 2.3, and the right-trace bound (`norm_le_card_mul_norm_partialTraceRight`).
- [`LovaszTheta.lean`](Papers/arxiv_2408_16858/LovaszTheta.lean): Section 2.3 (Theorem 2.4, $4 \times 3$ and $3 \times 4$ matrix examples, Corollary 2.5, and joint non-vacuity checks).
- `## Formalization Notes`: Proof discrepancies and repairs in `arXiv:2408.16858v1`.
