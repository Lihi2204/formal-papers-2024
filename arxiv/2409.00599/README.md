# Formalization of `arXiv:2409.00599v1` (Lee–Lee)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jihyun Lee and Kyungyong Lee, *"An unexpected property of $\mathbf{g}$-vectors for rank 3 mutation-cyclic quivers"* (`arXiv:2409.00599v1`, submitted 2024-08-31; source file `rank3_g_vec.tex`).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies, as well as minor notational clarifications, found while formalizing `arXiv:2409.00599v1` (`rank3_g_vec.tex`), together with compiling counterexamples on the Markov `(3,3,3)` exchange matrix `markovExchangeMatrix` (`Examples.lean`) and adjusted formulations (`TwoRegimes.lean`, `Main.lean`).

### 1. Theorem 3.1

- **Compiled statement**: For a rank-3 mutation-cyclic quiver $Q$, $A^{\mathbf{w}} = (G^{\mathbf{w}[m]})^T A^{[\mathbf{i}]} G^{\mathbf{w}[m]}$ for any reduced mutation sequence $\mathbf{w}$ of length $\ge 1$ starting with $\mathbf{i}$ (with $m \in \{1, 2, 3\}$ unrestricted).
- **Discrepancies**: Two additional hypotheses are required for the identity as stated:
  1. **Reduced extension ($m \ne \mathbf{w}_{\mathrm{last}}$, i.e., `IsReducedWord (w ++ [m])`)**: If $m$ equals the last vertex of $\mathbf{w}$, then $\mu_m$ cancels the preceding mutation in $G^{\mathbf{w}[m]}$ (while `aMatrixAtWord B₀ w` retains it). In `errata_thm_rank3_nonreduced` (`Examples.lean`), taking `markovExchangeMatrix` (verified skew-symmetric and mutation-cyclic), $\mathbf{w} = [2, 3]$ (0-indexed `[1, 2]`), and $m = 3$ (0-indexed `2`) gives `IsReducedWord [1, 2]` and `¬ IsReducedWord [1, 2, 2]`, with $(G^{[1,2,2]})^T A^{[1]} G^{[1,2,2]} = A^{[1, 0]} \ne A^{[1, 2]}$.
  2. **Visiting the in-neighbor of $\mathbf{i}$ (`inNeighbor B₀ i₀ ∈ w ++ [m]`)**: Even when $\mathbf{w}[m]$ is reduced, if every letter of $\mathbf{w}[m]$ lies in $\{\mathbf{i}, \mathrm{out}(Q, \mathbf{i})\}$ (so the unique in-neighbor $\mathrm{in}(Q, \mathbf{i})$ has not yet appeared — Regime 1), then $(G^{\mathbf{w}[m]})^T A^{[\mathbf{i}]} G^{\mathbf{w}[m]}$ equals $A^{\mathbf{w}[m, q]}$ rather than $A^{\mathbf{w}}$, where $q$ is the partner of $m$ in $\{\mathbf{i}, \mathrm{out}(Q, \mathbf{i})\}$. Concrete counterexamples on `markovExchangeMatrix` (where $\mathrm{out}(Q, 1) = 3$, $\mathrm{in}(Q, 1) = 2$, i.e. 0-indexed `outNeighbor 0 = 2`, `inNeighbor 0 = 1`) are verified in:
     - `errata_thm_rank3_regime1_len1` (`w = [0]`, `m = 2`, reduced length `2`): RHS equals `aMatrixAtWord markovExchangeMatrix [0, 2, 0] ≠ aMatrixAtWord markovExchangeMatrix [0]`.
     - `errata_thm_rank3_regime1_len2` (`w = [0, 2]`, `m = 0`, reduced length `3`): RHS equals `aMatrixAtWord markovExchangeMatrix [0, 2, 0, 2] ≠ aMatrixAtWord markovExchangeMatrix [0, 2]`.
- **Repairs**:
  - `thm_rank3` (`Main.lean`) proves the exact identity of Theorem 3.1 under the sharp hypotheses `IsReducedWord (w ++ [m])` and `inNeighbor B₀ i₀ ∈ w ++ [m]`.
  - `thm_rank3_dichotomy` (`Main.lean`) characterizes both Regime 1 (`inNeighbor B₀ i₀ ∉ w ++ [m]`) and Regime 2 (`inNeighbor B₀ i₀ ∈ w ++ [m]`) for every reduced word `w ++ [m]` starting at `i₀`.
  - Corollary 3.2 (`cor_rank3`, `cor_rank3_nil` in `Main.lean`) still holds unconditionally for every reduced sequence starting at `i₀` (and `[]`), since both `A^w` and `A^{w[m, q]}` have diagonal entries equal to `2`.

### 2. Base Step (Subsection 4.1)

- **Compiled statement**: Subsection 4.1 announces that the identity $A^{[\mathbf{i}]} = (G^{[\mathbf{i}, m]})^T A^{[\mathbf{i}]} G^{[\mathbf{i}, m]}$ will be shown for $(\mathbf{i}, m) = (1, 2)$ and $(1, 3)$, and that the remaining pairs $(2, 1), (2, 3), (3, 1), (3, 2)$ follow analogously.
- **Note**: Only $(\mathbf{i}, m) = (1, 2)$ is computed in the text, while $(1, 3)$ is omitted. Moreover, for the cyclic orientation of Eq. (4.1) ($b_{12}, b_{13}, b_{23} > 0$, forming the cycle $1 \to 3 \to 2 \to 1$), $(1, 3)$ — along with $(2, 1)$ and $(3, 2)$ — is the out-neighbor step in Regime 1 rather than Regime 2.
- **Formalization**: `baseStep_one_two` (`Main.lean`) verifies $(1, 2)$ (`[0, 1]`), while `baseStep_one_three` (`Main.lean`) computes $G^{[0, 2]}$ symbolically and proves $(G^{[0, 2]})^T A^{[0]} G^{[0, 2]} = A^{[0, 2, 0]}$ (distinct from $A^{[0]}$, as shown in `errata_thm_rank3_regime1_len1`). Together with `thm_rank3` and `thm_rank3_dichotomy`, all six pairs $(\mathbf{i}, m)$ are accounted for.

### 3. Inductive Step Sign Claim (Subsection 4.2)

- **Compiled step**: Subsection 4.2 notes the equivalence $[-\mathrm{sgn}(\mathbf{c}_u^{\mathbf{w}[m]}) b_{mu}^{\mathbf{w}[m]}]_+ \ne 0 \iff -\mathrm{sgn}(\mathbf{c}_u^{\mathbf{w}[m]}) b_{mu}^{\mathbf{w}[m]} > 0 \iff \mathrm{sgn}(\mathbf{c}_u^{\mathbf{w}[m]}) \ne \mathrm{sgn}(b_{mu}^{\mathbf{w}[m]})$ and immediately concludes $\mathrm{sgn}(b_{mu}^{\mathbf{w}[m]}) = -\mathrm{sgn}(\mathbf{c}_u^{\mathbf{w}[m]})$ without establishing the strict inequality $-\mathrm{sgn}(\mathbf{c}_u^{\mathbf{w}[m]}) b_{mu}^{\mathbf{w}[m]} > 0$.
- **Note**: Outside Regime 2 this strict positivity can fail. In `errata_sub4_2_regime1_sign_failure` (`Examples.lean`), on `markovExchangeMatrix` at $\mathbf{w} = [1]$ (`[0]`), $m = 3$ (`2`), and $u = 2$ (`1 = inNeighbor 0`), we have $-\mathrm{sgn}(\mathbf{c}_2^{[1,3]}) b_{3,2}^{[1,3]} = -6 < 0$, so $[-\mathrm{sgn}(\mathbf{c}_2^{[1,3]}) b_{3,2}^{[1,3]}]_+ = 0$.
- **Formalization**: `regime1_or_regime2` / `regime2At_pos_edge` (`TwoRegimes.lean`) and `inductiveStep_sub4_2` (`Main.lean`) prove by induction that $0 < -\mathrm{sgn}(\mathbf{c}_u^{\mathbf{w}[m]}) b_{mu}^{\mathbf{w}[m]}$ (together with opposite off-$m$ $\mathbf{c}$-vector signs and entrywise dominance when signs oppose) holds throughout Regime 2 (`inNeighbor B₀ i₀ ∈ w ++ [m]`), closing the induction on $G^{\mathbf{w}[m, u]} = G^{\mathbf{w}[m]} D^{(m, u)}(A^{\mathbf{w}})$.

### 4. Minor Notational Clarifications (Definition 2.2 and Corollary 3.2)

- **Definition 2.2 (Reduced mutation sequences)**: For a mutation sequence $[i_1, i_2, \dots, i_t]$ of length $t$, the source states the adjacent-inequality condition for $j \in \{1, \dots, n - 1\}$ rather than $j \in \{1, \dots, t - 1\}$. The formalization uses `TauCeti.IsReducedWord`, which enforces $i_j \ne i_{j+1}$ for all adjacent indices of any finite sequence length $t$.
- **Corollary 3.2 (Quadratic form coefficients)**: The first displayed definition of $q(x_1, x_2, x_3)$ omits absolute-value bars on $b_{ij}^{[\mathbf{i}]}$ while immediately describing $b_{ij}^{[\mathbf{i}]} > 0$ as the arrow count between $i$ and $j$ in $\mu_{\mathbf{i}}(Q)$ and writing $|b_{ij}^{[\mathbf{i}]}|$ explicitly in the displayed equation that follows. The formalization defines `quadForm` using $|B_{ij}|$ consistently throughout.

## Source & Attribution

- **Title**: *An unexpected property of $\mathbf{g}$-vectors for rank 3 mutation-cyclic quivers*
- **Author(s)**: Jihyun Lee, Kyungyong Lee
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.00599v1 (`arXiv:2409.00599v1`, submitted 2024-08-31); arXiv math.CO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every definition, lemma, theorem, corollary, example, and counterexample in `Papers.arxiv_2409_00599` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero conjectures.
- **Compiled paper coverage**: Formalizes 100% of the compiled definitions, theorems, corollaries, examples, and Section 4 proofs in `rank3_g_vec.tex`.
- **Main-theorem scope clarification (`## Formalization Notes`)**: Theorem 3.1 in the preprint requires two additional hypotheses omitted from its statement — that `w ++ [m]` remains reduced (`m` differs from the last letter of `w`) and that `w ++ [m]` visits `inNeighbor B₀ i₀` (exiting the 2-vertex alternating Regime 1 in `{i₀, outNeighbor B₀ i₀}`). Both adjusted formulations (`thm_rank3` and the two-regime dichotomy `thm_rank3_dichotomy`) are proved, while Corollary 3.2 (`cor_rank3`, `cor_rank3_nil`) holds unconditionally for every reduced word starting at `i₀` (and `[]`). Genuine-carrier counterexamples on the Markov `(3,3,3)` quiver are formalized in `Examples.lean` and detailed in `## Formalization Notes`.

## Conventions

- **Indexing**: Vertices `1, 2, 3` of the paper correspond to `0, 1, 2 : Fin 3`.
- **Quiver orientation**: `0 < B i j` (`TauCeti.HasDiagramArrow B i j`) corresponds to `B i j` arrows `i → j`.
- **Transpose convention**: `(ySeedAtWord B₀ w).cMatrix` stores $\mathbf{c}$-vectors as rows; `paperCMatrix B₀ w = ((ySeedAtWord B₀ w).cMatrix)ᵀ` stores them as columns, matching `G = ((C^\bw)^{-1})^T` (`gMatrix_eq_inv_transpose_paperCMatrix`).

## Module Structure

- `Papers/arxiv_2409_00599.lean`: Root umbrella importing all five modules below.
- `Papers/arxiv_2409_00599/Defs.lean`: Sections 2–3 definitions (`IsSkewSymmetric`, `quiverOfMatrix`, `matrixOfQuiver`, `paperCMatrix`, `paperCVector`, `posPartMat`, `colOnly`, `rowOnly`, `diagSignFlip`, `singleEntryMat`, `IsMutationCyclic`, `pseudoCartanCompanion`, `dMatrix`, `aMatrixStep`, `aMatrixAtWord`, `quadForm`) and bridges to `Mathlib`, `TauCeti`, and `PaperLib`.
- `Papers/arxiv_2409_00599/MutationCyclic.lean`: Rank-3 mutation-cyclic characterization (`IsOrientedThreeCycle`, `2 ≤ |B i j|`, `aMatrixAtWord = pseudoCartanCompanion (matrixAtWord)`), neighbor maps (`outNeighbor`, `inNeighbor`), and proof that `markovExchangeMatrix` is mutation-cyclic.
- `Papers/arxiv_2409_00599/TwoRegimes.lean`: Full two-regime structural induction (`regime1Invariant`, `regime2At`, `regime1_or_regime2`) along any reduced word starting at `i₀`.
- `Papers/arxiv_2409_00599/Main.lean`: Amended Theorem 3.1 (`thm_rank3`, `thm_rank3_companion`, `thm_rank3_dichotomy`), unconditional Corollary 3.2 (`cor_rank3`, `cor_rank3_nil`), Section 4 symbolic base and inductive steps (`baseStep_one_two`, `baseStep_one_three`, `inductiveStep_dMatrix_step`, `inductiveStep_sub4_2`), and Markov `(3,3,3)` witnesses (`thm_rank3_markov_witness`, `cor_rank3_markov_witness`).
- `Papers/arxiv_2409_00599/Examples.lean`: Explicit numerical examples from Subsection 2.1 (`markov_quiver_arrows`, `markov_initial_framed`, `markov_example2_1_step1`–`step3`) and Subsection 3.1 (`markov_section3_example1`, `markov_section3_example2`), plus counterexamples (`errata_thm_rank3_nonreduced`, `errata_thm_rank3_regime1_len1`, `errata_thm_rank3_regime1_len2`, `errata_sub4_2_regime1_sign_failure`).

## Statement-to-Declaration Correspondence

| Paper reference | Lean declaration(s) |
|:--- |:--- |
| Definition 2.1 (Exchange matrix) | `IsSkewSymmetric`, `quiverOfMatrix`, `matrixOfQuiver`, `arrowCount_quiverOfMatrix`, `hasDiagramArrow_iff_nonempty_hom` |
| Definition 2.2, Eq. (2.3) (Matrix mutation) | `matrixMutation_eq_paper`, `squareMatrixMutation_eq_paper`, `TauCeti.IsReducedWord` |
| Definition 2.4 ($C$-matrix, $G$-matrix) | `paperCMatrix`, `paperCVector`, `paperCMatrix_eq_submatrix_inr_principalExtendedAtWord`, `gMatrix_eq_inv_transpose_paperCMatrix` |
| Eq. (2.5), Definition 2.6, Eq. (2.7) (Sign-coherence, $C$/$G$-matrix mutation) | `posPartMat`, `colOnly`, `rowOnly`, `diagSignFlip`, `singleEntryMat`, `paperCMatrix_signCoherent_eq_paper`, `paperCMatrix_append_singleton_eq_paper`, `gMatrix_append_singleton_eq_paper` |
| Subsection 2.1, Eq. (2.8) (Markov quiver examples) | `markov_quiver_arrows`, `markov_initial_framed`, `markov_example2_1_step1`–`3` |
| Definition 3.1 (Mutation-cyclic quiver) | `IsMutationCyclic`, `isMutationCyclic_iff_forall_quiver_cyclic`, `IsSkewSymmetric.isOrientedThreeCycle_iff_not_isAcyclicDiagram`, `IsSkewSymmetric.two_le_abs_of_isMutationCyclic` |
| Definition 3.2 (Pseudo-Cartan companion / $A$-matrix) | `pseudoCartanCompanion`, `pseudoCartanCompanion_eq_neg_cartanCounterpart`, `IsSkewSymmetric.aMatrixAtWord_eq_pseudoCartanCompanion` |
| Definition 3.3 ($A$-mutation) | `dMatrix`, `dMatrix_conjugate_indep`, `aMatrixStep`, `aMatrixStep_eq_dMatrix_conjugate`, `aMatrixAtWord` |
| Theorem 3.1 | `thm_rank3`, `thm_rank3_companion`, `thm_rank3_dichotomy`, `thm_rank3_markov_witness` |
| Corollary 3.2 | `cor_rank3`, `cor_rank3_nil`, `quadForm`, `two_mul_quadForm_eq_dotProduct_mulVec`, `cor_rank3_markov_witness` |
| Subsection 3.1, Examples 3.3–3.4 | `markov_section3_example1`, `markov_section3_example2` |
| Eq. (4.1), Subsection 4.1 (Base Step) | `genericCyclicMatrix`, `two_le_mul_sub_of_isMutationCyclic`, `baseStep_one_two`, `baseStep_one_three` |
| Subsection 4.2, Eq. (4.2) (Inductive Step) | `regime1_or_regime2`, `inductiveStep_dMatrix_step`, `inductiveStep_sub4_2` |
