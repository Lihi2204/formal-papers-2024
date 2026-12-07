# Analogue of the Cauchy–Schwarz Inequality for Determinants: A Simple Proof

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Avram Sidi's preprint *"Analogue of the Cauchy–Schwarz Inequality for Determinants: A Simple Proof"* (`arXiv:2403.19691v1`).

## Source & Attribution

- **Title**: *Analogue of the Cauchy-Schwarz inequality for determinants: a simple proof*
- **Author(s)**: Avram Sidi
- **Copyright**: Copyright © 2024 Avram Sidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19691 (`arXiv:2403.19691v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled mathematical definitions, lemmas, and theorems in `main.tex` (`arXiv:2403.19691v1`, 2024-03-05), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`s:

1. **Euclidean $\ell_2$ norm and Hadamard's determinant inequality** (Footnotes 1–2): representation $\|z\| = \sqrt{\mathrm{Re}(z^* z)}$ for $z \in \mathbb{C}^q$ and Hadamard's upper bound $|\det H| \le \prod_{j=1}^s \|h_j\|$ for square complex matrices $H \in \mathbb{C}^{s \times s}$.
2. **Rectangular unitary contraction** (Lemma 1): for $U, V \in \mathbb{C}^{m \times n}$ satisfying $U^* U = I_n$ and $V^* V = I_n$, $|\det(U^* V)| \le 1$, with equality if and only if the columns of $U$ and $V$ span the same subspace of $\mathbb{C}^m$. Because $U^* U = I_n$ automatically implies $n \le m$ and the square case $m = n$ satisfies the same bound and equivalence unconditionally, `lemma_one` is stated and proved for all $m, n \in \mathbb{N}$ (directly specializing to the rectangular regime $m > n$).
3. **Unweighted determinant Cauchy–Schwarz inequality** (Theorem 2): for all $m, n \in \mathbb{N}$ and $A, B \in \mathbb{C}^{m \times n}$,
   $$|\det(A^* B)|^2 \le \det(A^* A)\det(B^* B),$$
   together with the complete case analysis: equality with all Gram determinants vanishing when $m < n$, unconditional equality when $m = n$, equality with vanishing determinants when $m > n$ and $\mathrm{rank}(A) < n$ or $\mathrm{rank}(B) < n$, and equality if and only if $\mathrm{span}(A) = \mathrm{span}(B)$ when $m > n$ and $\mathrm{rank}(A) = \mathrm{rank}(B) = n$.
4. **Weighted determinant Cauchy–Schwarz inequality** (Theorem 3): for all $m, n \in \mathbb{N}$, $A, B \in \mathbb{C}^{m \times n}$, and Hermitian positive-definite $M \in \mathbb{C}^{m \times m}$,
   $$|\det(A^* M B)|^2 \le \det(A^* M A)\det(B^* M B),$$
   together with the same complete equality characterization across all dimension and rank regimes, proved via the Hermitian square root $M^{1/2}$.

Because $(A^* A)$ and $(A^* M A)$ are Hermitian positive semidefinite, their determinants are nonnegative real numbers embedded in $\mathbb{C}$; the formalization provides both `ComplexOrder` inequalities in $\mathbb{C}$ and real-part inequalities in $\mathbb{R}$. Concrete non-diagonal $3 \times 3$ Hermitian positive-definite and full-rank $3 \times 2$ complex witnesses verify non-vacuity and sharpness for both strict inequality and equality.

## Module Structure

- [`Papers/arxiv_2403_19691.lean`](Papers/arxiv_2403_19691/): Top-level module re-exporting all formalization modules under `Papers.arxiv_2403_19691`.
- [`Papers/arxiv_2403_19691/RectUnitary.lean`](Papers/arxiv_2403_19691/RectUnitary.lean): Euclidean $\ell_2$ norm identity, Hadamard's determinant inequality, rectangular unitary contraction bound and equality criterion, and $3 \times 2$ rectangular unitary witnesses.
- [`Papers/arxiv_2403_19691/DeterminantCauchySchwarz.lean`](Papers/arxiv_2403_19691/DeterminantCauchySchwarz.lean): Unweighted and Hermitian positive-definite weighted determinant Cauchy–Schwarz inequalities, full equality analyses, and $3 \times 3$ and $3 \times 2$ witnesses.
- [`PaperLib/LinearAlgebra/Matrix/GramCauchySchwarz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/GramCauchySchwarz.lean): General `RCLike`-scalar library infrastructure for Hadamard's inequality, rectangular isometries, thin QR factorization, rectangular unitary contractions, and unweighted/weighted Gram determinant Cauchy–Schwarz inequalities.

## Source-to-Lean Correspondence

All paper-specific declarations live in `namespace Papers.arxiv_2403_19691`. Because `lemma` and `theorem` share a single counter in `main.tex`, the compiled statements are numbered **Lemma 1**, **Theorem 2**, and **Theorem 3** (corresponding to the bundled Lean declarations `lemma_one`, `theorem_one`, and `theorem_two`, respectively):

| Source Item (`arXiv:2403.19691v1`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Footnote 1 ($\|z\| = \sqrt{z^* z}$) | `euclidean_norm_eq_sqrt` | `RectUnitary.lean` |
| Footnote 2 (Hadamard's inequality) | `hadamard_det_le`, `hadamard_det_le_sqrt` | `RectUnitary.lean` |
| Lemma 1, Eq. (1) | `rectUnitary_dim_le`, `rectUnitary_norm_det_le`, `rectUnitary_norm_det_eq_one_iff`, `lemma_one` | `RectUnitary.lean` |
| Theorem 2, Eq. (7) | `cauchySchwarz_det`, `cauchySchwarz_det_re`, `cauchySchwarz_det_eq_of_lt`, `cauchySchwarz_det_eq_of_eq`, `cauchySchwarz_det_eq_of_rank_lt`, `cauchySchwarz_det_eq_iff_of_rank_eq`, `theorem_one` | `DeterminantCauchySchwarz.lean` |
| Theorem 3, Eq. (8) | `cauchySchwarz_det_posDef`, `cauchySchwarz_det_posDef_re`, `cauchySchwarz_det_posDef_eq_of_lt`, `cauchySchwarz_det_posDef_eq_of_eq`, `cauchySchwarz_det_posDef_eq_of_rank_lt`, `cauchySchwarz_det_posDef_eq_iff_of_rank_eq`, `theorem_two` | `DeterminantCauchySchwarz.lean` |
| Non-vacuity & sharpness witnesses | `witnessUnitary_strict_ineq`, `witnessUnitary_eq`, `witness_strict_ineq`, `witness_eq` | `RectUnitary.lean`, `DeterminantCauchySchwarz.lean` |
