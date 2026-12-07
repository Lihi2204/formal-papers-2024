# The structure of Gram matrices of sum of squares polynomials with restricted harmonic support

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mitchell Tong Harris, *The structure of Gram matrices of sum of squares polynomials with restricted harmonic support* (`arXiv:2407.20200v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of Mitchell Tong Harris, *The structure of Gram matrices of sum of squares polynomials with restricted harmonic support* (`arXiv:2407.20200v1`, `output.tex`).

### 1. Number of `SL(2)` irreducible components and factor labels in Theorem 1 and Corollary 1 (`output.tex:238-246`, `319-323`)

- **Source location**: `output.tex`, Theorem 1 (`output.tex:238-241`), Corollary 1 (`output.tex:244-247`), and the proof of Theorem 1 (`output.tex:319-323`) in `arXiv:2407.20200v1`.
- **Note**:
  1. Theorem 1 states that when $p = q_1 \cdot q_2$ is a sum of squares with $\deg q_1 = 2d_1$, $\deg q_2 = 2d_2$, and $q_1$ a sum of powers of linear forms, there exists a positive semidefinite Gram matrix of $p$ supported on the $\lceil d_2 / 2 \rceil + 1$ components
     $$F(2, 2(d_1 + d_2)) \oplus F(2, 2(d_1 + d_2) - 4) \oplus \cdots \oplus F(2, 2d_1 - (2d_2 \bmod 4)),$$
     and Corollary 1 correspondingly states that for $p \in \bigoplus_{j = 0}^k H_{2, 2j} \|x\|^{2(d - j)} \subseteq F(2, 2d)$, the Gram matrix is supported on $\lceil k / 2 \rceil + 1$ components down to $F(2, 2d - 2k - (2k \bmod 4))$.
     However, each application of the matrix transvectant $\mathcal{T}$ lowers the degree of the corresponding binary form by $4$, while $d_2$ and $k$ already parameterize half-degrees ($\deg q_2 = 2d_2$ and highest harmonic degree $2k$). Lemma 3 (`output.tex:298-302`) establishes $\mathcal{T}^{d_2 + 1}(G[q_1] \tot M) = 0$, which places the Gram matrix in the kernel of $\mathcal{T}^{d_2 + 1}$ (respectively $\mathcal{T}^{k + 1}$ in Corollary 1)—i.e., supported on $d_2 + 1$ components down to $F(2, 2(d_1 - d_2))$ (respectively $k + 1$ components down to $F(2, 2d - 4k)$, truncated at $F(2, 0)$ or $F(2, 2)$ when $d_2 > d_1$ or $2k > d$), rather than $\lceil d_2 / 2 \rceil + 1$ (respectively $\lceil k / 2 \rceil + 1$).
  2. In the statement of Theorem 1 (`output.tex:239`), $q_1$ is assumed to be a sum of powers of linear forms, whereas the proof (`output.tex:319-323`) swaps the labels $q_1$ and $q_2$ and forms $G[q_2] \tot M$.
- **Lean counterexamples**: In [`Papers/arxiv_2407_20200/Examples.lean`](Papers/arxiv_2407_20200/Examples.lean), [`erratum_counterexample_k_two`](Papers/arxiv_2407_20200/Examples.lean) and [`erratum_counterexample_thm1`](Papers/arxiv_2407_20200/Examples.lean) construct for $d = 4$, $k = 2$ (and $d_1 = 2, d_2 = 2$, $q_1 = (x_0^2 + x_1^2)^2$, $q_2 = (x_0 - x_1)^4$) the binary octic
  $$p(x_0, x_1) = (x_0^2 + x_1^2)^2 (x_0 - x_1)^4 \in H_{2, 0}\|x\|^8 \oplus H_{2, 2}\|x\|^6 \oplus H_{2, 4}\|x\|^4,$$
  prove that $p$ is a sum of squares (`IsSumSq p`) and $q_1$ is a sum of fourth powers of real linear forms (`IsSumEvenPowers 2 2 q₁`), and prove that **every** positive semidefinite Gram matrix $Q \in S^5$ of $p$ satisfies $\mathcal{T}_4^2(Q) \ne 0$. Hence no positive semidefinite Gram matrix of $p$ is supported on $\lceil 2 / 2 \rceil + 1 = 2$ components, whereas Theorem 1 and Corollary 1 hold with $d_2 + 1 = k + 1 = 3$ components ($\mathcal{T}_4^3(Q) = 0$).
- **Amended statements**: Formalized in [`thm_main_gram_structure`](Papers/arxiv_2407_20200/GramStructure.lean) ($\mathcal{T}_{d_1 + d_2}^{d_2 + 1}(Q) = 0$, corresponding to $d_2 + 1$ components) and [`cor_main_harmonic_support_gram_structure`](Papers/arxiv_2407_20200/GramStructure.lean) ($\mathcal{T}_d^{k + 1}(Q) = 0$, corresponding to $k + 1$ components).

### 2. Minor notational typos (`output.tex:56`, `152`, `189`, `299`)

- **Source location**: `output.tex`, Eq. (1) (line 56), the unscaled canonical Gram matrix description (line 152), Proposition 3 (line 189), and Lemma 3 (line 299) in `arXiv:2407.20200v1`.
- **Note**:
  1. In Eq. (1) (`output.tex:56`), where $A^{[d]} x^{[d]} = (A x)^{[d]}$, $p(A x) = v^T (A x)^{[d]} = v^T A^{[d]} x^{[d]}$ is written as $(A^{[d]} v)^T x^{[d]}$ rather than $(A^{[d]^T} v)^T x^{[d]}$. The exact identity `eval x (linearSubst A p) = dotProduct ((inducedMatrix n d A)ᵀ.mulVec v) (monomialLift n d x)` is proved in [`eval_linearSubst_eq_dotProduct`](Papers/arxiv_2407_20200/Preliminaries.lean).
  2. In `output.tex:152`, the unscaled canonical Gram matrix $(G[p])_{\alpha, \beta} = c_{\alpha + \beta} \frac{\alpha! \beta!}{(\alpha + \beta)!}$ (cf. `output.tex:330`) is described as removing the square root from the numerator of $c_{\alpha + \beta} \frac{\sqrt{\alpha! \beta!}}{(\alpha + \beta)!}$ (yielding $\alpha! \beta!$ in the numerator, rather than omitting the factor altogether). The exact unscaled definition `p.coeff (α + β) * α! * β! / (α + β)!` is formalized in [`canonicalGramUnscaled`](Papers/arxiv_2407_20200/GramTools.lean).
  3. In Proposition 3 (`output.tex:189`), the statement writes $p \in F(n, d_1)$, $q \in F(n, d_2)$, and $d = d_1 + d_2$ for Gram matrices $A = M(p)$ and $B = M(q)$, whereas Gram matrices represent even-degree forms $p \in F(n, 2d_1)$, $q \in F(n, 2d_2)$, and $p \cdot q \in F(n, 2(d_1 + d_2))$ (cf. `output.tex:175`). In [`homGramPoly_symTensorProd`](Papers/arxiv_2407_20200/GramTools.lean), `homGramPoly (symTensorProd A B) = homGramPoly A * homGramPoly B` is proved for arbitrary matrices `A` and `B` indexed by `HomIndex n d₁` and `HomIndex n d₂`.
  4. In Lemma 3 (`output.tex:299`), the ambient dimension in $p \in F(n, 2d_1)$ is written as $n$ rather than $2$, whereas $\mathcal{T}$ and $S^{d_2 + 1}$ act on binary forms ($n = 2$). The binary-form hypothesis `p.IsHomogeneous (2 * d₁)` on `MvPolynomial (Fin 2) ℝ` is formalized in [`iterMatrixTransvectant_canonicalGram_symTensorProd`](Papers/arxiv_2407_20200/TransvectantKernel.lean).

## Source & Attribution

- **Title**: *The structure of Gram matrices of sum of squares polynomials with restricted harmonic support*
- **Author(s)**: Mitchell Tong Harris
- **Copyright**: Copyright © 2024 Mitchell Tong Harris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20200 (`arXiv:2407.20200v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, and examples in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Section 2 (Preliminaries)**: Homogeneous multi-indices `HomIndex n d`, unscaled and multinomial-scaled monomial lifts `x^{[d]}` and `\tilde{x}^{[d]}`, induced matrix actions `A^{[d]}` with `A^{[d]} x^{[d]} = (A x)^{[d]}`, Gram matrix representation `x^{[d]}ᵀ Q x^{[d]}`, congruence equivariance `p(A x) = x^{[d]}ᵀ (A^{[d]}ᵀ Q A^{[d]}) x^{[d]}`, characterization of homogeneous sums of squares via positive semidefinite Gram matrices, harmonic decomposition of `F(n, 2d)` into `⨁_{j ≤ d} H_{n, 2j} ‖x‖^{2(d - j)}`, orthogonal invariance of harmonic subspaces, Cayley's `Ω` process, the `n`-th transvectant `ψ_n(p, q)`, vanishing of odd-order transvectants on symmetric tensors, and the matrix transvectant operator `𝒯_d : S^{d + 1} → S^{d - 1}` (Definition 1).
- **Section 3 (Building Gram Matrices)**: Canonical Gram matrices `G[p]` in both unscaled and multinomial-scaled bases, congruence equivariance `G[p(Ax)] = A^{[d]ᵀ} G[p] A^{[d]}` (Eq. (4)), rank-one factorization on `(cᵀ x)^{2d}` (Proposition 1), positive semidefiniteness for sums of even powers of linear forms (`IsSumEvenPowers`, with nonnegative weights covering all nonnegative constants at `d = 0`), exact kernel characterization `ker(𝒯_d) = {G[p] | p ∈ F(2, 2d)}` for `d ≥ 2` (Proposition 2), symmetric tensor product of matrices `A \tot B`, polynomial multiplication `x^{[d₁ + d₂]}ᵀ (A \tot B) x^{[d₁ + d₂]} = p(x) q(x)` (Proposition 3), worked `4 × 4` product (Example 1), commutativity and bilinearity (Proposition 4), and preservation of positive semidefiniteness `A, B ⪰ 0 → A \tot B ⪰ 0` (Lemma 1).
- **Section 4 (Gram Matrix Structure)**: Annihilation `Ω^{2(k + 1)}((a x₁ + b x₂)^d q ⊗ (a x₁ + b x₂)^d r) = 0` for `q, r ∈ F(2, k)` (Lemma 2), annihilation `𝒯^{d₂ + 1}(G[p] \tot M) = 0` for `p ∈ F(2, 2d₁)` and symmetric `M ∈ S^{d₂ + 1}` (Lemma 3), representation of `(X₀² + X₁²)^m` as a sum of `(2m)`-th powers of real linear forms, SOS decomposition of nonnegative binary forms, the main Gram-matrix structure theorem (Theorem 1) and harmonic-support corollary (Corollary 1) in their sharp forms (`d₂ + 1` and `k + 1` components; see `## Formalization Notes`), the explicit worked computation in Example 2, and formal counterexamples for `k = 2` and `d₂ = 2`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2.1.1–2.1.2, 2.2.1 (Preliminaries) | [`Papers/arxiv_2407_20200/Preliminaries.lean`](Papers/arxiv_2407_20200/Preliminaries.lean) | `HomIndex`, `monomialLift`, `scaledMonomialLift`, `inducedMatrix`, `inducedMatrix_mulVec_monomialLift`, `homGramPoly`, `linearSubst_homGramPoly`, `isHomogeneousSOS_iff_exists_posSemidef`, `isSumSq_iff_isHomogeneousSOS`, `harmonicComponentSpace`, `harmonic_decomposition_even_degree`, `orthogonalGroup_mem_harmonicSubmodule` |
| Section 3.1–3.2 (Canonical Gram & `A \tot B`) | [`Papers/arxiv_2407_20200/GramTools.lean`](Papers/arxiv_2407_20200/GramTools.lean) | `canonicalGramUnscaled`, `canonicalGramScaled`, `homGramPoly_canonicalGramUnscaled`, `canonicalGramUnscaled_linearSubst`, `canonicalGramScaled_linearSubst`, `canonicalGramScaled_linearForm_pow`, `canonicalGramUnscaled_linearForm_pow`, `posSemidef_canonicalGramUnscaled_of_isSumEvenPowers`, `symTensorProd`, `homGramPoly_symTensorProd`, `symTensorProd_comm`, `symTensorProd_add_right`, `posSemidef_symTensorProd` |
| Section 2.2.3, 3.1 (Eq. (7), Def. 1, iterated `𝒯`) | [`Papers/arxiv_2407_20200/Transvectant.lean`](Papers/arxiv_2407_20200/Transvectant.lean) | `cayleyOmega`, `transvectantForm`, `transvectantForm_odd_symm`, `matrixTransvectant`, `iterMatrixTransvectant`, `cayleyOmega_sq_tensorOfBinaryMatrix`, `iterMatrixTransvectant_eq_zero_iff` |
| Section 3.1 (Prop. 2), 4 (Lemmas 2–3) | [`Papers/arxiv_2407_20200/TransvectantKernel.lean`](Papers/arxiv_2407_20200/TransvectantKernel.lean) | `ker_matrixTransvectant_eq_range_canonicalGramUnscaled`, `cayleyOmega_pow_linearForm_pow_mul_tmul`, `iterMatrixTransvectant_canonicalGram_symTensorProd` |
| Section 4 (Thm. 1, Cor. 1) | [`Papers/arxiv_2407_20200/GramStructure.lean`](Papers/arxiv_2407_20200/GramStructure.lean) | `normSq_pow_isSumEvenPowers`, `binaryForm_nonneg_isHomogeneousSOS`, `thm_main_gram_structure`, `cor_main_harmonic_support_gram_structure` |
| Section 3.2 (Ex. 1), 4 (Ex. 2 & counterexamples) | [`Papers/arxiv_2407_20200/Examples.lean`](Papers/arxiv_2407_20200/Examples.lean) | `example_symTensorProd_gram`, `example_thmcomputation_gram`, `example_thmcomputation_transvectant_one`, `example_thmcomputation_transvectant_two`, `erratum_counterexample_k_two`, `erratum_counterexample_thm1` |
