# Forward Operator Monoids

Lean 4 formalization of **Christopher Felder**, *Forward Operator Monoids* (`arXiv:2409.16489v1`).

## Formalization Notes

The notes below record three mathematical statement/notation discrepancies encountered when formalizing Christopher Felder, *Forward Operator Monoids*, `arXiv:2409.16489v1` (`CFelder_FOMv3_ARXIV.tex`), together with their machine-checked counterexamples on the Hardy space $H^2(\mathbb{D})$ (`TauCeti.HardySpace`) and the corresponding amended statements in `Papers.arxiv_2409_16489.OptimalApproximants`.

---

### 1. Theorem 4.7 (`\label{opa}`, lines 586–615 of `CFelder_FOMv3_ARXIV.tex`, `arXiv:2409.16489v1`)

- **Compiled statement**: Let $\mathcal{F} \subseteq \mathcal{B}(\mathcal{H})$ be a forward operator monoid, let $u \in \mathcal{H}$ be an aleph vector for $\mathcal{F}$, let $h \in \mathcal{H}$, and let $P_N u$ denote the orthogonal projection of $u$ onto $\mathrm{span}\{T_j h : j = n_0, \dots, N\}$. Theorem 4.7 asserts that $h$ is $\mathcal{F}$-inner if and only if $P_N u = P_{n_0} u$ for all $N \ge n_0$.
- **Note**: The forward implication ($h$ is $\mathcal{F}$-inner $\implies P_N u = P_{n_0} u$ for all $N \ge n_0$) holds unconditionally, whereas the converse requires the non-orthogonality condition $\langle u, h \rangle \ne 0$. In lines 598–614, deducing $\langle h, T_{n_0+1} h \rangle = 0$ from the $2 \times 2$ normal system uses $c_{n_0}^{(n_0+1)} = c_{n_0}^{(n_0)} \ne 0$, which fails whenever $\langle u, h \rangle = 0$: by Lemma 3.2 (`\label{unit_ortho}`), $\langle u, T_j h \rangle = 0$ already holds for every $j > n_0$, so any vector $h \perp u$ satisfies $P_N u = 0 = P_{n_0} u$ for all $N \ge n_0$ regardless of whether $h$ is $\mathcal{F}$-inner.
- **Counterexample (`Papers.arxiv_2409_16489.not_isInnerFor_and_forall_optimalApproximant_eq_base_hardyShiftMonoid`)**: Take the separable infinite-dimensional Hardy space $\mathcal{H} = H^2(\mathbb{D})$ (`TauCeti.HardySpace`), the unilateral forward shift monoid $\mathcal{S} = \{S^j\}_{j=0}^\infty$ (`hardyShiftMonoid`), the normalized aleph vector $u(z) = 1$ (`hardyBasis 0`), and the nonzero vector $h(z) = z + z^2$ (`hardyBasis 1 + hardyBasis 2`). Because $u \perp S^j h$ for all $j \ge 0$, one has $P_N u = 0 = P_0 u$ for every $N \ge 0$, while $\langle S h, h \rangle = \langle z^2 + z^3, z + z^2 \rangle = 1 \ne 0$, so $h$ is not $\mathcal{S}$-inner.
- **Amended statements**:
  - `Papers.arxiv_2409_16489.IsForwardOperatorMonoid.optimalApproximant_eq_base_of_isInnerFor`: unconditional forward stabilization when $h$ is $\mathcal{F}$-inner.
  - `Papers.arxiv_2409_16489.IsForwardOperatorMonoid.forall_optimalApproximant_eq_base_iff`: unconditional characterization $(\forall N \ge n_0,\, P_N u = P_{n_0} u) \iff (\langle u, h \rangle = 0 \lor \text{$h$ is $\mathcal{F}$-inner})$.
  - `Papers.arxiv_2409_16489.IsForwardOperatorMonoid.isInnerFor_iff_forall_optimalApproximant_eq_base`: sharp equivalence between $\mathcal{F}$-innerness of $h$ and stabilization $\forall N \ge n_0,\, P_N u = P_{n_0} u$ under $\langle u, h \rangle \ne 0$.

---

### 2. Proposition 4.2(iii) (lines 450–465 of `CFelder_FOMv3_ARXIV.tex`, `arXiv:2409.16489v1`)

- **Compiled statement**: Proposition 4.2 states that for a forward operator monoid $\mathcal{F} = \{T_j\}_{j = n_0}^\infty \subseteq \mathcal{B}(\mathcal{H})$, (i) $h \in \mathcal{H}$ is cyclic for $\mathcal{F}$ is equivalent to (ii) $[h]_{\mathcal{F}}$ contains an $\mathcal{F}$-cyclic vector $\sigma$, and to (iii) for every $v \in \mathcal{H}$, there exist scalars $(c_j)_{j = n_0}^\infty \subseteq \mathbb{C}$ such that $\sum_{j = n_0}^\infty c_j T_j h \to v$.
- **Note**: Density of $\mathrm{span}\{T_j h : j \ge n_0\}$ in $\mathcal{H}$ yields finite linear combinations $\sum_{j = n_0}^N c_j^{(N)} T_j h \to v$ whose coefficients depend on the truncation index $N$ (as subsequently written in Problem 4.3, line 480), rather than convergence of the partial sums of a single $N$-independent series $\sum_{j = n_0}^\infty c_j T_j h$.
- **Counterexample (`Papers.arxiv_2409_16489.isCyclicFor_and_not_exists_seq_tendsto_hardyShiftMonoid`)**: On $\mathcal{H} = H^2(\mathbb{D})$ (`TauCeti.HardySpace`) with the forward shift monoid $\mathcal{S} = \{S^j\}_{j=0}^\infty$, the outer polynomial $h(z) = 1 - z$ (`hardyBasis 0 - hardyBasis 1`) is $\mathcal{S}$-cyclic (for instance via Cesàro sums), yet for $v(z) = 1$ (`hardyBasis 0`) no sequence $(c_j)_{j=0}^\infty \subseteq \mathbb{C}$ satisfies $\sum_{j=0}^N c_j S^j h \to 1$ in $H^2(\mathbb{D})$: expanding $\left\lVert \sum_{j=0}^N c_j S^j(1 - z) - 1 \right\rVert_{H^2}^2 = |c_0 - 1|^2 + \sum_{k=1}^N |c_k - c_{k-1}|^2 + |c_N|^2$ forces $c_k = 1$ for all $k \ge 0$, leaving residual norm $|c_N| = 1 \not\to 0$.
- **Amended statements**:
  - `Papers.arxiv_2409_16489.IsForwardOperatorMonoid.isCyclicFor_tfae`: full three-way equivalence with triangular-array scalars $c_j^{(N)}$.
  - `Papers.arxiv_2409_16489.IsForwardEnumeration.isCyclicFor_of_forall_exists_seq_tendsto`: sufficiency of the single-sequence series condition for $\mathcal{F}$-cyclicity.

---

### 3. Equation (4.1) (`\label{opt-sys}`, lines 495–518 of `CFelder_FOMv3_ARXIV.tex`, `arXiv:2409.16489v1`)

- **Compiled equation**: Using an inner product linear in the first slot and conjugate-linear in the second slot (as in lines 382–383, 495, 690–691, and 845–846), line 495 derives the normal equations $\sum_{j = n_0}^N c_j^{(N)} \langle T_j h, T_k h \rangle = \langle \sigma, T_k h \rangle$ for $k = n_0, \dots, N$. Equation (4.1) displays the coefficient matrix with $(k, j)$-entry $\langle T_k h, T_j h \rangle$ rather than $\langle T_j h, T_k h \rangle = \overline{\langle T_k h, T_j h \rangle}$.
- **Discrepancy and scope**: For a general target vector $\sigma$, replacing the Gram matrix by its transpose conjugates the off-diagonal entries and alters the solution vector $c^{(N)}$ when $\langle T_j h, T_k h \rangle \notin \mathbb{R}$. When $\sigma = u$ is an aleph vector (as in Remark 4.6 and Theorem 5.8 `\label{RH-reform}`), the right-hand side vanishes in every entry past $k = n_0$, and since the inverse of an invertible Hermitian matrix has real diagonal entries, $(G_N^{-1})_{n_0, n_0} = ((G_N^T)^{-1})_{n_0, n_0}$, leaving $c_{n_0}^{(N)}$ unchanged.
- **Witness and amended statements**:
  - `Papers.arxiv_2409_16489.printedGramMatrix_ne_normalRhs_hardyShift`: concrete witness on $H^2(\mathbb{D})$ (`n₀ = 0`, `N = 1`, $h(z) = 1 + i z$, $\sigma(z) = z$) where the projection coefficients satisfy line 495 but not the transposed matrix equation in (4.1).
  - `Papers.arxiv_2409_16489.sum_mul_inner_eq_iff_eq_optimalApproximant`: exact normal-equation characterization of `optimalApproximant`.
  - `Papers.arxiv_2409_16489.inv_mulVec_zero_eq_transpose_of_isHermitian`: invariance of the initial coordinate of $G^{-1} b$ under transposition when $G$ is invertible Hermitian and $b_i = 0$ for $i \ne 0$.

## Source & Attribution

- **Title**: *Forward Operator Monoids*
- **Author**: Christopher Felder
- **Source**: `arXiv:2409.16489v1` ([https://arxiv.org/abs/2409.16489](https://arxiv.org/abs/2409.16489)), September 24, 2024 (`CFelder_FOMv3_ARXIV.tex`)
- **Copyright**: Copyright © 2024 Christopher Felder (retained under the source license)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode), including the disclaimer of warranties and limitation of liability in Section 5, under which the source work is provided as-is without warranties of any kind)
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2409_16489/` and the accompanying `README.md` file are an AI-generated formalization adapted and translated from the LaTeX preprint cited above into machine-checked definitions and proofs.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by Christopher Felder or any licensor of the original work.

## Mathematical Scope

This formalization covers all definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `arXiv:2409.16489v1` on genuine Hilbert-space and Hardy-space (`TauCeti.HardySpace`, $H^2(\mathbb{D})$) carriers:

- **Sections 2 & 3 (`ForwardMonoid.lean`)**: strict commutative monoids, forward operator monoids, all five elementary and forward properties, additive and multiplicative monoid constructors, invariant subspaces, cyclic/inner/aleph vectors, the forward shift monoid on $H^2(\mathbb{D})$ with aleph $u(z) = 1$ (Remark 2.3), non-existence of cyclic and inner vectors for non-root-of-unity scalar iterates on infinite-dimensional Hilbert spaces (Example 3.1), orthogonality of aleph vectors to non-identity orbits (Lemma 3.2), uniqueness of aleph vectors up to nonzero scalar multiples (Theorem 3.3), and the orthogonal-projection characterization of inner vectors (Proposition 3.4).
- **Section 4 (`OptimalApproximants.lean`)**: forward enumerations, triangular-array characterization of cyclicity (Proposition 4.2), finite-dimensional least-squares optimal approximants, Gram normal equations, Pythagorean distance and norm-convergence criteria (Problem 4.3), first-coefficient characterization of cyclicity via a normalized aleph vector (Theorem 4.5), and optimal-approximant stabilization for inner vectors (Theorem 4.7), together with standing-assumption-compliant counterexamples on $H^2(\mathbb{D})$ for the statement discrepancies noted in `## Formalization Notes`.
- **Section 5.1 (`PowerDilation.lean`)**: the origin-vanishing Hardy Hilbert space $H^2_0$, Nikolskii's power dilation monoid $\mathcal{T} = \{T_n\}_{n \ge 1}$ with $(T_n f)(z) = f(z^n)$, uniqueness up to scalar multiple of its aleph $u(z) = z$ (Proposition 5.2), cyclicity of $f_\lambda(z) = z(\lambda - z^d)$ if and only if $|\lambda| \ge 1$ (Proposition 5.3), and $\mathcal{T}$-innerness of $\sum_{j \ge 1} a_j z^{p_j}$ for pairwise-coprime exponents $p_j > 1$ (Proposition 5.4).
- **Section 5.2 (`NoorMonoid.lean` & `PaperLib.NumberTheory.RiemannZeta.NymanBeurling`)**: Noor's weighted composition operators $(W_n f)(z) = \frac{1 - z^n}{1 - z} f(z^n)$ and logarithm sequence $h_k(z) = \frac{1}{1 - z}\log\left(\frac{1 - z^k}{k(1 - z)}\right)$ on $H^2(\mathbb{D})$, $W_n^* W_n = n I$, semiconjugacy $T_n(I - S) = (I - S)W_n$, the semigroup identity $W_j h_k = h_{jk} - h_j$, both directions of Noor's three-way equivalence Theorem 5.5 (`\label{SWNoor}`) via `PaperLib.HardySpace.baezDuarte_noor_completeness` in `PaperLib.NumberTheory.RiemannZeta.NymanBeurling.BaezDuarteNoor`, cyclicity and non-innerness of $1$, uniqueness up to scalar multiple of the $\mathcal{W}$-aleph $u(z) = 1 - z$ (Proposition 5.6), $\mathrm{dist}^2(1 - z, [f]_{\mathcal{W}}) = 2$ and non-cyclicity when $f(0) = f'(0)$ (Corollary 5.7), per-vector equivalence of $\mathcal{W}$-cyclicity with convergence of the first Gram-system coordinate $c_1^{(N)}$, and both directions of Felder's Gram-system reformulation of `RiemannHypothesis` (Theorem 5.8, `\label{RH-reform}`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2409.16489v1`) | Source Items | Lean Module |
|:--- |:--- |:--- |
| Section 2 (`\label{n-and-d}`) | Definition 2.1 (`\label{FOM}`), properties (i)–(v), Definition 2.2 (`\label{main-def}`), Remark 2.3 | `Papers.arxiv_2409_16489.ForwardMonoid` |
| Section 3 (`\label{aleph}`) | Example 3.1, Lemma 3.2 (`\label{unit_ortho}`), Theorem 3.3 (`\label{uniqueness}`), Proposition 3.4 (`\label{cheng-inner}`) | `Papers.arxiv_2409_16489.ForwardMonoid` |
| Section 4 (`\label{least-squares}`) | Remark 4.1, Proposition 4.2, Problem 4.3, Equation (4.1) (`\label{opt-sys}`), Theorem 4.5 (`\label{al-approx}`), Theorem 4.7 (`\label{opa}`) | `Papers.arxiv_2409_16489.OptimalApproximants` |
| Section 5.1 (`\label{apps}`) | Question 5.1, Propositions 5.2, 5.3, and 5.4 | `Papers.arxiv_2409_16489.PowerDilation` |
| Section 5.2 | Theorem 5.5 (`\label{SWNoor}`), Proposition 5.6 (`\label{W-aleph}`), Equation (5.1) (`\label{avg}`), Corollary 5.7, Theorem 5.8 (`\label{RH-reform}`), $W_n^* W_n = n I$ | `Papers.arxiv_2409_16489.NoorMonoid`, `PaperLib.NumberTheory.RiemannZeta.NymanBeurling` |
