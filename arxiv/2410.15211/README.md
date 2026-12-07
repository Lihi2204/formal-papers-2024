# Vector Fourier Analysis on Compact Groups and Assiamoua Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yaogan Mensah's paper *Vector Fourier analysis on compact groups and Assiamoua spaces* (`arXiv:2410.15211v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below concern compiled text in `main.tex` (`arXiv:2410.15211v2`). Every discrepancy is accompanied by a compiling counterexample on genuine mathematical carriers under the paper's standing assumptions, together with the amended theorem.

### 1. Scalar Plancherel Norm on Non-Abelian Compact Groups (Section 3, Theorem 3.3, lines 105–109)

- **Source statement (`arXiv:2410.15211v2`, lines 84–85 and 105–109)**: Section 3 item (1) defines $\ell^p\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$ using the operator norm $\|T_\sigma\|_{B(H_\sigma)}$, and Theorem 3.3 states that $f \mapsto \widehat{f}$ is an isometric isomorphism from $L^2(G)$ onto $\ell^2\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$ for every compact group $G$.
- **Note**: For any representation space $H_\sigma$ of dimension $d_\sigma \ge 2$, the operator norm $\|T_\sigma\|_{B(H_\sigma)}$ is strictly smaller than the Hilbert–Schmidt norm $\|T_\sigma\|_{\mathrm{HS}}$ on operators of rank $\ge 2$ (for instance, $\|\mathrm{id}_{H_\sigma}\|_{B(H_\sigma)} = 1$ whereas $\|\mathrm{id}_{H_\sigma}\|_{\mathrm{HS}} = \sqrt{d_\sigma}$). Consequently, the map into `ScalarEllPDirectSum G 2` is a contraction (`norm_scalarFourierEllTwo_le`) rather than an isometry whenever $\widehat{G}$ contains an irreducible representation of dimension $\ge 2$.
- **Counterexample and repair (`Papers/arxiv_2410_15211/ScalarFourier.lean`)**:
  - `exists_repDimNat_ge_two_perm3` proves that $G = S_3$ (`Equiv.Perm (Fin 3)` with the discrete topology) admits $\sigma \in \widehat{G}$ with $d_\sigma \ge 2$, and `not_isometry_scalarFourier_ell2_opNorm_perm3` constructs $f \in L^2(S_3)$ with $\|\widehat{f}\|_{\ell^2\text{-}\bigoplus B(H_\sigma)} = \sqrt{d_\sigma} < d_\sigma = \|f\|_{L^2(S_3)}$.
  - `scalarPlancherelEquiv` establishes the exact isometric isomorphism $L^2(G) \simeq_{\ell i} \ell^2_{\mathrm{HS}}\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$ (`ScalarHilbertSchmidtDirectSum G`) for all compact Hausdorff groups $G$, and `scalarPlancherelAbelianEquiv` shows that the operator-norm statement holds verbatim when $G$ is abelian (`repDimNat_eq_one_of_commGroup`).

### 2. Vector Plancherel Theorem and Inversion Formula (Section 4, Theorem 4.4, lines 158–161)

- **Source statement (`arXiv:2410.15211v2`, lines 114 and 158–161)**: Section 4 takes $A$ to be an arbitrary complex Banach space, and Theorem 4.4 states that $f \mapsto \widehat{f}$ is an isometry from $L^2(G, A)$ onto $\mathscr{S}_2(\widehat{G}, A)$ with inversion formula
  $$f(x) = \sum_{\sigma \in \widehat{G}} d_\sigma \sum_{i=1}^{d_\sigma} \sum_{j=1}^{d_\sigma} \widehat{f}(\sigma) \langle \sigma(x)\xi_j^\sigma, \xi_i^\sigma \rangle, \quad x \in G.$$
- **Discrepancies**:
  1. *Hilbert hypothesis on $A$*: The $L^2(G, A) \simeq_{\ell i} \mathscr{S}_2(\widehat{G}, A)$ isometry requires $A$ to be a complex Hilbert space (an instance of Kwapień's characterization of spaces isomorphic to Hilbert spaces). For $G = \mathbb{Z}/2\mathbb{Z}$ (`Multiplicative (ZMod 2)`) and the non-Hilbert complex Banach space $A = \ell^1_2$ (`PiLp 1 (fun _ : Fin 2 ↦ ℂ)`), the function $f(1) = e_0$, $f(-1) = e_1$ has $\|f\|_{L^2(G, A)} = 1$ while $\|\widehat{f}\|_{\mathscr{S}_2(\widehat{G}, A)}^2 \ge 3/2 > 1$.
  2. *Basis-argument order and convergence mode in inversion*: Line 160 omits the basis arguments to the sesquilinear map $\widehat{f}(\sigma)$. With Assiamoua's formula $\widehat{f}(\sigma)(\xi, \eta) = \int_G \langle \sigma(x)^* \xi, \eta \rangle_{H_\sigma} f(x)\,dx$, Peter–Weyl synthesis pairs $\langle \xi_i^\sigma, \sigma(x)\xi_j^\sigma \rangle$ with $\widehat{f}(\sigma)(\xi_i^\sigma, \xi_j^\sigma)$, whereas the transposed evaluation $\widehat{f}(\sigma)(\xi_j^\sigma, \xi_i^\sigma)$ fails on non-abelian compact groups such as $S_3$. Moreover, for general $f \in L^2(G, A)$ the Fourier series converges unconditionally in $L^2(G, A)$, and uniformly/pointwise on $C(G, A)$ under Fourier series summability.
- **Counterexamples and repairs (`Papers/arxiv_2410_15211/VectorFourier.lean`)**:
  - `erratum_plancherel_non_hilbert_of_card_two` and `erratum_plancherel_non_hilbert_counterexample` formalize the $\mathbb{Z}/2\mathbb{Z}$ and $\ell^1_2$ norm discrepancy.
  - `erratum_transposed_fourier_inversion_of_nonabelian` and `erratum_transposed_fourier_inversion_counterexample` prove that transposed basis evaluation fails on $S_3$.
  - `vectorPlancherelEquiv` proves the surjective linear isometry $L^2(G, A) \simeq_{\ell i} \mathscr{S}_2(\widehat{G}, A)$ for complex Hilbert spaces $A$; `hasSum_vectorFourier_l2` proves unconditional $L^2$ Fourier inversion for Hilbert $A$; and `hasSum_vectorFourier_continuous` / `hasSum_vectorFourier_continuous_apply` prove uniform and pointwise Fourier inversion on $C(G, A)$ for arbitrary complex Banach spaces $A$ with summable Fourier series.

### 3. Endpoint Duality at $p = 1, q = \infty$ on Non-Abelian Compact Groups (Section 6, Theorem 6.3, lines 215–224)

- **Source statement (`arXiv:2410.15211v2`, lines 215–224)**: Theorem 6.3 asserts for every $1 \le p < \infty$ (including $p = 1$, $q = \infty$) that $T : \mathscr{S}_q(\widehat{G}, A^*) \to (\mathscr{S}_p(\widehat{G}, A))^*$,
  $$\langle T\theta, \varphi \rangle = \sum_{\sigma \in \widehat{G}} d_\sigma \sum_{i=1}^{d_\sigma} \sum_{j=1}^{d_\sigma} \langle \theta(\sigma)(\xi_j^\sigma, \xi_i^\sigma), \varphi(\sigma)(\xi_j^\sigma, \xi_i^\sigma) \rangle,$$
  is a surjective linear isometry.
- **Note**: For $1 < p < \infty$, the $\ell^p$-$\ell^q$ Hölder pairing is indeed a surjective linear isometry. At $p = 1$, $q = \infty$, however, $\mathscr{S}_\infty(\widehat{G}, A^*)$ carries the supremum of the sesquilinear operator norms $\|\theta(\sigma)\|_{\mathscr{S}(H_\sigma \times H_\sigma, A^*)}$, whereas $(\mathscr{S}_1(\widehat{G}, A))^*$ is isometrically isomorphic to $\ell^\infty(\{(\sigma, j, i)\}, A^*)$ with the supremum over individual orthonormal basis matrix entries $\|\theta(\sigma)(\xi_j^\sigma, \xi_i^\sigma)\|_{A^*}$. Whenever $d_\sigma \ge 2$, the sesquilinear operator norm can exceed the maximum basis matrix entry (e.g., $\sqrt{2}$ vs $1$).
- **Counterexample and repairs (`Papers/arxiv_2410_15211/TensorAndTopology.lean`)**:
  - `exists_counterexample_assiamouaDualMap_one_of_dim_ge_two`, `exists_counterexample_assiamouaDualMap_one_perm3`, and `not_isometry_assiamouaDualMap_one_perm3` construct $\theta \in \mathscr{S}_\infty(\widehat{S_3}, \mathbb{C}^*)$ with $\|T\theta\| = 1$ and $\sqrt{2} \le \|\theta\|$.
  - `assiamouaDualEquiv` proves the surjective linear isometry $\mathscr{S}_q(\widehat{G}, A^*) \simeq_{\ell i} (\mathscr{S}_p(\widehat{G}, A))^*$ for all $1 < p < \infty$; `assiamouaOneDualEquiv` establishes the exact isometric dual $(\mathscr{S}_1(\widehat{G}, A))^* \simeq_{\ell i} \ell^\infty(\{(\sigma, j, i)\}, A^*)$ for general compact groups; and `assiamouaDualOneAbelianEquiv` shows that $T$ is a surjective linear isometry at $p = 1$ whenever $G$ is abelian.

### 4. Bessel-Potential Sobolev Spaces $H_\gamma^s(G, A)$ over Non-Hilbert Banach Spaces (Section 7, Theorem 7.1(1)–(2), lines 237–241)

- **Source statement (`arXiv:2410.15211v2`, lines 237–241)**: Theorem 7.1 states for any compact group $G$ and arbitrary complex Banach space $A$ that:
  1. $H_\gamma^s(G, A)$ is a Banach space;
  2. $H_\gamma^s(G, A)$ is continuously embedded in $L^2(G, A)$ with $\|f\|_{L^2(G, A)} \le \|f\|_{H_\gamma^s(G, A)}$.
- **Note**: Theorem 7.1(3) (continuous embedding into $C(G, A)$ when $\sum_{\sigma \in \widehat{G}} d_\sigma^3 (1 + \gamma(\sigma)^2)^{-s} < \infty$) holds for arbitrary complex Banach spaces $A$. In contrast, items (1) and (2) depend on the $L^2(G, A) \simeq_{\ell i} \mathscr{S}_2(\widehat{G}, A)$ Plancherel theorem and fail for general non-Hilbert Banach spaces $A$:
  - Already on $G = \mathbb{Z}/2\mathbb{Z}$, $A = \ell^1_2$, and $\gamma \equiv 0$, the element $f(1) = (1, 1)$, $f(-1) = (1, -1)$ satisfies $\|f\|_{H_0^s(G, A)} = \sqrt{2} < 2 = \|f\|_{L^2(G, A)}$ for every $s \in \mathbb{R}$.
  - On $G = S^1$ (`Multiplicative (AddCircle (1 : ℝ))`), $A = \ell^1(\mathbb{N}, \mathbb{C})$, and $\gamma \equiv 0$, the partial sums $f_N(x) = \sum_{k=0}^{N-1} (k+1)^{-1} \chi_k(x) e_k$ form a Cauchy sequence in $H_0^s(S^1, \ell^1)$ with $\|f_N\|_{L^2(S^1, \ell^1)} = \sum_{k=1}^N k^{-1} \to \infty$ and no limit in $H_0^s(S^1, \ell^1)$.
- **Counterexamples and repairs (`Papers/arxiv_2410_15211/SobolevSpace.lean` and `Papers/arxiv_2410_15211/SobolevExamples.lean`)**:
  - `erratum_sobolev_norm_le_non_hilbert_counterexample` disproves $\|f\|_{L^2(G, A)} \le \|f\|_{H_\gamma^s(G, A)}$ on $\mathbb{Z}/2\mathbb{Z}$ with $A = \ell^1_2$.
  - `erratum_sobolev_not_continuous_embedding_non_hilbert` and `erratum_sobolev_not_complete_non_hilbert` prove that $H_0^s(S^1, \ell^1)$ is neither continuously embedded in $L^2(S^1, \ell^1)$ nor complete.
  - `completeSpace_sobolevSpace` and `sobolevToLpCLM` (`norm_toLp_le_sobolevSpace`) prove Theorem 7.1(1)–(2) for complex Hilbert spaces $A$ when $s \ge 0$, while `sobolevToContinuousMapCLM` and `completeSpace_sobolevSpace_of_summable` prove Theorem 7.1(3) (and Banach completeness under the embedding summability hypothesis) for arbitrary complex Banach spaces $A$.

## Source & Attribution

- **Title**: *Vector Fourier analysis on compact groups and Assiamoua spaces*
- **Author(s)**: Yaogan Mensah
- **Copyright**: Copyright © 2024 Yaogan Mensah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15211 (`arXiv:2410.15211v2`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers Sections 2–8 of `arXiv:2410.15211v2` (`main.tex`) over compact Hausdorff topological groups $G$ equipped with normalized Haar probability measure (`TauCeti.haarProb G`) and complex Banach or Hilbert spaces $A$, all inside `namespace Papers.arxiv_2410_15211`:

- **Section 2 (Representation theory of compact groups)**: strongly continuous unitary representations, invariant subspaces, finite-dimensionality and algebraic irreducibility of topologically irreducible unitary representations, unitary equivalence, and classification of the unitary dual $\widehat{G}$ (`UnitaryDual G`).
- **Section 3 (Scalar Fourier analysis)**: scalar Fourier operators $\widehat{f}(\sigma) \in B(H_\sigma)$, direct-sum spaces $\ell^p\text{-}\bigoplus B(H_\sigma)$, $\ell^\infty\text{-}\bigoplus B(H_\sigma)$, and $c_0\text{-}\bigoplus B(H_\sigma)$, boundedness on $L^1(G)$, the Riemann–Lebesgue lemma, and the Hilbert–Schmidt Plancherel theorem (with exact abelian specialization and a non-abelian $S_3$ counterexample for the operator norm; see `## Formalization Notes`).
- **Section 4 (Vector-valued Fourier analysis and Assiamoua spaces)**: bounded sesquilinear maps $\mathscr{S}(H_\sigma \times H_\sigma, A)$, Assiamoua's formula $\widehat{f}(\sigma)(\xi, \eta) = \int_G \langle \sigma(x)^* \xi, \eta \rangle_{H_\sigma} f(x)\,dx$, Assiamoua spaces $\mathscr{S}_p(\widehat{G}, A)$ ($1 \le p \le \infty$) and $\mathscr{S}_0(\widehat{G}, A)$, $L^1$ boundedness and Hahn–Banach uniqueness, vector Riemann–Lebesgue lemma and norm density of $\widehat{L^1(G, A)}$ in $\mathscr{S}_0(\widehat{G}, A)$, repaired Plancherel isometry $L^2(G, A) \simeq_{\ell i} \mathscr{S}_2(\widehat{G}, A)$ for complex Hilbert spaces $A$, unconditional $L^2$ and uniform/pointwise continuous Fourier inversion, and counterexamples to the unpatched Plancherel and transposed inversion statements.
- **Section 5 (Projective tensor product realization)**: conjugate Hilbert spaces $\overline{H}_\sigma$, finite-dimensional projective tensor carriers $H_\sigma \widehat{\otimes}_\pi \overline{H}_\sigma$, isometric linearization $\mathscr{S}(H_\sigma \times H_\sigma, A) \simeq_{\ell i} \mathfrak{B}(H_\sigma \widehat{\otimes}_\pi \overline{H}_\sigma, A)$, projective-tensor Assiamoua spaces $\mathfrak{B}_p(\widehat{G}, A) \simeq_{\ell i} \mathscr{S}_p(\widehat{G}, A)$, and the tensor Plancherel isometry $L^2(G, A) \simeq_{\ell i} \mathfrak{B}_2(\widehat{G}, A)$ for Hilbert $A$.
- **Section 6 (Topological properties)**: Banach-space completeness of $\mathscr{S}_p(\widehat{G}, A)$, $\mathscr{S}_0(\widehat{G}, A)$, and $\mathfrak{B}_p(\widehat{G}, A)$, Hilbert-space structure on $\mathscr{S}_2(\widehat{G}, A)$ when $A$ is Hilbert, sharp isometric duality $\mathscr{S}_q(\widehat{G}, A^*) \simeq_{\ell i} (\mathscr{S}_p(\widehat{G}, A))^*$ for $1 < p < \infty$, exact coordinate-$\ell^\infty$ duality at $p = 1$ (with abelian exactness and an $S_3$ counterexample).
- **Sections 7–8 (Bessel-potential Sobolev spaces and open directions)**: Sobolev spaces $H_\gamma^s(G, A)$ and $H_\gamma^{s, p}(G, A)$ (Section 8 item 4), Hilbert completeness and contractive $L^2$ embedding for Hilbert $A$ and $s \ge 0$, continuous embedding $H_\gamma^s(G, A) \hookrightarrow C(G, A)$ for general complex Banach spaces $A$ under $\sum_{\sigma \in \widehat{G}} d_\sigma^3 (1 + \gamma(\sigma)^2)^{-s} < \infty$, non-Hilbert Banach counterexamples on $\mathbb{Z}/2\mathbb{Z}$ and $S^1$, classification $\widehat{S^1} \simeq \mathbb{Z}$, and joint intended-domain non-vacuity witnesses on $S_3$ and $S^1$ (Section 8 items 1–3 pose open research questions).

## Module Map

- [`Papers/arxiv_2410_15211.lean`](Papers/arxiv_2410_15211/): root umbrella importing all six modules below.
- [`Papers/arxiv_2410_15211/Basic.lean`](Papers/arxiv_2410_15211/Basic.lean): Section 2 representation theory, bounded sesquilinear maps, Assiamoua's Fourier transform, and `AssiamouaSpace` / `AssiamouaZeroSpace`.
- [`Papers/arxiv_2410_15211/ScalarFourier.lean`](Papers/arxiv_2410_15211/ScalarFourier.lean): Section 3 scalar Fourier analysis (`ScalarEllPDirectSum`, `ScalarC0DirectSum`, `ScalarHilbertSchmidtDirectSum`, Theorems 3.1–3.3, abelian exactness, and $S_3$ counterexample).
- [`Papers/arxiv_2410_15211/VectorFourier.lean`](Papers/arxiv_2410_15211/VectorFourier.lean): Section 4 vector-valued Fourier analysis (Theorems 4.2–4.4, Fourier inversion, and non-Hilbert / non-abelian counterexamples).
- [`Papers/arxiv_2410_15211/TensorAndTopology.lean`](Papers/arxiv_2410_15211/TensorAndTopology.lean): Section 5 projective tensor realization (`ConjHilbert`, `TensorAssiamouaSpace`) and Section 6 topological/duality properties (Theorems 6.1–6.3 and $p = 1$ duality analysis).
- [`Papers/arxiv_2410_15211/SobolevSpace.lean`](Papers/arxiv_2410_15211/SobolevSpace.lean): Section 5 tensor Plancherel isometry (`tensorPlancherelEquiv`) and Sections 7–8 Sobolev spaces (`SobolevSpace`, `SobolevLpSpace`, amended Theorem 7.1(1)–(3)).
- [`Papers/arxiv_2410_15211/SobolevExamples.lean`](Papers/arxiv_2410_15211/SobolevExamples.lean): non-Hilbert counterexamples to Theorem 7.1(1)–(2), classification of $\widehat{S^1} \simeq \mathbb{Z}$, and joint non-vacuity witnesses on $S_3$ and $S^1$.
- `## Formalization Notes`: detailed summary of the four compiled-source discrepancies and their Lean counterexamples and repairs.

## Main Formalized Results

| Source Location | Lean Declaration(s) | Summary |
|:--- |:--- |:--- |
| Section 2 (lines 58–72) | `IsStronglyContinuousUnitary`, `finiteDimensional_of_isTopologicallyIrreducible`, `isIrreducible_of_isTopologicallyIrreducible`, `UnitaryDual`, `existsUnique_unitaryDual_of_isTopologicallyIrreducible` | Finite-dimensionality and algebraic irreducibility of topologically irreducible unitary representations of compact groups, and classification of $\widehat{G}$. |
| Section 3, items (1)–(3) & Thm. 3.1 (lines 83–100) | `ScalarEllPDirectSum`, `ScalarC0DirectSum`, `scalarFourierEllInftyCLM`, `norm_scalarFourierEllInftyCLM_le` | Direct-sum operator spaces and contraction $L^1(G) \toL[\mathbb{C}] \ell^\infty\text{-}\bigoplus B(H_\sigma)$. |
| Section 3, Thm. 3.2 (lines 101–103) | `scalarFourier_mem_c0`, `scalarFourierC0CLM` | Scalar Riemann–Lebesgue lemma into $c_0\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$. |
| Section 3, Thm. 3.3 (lines 105–110) | `ScalarHilbertSchmidtDirectSum`, `scalarPlancherelEquiv`, `scalarPlancherelAbelianEquiv`, `not_isometry_scalarFourier_ell2_opNorm_perm3` | Hilbert–Schmidt Plancherel isometry, abelian operator-norm exactness, and $S_3$ operator-norm counterexample. |
| Section 4, Eq. (1) & Def. 4.1 (lines 120–145) | `SesqMap`, `vectorFourier`, `vectorFourier_apply`, `AssiamouaSpace`, `AssiamouaZeroSpace` | Assiamoua's formula and the spaces $\mathscr{S}_p(\widehat{G}, A)$ ($1 \le p \le \infty$) and $\mathscr{S}_0(\widehat{G}, A)$. |
| Section 4, Thm. 4.2 (lines 150–152) | `vectorFourierInftyCLM`, `norm_vectorFourierInftyCLM_le`, `vectorFourierInftyCLM_injective` | Linearity, contraction bound, and Hahn–Banach injectivity of $L^1(G, A) \toL[\mathbb{C}] \mathscr{S}_\infty(\widehat{G}, A)$. |
| Section 4, Thm. 4.3 (lines 154–156) | `vectorFourier_mem_assiamouaZeroSubmodule`, `vectorFourierZeroCLM`, `denseRange_vectorFourierZeroCLM` | Vector Riemann–Lebesgue lemma and norm density of $\widehat{L^1(G, A)}$ in $\mathscr{S}_0(\widehat{G}, A)$. |
| Section 4, Thm. 4.4 (lines 158–161) | `vectorPlancherelEquiv`, `hasSum_vectorFourier_l2`, `hasSum_vectorFourier_continuous`, `erratum_plancherel_non_hilbert_counterexample`, `erratum_transposed_fourier_inversion_counterexample` | Repaired Plancherel isometry $L^2(G, A) \simeq_{\ell i} \mathscr{S}_2(\widehat{G}, A)$ for Hilbert $A$, $L^2$ and continuous inversion, and counterexamples. |
| Section 5, Eq. (2) & Def. 5.1 (lines 165–199) | `ConjHilbert`, `TensorCarrier`, `sesqEquivTensorCLM`, `TensorAssiamouaSpace`, `assiamouaEquivTensorAssiamoua`, `tensorPlancherelEquiv` | Projective tensor realization $\mathfrak{B}_p(\widehat{G}, A) \simeq_{\ell i} \mathscr{S}_p(\widehat{G}, A)$ and tensor Plancherel isometry. |
| Section 6, Thm. 6.1 (lines 202–205) | `completeSpace_assiamouaSpace`, `completeSpace_assiamouaZeroSpace`, `completeSpace_tensorAssiamouaSpace` | Banach-space completeness of $\mathscr{S}_p(\widehat{G}, A)$, $\mathscr{S}_0(\widehat{G}, A)$, and $\mathfrak{B}_p(\widehat{G}, A)$. |
| Section 6, Thm. 6.2 & Eq. (3) (lines 207–213) | `instInnerProductSpaceAssiamouaSpaceTwo`, `inner_assiamouaSpace_two` | Hilbert-space structure and inner-product series on $\mathscr{S}_2(\widehat{G}, A)$ for Hilbert $A$. |
| Section 6, Thm. 6.3 (lines 215–224) | `assiamouaDualMap`, `assiamouaDualEquiv`, `assiamouaOneDualEquiv`, `assiamouaDualOneAbelianEquiv`, `not_isometry_assiamouaDualMap_one_perm3` | Duality isomorphism $\mathscr{S}_q(\widehat{G}, A^*) \simeq_{\ell i} (\mathscr{S}_p(\widehat{G}, A))^*$ for $1 < p < \infty$, $p = 1$ coordinate-$\ell^\infty$ dual, abelian exactness, and $S_3$ counterexample. |
| Sections 7–8, Thm. 7.1 (lines 230–276) | `SobolevSpace`, `SobolevLpSpace`, `completeSpace_sobolevSpace`, `sobolevToLpCLM`, `sobolevToContinuousMapCLM`, `erratum_sobolev_norm_le_non_hilbert_counterexample`, `erratum_sobolev_not_complete_non_hilbert`, `nonvacuous_sobolev_nonabelian_perm3`, `nonvacuous_sobolev_infinite_circle` | Bessel-potential Sobolev spaces $H_\gamma^s(G, A)$ and $H_\gamma^{s, p}(G, A)$, Hilbert completeness and $L^2$ embedding, continuous embedding into $C(G, A)$ for Banach $A$, non-Hilbert counterexamples, and joint non-vacuity witnesses. |
