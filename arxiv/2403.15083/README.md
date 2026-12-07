# SIMAP: A Simplicial-Map Layer for Neural Networks (`arXiv:2403.15083v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical foundations and theoretical results of Rocio Gonzalez-Diaz, Miguel A. Gutiérrez-Naranjo, and Eduardo Paluzo-Hidalgo, *"SIMAP: A simplicial-map layer for neural networks"* (`arXiv:2403.15083v1`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing Rocio Gonzalez-Diaz, Miguel A. Gutiérrez-Naranjo, and Eduardo Paluzo-Hidalgo, *"SIMAP: A simplicial-map layer for neural networks"* (`arXiv:2403.15083v1`), together with compiling Lean 4 counterexamples on the paper's exact objects and sharp amended theorems in [`Papers/arxiv_2403_15083/ClassificationCapacity.lean`](Papers/arxiv_2403_15083/ClassificationCapacity.lean).

---

### 1. VC-Dimension of the Vertex-Indexed SIMAP Layer (`Theorem 3.6`, Section 3.3, line 526)

#### Source Statement (`arXiv:2403.15083v1`)

In Section 3.3 (`main.tex`, lines 508–532), the SIMAP layer after $k$ barycentric subdivisions of the enclosing $n$-simplex $\sigma \subset \mathbb{R}^n$ is defined via the global barycentric coordinate vector $\xi_{\operatorname{Sd}^k \sigma}(x)$ and a single vertex-indexed weight matrix $\Omega^k$ (for instance, a $(2^{n+1}-1) \times (C+1)$ matrix at $k = 1$, line 512, and a $25 \times 2$ matrix at $n = 2, k = 2$, line 685):
$$\mathcal{N}^k(x) = \operatorname{softmax}\!\big(\xi_{\operatorname{Sd}^k \sigma}(x) \cdot \Omega^k\big).$$
`Theorem 3.6` (line 526) states that for all $k \ge 0$,
$$\mathrm{VC}(\mathcal{N}^k) = ((n+1)!)^k \cdot (n+1).$$

#### Note

In the proof (lines 538–543), $\mathcal{N}^k$ is treated as acting as $((n+1)!)^k$ *independent* perceptrons across the $((n+1)!)^k$ maximal simplices of $\operatorname{Sd}^k \sigma$. For the vertex-indexed SIMAP layer $\mathcal{N}^k(x) = \operatorname{softmax}(\xi_{\operatorname{Sd}^k \sigma}(x) \cdot \Omega^k)$, however, adjacent maximal simplices share vertices of $\operatorname{Sd}^k \sigma$ and therefore share the corresponding rows of $\Omega^k$ (ensuring continuity of $x \mapsto \xi_{\operatorname{Sd}^k \sigma}(x) \cdot \Omega^k$ across shared faces). Because the pre-softmax score difference is a linear functional on $\mathbb{R}^{|V(\operatorname{Sd}^k \sigma)|}$ evaluated at $\xi_{\operatorname{Sd}^k \sigma}(x)$, its VC-dimension is bounded above by the number of vertices $|V(\operatorname{Sd}^k \sigma)|$ (and equals $|V(\operatorname{Sd}^k \sigma)|$ because the $|V(\operatorname{Sd}^k \sigma)|$ vertices of $\operatorname{Sd}^k \sigma$ have standard basis coordinate vectors).

For $k = 0$, $|V(\operatorname{Sd}^0 \sigma)| = n + 1 = ((n+1)!)^0 (n+1)$, so the formula holds. For $k = 1$ and $n \ge 1$, $|V(\operatorname{Sd}^1 \sigma)| = 2^{n+1} - 1 < (n+1)!(n+1)$. In particular, for $n = 1$ and $k = 1$ ($\sigma = [0, 1] \subset \mathbb{R}$, subdivided at $1/2$ into $[0, 1/2]$ and $[1/2, 1]$ with $3$ vertices),
$$\mathrm{VC}(\mathcal{N}^1) = 3 < 4 = ((1+1)!)^1 \cdot (1+1).$$

#### Lean Counterexample & Sharp Amended Theorems

In [`Papers/arxiv_2403_15083/ClassificationCapacity.lean`](Papers/arxiv_2403_15083/ClassificationCapacity.lean), all statements are proved under standard Lean axioms:
- **Exact VC-dimension of the vertex-indexed SIMAP layer** (`vcDimNat_coupledSimapBinaryClass` and `vcDimNat_coupledSimapBinaryClass_one`): for all $n, k \in \mathbb{N}$,
  $$\mathrm{VC}(\mathcal{N}^k) = \big|V(\operatorname{Sd}^k \sigma)\big|,$$
  and in particular $\mathrm{VC}(\mathcal{N}^1) = 2^{n+1} - 1$.
- **Compiling counterexample at $n = 1, k = 1$** (`theorem_3_6_counterexample` and `not_shattersSet_coupledSimapBinaryClass_one_one`): proves $\mathrm{VC}(\mathcal{N}^1) = 3 \ne ((1+1)!)^1 (1+1)$ and shows explicitly that no $4$-point subset of $|\sigma| = [0, 1]$ can be shattered by $\mathcal{N}^1$.
- **Exact VC-dimension of the uncoupled simplex-wise architecture** (`vcDimNat_uncoupledSimapBinaryClass`): if each of the $((n+1)!)^k$ maximal $n$-simplices of $\operatorname{Sd}^k \sigma$ is assigned an independent weight vector in $\mathbb{R}^{n+1}$ (as described in lines 469 and 541–542), then for every $n, k \ge 0$ its VC-dimension is indeed $((n+1)!)^k \cdot (n+1)$.

---

### 2. Multi-Class Separability Within a Single Simplex (`Lemma 3.7`, Section 3.3, line 549)

#### Source Statement (`arXiv:2403.15083v1`)

`Lemma 3.7` (`main.tex`, lines 549–563) states that for a dataset $D = (X, \lambda)$ with $X \subset \mathbb{R}^n$, any $k \ge 0$, and any simplex $\mu \in \operatorname{Sd}^k \sigma$, if $Y = \{x^0, \dots, x^{n+1}\} \subseteq X$ is a set of $n + 2$ points in $|\mu|$ whose labels $\lambda(x^0), \dots, \lambda(x^{n+1})$ are pairwise distinct, then $\mathcal{N}^k$ cannot correctly classify $X$.

#### Note

In the proof (lines 566–569), the authors observe that for $x \in |\mu|$ the input vector $\xi_{\operatorname{Sd}^k \sigma}(x)$ has at most $n + 1$ nonzero coordinates, and infer from this that the output $\mathcal{N}^k(x) = \operatorname{softmax}(\xi_{\operatorname{Sd}^k \sigma}(x) \cdot \Omega^k)$ also has at most $n + 1$ nonzero coordinates. While $\xi_{\operatorname{Sd}^k \sigma}(x)$ has at most $n + 1$ nonzero entries, multiplying by an unconstrained weight matrix $\Omega^k \in \mathbb{R}^{N_k \times C}$ produces $C$ arbitrary affine functions on $|\mu|$, and $\operatorname{softmax}$ is strictly positive in all $C$ coordinates and preserves strict inequalities among logits. Consequently, when $C \ge n + 2$, an unconstrained weight matrix $\Omega^k$ *can* assign distinct strict argmax classes to $n + 2$ (or even arbitrarily many) points inside a single $n$-simplex $|\mu|$.

Concretely, for $n = 1$, $k = 0$, $\mu = \sigma = [0, 1] \subset \mathbb{R}$, $C = 3$, and $Y = \{0, 1/2, 1\} \subset |\sigma|$ with labels $\lambda(0) = 0$, $\lambda(1/2) = 1$, $\lambda(1) = 2$, the $2 \times 3$ weight matrix
$$\Omega = \begin{pmatrix} 10 & 6 & 0 \\ 0 & 6 & 10 \end{pmatrix}$$
yields logits $b(x) \cdot \Omega = (10(1 - x),\, 6,\, 10x)$ on $x \in [0, 1]$, whose unique strict maximum (preserved by $\operatorname{softmax}$) is $0$ at $x = 0$, $1$ at $x = 1/2$, and $2$ at $x = 1$.

The claimed impossibility holds under the simplicial-map regime introduced earlier in Section 3.3 (line 481), where each row of $\Omega^k$ is restricted to a one-hot label vector in $L = \{e_0, \dots, e_{C-1}\}$ (so $\Omega^k$ represents a vertex map $\varphi^{(0)} : V(\operatorname{Sd}^k \sigma) \to L$ and at most $n + 1$ classes appear among the vertices of $\mu$), or for binary shattering ($C = 2$).

#### Lean Counterexample & Sharp Amended Theorems

In [`Papers/arxiv_2403_15083/ClassificationCapacity.lean`](Papers/arxiv_2403_15083/ClassificationCapacity.lean):
- **Compiling counterexample at $n = 1, k = 0, C = 3$** (`lemma_3_7_counterexample`): constructs the $1$-simplex $\sigma = [0, 1]$ from `Lemma 3.1`, the $3$-point dataset $Y = \{0, 1/2, 1\} \subset |\sigma|$ with pairwise distinct labels $0, 1, 2 \in \mathrm{Fin}\,3$, and the weight matrix $\Omega = \bigl(\begin{smallmatrix} 10 & 6 & 0 \\ 0 & 6 & 10 \end{smallmatrix}\bigr)$, and proves that $\mathcal{N}^0(x)$ attains its unique strict maximum at class $\lambda(x)$ for every $x \in Y$.
- **Sharp repaired multi-class theorem** (`not_correctlyClassified_of_oneHotRows`): proves that whenever every row of $\Omega^k$ is a one-hot basis vector $e_c$ ($c \in \mathrm{Fin}\,C$), for any face $\mu \in \operatorname{Sd}^k \sigma$ and any $(n + 2)$-element subset $Y \subseteq |\mu|$ with pairwise distinct labels, $\mathcal{N}^k$ cannot correctly classify $Y$ (or any superset $X \supseteq Y$).
- **Binary shattering bound within a single simplex** (`not_shattered_within_simplex`): proves that for unconstrained binary weight matrices, no $(n + 2)$-element subset $Y \subseteq |\mu|$ can be shattered by $\mathcal{N}^k$.

## Source & Attribution

- **Title**: *SIMAP: A simplicial-map layer for neural networks*
- **Author(s)**: Rocio Gonzalez-Diaz, Miguel A. Gutiérrez-Naranjo, Eduardo Paluzo-Hidalgo
- **Copyright**: Copyright © 2024 Rocio Gonzalez-Diaz, Miguel A. Gutiérrez-Naranjo, Eduardo Paluzo-Hidalgo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.15083 (`arXiv:2403.15083v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered Mathematics (Sections 2 and 3 of `arXiv:2403.15083v1`)**:
  - **Combinatorial & geometric simplicial complexes (`Basic.lean`)**: abstract simplicial complexes, simplex dimension and maximal simplices (facets), affine simplices and geometric realizations in $\mathbb{R}^n$, face and complex barycentric coordinates $b(x)$ and $\xi_K(x)$ (including overlap invariance across shared faces), iterated barycentric subdivision $\operatorname{Sd}^k K$ and its realization homeomorphism onto $|K|$, continuous Euclidean simplicial maps, and the worked planar $2$-simplex subdivision example (`Example 2.1`).
  - **Enclosing simplex & subdivision transition matrices (`SubdivisionMatrix.lean`)**: the unit hypercube $\mathcal{H} = [0,1]^n \subset \mathbb{R}^n$, the enclosing $n$-simplex $\sigma$ with vertex matrix $S$ and inclusion $\mathcal{H} \subseteq |\sigma|$ (`Lemma 3.1`), the augmented matrix $T = (\mathbf{1} \mid S)$ and barycentric coordinate matrix $M$ with $T M = I_{n+1}$ (`Lemma 3.2`), ordered barycentric subdivision simplices $\sigma^\pi$ and lower-triangular/bidiagonal transition matrices $Q$ and $P$ with $Q P = I_{n+1}$ (`Lemma 3.4`), and the non-increasing barycentric coordinate chamber test (`Lemma 3.5`).
  - **SIMAP layers, weight transfer & worked XOR classification (`SimapLayer.lean`)**: one-hot encodings, $\mathrm{softmax}$ order preservation, cross-entropy loss derivative, the vertex-indexed SIMAP layer $\mathcal{N}^k(x) = \mathrm{softmax}(\xi_{\mathrm{Sd}^k \sigma}(x) \cdot \Omega^k)$, exact weight-transfer invariance $\xi_{\mathrm{Sd}^{k+1}\sigma}(x) \cdot (Q_k \cdot \Omega^k) = \xi_{\mathrm{Sd}^k \sigma}(x) \cdot \Omega^k$, and the 8-point planar XOR dataset (`Example 3.8`) proving non-separability at $k = 0$ and explicit exact classification at $k = 1$.
  - **VC-dimension & single-simplex classification capacity (`ClassificationCapacity.lean`)**: exact VC-dimension formulas for both the coupled vertex-indexed SIMAP layer ($|V(\mathrm{Sd}^k \sigma)|$, equal to $2^{n+1}-1$ at $k=1$) and the uncoupled simplex-wise perceptron model ($((n+1)!)^k (n+1)$ for all $n, k \ge 0$), sharp multi-class non-separability within a single simplex under one-hot simplicial-map rows, binary shattering impossibility within a single simplex, and compiling counterexamples and adjusted formulations for `Theorem 3.6` and `Lemma 3.7` (see `## Formalization Notes`).
- **Out-of-Scope Material**: Section 4 reports empirical numerical experiments (`scikit-learn` synthetic benchmarks and MNIST convolutional neural network training) rather than formal mathematical statements and is not formalized.

## Module Structure

| Module | Source Section (`arXiv:2403.15083v1`) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2403_15083/Basic.lean`](Papers/arxiv_2403_15083/Basic.lean) | Section 2 | Simplicial complexes, barycentric coordinates $b(x)$ and $\xi_K(x)$, iterated barycentric subdivision $\mathrm{Sd}^k K$, continuous simplicial maps, and `Example 2.1`. |
| [`Papers/arxiv_2403_15083/SubdivisionMatrix.lean`](Papers/arxiv_2403_15083/SubdivisionMatrix.lean) | Sections 3.1–3.2 | Hypercube $[0,1]^n$, enclosing $n$-simplex $\sigma$, matrices $S, T, M, P, Q$, `Lemma 3.1`, `Lemma 3.2`, `Lemma 3.4`, and `Lemma 3.5`. |
| [`Papers/arxiv_2403_15083/SimapLayer.lean`](Papers/arxiv_2403_15083/SimapLayer.lean) | Section 3.3 | Softmax, cross-entropy gradient, SIMAP layer $\mathcal{N}^k$, weight-transfer invariance, and `Example 3.8` (XOR). |
| [`Papers/arxiv_2403_15083/ClassificationCapacity.lean`](Papers/arxiv_2403_15083/ClassificationCapacity.lean) | Section 3.3 | VC-dimension (`Theorem 3.6`), facet count $((n+1)!)^k$, uncoupled SIMAP capacity, and single-simplex multi-class/binary separation (`Lemma 3.7`). |
| [`Papers/arxiv_2403_15083.lean`](Papers/arxiv_2403_15083/) | Root export | Re-exports all paper modules under `Papers.arxiv_2403_15083`. |
| `## Formalization Notes` | Statement discrepancies | Formal analysis, compiling Lean counterexamples, and sharp amended theorems for `Theorem 3.6` and `Lemma 3.7`. |
