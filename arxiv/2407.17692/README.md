# Arithmetic and $k$-Maximality of the Cyclic Free Magma

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: Carles Cardó, *Arithmetic and $k$-maximality of the cyclic free magma*, *Algebra Universalis* **80**:35 (2019), `arXiv:2407.17692v1`.

All items below refer to the compiled LaTeX source `arithmeticfreemag.tex` of `arXiv:2407.17692v1` and are accompanied by formal counterexamples and amended statements proved inside `namespace Papers.arxiv_2407_17692` under standard Lean axioms.

---

### 1. Proposition 3.5 (line 392, `arXiv:2407.17692v1`)

- **Source statement**: For composite $n > 1$,
  $$\Pi_n = \sum_{s=1}^{\Omega(n)} \sum_{\substack{1 < k_1, \dots, k_s < n \\ k_1 \cdots k_s = n}} (-1)^{s+1} c_{k_1} \cdots c_{k_s}.$$
- **Note**: Writing the strict upper bound $k_i < n$ across all $1 \le s \le \Omega(n)$ makes the $s = 1$ inner sum empty ($1 < k_1 < n$ and $k_1 = n$ cannot hold simultaneously), so the $s = 1$ term contributes $0$ rather than $c_n$. Consequently, the printed sum equals $\Pi_n - c_n$ for every $n > 1$; at $n = 4$ ($\Omega(4) = 2$, $c_2 = 1$, $c_4 = 5$), $\Pi_4 = 4$ whereas the printed formula evaluates to $-1$.
- **Counterexample**: `FreeAddMagma.literal_prop_3_5_false_at_four` and `FreeAddMagma.sum_strictFactorTuples_eq_sub` (`Papers/arxiv_2407_17692/FactorTuples.lean`).
- **Amended statements**: `FreeAddMagma.primeCount_eq_altSum_factorTuples` (dropping $k_i < n$, valid uniformly for all $n > 1$) and `FreeAddMagma.primeCount_eq_magmaCatalan_add_altSum_strictFactorTuples` (separating the $s = 1$ term $c_n$ from $2 \le s \le \Omega(n)$).

---

### 2. Example 4.3 and Example 4.8 (Longitudinal, Tail, and Modular-Length Submagmas, lines 484–488 and 531, `arXiv:2407.17692v1`)

- **Source statements**:
  1. Line 484: *"Longitudinal submagmas form a complete sublattice of $\mathbf{Sub}(\mathbb{M})$."*
  2. Line 486: *"Such submagmas [$M_i = \ell^{-1}(\{n \in \mathbb{N} \mid n \ge i\})$] form a complete sublattice of that of the longitudinal submagmas, which is distributive: $M_i \cap M_j = M_{\min\{i,j\}}$, $M_i \vee M_j = M_{\max\{i,j\}}$."*
  3. Line 488 and Example 4.8 (line 531): For $\alpha \ge 1$, $a\mathbb{M} \subsetneq \ell^{-1}(\ell(a)\mathbb{N})$, and $\mathcal{G}(\ell^{-1}(\alpha\mathbb{N})) = \bigcup_{\alpha \mid p+q,\, \alpha \nmid p,\, \alpha \nmid q} (\mathbb{M})_p + (\mathbb{M})_q$.
- **Discrepancies**:
  1. Longitudinal submagmas are closed under `⊥`, `⊤`, binary intersection `⊓`, and arbitrary infima `sInf`, and are order-isomorphic to `AddSubsemigroup ℕ+` (`FreeAddMagma.longitudinalOrderIsoPNat`), but they are not closed under the submagma join `⊔` in $\mathbf{Sub}(\mathbb{M})$: $\ell^{-1}(2\mathbb{N}) \vee \ell^{-1}(3\mathbb{N})$ contains $2 + 3_-$ (length $5$) but not $1 + 4_-$ (length $5$).
  2. Because $M_i$ is antitone in $i$, binary meet and join exchange $\min$ and $\max$: $M_i \cap M_j = M_{\max\{i,j\}}$ and $M_i \vee M_j = M_{\min\{i,j\}}$. Moreover, $\bigcap_{i \ge 1} M_i = \emptyset$, which is outside $\{M_i \mid i \ge 1\}$.
  3. At the generator/unit boundary $a = 1$ (and modulus $\alpha = 1$), $1\mathbb{M} = \mathbb{M} = \ell^{-1}(1\mathbb{N})$ has $\mathcal{G}(\mathbb{M}) = \{1\}$, while the union over $1 \nmid p, 1 \nmid q$ is empty.
- **Counterexamples**: `FreeAddMagma.not_isLongitudinal_sup`, `FreeAddMagma.tailSubmagma_two_inf_three_ne_min`, `FreeAddMagma.iInf_tailSubmagma` (`Papers/arxiv_2407_17692/Submagmas.lean`), and `FreeAddMagma.minGenSet_divisorLongitudinal_one_ne` (`Papers/arxiv_2407_17692/SymmetricSubmagmas.lean`).
- **Amended statements**: `FreeAddMagma.IsLongitudinal.inf`, `FreeAddMagma.IsLongitudinal.sInf`, `FreeAddMagma.longitudinalOrderIsoPNat`, `FreeAddMagma.tailSubmagma_inf`, `FreeAddMagma.tailSubmagma_sup`, `FreeAddMagma.principalSubmagma_lt_divisorLongitudinal_iff` ($a\mathbb{M} \subsetneq \ell^{-1}(\ell(a)\mathbb{N}) \iff a \neq 1$), and `FreeAddMagma.minGenSet_divisorLongitudinal` (for $2 \le \alpha$).

---

### 3. Lemma 4.5 (Minimal Generating Set and Galois Connection, lines 504–505 and 513, `arXiv:2407.17692v1`)

- **Source statement**: *"The pair of mappings $\langle \cdot \rangle : 2^{\mathbb{M}_X} \longrightarrow \mathbf{Sub}(\mathbb{M}_X)$, $\mathcal{G} : \mathbf{Sub}(\mathbb{M}_X) \longrightarrow 2^{\mathbb{M}_X}$ form a Galois connection"* and *"we have that $M \subseteq \langle A \rangle$ iff $\mathcal{G}(M) \subseteq A$"*.
- **Note**: $\mathcal{G}$ is neither monotone nor antitone; for $M = 2\mathbb{M}$ and $A = \{1\}$, $2\mathbb{M} \subseteq \mathbb{M} = \langle \{1\} \rangle$ holds whereas $\mathcal{G}(2\mathbb{M}) = \{2\} \nsubseteq \{1\}$.
- **Counterexamples**: `FreeAddMagma.not_galoisConnection_closure_minGenSet`, `FreeAddMagma.not_monotone_minGenSet`, and `FreeAddMagma.not_antitone_minGenSet` (`Papers/arxiv_2407_17692/SymmetricSubmagmas.lean`).
- **Amended statements**: `FreeAddMagma.le_closure_iff_minGenSet_subset_closure` ($S \le \langle A \rangle \iff \mathcal{G}(S) \subseteq \langle A \rangle$) and the Galois insertion `FreeAddMagma.giClosureCoe` between `AddSubsemigroup.closure` and underlying-set coercion (`Papers/arxiv_2407_17692/Submagmas.lean`).

---

### 4. Example 4.9 (Parity of Rank in Symmetric Submagma Decompositions, lines 550–554, `arXiv:2407.17692v1`)

- **Source statement**: In the decomposition $N = S \vee T$ with $S \cap T = \emptyset$, $T$ strongly symmetric, and $S$ symmetric containing no nonempty strongly symmetric submagma, *"When $N$ has finite rank, $\mathrm{rk}(S)$ is even"*.
- **Note**: Non-dyadic trees can still be fixed by mirror reflection, for example $3_- + 3_+$ (of length $6$). For $N = \langle 3_- + 3_+ \rangle$, every decomposition $N = S \vee T$ with $T$ strongly symmetric forces $T = \emptyset$ and $S = N$, which has odd rank $1$.
- **Counterexample**: `FreeAddMagma.not_even_rank_in_symmetric_decomposition` (`Papers/arxiv_2407_17692/SymmetricSubmagmas.lean`).
- **Formalized statement**: `FreeAddMagma.even_ncard_minGenSet_iff_even_nonDyadic_fixed` ($\mathrm{rk}(S)$ is even if and only if the number of non-dyadic mirror-fixed minimal generators of $N$ is even).

---

### 5. Definition 6.1 ($k$-Maximality Gloss vs Chain Length, line 680; cf. lines 164 and 193, `arXiv:2407.17692v1`)

- **Source statement**: *"we say that $X \in \mathcal{L}$ is $k$-maximal iff the longest ascending chain from $X$ to $U$ has length $k$, i.e. there are only $k-1$ elements between $X$ and $U$."*
- **Note**: Any strict chain $X = X_0 < X_1 < \dots < X_k = U$ of length $k$ contains $k - 1$ strict intermediate elements *within that chain*, whereas the open interval $(X, U) = \{Y \in \mathcal{L} \mid X < Y < U\}$ has cardinality $k - 1$ only when $[X, U]$ is linearly ordered. For $N = \{1, 3_-, 5_+\}^\complement \in \mathbf{Sub}(\mathbb{M})$ (Example 6.4 and Figure 2), the longest ascending chain from $N$ to $\mathbb{M}$ has length $3$, while $(N, \mathbb{M}) = \{\{1\}^\complement, \{1, 3_-\}^\complement, \{1, 5_+\}^\complement\}$ has $3 \neq 2$ elements.
- **Counterexample**: `FreeAddMagma.isKMaximal_and_ncard_Ioo_complSubmagma_example_three` (`Papers/arxiv_2407_17692/PrimeSpectrum.lean`).
- **Amended statements**: `Order.IsKMaximal` (`Papers/arxiv_2407_17692/KMaximalOrder.lean`) is defined by the primary chain-length condition (`Order.coheight x = k`, `Order.isKMaximal_iff_exists_ltSeries_top`), under which Theorem 6.10 (`FreeAddMagma.isKMaximal_iff_encard_compl_eq`, `Papers/arxiv_2407_17692/PrimeSpectrum.lean`) holds for all submagmas of $\mathbb{M}$, and `FreeAddMagma.ncard_Ioo_eq_sub_one_iff_isSlimPrimeSet_compl` (`Papers/arxiv_2407_17692/SlimPrimeSets.lean`) characterizes when $|(N, \mathbb{M})| = k - 1$ via slimness of $N^\complement$.

---

### 6. Proposition 6.6(3) (lines 719 and 726, `arXiv:2407.17692v1`)

- **Source statement**: For subsets $\mathfrak{p}, \mathfrak{q}$ of a magma $M$, *"$\mathfrak{p}, \mathfrak{q}$ prime $\implies \mathfrak{p} \cup \mathfrak{q} \cup (\mathfrak{p} + \mathfrak{q})$ prime."*
- **Note**: While items (1), (2), and (4) hold for any magma $M$, the proof step on line 726 (*"$x + y \in \mathfrak{p} + \mathfrak{q}$, which means that $x \in \mathfrak{p}$ and $y \in \mathfrak{q}$"*) requires $M$ to be unidecomposable. In the graded commutative magma $\mathbb{N}_+ \times \mathbb{N}_+$, $\mathfrak{p} = \{(2, 1)\}$ and $\mathfrak{q} = \{(1, 2)\}$ are additive prime sets, yet $(1, 1) + (2, 2) = (3, 3) \in \mathfrak{p} + \mathfrak{q}$ with neither $(1, 1)$ nor $(2, 2)$ in $\mathfrak{p} \cup \mathfrak{q} \cup (\mathfrak{p} + \mathfrak{q})$.
- **Counterexample**: `AddMagma.not_isAddPrimeSet_union_union_add_pnat_prod` (`Papers/arxiv_2407_17692/PrimeSets.lean`).
- **Amended statements**: `AddMagma.IsAddPrimeSet.union_union_add` (assuming `[AddMagma.IsUnidecomposable M]`) and `FreeAddMagma.isAddPrimeSet_union_union_add` (unconditional on free magmas).

---

### 7. Proposition 6.7(4) (Properness of Closed Subsets, lines 737 and 750–756, `arXiv:2407.17692v1`)

- **Source statement**: *"If $M = \mathbb{M}$ and $\mathfrak{s} \neq \emptyset$ is closed, $\mathfrak{s}^\complement$ is not finitely generated."*
- **Note**: Because $\emptyset \in \mathbf{Sub}(\mathbb{M})$ with $\mathcal{G}(\emptyset) = \emptyset$ and $\mathrm{rk}(\emptyset) = 0$ by convention (lines 209 and 500–501), the improper closed set $\mathfrak{s} = \mathbb{M}$ satisfies $\mathfrak{s} \neq \emptyset$ while $\mathfrak{s}^\complement = \emptyset = \langle \emptyset \rangle$ is generated by the finite set $\emptyset$; the proof on line 752 forms $b = (\cdots(a_1 + a_2) + \cdots + a_n) \in \mathfrak{s}^\complement$, requiring $n \ge 1$ ($\mathfrak{s} \neq \mathbb{M}$).
- **Counterexample**: `FreeAddMagma.complSubmagma_univ_finitely_generated` (`Papers/arxiv_2407_17692/PrimeSets.lean`).
- **Amended statements**: `FreeAddMagma.not_fg_complSubmagma_of_isAddClosedSet` (for nonempty proper closed sets $\mathfrak{s} \neq \mathbb{M}$) and `FreeAddMagma.fg_complSubmagma_iff_of_isAddClosedSet` ($\mathfrak{s}^\complement$ is finitely generated if and only if $\mathfrak{s} = \emptyset \lor \mathfrak{s} = \mathbb{M}$).

---

### 8. Theorem 7.4 (line 892) and Digraph $\mathcal{R}_\rightarrow$ Out-Degrees (line 922, `arXiv:2407.17692v1`)

- **Source statements**:
  1. Theorem 7.4 (line 892): *"$\mathfrak{p} \subset \mathbb{M}$ is a finite prime set iff there is a rooted tree $T$ with $|T| = |\mathfrak{p}|$ such that $\mathfrak{p} \in \Lambda(T)$."*
  2. Digraph remark (line 922): *"The out-degree of a vertex $x$ is two, provided that $x \notin \mathbb{M} \cdot 2$. When $x \in \mathbb{M} \cdot 2$, the out-degree is one if $x \neq 1$, and zero if $x = 1$."*
- **Discrepancies**:
  1. By Proposition 7.1(1) (line 828), $\emptyset$ is a finite prime set of size $0$, whereas every rooted tree $T$ has a root $r \in T$ with $\sigma(\mathrm{Lab}(r)) = 1$, so every $\mathfrak{p} \in \Lambda(T)$ contains $1$ and is nonempty.
  2. Every element of $\mathbb{M} \cdot 2$ has even length $\ge 2$, so $1 \notin \mathbb{M} \cdot 2$, while the out-degree of $1$ in $\mathcal{R}_\rightarrow$ is $0 \neq 2$.
- **Counterexamples**: `FreeAddMagma.isAddPrimeSet_empty_and_not_exists_rootedTreeFamily` and `FreeAddMagma.one_notMem_univ_mul_two_and_ncard_immChildOutSet_ne_two` (`Papers/arxiv_2407_17692/SpanningArborescence.lean`).
- **Amended statements**: `FreeAddMagma.isAddPrimeSet_iff_exists_rootedTreeFamily` and `FreeAddMagma.isAddPrimeSet_iff_exists_fin_rootedTreeFamily` (for nonempty finite subsets $\mathfrak{p}$), and the exact out-degree formulas `FreeAddMagma.ncard_immChildOutSet_one`, `FreeAddMagma.ncard_immChildOutSet_of_mem_univ_mul_two`, and `FreeAddMagma.ncard_immChildOutSet_of_ne_one_of_notMem_univ_mul_two`.

---

### 9. Lemma 7.6 (lines 996–1008) and Example 7.7 (lines 1013–1017, `arXiv:2407.17692v1`)

- **Source statements**:
  1. Lemma 7.6 (line 996): *"If $T$ is a rooted tree and $\mathfrak{p} \in \Lambda(T)$: $\mathrm{width}(\mathbf{Spec}_+(\mathfrak{p})) \ge \text{number of leaves of } T$."*
  2. Example 7.7 (lines 1013–1017): Slim prime sets of size $n$ are written as $\{1, a_1 \pm 1, a_2 \pm (a_1 \pm 1), \dots, a_n \pm (a_{n-1} \pm (\cdots(a_1 \pm 1)\cdots))\}$, and *"the unique slim closed sets must be of the form $[2^n] = \{1, 2, 2^2, \dots, 2^n\}$ for some $n \ge 0$"*.
- **Discrepancies**:
  1. Without the cardinality hypothesis $|\mathfrak{p}| = |T|$ (implicitly assumed on line 1003 to make $\sigma \circ \mathrm{Lab} : T \to \mathfrak{p}$ bijective), a non-injective substitution on the $3$-vertex star tree $T$ ($2$ rooted leaves) yields $\mathfrak{p} = \{1, 2\} \in \Lambda(T)$ with $\mathrm{width}(\mathbf{Spec}_+(\{1, 2\})) = 1 < 2$. Moreover, even when $|\mathfrak{p}| = |T|$, line 1006's intermediate deduction that leaf images are $\le$-maximal in $\mathfrak{p}$ does not hold in general (on the $3$-vertex star tree, $\{1, 2, 3_-\} \in \Lambda(T)$ has $|\mathfrak{p}| = 3 = |T|$, yet leaf image $2 < 3_-$ is not $\le$-maximal). Under $|\mathfrak{p}| = |T|$, however, the leaf-pruning complements $\mathfrak{p} \setminus \{\varphi(v)\} \in \mathbf{Spec}_+(\mathfrak{p})$ form an antichain proving the Lemma 7.6 inequality.
  2. Including $1$ together with $n$ distinct signed additions gives $n + 1$ elements, so a slim prime set of size $n \ge 1$ uses $n - 1$ signed steps. For slim closed sets, restricting to nonempty finite subsets characterizes $[2^n]$, while among arbitrary subsets of $\mathbb{M}$ both $\emptyset$ and the infinite dyadic set $\{2^k \mid k \in \mathbb{N}\}$ also have linearly ordered prime spectra of width $1$.
- **Counterexamples**: `FreeAddMagma.starGraph_fin_three_width_lt_leaves` and `FreeAddMagma.starGraph_fin_three_leaf_not_maximal` (`Papers/arxiv_2407_17692/FiveVertexTrees.lean`), and `FreeAddMagma.ncard_image_pmPathChain_Iio_succ_ne` and `FreeAddMagma.isAddClosedSet_and_isSlimPrimeSet_empty_and_range_two_pow` (`Papers/arxiv_2407_17692/SlimPrimeSets.lean`).
- **Amended statements**: `FreeAddMagma.encard_leaves_le_antichainWidthENat_addPrimeSpectrum` (under `p.ncard = Nat.card V`, `Papers/arxiv_2407_17692/FiveVertexTrees.lean`), `FreeAddMagma.IsSlimPrimeSet.exists_pmPathChain` ($n - 1$ steps for size $n$), `FreeAddMagma.isAddClosedSet_and_isSlimPrimeSet_iff_exists_two_pow` (nonempty finite closed sets), and `FreeAddMagma.isAddClosedSet_and_isSlimPrimeSet_iff` (all subsets of $\mathbb{M}$).

## Source & Attribution

- **Title**: *Arithmetic and $k$-maximality of the cyclic free magma*
- **Author(s)**: Carles Cardó
- **Copyright**: Copyright © 2024 Carles Cardó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17692 (`arXiv:2407.17692v1`); DOI: https://doi.org/10.1007/s00012-019-0608-2 (*Algebra Universalis* **80**:35, 2019).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a Lean 4 formalization of Sections 2–7 of `arXiv:2407.17692v1` inside
`namespace Papers.arxiv_2407_17692` (`Papers/arxiv_2407_17692.lean`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or unproved conjectures are
assumed. Statement discrepancies and boundary conditions encountered in the source text are
documented with formal counterexamples and sharp amended theorems in `## Formalization Notes`.

Free additive magmas are represented directly on Mathlib's `FreeAddMagma` carrier (with the cyclic
free magma $\mathbb{M}$ modeled as `FreeAddMagma Unit` and generator $1 = \mathrm{of}\,()$),
submagmas on `AddSubsemigroup` (whose bottom element `⊥` is the empty submagma $\emptyset$), order
height/coheight and Krull dimension on `Order.height`, `Order.coheight`, and `Order.krullDim`, and
rooted trees and rooted-tree isomorphisms on `SimpleGraph.IsTree` and `SimpleGraph.TreeRootedIso`
(`PaperLib.Combinatorics.SimpleGraph.RootedTreeAut`).

## Section-to-Module Mapping

| Paper section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 2: *Free magmas* (Definitions 2.1–2.2) | `Papers/arxiv_2407_17692/FreeMagma.lean` | Magma gradations (`AddMagma.IsGradation`, `AddMagma.IsGraded`), minimal generating sets (`AddSubsemigroup.IsMinGeneratingSet`), free additive magmas (`AddMagma.IsFree`), homogeneous slices, universal quotient properties, and generator bijections. |
| Section 2: *Characterization & products* (Definition 2.3, Theorem 2.4, Examples 2.5–2.6) | `Papers/arxiv_2407_17692/Unidecomposable.lean` | Unidecomposability (`AddMagma.IsUnidecomposable`), characterization `AddMagma.isFree_iff_isGraded_and_isUnidecomposable` (Theorem 2.4), finite and infinite-tree sharpness examples (`AddMagma.InfBinaryTree`, Example 2.5), and direct products (Example 2.6). |
| Section 2: *The cyclic free magma* (Definition 2.2) | `Papers/arxiv_2407_17692/CyclicFreeMagma.lean` | Generator `1`, immediate summands `FreeAddMagma.ImmChild`, subtree partial order, dyadic and comb trees, and Catalan slice enumeration $c_n = C_{n-1}$. |
| Section 3: *Substitution product & primes* (Definitions 3.1–3.2) | `Papers/arxiv_2407_17692/Arithmetic.lean` | Substitution product `x * y`, left distributivity, two-sided cancellation, external right magma action `AddMagma.rightAct`, left divisibility, equidivisibility, and unique prime factorization (`FreeAddMagma.freeMonoidIrreducibleEquiv`). |
| Section 3: *Left $\gcd$ & endomorphisms* (Theorem 3.3, Proposition 3.4) | `Papers/arxiv_2407_17692/Endomorphisms.lean` | Greatest common leftmost divisor `FreeAddMagma.leftGcd`, divisibility and primality of sums (Theorem 3.3), and endomorphisms and automorphisms of $\mathbb{M}$ (Proposition 3.4). |
| Section 3: *Prime-tree recurrence* (Section 3, Proposition 3.5) | `Papers/arxiv_2407_17692/PrimeCounting.lean` | Euclid divisibility property, shifted Catalan sequence `FreeAddMagma.magmaCatalan`, prime-tree count $\Pi_n$ (`FreeAddMagma.primeCount`), and proper-divisor recurrence. |
| Section 3: *Dirichlet convolution & alternating sums* (Proposition 3.5) | `Papers/arxiv_2407_17692/FactorTuples.lean` | Partial Dirichlet convolution `FreeAddMagma.partialDirichletConv`, factor tuples, and repaired alternating-sum formulas for $\Pi_n$ (Proposition 3.5). |
| Section 3: *Closed forms & asymptotic density* (Example 3.6, Proposition 3.7) | `Papers/arxiv_2407_17692/PrimeAsymptotics.lean` | Closed-form formulas for $\Pi_{p^k}, \Pi_{pq}, \Pi_{p^2}, \Pi_{p^2q}, \Pi_{pqr}, \Pi_{p^3}$ (Example 3.6), OEIS `A035010` values $\Pi_1, \dots, \Pi_{13}$, and $\lim_{n \to \infty} \Pi_n / c_n = 1$ (Proposition 3.7). |
| Section 4: *Submagmas & minimal generators* (Proposition 4.1, Examples 4.2–4.3, Definition 4.4, Lemmas 4.5–4.6) | `Papers/arxiv_2407_17692/Submagmas.lean` | Freeness of submagmas (`AddSubsemigroup.instIsFreeSubtype`), right and left multiples (Proposition 4.1), principal, maximal proper, longitudinal, and tail submagmas (Examples 4.2–4.3), unique minimal generating set $\mathcal{G}(N)$ (`FreeAddMagma.minGenSet`, Lemmas 4.5–4.6), and submagma rank. |
| Section 4: *Generator examples & mirror symmetry* (Examples 4.7–4.10) | `Papers/arxiv_2407_17692/SymmetricSubmagmas.lean` | Generators of $\mathbb{M} \setminus \{1\}$, $\ell^{-1}(\alpha\mathbb{N})$, and $2$-generated submagmas (Examples 4.7–4.8, 4.10), mirror reflection `FreeAddMagma.mirror`, and symmetric/strongly symmetric submagma decompositions (Example 4.9). |
| Section 4: *Uncountability & direct products* (Lemma 4.11, Theorem 4.12, Example 4.13) | `Papers/arxiv_2407_17692/SubmagmaCardinality.lean` | Right-comb minimal generating sets (Lemma 4.11), countable free magma embeddings, continuum cardinality $|\mathbf{Sub}(\mathbb{M})| = \mathfrak{c}$ (Theorem 4.12), and $\mathbb{M}^2 \simeq_+ \mathbb{M} \setminus \{1\}$ (Example 4.13). |
| Section 5: *Ideals & principal ideals* (Proposition 5.1, Theorem 5.2) | `Papers/arxiv_2407_17692/PrincipalIdeals.lean` | Right multiplicative ideals (Proposition 5.1), principal ideal inclusion, intersection trichotomy, complete meet-semilattice, coatoms, and $\gcd(a,b)\mathbb{M}$ join envelope (Theorem 5.2 and Note). |
| Section 5: *Pentagon & non-modularity* (Corollary 5.3, Figure 1) | `Papers/arxiv_2407_17692/PentagonSublattice.lean` | Five-element pentagon sublattice `FreeAddMagma.pentagonSublattice` and non-modularity and non-distributivity of $\mathbf{Sub}(\mathbb{M}_X)$ for nonempty $X$ (Corollary 5.3). |
| Section 6: *$k$-maximality & ACC* (Definition 6.1, Example 6.2) | `Papers/arxiv_2407_17692/KMaximalOrder.lean` | $k$-maximal and $k$-minimal elements (`Order.IsKMaximal`, `Order.IsKMinimal`), antichain width (`Order.antichainWidthENat`), $k$-maximality transfer from $\mathbb{M}^2$, absence of nonempty $k$-minimal submagmas, and failure of ACC (Definition 6.1, Example 6.2). |
| Section 6: *Additive prime & closed sets* (Definition 6.3, Examples 6.4–6.5, Propositions 6.6–6.7) | `Papers/arxiv_2407_17692/PrimeSets.lean` | Additive prime sets, closed sets, bilateral ideals, subtree segments, and infinite generation of proper closed-set complements (Definition 6.3, Examples 6.4–6.5, Propositions 6.6–6.7). |
| Section 6: *Prime spectra & $k$-maximal submagmas* (Definition 6.8, Figure 2, Lemma 6.9, Theorem 6.10) | `Papers/arxiv_2407_17692/PrimeSpectrum.lean` | Prime-set spectra `FreeAddMagma.AddPrimeSpectrum`, exact length $\mathrm{length}(\mathbf{Spec}_+(\mathfrak{p})) = |\mathfrak{p}|$ (Lemma 6.9), and $N$ $k$-maximal $\iff |N^\complement| = k$ (Theorem 6.10). |
| Section 7: *Small prime sets & $\pm$-labelizations* (Proposition 7.1, Definitions 7.2–7.3) | `Papers/arxiv_2407_17692/PrimeSetTrees.lean` | Signed addition `FreeAddMagma.pmAdd`, prime sets of cardinality $\le 3$ (Proposition 7.1), formal $\pm$-terms `FreeAddMagma.PmTerm` and substitutions (Definition 7.2), and rooted-tree labelizations and families $\Lambda(T)$ (Definition 7.3). |
| Section 7: *Digraph $\mathcal{R}_\rightarrow$ & arborescences* (Theorem 7.4) | `Papers/arxiv_2407_17692/SpanningArborescence.lean` | Leaf pruning, immediate-child digraph $\mathcal{R}_\rightarrow$ and its out-degrees, spanning arborescences, and the rooted-tree characterization of nonempty finite prime sets (Theorem 7.4). |
| Section 7: *Five-vertex families & leaf bounds* (Example 7.5, Lemma 7.6) | `Papers/arxiv_2407_17692/FiveVertexTrees.lean` | Faithfulness $\Lambda(T_1) = \Lambda(T_2) \iff T_1 \cong T_2$, classification of the nine $5$-vertex rooted-tree families (Example 7.5), principal spectrum downsets, and leaf-count lower bound $\mathrm{width}(\mathbf{Spec}_+(\mathfrak{p})) \ge |\mathrm{Leaves}(T)|$ when $|\mathfrak{p}| = |T|$ (Lemma 7.6). |
| Section 7: *Slim prime & closed sets* (Example 7.7) | `Papers/arxiv_2407_17692/SlimPrimeSets.lean` | Single-leaf path characterization, slim prime sets `FreeAddMagma.IsSlimPrimeSet`, join-irreducibility, path-chain representation, $|(N,\mathbb{M})| = k - 1$ criterion, and classification of slim closed sets (Example 7.7). |
